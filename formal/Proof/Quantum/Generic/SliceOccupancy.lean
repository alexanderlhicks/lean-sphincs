/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryPotential
public import VCVio.Quantum.Comp.RowWeight
public import VCVio.Quantum.Oracle.Compressed.Equivalence
import Mathlib.Tactic.NoncommRing
import VCVio.Quantum.Oracle.Compressed.CellRead

/-!
# Occupancy of a purified random table

A random function `H : X → Y` is purified as the uniform superposition `|u⟩^{⊗X}` over all
tables, `|u⟩ = |Y|^(-1/2) ∑ y, |y⟩` on each cell. A cell is *occupied* when it has left `|u⟩`,
and the occupancy of a set `S` of cells is the observable `∑ x ∈ S, (1 - |u⟩⟨u|_x)`. This file
builds that observable as the Kraus factor `purifiedOccupancy S` of a VCVio potential, and as
`tableOccupancy G S` for a table beside a further register `G`, and proves the facts the exchange
argument needs.

* `purifiedOccupancy_eq_conj`: transported through the isometry `compressTable` (tabulate, then
  compress every cell with VCVio's `compressAll`), the occupancy is the diagonal count
  `occupiedCount S D` of nonempty cells of `S` in the compressed database `D`. The purified and
  compressed occupancies are therefore the same quantity.
* `potential_conj_basisMatrix_le_rowWeight`: a call that permutes the basis of a query register
  and of the register `(X → Y) × G`, leaves that register in place and reads the table only at the
  cell `w q` addressed by the query `q` raises the table occupancy potential of `S` by at most the
  weight of the query rows with `w q ∈ S`. It is an instance of the operator form
  `potential_conj_le_add_rowWeight`; `potential_purifiedOccupancy_conj_basisMatrix_le_rowWeight`
  is the form without `G`, and VCVio's additive table oracle
  (`potential_conj_tableOracle_le_rowWeight`, `potential_purifiedQueryStep_le`) is a special case.
* `potential_kronecker_one`: a register `G` counted by the identity beside the counted register
  may be moved into the spectator, `potential (K ⊗ 1_G) ρ = potential K ρ'` with `ρ'` relabelled
  by `spectatorEquiv`; in particular `potential_tableOccupancy_eq`.
* `layoutOccupancy G ι S`: the occupancy of `S` for a register `D` that holds the table and `G`
  in its own shape, read through a layout `ι : D ≃ (X → Y) × G`. The split, the steps that
  commute with the occupancy and the one-call charge hold through any layout
  (`potential_layoutOccupancy_eq_sdiff_add`, `tsum_potential_layoutOccupancy_conj_le`,
  `potential_layoutOccupancy_conj_basisMatrix_le_rowWeight`).
* `potential_retire`: along a history run of VCVio's `historyArrivalWeight`, the occupancy
  retired at the queries (cells leaving the live set) is paid for by the initial potential and
  the per-query charges. The retirement split holds for `purifiedOccupancy` and for
  `tableOccupancy` (`potential_purifiedOccupancy_eq_sdiff_add`,
  `potential_tableOccupancy_eq_sdiff_add`), and a fresh table starts at zero
  (`potential_purifiedOccupancy_kronecker_uniform`, `potential_tableOccupancy_kronecker_uniform`).

The steps of a run other than oracle calls discharge the step hypotheses of `potential_retire`
through `tsum_potential_conj_le_of_commute`: a trace-nonincreasing step whose Kraus operators
commute with the occupancy of every counted cell does not raise the potential
(`tsum_potential_purifiedOccupancy_conj_le`, `tsum_potential_tableOccupancy_conj_le`; diagonal
operators that do not read a cell commute with its occupancy, `commute_diagonal_cellOccupied`),
and the potential shrinks with the set of cells (`potential_purifiedOccupancy_mono`).
`potential_mul` moves a potential between two layouts of the same register.
-/

@[expose] public section

open Matrix Quantum
open scoped ENNReal Kronecker ComplexOrder

namespace SliceOccupancy

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! ## One cell -/

variable (Y) in
/-- The projector `|u⟩⟨u|` onto the uniform superposition `|u⟩ = |Y|^(-1/2) ∑ y, |y⟩` of one
cell: every entry is `1 / |Y|`. -/
noncomputable def uniformProj : Matrix Y Y ℂ :=
  Matrix.of fun _ _ => (Fintype.card Y : ℂ)⁻¹

omit [DecidableEq Y] in
/-- Every entry of the uniform projector is `1 / |Y|`. -/
@[simp]
theorem uniformProj_apply (y y' : Y) : uniformProj Y y y' = (Fintype.card Y : ℂ)⁻¹ :=
  rfl

omit [DecidableEq Y] in
/-- The uniform projector is Hermitian. -/
theorem conjTranspose_uniformProj : (uniformProj Y)ᴴ = uniformProj Y := by
  ext
  simp [Matrix.conjTranspose_apply]

omit [DecidableEq Y] in
/-- The uniform projector is idempotent. -/
theorem uniformProj_mul_self [Nonempty Y] : uniformProj Y * uniformProj Y = uniformProj Y := by
  have hN : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext y y'
  simp only [Matrix.mul_apply, uniformProj_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

variable (Y) in
/-- The occupancy of the cell `x` of a purified table: `1 - |u⟩⟨u|` on the cell `x` and the
identity on every other cell. -/
noncomputable def cellOccupied (x : X) : Matrix (X → Y) (X → Y) ℂ :=
  piKron (Pi.mulSingle x (1 - uniformProj Y))

/-- The occupancy of one cell is Hermitian. -/
theorem conjTranspose_cellOccupied (x : X) : (cellOccupied Y x)ᴴ = cellOccupied Y x := by
  rw [cellOccupied, conjTranspose_piKron]
  congr 1
  funext z
  by_cases h : z = x
  · subst h
    simp [conjTranspose_uniformProj]
  · simp [Pi.mulSingle_eq_of_ne h]

/-- The occupancy of one cell is idempotent. -/
theorem cellOccupied_mul_self [Nonempty Y] (x : X) :
    cellOccupied Y x * cellOccupied Y x = cellOccupied Y x := by
  rw [cellOccupied, piKron_mul]
  congr 1
  funext z
  by_cases h : z = x
  · subst h
    simp [sub_mul, mul_sub, uniformProj_mul_self]
  · simp [Pi.mulSingle_eq_of_ne h]

/-- The occupancy of the cell `x` relates only tables that agree off `x`. -/
theorem eq_of_cellOccupied_ne_zero {x : X} {H H' : X → Y} (h : cellOccupied Y x H H' ≠ 0)
    {z : X} (hz : z ≠ x) : H z = H' z := by
  by_contra hne
  refine h ?_
  rw [cellOccupied, piKron_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ z) (by simp [Pi.mulSingle_eq_of_ne hz, hne])

/-- A diagonal operator that does not read the cell `x` commutes with the occupancy of `x`. -/
theorem commute_diagonal_cellOccupied {g : (X → Y) → ℂ} {x : X}
    (hg : ∀ H y, g (Function.update H x y) = g H) :
    Commute (diagonal g) (cellOccupied Y x) := by
  ext H H'
  rw [diagonal_mul, mul_diagonal]
  by_cases h : cellOccupied Y x H H' = 0
  · simp [h]
  · have e : H' = Function.update H x (H' x) := by
      funext z
      by_cases hz : z = x
      · subst hz
        simp
      · rw [Function.update_of_ne hz, eq_of_cellOccupied_ne_zero h hz]
    rw [e, hg, ← e, mul_comm]

/-- A diagonal operator on a table beside a further register `G` that does not read the cell `x`
commutes with the occupancy of `x`. -/
theorem commute_diagonal_cellOccupied_kronecker_one {G : Type*} [Fintype G] [DecidableEq G]
    {g : (X → Y) × G → ℂ} {x : X} (hg : ∀ H b y, g (Function.update H x y, b) = g (H, b)) :
    Commute (diagonal g) (cellOccupied Y x ⊗ₖ (1 : Matrix G G ℂ)) := by
  ext ⟨H, b⟩ ⟨H', b'⟩
  rw [diagonal_mul, mul_diagonal, kroneckerMap_apply]
  by_cases h : cellOccupied Y x H H' * (1 : Matrix G G ℂ) b b' = 0
  · simp [h]
  · have hb : b = b' := by
      by_contra hb
      exact h (by rw [Matrix.one_apply_ne hb, mul_zero])
    have hc : cellOccupied Y x H H' ≠ 0 := left_ne_zero_of_mul h
    have e : H' = Function.update H x (H' x) := by
      funext z
      by_cases hz : z = x
      · subst hz
        simp
      · rw [Function.update_of_ne hz, eq_of_cellOccupied_ne_zero hc hz]
    subst hb
    rw [e, hg, ← e, mul_comm]

/-! ## The occupancy factor of a set of cells -/

/-- The occupancy of a set `S` of cells of a purified table, as a Kraus factor: the row `(x, H)`
is row `H` of `cellOccupied Y x` for `x ∈ S` and zero otherwise. Its potential
`Kᴴ K = ∑ x ∈ S, (1 - |u⟩⟨u|_x)` (`conjTranspose_purifiedOccupancy_mul_self`) is the number of
cells of `S` that are not in the uniform state. -/
noncomputable def purifiedOccupancy (S : Finset X) : Matrix (X × (X → Y)) (X → Y) ℂ :=
  Matrix.of fun p H => if p.1 ∈ S then cellOccupied Y p.1 p.2 H else 0

/-- The entry of the occupancy factor at row `(x, H)` and column `H'`. -/
theorem purifiedOccupancy_apply (S : Finset X) (x : X) (H H' : X → Y) :
    purifiedOccupancy S (x, H) H' = if x ∈ S then cellOccupied Y x H H' else 0 :=
  rfl

/-- The potential of the occupancy factor of `S` is `∑ x ∈ S, (1 - |u⟩⟨u|_x)`. -/
theorem conjTranspose_purifiedOccupancy_mul_self [Nonempty Y] (S : Finset X) :
    (purifiedOccupancy (Y := Y) S)ᴴ * purifiedOccupancy S = ∑ x ∈ S, cellOccupied Y x := by
  ext H H'
  have hx (x : X) : ∑ G, (purifiedOccupancy (Y := Y) S)ᴴ H (x, G) * purifiedOccupancy S (x, G) H' =
      if x ∈ S then cellOccupied Y x H H' else 0 := by
    split_ifs with h
    · have e : cellOccupied Y x = (cellOccupied Y x)ᴴ * cellOccupied Y x := by
        rw [conjTranspose_cellOccupied, cellOccupied_mul_self]
      simp only [conjTranspose_apply, purifiedOccupancy_apply, h, ite_true]
      conv_rhs => rw [e]
      simp only [Matrix.mul_apply, conjTranspose_apply]
    · simp [purifiedOccupancy_apply, h]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_congr rfl fun x _ => hx x,
    ← Finset.sum_filter, Matrix.sum_apply, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-! ## Potentials of sums of factors -/

section potential

open QuantumRuntime

variable {D Z Z' A : Type*} [Fintype D] [Fintype Z] [Fintype Z'] [Fintype A]

/-- The potential of `K` depends on `K` only through `Kᴴ K`. -/
theorem potential_congr {K : Matrix Z D ℂ} {K' : Matrix Z' D ℂ} (h : Kᴴ * K = K'ᴴ * K')
    (ρ : Matrix (A × D) (A × D) ℂ) : potential K ρ = potential K' ρ := by
  classical
  rw [potential_eq, potential_eq, h]

/-- The trace of `(1 ⊗ Kᴴ K) ρ` is nonnegative on a positive semidefinite `ρ`. -/
theorem re_trace_one_kronecker_mul_nonneg [DecidableEq A] (K : Matrix Z D ℂ)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ (((1 : Matrix A A ℂ) ⊗ₖ (Kᴴ * K)) * ρ).trace.re := by
  have h := hρ.mul_mul_conjTranspose_same ((1 : Matrix A A ℂ) ⊗ₖ K)
  have e : (((1 : Matrix A A ℂ) ⊗ₖ K) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ K)ᴴ).trace =
      (((1 : Matrix A A ℂ) ⊗ₖ (Kᴴ * K)) * ρ).trace := by
    rw [Matrix.trace_mul_cycle, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul]
  rw [← e]
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

omit [Fintype D] [Fintype A] in
/-- The identity beside a finite sum of operators is the sum of the identity beside each. -/
theorem one_kronecker_sum [DecidableEq A] {ι : Type*} (s : Finset ι) (M : ι → Matrix D D ℂ) :
    (1 : Matrix A A ℂ) ⊗ₖ ∑ i ∈ s, M i = ∑ i ∈ s, (1 : Matrix A A ℂ) ⊗ₖ M i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, kronecker_add, ih]

/-- The trace of `(1 ⊗ ∑ i ∈ s, M i) ρ` is the sum of the traces of `(1 ⊗ M i) ρ`. -/
private theorem re_trace_one_kronecker_sum_mul {ι : Type*} [DecidableEq A] (s : Finset ι)
    (M : ι → Matrix D D ℂ) (ρ : Matrix (A × D) (A × D) ℂ) :
    (((1 : Matrix A A ℂ) ⊗ₖ ∑ i ∈ s, M i) * ρ).trace.re =
      ∑ i ∈ s, (((1 : Matrix A A ℂ) ⊗ₖ M i) * ρ).trace.re := by
  rw [one_kronecker_sum, Finset.sum_mul, trace_sum, Complex.re_sum]

/-- **Additivity of potentials.** If `Kᴴ K = ∑ i ∈ s, (F i)ᴴ (F i)`, the potential of `K` on a
positive semidefinite operator is the sum of the potentials of the `F i`. -/
theorem potential_eq_sum {ι : Type*} (s : Finset ι) (K : Matrix Z D ℂ)
    (F : ι → Matrix Z' D ℂ) (h : Kᴴ * K = ∑ i ∈ s, (F i)ᴴ * F i)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    potential K ρ = ∑ i ∈ s, potential (F i) ρ := by
  classical
  simp only [potential_eq, h, re_trace_one_kronecker_sum_mul]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => re_trace_one_kronecker_mul_nonneg (F i) hρ]

/-- **Transport of a potential.** The potential of `K M` is the potential of `K` on the state
transported by `1 ⊗ M`; for the basis matrix of a register relabeling `M`, this moves a
potential between two layouts of the same register. -/
theorem potential_mul {D' : Type*} [Fintype D'] [DecidableEq A] (K : Matrix Z D' ℂ)
    (M : Matrix D' D ℂ) (ρ : Matrix (A × D) (A × D) ℂ) :
    potential (K * M) ρ = potential K (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ M) ρ) := by
  simp only [potential, MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply]
  rw [← Matrix.one_mul (1 : Matrix A A ℂ), mul_kronecker_mul, Matrix.one_mul,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **Steps away from the counted projectors.** Let `Kᴴ K = ∑ x ∈ s, P x` be a sum of
orthogonal projectors, and let `U` be the Kraus operators of a trace-nonincreasing step
(`∑ r, (U r)ᴴ U r ≤ 1`) that commute with every `1 ⊗ P x`. Then the potentials of the branches
of the step add up to at most the potential of the input. -/
theorem tsum_potential_conj_le_of_commute {J O α ι : Type*} [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype α] [DecidableEq D] (K : Matrix Z D ℂ) (s : Finset ι)
    (P : ι → Matrix D D ℂ) (hK : Kᴴ * K = ∑ x ∈ s, P x) (hP : ∀ x ∈ s, (P x)ᴴ = P x)
    (hPP : ∀ x ∈ s, P x * P x = P x) (U : α → Matrix (O × D) (J × D) ℂ)
    (hU : (1 - ∑ r, (U r)ᴴ * U r).PosSemidef)
    (hcomm : ∀ r, ∀ x ∈ s,
      ((1 : Matrix O O ℂ) ⊗ₖ P x) * U r = U r * ((1 : Matrix J J ℂ) ⊗ₖ P x))
    {σ : Matrix (J × D) (J × D) ℂ} (hσ : σ.PosSemidef) :
    ∑' r, potential K (MatrixMap.conj (U r) σ) ≤ potential K σ := by
  have hterm (r : α) (x : ι) (hx : x ∈ s) :
      (U r)ᴴ * ((1 : Matrix O O ℂ) ⊗ₖ P x) * U r =
        ((1 : Matrix J J ℂ) ⊗ₖ P x) * ((U r)ᴴ * U r) * ((1 : Matrix J J ℂ) ⊗ₖ P x) := by
    have hc := congrArg conjTranspose (hcomm r x hx)
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hP x hx] at hc
    have hsq : ((1 : Matrix O O ℂ) ⊗ₖ P x) = ((1 : Matrix O O ℂ) ⊗ₖ P x) *
        ((1 : Matrix O O ℂ) ⊗ₖ P x) := by
      rw [← mul_kronecker_mul, Matrix.one_mul, hPP x hx]
    calc (U r)ᴴ * ((1 : Matrix O O ℂ) ⊗ₖ P x) * U r
        = ((U r)ᴴ * ((1 : Matrix O O ℂ) ⊗ₖ P x)) * (((1 : Matrix O O ℂ) ⊗ₖ P x) * U r) := by
          conv_lhs => rw [hsq]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc, hcomm r x hx]; simp only [Matrix.mul_assoc]
  have hΔ : ((1 : Matrix J J ℂ) ⊗ₖ (Kᴴ * K) + 0 -
      ∑ r, (U r)ᴴ * ((1 : Matrix O O ℂ) ⊗ₖ (Kᴴ * K)) * U r).PosSemidef := by
    have e : (1 : Matrix J J ℂ) ⊗ₖ (Kᴴ * K) + 0 -
        ∑ r, (U r)ᴴ * ((1 : Matrix O O ℂ) ⊗ₖ (Kᴴ * K)) * U r =
          ∑ x ∈ s, ((1 : Matrix J J ℂ) ⊗ₖ P x)ᴴ * (1 - ∑ r, (U r)ᴴ * U r) *
            ((1 : Matrix J J ℂ) ⊗ₖ P x) := by
      simp only [hK, one_kronecker_sum, add_zero, Matrix.mul_sum, Matrix.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.sum_congr rfl fun r _ => hterm r x hx, conjTranspose_kronecker,
        conjTranspose_one, hP x hx, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        ← Finset.sum_mul, ← Finset.mul_sum]
      rw [← mul_kronecker_mul, Matrix.one_mul, hPP x hx]
    rw [e]
    exact Matrix.posSemidef_sum _ fun x _ => hU.conjTranspose_mul_mul_same _
  have h := drop_of_posSemidef U K K 0 hσ hΔ
  simp only [Matrix.zero_mul, trace_zero, Complex.zero_re, ENNReal.ofReal_zero, add_zero] at h
  exact le_add_self.trans h

omit [Fintype D] in
/-- A finite sum of operators beside a further operator is the sum of each beside it. -/
theorem sum_kronecker {ι n : Type*} (s : Finset ι) (M : ι → Matrix n n ℂ) (N : Matrix D D ℂ) :
    (∑ i ∈ s, M i) ⊗ₖ N = ∑ i ∈ s, M i ⊗ₖ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_kronecker, ih]

/-- An orthogonal projector is positive semidefinite. -/
theorem posSemidef_of_idempotent {n : Type*} [Fintype n] {P : Matrix n n ℂ} (hP : Pᴴ = P)
    (hPP : P * P = P) : P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self P
  rwa [hP, hPP] at h

/-- The ring identity behind the one-cell charge. Let `u` be an isometry with left inverse `v`,
`π` an idempotent, and let `u` commute with `p` on the complement of `π` (`h₁`, and its adjoint
form `h₂`). Then `p + π - v p u` is `π (v (1 - p) u) π + π p π`, which is positive when
`0 ≤ p ≤ 1`. -/
private theorem add_sub_mul_mul_eq {R : Type*} [Ring R] {u v p π : R} (hu : v * u = 1)
    (hπ : π * π = π) (h₁ : u * p * (1 - π) = p * u * (1 - π))
    (h₂ : (1 - π) * v * p = (1 - π) * p * v) :
    p + π - v * p * u = π * (v * (1 - p) * u) * π + π * p * π := by
  have hV₁ : v * p * u * (1 - π) = p * (1 - π) := by
    calc v * p * u * (1 - π) = v * (p * u * (1 - π)) := by simp only [mul_assoc]
      _ = v * u * p * (1 - π) := by rw [← h₁]; simp only [mul_assoc]
      _ = p * (1 - π) := by rw [hu, one_mul]
  have hV₂ : (1 - π) * (v * p * u) = (1 - π) * p := by
    calc (1 - π) * (v * p * u) = (1 - π) * v * p * u := by simp only [mul_assoc]
      _ = (1 - π) * p * (v * u) := by rw [h₂]; simp only [mul_assoc]
      _ = (1 - π) * p := by rw [hu, mul_one]
  have key : v * p * u = π * (v * p * u) * π + p - π * p * π := by
    calc v * p * u = π * (v * p * u) * π + π * (v * p * u * (1 - π)) +
          (1 - π) * (v * p * u) * π + (1 - π) * (v * p * u) * (1 - π) := by noncomm_ring
      _ = π * (v * p * u) * π + π * (p * (1 - π)) + (1 - π) * p * π +
          (1 - π) * p * (1 - π) := by rw [hV₁, hV₂]
      _ = π * (v * p * u) * π + p - π * p * π := by noncomm_ring
  rw [show π * (v * (1 - p) * u) * π = π * (v * u) * π - π * (v * p * u) * π by noncomm_ring,
    hu, mul_one, hπ]
  conv_lhs => rw [key]
  abel

/-- The row projector of `p` beside the identity is Hermitian and idempotent. -/
theorem rowProjector_kronecker_one_facts {J : Type*} [Fintype J] [DecidableEq J] [DecidableEq D]
    (p : J → Prop) [DecidablePred p] :
    (rowProjector p ⊗ₖ (1 : Matrix D D ℂ))ᴴ = rowProjector p ⊗ₖ 1 ∧
      (rowProjector p ⊗ₖ (1 : Matrix D D ℂ)) * (rowProjector p ⊗ₖ 1) = rowProjector p ⊗ₖ 1 := by
  have h := isStarProjection_rowProjector_kronecker_one (W := D) p
  exact ⟨by rw [← star_eq_conjTranspose]; exact h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq⟩

/-- The row weight of `p` is the trace of `(P ⊗ 1) ρ` for the row projector `P` of `p`. -/
theorem rowWeight_eq_ofReal_trace {J : Type*} [Fintype J] [DecidableEq J] [DecidableEq D]
    (p : J → Prop) [DecidablePred p] (ρ : Matrix (J × D) (J × D) ℂ) :
    rowWeight p ρ = ENNReal.ofReal ((rowProjector p ⊗ₖ (1 : Matrix D D ℂ)) * ρ).trace.re := by
  obtain ⟨hR, hRR⟩ := rowProjector_kronecker_one_facts (D := D) p
  rw [rowWeight, MatrixMap.trace_conj_apply, hR, hRR]

/-- **A call charged on the rows that read a counted cell.** Let the potential of `K` count
orthogonal projectors, `Kᴴ K = ∑ x ∈ S, P x`, and let the unitary `U` of `J × D` commute with
`1 ⊗ P x` on the query rows `q` with `w q ≠ x` (the complement of the row projector of
`w q = x`), i.e. off the rows on which it reads the cell `x`. Then across `U` the potential grows
by at most the weight of the query rows `q` with `w q ∈ S`. -/
theorem potential_conj_le_add_rowWeight {J ι : Type*} [Fintype J] [DecidableEq J] [DecidableEq D]
    [DecidableEq ι] (K : Matrix Z D ℂ) (S : Finset ι) (P : ι → Matrix D D ℂ)
    (hK : Kᴴ * K = ∑ x ∈ S, P x) (hP : ∀ x ∈ S, (P x)ᴴ = P x)
    (hPP : ∀ x ∈ S, P x * P x = P x) (U : Matrix (J × D) (J × D) ℂ) (hU : Uᴴ * U = 1)
    (w : J → ι)
    (hcomm : ∀ x ∈ S, U * ((1 : Matrix J J ℂ) ⊗ₖ P x) *
        (1 - rowProjector (fun q => w q = x) ⊗ₖ (1 : Matrix D D ℂ)) =
      ((1 : Matrix J J ℂ) ⊗ₖ P x) * U * (1 - rowProjector (fun q => w q = x) ⊗ₖ 1))
    {σ : Matrix (J × D) (J × D) ℂ} (hσ : σ.PosSemidef) :
    potential K (MatrixMap.conj U σ) ≤ potential K σ + rowWeight (fun q => w q ∈ S) σ := by
  have hΘ : rowProjector (fun q => w q ∈ S) ⊗ₖ (1 : Matrix D D ℂ) =
      ∑ x ∈ S, rowProjector (fun q => w q = x) ⊗ₖ (1 : Matrix D D ℂ) := by
    rw [← sum_kronecker]
    congr 1
    ext q q'
    simp only [rowProjector, Matrix.sum_apply, diagonal_apply]
    by_cases h : q = q' <;> simp [h]
  have hterm (x : ι) (hx : x ∈ S) : ((1 : Matrix J J ℂ) ⊗ₖ P x +
      rowProjector (fun q => w q = x) ⊗ₖ (1 : Matrix D D ℂ) -
      Uᴴ * ((1 : Matrix J J ℂ) ⊗ₖ P x) * U).PosSemidef := by
    obtain ⟨hR, hRR⟩ := rowProjector_kronecker_one_facts (D := D) fun q => w q = x
    have hc : ((1 : Matrix J J ℂ) ⊗ₖ P x)ᴴ = (1 : Matrix J J ℂ) ⊗ₖ P x := by
      rw [conjTranspose_kronecker, conjTranspose_one, hP x hx]
    have hcc : ((1 : Matrix J J ℂ) ⊗ₖ P x) * ((1 : Matrix J J ℂ) ⊗ₖ P x) =
        (1 : Matrix J J ℂ) ⊗ₖ P x := by
      rw [← mul_kronecker_mul, Matrix.one_mul, hPP x hx]
    have h₂ := congrArg conjTranspose (hcomm x hx)
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hR, hc,
      ← Matrix.mul_assoc] at h₂
    rw [add_sub_mul_mul_eq hU hRR (hcomm x hx) h₂.symm]
    have h1c : (1 - (1 : Matrix J J ℂ) ⊗ₖ P x).PosSemidef := posSemidef_of_idempotent
      (by rw [conjTranspose_sub, conjTranspose_one, hc])
      (by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hcc, Matrix.one_mul,
        Matrix.mul_one, Matrix.one_mul, sub_self, sub_zero])
    have hA := (h1c.conjTranspose_mul_mul_same U).conjTranspose_mul_mul_same
      (rowProjector (fun q => w q = x) ⊗ₖ (1 : Matrix D D ℂ))
    have hB := (posSemidef_of_idempotent hc hcc).conjTranspose_mul_mul_same
      (rowProjector (fun q => w q = x) ⊗ₖ (1 : Matrix D D ℂ))
    rw [hR] at hA hB
    exact hA.add hB
  have hΔ : ((1 : Matrix J J ℂ) ⊗ₖ (Kᴴ * K) + rowProjector (fun q => w q ∈ S) ⊗ₖ 1 -
      ∑ _ : Unit, Uᴴ * ((1 : Matrix J J ℂ) ⊗ₖ (Kᴴ * K)) * U).PosSemidef := by
    rw [Fintype.sum_unique, hK, one_kronecker_sum, hΘ, Matrix.mul_sum, Matrix.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Matrix.posSemidef_sum _ hterm
  have h := drop_of_posSemidef (fun _ : Unit => U) K K _ hσ hΔ
  simp only [tsum_fintype, Fintype.sum_unique] at h
  rw [rowWeight_eq_ofReal_trace]
  exact le_add_self.trans h

end potential

section purifiedPotential

open QuantumRuntime

variable {A : Type*} [Fintype A] [Nonempty Y]

/-- The occupancy potential of `S` is the sum over the cells of `S` of the weight off the
uniform state, `tr ((1 ⊗ (1 - |u⟩⟨u|_x)) ρ)`. -/
theorem potential_purifiedOccupancy_eq_sum (S : Finset X)
    {ρ : Matrix (A × (X → Y)) (A × (X → Y)) ℂ} (hρ : ρ.PosSemidef) :
    potential (purifiedOccupancy S) ρ = ∑ x ∈ S, potential (cellOccupied Y x) ρ :=
  potential_eq_sum S _ _ (by
    rw [conjTranspose_purifiedOccupancy_mul_self]
    exact Finset.sum_congr rfl fun x _ => by
      rw [conjTranspose_cellOccupied, cellOccupied_mul_self]) hρ

/-- **Retirement.** The occupancy potential of `S` splits into that of the cells of `S` outside
`T` and that of the cells of `S` in `T`. -/
theorem potential_purifiedOccupancy_eq_sdiff_add (S T : Finset X)
    {ρ : Matrix (A × (X → Y)) (A × (X → Y)) ℂ} (hρ : ρ.PosSemidef) :
    potential (purifiedOccupancy S) ρ =
      potential (purifiedOccupancy (S \ T)) ρ + potential (purifiedOccupancy (S ∩ T)) ρ := by
  rw [potential_purifiedOccupancy_eq_sum _ hρ, potential_purifiedOccupancy_eq_sum _ hρ,
    potential_purifiedOccupancy_eq_sum _ hρ, ← Finset.sum_union (Finset.disjoint_sdiff_inter S T),
    Finset.sdiff_union_inter]

/-- The occupancy potential is monotone in the set of cells. -/
theorem potential_purifiedOccupancy_mono {S T : Finset X} (hST : S ⊆ T)
    {ρ : Matrix (A × (X → Y)) (A × (X → Y)) ℂ} (hρ : ρ.PosSemidef) :
    potential (purifiedOccupancy S) ρ ≤ potential (purifiedOccupancy T) ρ := by
  rw [potential_purifiedOccupancy_eq_sum _ hρ, potential_purifiedOccupancy_eq_sum _ hρ]
  exact Finset.sum_le_sum_of_subset hST

/-- **Steps away from the counted cells.** A trace-nonincreasing step whose Kraus operators
commute with the occupancy `1 ⊗ (1 - |u⟩⟨u|_x)` of every cell `x ∈ S` does not raise the
occupancy potential of `S`, summed over its branches. -/
theorem tsum_potential_purifiedOccupancy_conj_le {J O α : Type*} [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype α] (S : Finset X)
    (U : α → Matrix (O × (X → Y)) (J × (X → Y)) ℂ) (hU : (1 - ∑ r, (U r)ᴴ * U r).PosSemidef)
    (hcomm : ∀ r, ∀ x ∈ S, ((1 : Matrix O O ℂ) ⊗ₖ cellOccupied Y x) * U r =
      U r * ((1 : Matrix J J ℂ) ⊗ₖ cellOccupied Y x))
    {σ : Matrix (J × (X → Y)) (J × (X → Y)) ℂ} (hσ : σ.PosSemidef) :
    ∑' r, potential (purifiedOccupancy S) (MatrixMap.conj (U r) σ) ≤
      potential (purifiedOccupancy S) σ :=
  tsum_potential_conj_le_of_commute _ S _ (conjTranspose_purifiedOccupancy_mul_self S)
    (fun x _ => conjTranspose_cellOccupied x) (fun x _ => cellOccupied_mul_self x) U hU hcomm hσ

/-- A contraction commuting with the occupancy of every cell of `S` does not raise the occupancy
potential of `S`. -/
theorem potential_purifiedOccupancy_conj_le {J O : Type*} [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] (S : Finset X) (U : Matrix (O × (X → Y)) (J × (X → Y)) ℂ)
    (hU : (1 - Uᴴ * U).PosSemidef)
    (hcomm : ∀ x ∈ S, ((1 : Matrix O O ℂ) ⊗ₖ cellOccupied Y x) * U =
      U * ((1 : Matrix J J ℂ) ⊗ₖ cellOccupied Y x))
    {σ : Matrix (J × (X → Y)) (J × (X → Y)) ℂ} (hσ : σ.PosSemidef) :
    potential (purifiedOccupancy S) (MatrixMap.conj U σ) ≤ potential (purifiedOccupancy S) σ := by
  simpa using tsum_potential_purifiedOccupancy_conj_le S (fun _ : Unit => U) (by simpa using hU)
    (fun _ => hcomm) hσ

/-- The occupancy of a cell kills the uniform superposition over tables. -/
theorem cellOccupied_mul_uniformColumn (x : X) :
    cellOccupied Y x * uniformColumn X Y = 0 := by
  ext H u
  simp only [Matrix.mul_apply, uniformColumn_apply, Matrix.zero_apply, ← Finset.sum_mul,
    cellOccupied, piKron_apply]
  rw [← Fintype.prod_sum fun z (y : Y) =>
    (Pi.mulSingle x (1 - uniformProj Y) : X → Matrix Y Y ℂ) z (H z) y]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ x) ?_) _
  have hN : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Pi.mulSingle_eq_same, Matrix.sub_apply, Matrix.one_apply, uniformProj_apply,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [mul_inv_cancel₀ hN, sub_self]

/-- A fresh purified table, in the uniform superposition over all tables, has occupancy zero. -/
theorem potential_purifiedOccupancy_kronecker_uniform [DecidableEq A] (S : Finset X)
    (ρ : Matrix A A ℂ) :
    potential (purifiedOccupancy S) (ρ ⊗ₖ (uniformFunctionState X Y).matrix) = 0 := by
  rw [potential_eq, conjTranspose_purifiedOccupancy_mul_self, ← mul_kronecker_mul,
    matrix_uniformFunctionState, MatrixMap.conj_apply, Finset.sum_mul]
  simp only [← Matrix.mul_assoc, cellOccupied_mul_uniformColumn, Matrix.zero_mul,
    Finset.sum_const_zero, kronecker_zero, trace_zero, Complex.zero_re, ENNReal.ofReal_zero]

end purifiedPotential

/-! ## The compressed picture -/

section compressed

open QuantumRuntime

variable (X Y) in
/-- Tabulating a total function and compressing every cell, `S^{⊗X} E` with
`E |H⟩ = |Database.ofFun H⟩`: the isometry from the purified table register to the database
register of the compressed oracle. -/
noncomputable def compressTable : Matrix (Database X Y) (X → Y) ℂ :=
  compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y)

/-- The entry of `compressTable` at `(D, H)` is a product of one-cell compression entries. -/
theorem compressTable_apply (D : Database X Y) (H : X → Y) :
    compressTable X Y D H = ∏ x, cellCompress Y (D x) (some (H x)) := by
  simp only [compressTable, Matrix.mul_apply, basisMatrix_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, compressAll, piKron_apply,
    Database.ofFun_apply]

/-- Tabulating and compressing is an isometry. -/
theorem conjTranspose_compressTable_mul_self [Nonempty Y] :
    (compressTable X Y)ᴴ * compressTable X Y = 1 :=
  conjTranspose_compressAll_mul_basisMatrix_mul_self

variable (Y) in
/-- The one-cell operator `cᴴ diag(g) c` read off a diagonal weight `g` of a database cell, for
the one-cell compression `c` of a value: its entry at `(y, y')` is
`∑ u, c (some y) u * g u * c u (some y')`. -/
noncomputable def cellRead (g : Option Y → ℂ) : Matrix Y Y ℂ :=
  Matrix.of fun y y' => ∑ u, cellCompress Y u (some y) * g u * cellCompress Y u (some y')

omit [DecidableEq X] in
/-- The one-cell compression is symmetric. -/
theorem cellCompress_comm (u v : Option Y) : cellCompress Y u v = cellCompress Y v u := by
  rcases u with _ | y <;> rcases v with _ | y' <;> simp [eq_comm]

omit [DecidableEq X] in
/-- The one-cell compression is real. -/
theorem star_cellCompress (u v : Option Y) : star (cellCompress Y u v) = cellCompress Y u v := by
  have h := congrFun (congrFun (conjTranspose_cellCompress Y) v) u
  rw [conjTranspose_apply] at h
  rw [h, cellCompress_comm]

/-- **A product weight in the compressed picture.** Conjugating the diagonal of a product of
one-cell weights `∏ x, g x (D x)` by `compressTable` gives the pi-tensor product of the one-cell
operators `cellRead Y (g x)`. -/
theorem conjTranspose_compressTable_mul_diagonal_prod_mul (g : X → Option Y → ℂ) :
    (compressTable X Y)ᴴ * diagonal (fun D : Database X Y => ∏ x, g x (D x)) *
        compressTable X Y = piKron fun x => cellRead Y (g x) := by
  ext H H'
  rw [Matrix.mul_apply, piKron_apply]
  simp only [cellRead, Matrix.of_apply]
  rw [Fintype.prod_sum]
  simp only [mul_diagonal, conjTranspose_apply, compressTable_apply, star_prod, star_cellCompress,
    ← Finset.prod_mul_distrib]

omit [DecidableEq X] in
/-- Reading the constant weight `1` gives the identity: the compression of a value is an
isometry. -/
theorem cellRead_one [Nonempty Y] : cellRead Y (fun _ => 1) = 1 := by
  ext y y'
  have h := congrFun (congrFun (cellCompress_mul_self Y) (some y)) (some y')
  simp only [Matrix.mul_apply, Matrix.one_apply, Option.some.injEq] at h
  simp only [cellRead, Matrix.of_apply, mul_one, Matrix.one_apply, ← h]
  exact Finset.sum_congr rfl fun u _ => by rw [cellCompress_comm u]

omit [DecidableEq X] in
/-- Reading the weight of an occupied cell gives `1 - |u⟩⟨u|`. -/
theorem cellRead_isSome [Nonempty Y] :
    cellRead Y (fun u => if u.isSome then 1 else 0) = 1 - uniformProj Y := by
  ext y y'
  have h := congrFun (congrFun (cellRead_one (Y := Y)) y) y'
  simp only [cellRead, Matrix.of_apply, mul_one, Fintype.sum_option] at h ⊢
  simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false, ite_true,
    mul_zero, zero_mul, mul_one, zero_add]
  rw [Matrix.sub_apply, ← h, uniformProj_apply, cellCompress_none_some, cellCompress_none_some,
    cellAmp_mul_self]
  ring

/-- The number of occupied cells of `S` in a database. -/
def occupiedCount (S : Finset X) (D : Database X Y) : ℝ :=
  ∑ x ∈ S, if (D x).isSome then 1 else 0

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The occupancy count is nonnegative. -/
theorem occupiedCount_nonneg (S : Finset X) (D : Database X Y) : 0 ≤ occupiedCount S D :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- The diagonal Kraus factor of the occupancy count of `S` in the compressed picture:
`√(occupiedCount S D)` at the database `D`. -/
noncomputable def occupancyFactor (S : Finset X) : Matrix (Database X Y) (Database X Y) ℂ :=
  diagonal fun D => (√(occupiedCount S D) : ℂ)

/-- The potential of the occupancy factor is the diagonal occupancy count. -/
theorem conjTranspose_occupancyFactor_mul_self (S : Finset X) :
    (occupancyFactor (Y := Y) S)ᴴ * occupancyFactor S =
      diagonal fun D => (occupiedCount S D : ℂ) := by
  rw [occupancyFactor, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  funext D
  rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (occupiedCount_nonneg S D)]

/-- **The purified and compressed occupancies agree.** The potential of the purified occupancy
factor, `∑ x ∈ S, (1 - |u⟩⟨u|_x)`, is the occupancy count of `S` in the compressed picture
conjugated by the isometry `compressTable` from tables to databases. -/
theorem purifiedOccupancy_eq_conj [Nonempty Y] (S : Finset X) :
    (purifiedOccupancy (Y := Y) S)ᴴ * purifiedOccupancy S =
      (compressTable X Y)ᴴ * ((occupancyFactor S)ᴴ * occupancyFactor S) * compressTable X Y := by
  let g (x z : X) : Option Y → ℂ :=
    if z = x then fun u => if u.isSome then 1 else 0 else fun _ => 1
  have hd : (diagonal fun D : Database X Y => (occupiedCount S D : ℂ)) =
      ∑ x ∈ S, diagonal fun D : Database X Y => ∏ z, g x z (D z) := by
    ext D D'
    rw [Matrix.sum_apply]
    by_cases h : D = D'
    · subst h
      simp only [diagonal_apply_eq, occupiedCount, g]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.prod_eq_single x fun z hz => by simp [hz]]
      split_ifs <;> simp_all
    · simp [diagonal_apply_ne _ h]
  rw [conjTranspose_occupancyFactor_mul_self, conjTranspose_purifiedOccupancy_mul_self, hd,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_compressTable_mul_diagonal_prod_mul, cellOccupied]
  congr 1
  funext z
  by_cases h : z = x
  · subst h
    simp [g, cellRead_isSome]
  · simp [g, h, cellRead_one]

/-- The occupancy potential of `S` is the compressed occupancy potential: the expected number of
occupied cells of `S` after tabulating and compressing. -/
theorem potential_purifiedOccupancy_eq_compressed [Nonempty Y] (S : Finset X) {A : Type*}
    [Fintype A] (ρ : Matrix (A × (X → Y)) (A × (X → Y)) ℂ) :
    potential (purifiedOccupancy S) ρ = potential (occupancyFactor S * compressTable X Y) ρ :=
  potential_congr (by rw [purifiedOccupancy_eq_conj, conjTranspose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]) ρ

end compressed

/-! ## A purified table beside further registers -/

section table

open QuantumRuntime

variable (G : Type*) [Fintype G] [DecidableEq G]

/-- The occupancy factor of a set `S` of cells of a purified table that sits beside a further
register `G` (a bank of fresh cells, other oracles): `purifiedOccupancy S ⊗ 1_G`. -/
noncomputable def tableOccupancy (S : Finset X) :
    Matrix ((X × (X → Y)) × G) ((X → Y) × G) ℂ :=
  purifiedOccupancy S ⊗ₖ (1 : Matrix G G ℂ)

/-- The potential of the table occupancy factor is `∑ x ∈ S, (1 - |u⟩⟨u|_x) ⊗ 1_G`. -/
theorem conjTranspose_tableOccupancy_mul_self [Nonempty Y] (S : Finset X) :
    (tableOccupancy (Y := Y) G S)ᴴ * tableOccupancy G S =
      ∑ x ∈ S, (cellOccupied Y x ⊗ₖ (1 : Matrix G G ℂ))ᴴ * (cellOccupied Y x ⊗ₖ 1) := by
  rw [tableOccupancy, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, conjTranspose_purifiedOccupancy_mul_self, sum_kronecker]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    conjTranspose_cellOccupied, cellOccupied_mul_self]

/-- **Steps away from the counted cells, beside further registers.** A trace-nonincreasing step
whose Kraus operators commute with `1 ⊗ (1 - |u⟩⟨u|_x) ⊗ 1_G` for every cell `x ∈ S` does not
raise the table occupancy potential of `S`, summed over its branches. -/
theorem tsum_potential_tableOccupancy_conj_le [Nonempty Y] {J O α : Type*} [Fintype J]
    [DecidableEq J] [Fintype O] [DecidableEq O] [Fintype α] (S : Finset X)
    (U : α → Matrix (O × ((X → Y) × G)) (J × ((X → Y) × G)) ℂ)
    (hU : (1 - ∑ r, (U r)ᴴ * U r).PosSemidef)
    (hcomm : ∀ r, ∀ x ∈ S, ((1 : Matrix O O ℂ) ⊗ₖ (cellOccupied Y x ⊗ₖ (1 : Matrix G G ℂ))) *
      U r = U r * ((1 : Matrix J J ℂ) ⊗ₖ (cellOccupied Y x ⊗ₖ (1 : Matrix G G ℂ))))
    {σ : Matrix (J × ((X → Y) × G)) (J × ((X → Y) × G)) ℂ} (hσ : σ.PosSemidef) :
    ∑' r, potential (tableOccupancy G S) (MatrixMap.conj (U r) σ) ≤
      potential (tableOccupancy G S) σ := by
  have hP (x : X) : (cellOccupied Y x ⊗ₖ (1 : Matrix G G ℂ))ᴴ = cellOccupied Y x ⊗ₖ 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_cellOccupied]
  have hPP (x : X) : (cellOccupied Y x ⊗ₖ (1 : Matrix G G ℂ)) * (cellOccupied Y x ⊗ₖ 1) =
      cellOccupied Y x ⊗ₖ 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, cellOccupied_mul_self]
  refine tsum_potential_conj_le_of_commute _ S _ ?_ (fun x _ => hP x) (fun x _ => hPP x) U hU
    hcomm hσ
  rw [conjTranspose_tableOccupancy_mul_self]
  exact Finset.sum_congr rfl fun x _ => by rw [hP, hPP]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- Operators on the table that commute still commute beside the identity on a query register
and on the further register `G`: the form of the commutation hypothesis of
`tsum_potential_tableOccupancy_conj_le`. -/
theorem commute_one_kronecker_kronecker_one {O D : Type*} [Fintype O] [DecidableEq O]
    [Fintype D] {V P : Matrix D D ℂ} (h : Commute V P) :
    Commute ((1 : Matrix O O ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix G G ℂ)))
      ((1 : Matrix O O ℂ) ⊗ₖ (P ⊗ₖ (1 : Matrix G G ℂ))) := by
  change _ * _ = _ * _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    h.eq]

/-- **Retirement beside further registers.** The table occupancy potential of `S` splits into
that of `S \ T` and that of `S ∩ T`. -/
theorem potential_tableOccupancy_eq_sdiff_add [Nonempty Y] (S T : Finset X) {A : Type*}
    [Fintype A] {ρ : Matrix (A × ((X → Y) × G)) (A × ((X → Y) × G)) ℂ} (hρ : ρ.PosSemidef) :
    potential (tableOccupancy G S) ρ =
      potential (tableOccupancy G (S \ T)) ρ + potential (tableOccupancy G (S ∩ T)) ρ := by
  rw [potential_eq_sum _ _ _ (conjTranspose_tableOccupancy_mul_self G S) hρ,
    potential_eq_sum _ _ _ (conjTranspose_tableOccupancy_mul_self G (S \ T)) hρ,
    potential_eq_sum _ _ _ (conjTranspose_tableOccupancy_mul_self G (S ∩ T)) hρ,
    ← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]

/-- A fresh purified table beside any register has table occupancy zero. -/
theorem potential_tableOccupancy_kronecker_uniform [Nonempty Y] {A : Type*} [Fintype A]
    [DecidableEq A] (S : Finset X) (ρ : Matrix A A ℂ) (τ : Matrix G G ℂ) :
    potential (tableOccupancy G S) (ρ ⊗ₖ ((uniformFunctionState X Y).matrix ⊗ₖ τ)) = 0 := by
  rw [potential_eq, conjTranspose_tableOccupancy_mul_self, ← mul_kronecker_mul, Matrix.one_mul,
    Finset.sum_mul]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    conjTranspose_cellOccupied, cellOccupied_mul_self, matrix_uniformFunctionState,
    MatrixMap.conj_apply, ← Matrix.mul_assoc, cellOccupied_mul_uniformColumn, Matrix.zero_mul,
    zero_kronecker, Finset.sum_const_zero, kronecker_zero, trace_zero, Complex.zero_re,
    ENNReal.ofReal_zero]

/-! ## Moving registers between the spectator and the counted register

A potential `potential K ρ` on `A × D` counts `D` and treats `A` as a spectator. A register `G`
beside the counted register, counted by the identity (`K ⊗ 1_G`, e.g. `tableOccupancy`), may be
moved into the spectator by the relabelling `spectatorEquiv`, and back. -/

variable {A D : Type*}

omit [Fintype G] [DecidableEq G] in
variable (A D) in
/-- The relabelling `((a, g), d) ↦ (a, (d, g))`: read from left to right it moves the register
`G` from the spectator `A × G` to beside the counted register `D`, and back from right to
left. -/
def spectatorEquiv : (A × G) × D ≃ A × (D × G) :=
  (Equiv.prodAssoc A G D).trans ((Equiv.refl A).prodCongr (Equiv.prodComm G D))

omit [Fintype G] [DecidableEq G] in
/-- The relabelling `spectatorEquiv` on a basis state. -/
@[simp]
theorem spectatorEquiv_apply (a : A) (g : G) (d : D) :
    spectatorEquiv G A D ((a, g), d) = (a, (d, g)) :=
  rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype G] [DecidableEq G] in
/-- Relabelled by `spectatorEquiv`, the operator `N ⊗ (M ⊗ O)` on `A × (D × G)` is
`(N ⊗ O) ⊗ M` on `(A × G) × D`. -/
theorem submatrix_spectatorEquiv_kronecker (N : Matrix A A ℂ) (M : Matrix D D ℂ)
    (O : Matrix G G ℂ) :
    (N ⊗ₖ (M ⊗ₖ O)).submatrix (spectatorEquiv G A D) (spectatorEquiv G A D) = (N ⊗ₖ O) ⊗ₖ M := by
  ext ⟨⟨a, g⟩, d⟩ ⟨⟨a', g'⟩, d'⟩
  simp only [submatrix_apply, spectatorEquiv_apply, kroneckerMap_apply]
  ring

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype G] in
/-- Relabelled by `spectatorEquiv`, the operator `1 ⊗ (M ⊗ 1)` that acts on the counted register
`D` alone is `1 ⊗ M` with `G` in the spectator. -/
theorem submatrix_spectatorEquiv_one_kronecker_kronecker_one [DecidableEq A] (M : Matrix D D ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ (M ⊗ₖ (1 : Matrix G G ℂ))).submatrix (spectatorEquiv G A D)
      (spectatorEquiv G A D) = (1 : Matrix (A × G) (A × G) ℂ) ⊗ₖ M := by
  rw [submatrix_spectatorEquiv_kronecker, one_kronecker_one]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype G] [DecidableEq G] in
/-- The trace is invariant under a relabelling of the basis. -/
theorem trace_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n] (M : Matrix n n ℂ)
    (e : m ≃ n) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, diag_apply, submatrix_apply]
  exact e.sum_comp fun i => M i i

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype G] [DecidableEq G] in
/-- Conjugation commutes with a relabelling of the basis. -/
theorem submatrix_conj {m n : Type*} [Fintype m] [Fintype n] (U ρ : Matrix n n ℂ) (e : m ≃ n) :
    (MatrixMap.conj U ρ).submatrix e e =
      MatrixMap.conj (U.submatrix e e) (ρ.submatrix e e) := by
  rw [MatrixMap.conj_apply, MatrixMap.conj_apply, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- **Reassociation of a potential.** Counting a register `G` by the identity beside the counted
register `D` is the same as moving `G` into the spectator:
`potential (K ⊗ 1_G) ρ = potential K ρ'`, where `ρ'` is `ρ` relabelled by `spectatorEquiv`. -/
theorem potential_kronecker_one [Fintype A] [DecidableEq A] [Fintype D] {Z : Type*} [Fintype Z]
    (K : Matrix Z D ℂ) (ρ : Matrix (A × (D × G)) (A × (D × G)) ℂ) :
    potential (K ⊗ₖ (1 : Matrix G G ℂ)) ρ =
      potential K (ρ.submatrix (spectatorEquiv G A D) (spectatorEquiv G A D)) := by
  rw [potential_eq, potential_eq,
    ← submatrix_spectatorEquiv_one_kronecker_kronecker_one, submatrix_mul_equiv,
    trace_submatrix_equiv,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

/-- The table occupancy potential of `S` is the purified occupancy potential of `S` with the
further register `G` moved into the spectator. -/
theorem potential_tableOccupancy_eq [Fintype A] [DecidableEq A] (S : Finset X)
    (ρ : Matrix (A × ((X → Y) × G)) (A × ((X → Y) × G)) ℂ) :
    potential (tableOccupancy G S) ρ =
      potential (purifiedOccupancy S) (ρ.submatrix (spectatorEquiv G A (X → Y))
        (spectatorEquiv G A (X → Y))) :=
  potential_kronecker_one G _ ρ

end table

/-! ## A call that reads the table at one cell

A call of a random oracle permutes the basis of the query register `J` and of the oracle's
register, leaves the oracle's register in place and reads the table only at the cell addressed by
the query. Off the query rows addressing a cell `x` it commutes with the occupancy of `x`
(`basisMatrix_mul_one_kronecker_mul_one_sub`), so by `potential_conj_le_add_rowWeight` it raises
the occupancy of a set `S` of cells by at most the weight of the query rows addressing `S`. -/

section query

open QuantumRuntime

variable (G : Type*) [Fintype G] [DecidableEq G]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- An operator beside the identity acts on each block of the first register. -/
theorem one_kronecker_mulVec_apply {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (M : Matrix C B ℂ) (w : A × B → ℂ) (a : A) (c : C) :
    (((1 : Matrix A A ℂ) ⊗ₖ M) *ᵥ w) (a, c) = (M *ᵥ fun b => w (a, b)) c := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ite_mul,
    Finset.sum_ite_eq]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- A permutation matrix moves the amplitudes of a vector along the permutation. -/
theorem basisMatrix_mulVec_apply {α β : Type*} [Fintype α] [DecidableEq β] (e : α ≃ β)
    (v : α → ℂ) (p : β) : (basisMatrix e *ᵥ v) p = v (e.symm p) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [basisMatrix_apply, ite_mul, one_mul, zero_mul]
  refine (Finset.sum_eq_single (e.symm p) (fun p' _ hp => ?_) (by simp)).trans ?_
  · rw [ite_eq_right fun h => absurd (by rw [h, Equiv.symm_apply_apply]) hp]
  · simp

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- **Commutation off the read rows.** A permutation `π` of the basis of `J × D` that leaves `D`
in place commutes with `1 ⊗ P` on the query rows `q` with `w q ≠ x`, provided that on those rows
its action on the query register agrees on any two basis states of `D` that `P` relates. -/
theorem basisMatrix_mul_one_kronecker_mul_one_sub {J D ι : Type*} [Fintype J] [DecidableEq J]
    [Fintype D] [DecidableEq D] [DecidableEq ι] (π : Equiv.Perm (J × D))
    (hpres : ∀ z, (π z).2 = z.2) (w : J → ι) (x : ι) (P : Matrix D D ℂ)
    (hread : ∀ q, w q ≠ x → ∀ d d', P d d' ≠ 0 → (π (q, d)).1 = (π (q, d')).1) :
    basisMatrix π * ((1 : Matrix J J ℂ) ⊗ₖ P) *
        (1 - rowProjector (fun q => w q = x) ⊗ₖ (1 : Matrix D D ℂ)) =
      ((1 : Matrix J J ℂ) ⊗ₖ P) * basisMatrix π *
        (1 - rowProjector (fun q => w q = x) ⊗ₖ (1 : Matrix D D ℂ)) := by
  have hdiag : (1 : Matrix (J × D) (J × D) ℂ) -
      rowProjector (fun q => w q = x) ⊗ₖ (1 : Matrix D D ℂ) =
        diagonal fun z => if w z.1 = x then 0 else 1 := by
    rw [one_sub_rowProjector_kronecker_one, rowProjector, ← diagonal_one (n := D),
      diagonal_kronecker_diagonal]
    congr 1
    funext z
    by_cases hw : w z.1 = x <;> simp [hw]
  have hsymm (z : J × D) : (π.symm z).2 = z.2 := by
    simpa using (hpres (π.symm z)).symm
  rw [hdiag]
  ext ⟨q', d'⟩ ⟨q, d⟩
  simp only [mul_diagonal]
  by_cases hw : w q = x
  · simp [hw]
  simp only [hw, ↓reduceIte, mul_one]
  rw [basisMatrix_equiv_mul_apply, mul_basisMatrix_apply]
  simp only [kroneckerMap_apply, hsymm, hpres]
  by_cases hP : P d' d = 0
  · simp [hP]
  have key : (π.symm (q', d')).1 = q ↔ q' = (π (q, d)).1 := by
    rw [← hread q hw d' d hP]
    constructor
    · intro hq
      have h : π.symm (q', d') = (q, d') := Prod.ext hq (hsymm _)
      rw [← h, Equiv.apply_symm_apply]
    · intro hq
      have h : π (q, d') = (q', d') := Prod.ext hq.symm (hpres _)
      rw [← h, Equiv.symm_apply_apply]
  simp only [Matrix.one_apply, key]

/-- **One call reading one cell, on a purified table.** Let the permutation `π` of the basis of a
query register `J` and a purified table `X → Y` leave the table in place and read it only at the
cell `w q` of the query `q`. Then across the call the occupancy potential of `S` grows by at most
the weight of the query rows addressing a cell of `S`. -/
theorem potential_purifiedOccupancy_conj_basisMatrix_le_rowWeight [Nonempty Y] {J : Type*}
    [Fintype J] [DecidableEq J] (S : Finset X) (π : Equiv.Perm (J × (X → Y))) (w : J → X)
    (hpres : ∀ z, (π z).2 = z.2)
    (hread : ∀ q H H', H (w q) = H' (w q) → (π (q, H)).1 = (π (q, H')).1)
    {σ : Matrix (J × (X → Y)) (J × (X → Y)) ℂ} (hσ : σ.PosSemidef) :
    potential (purifiedOccupancy S) (MatrixMap.conj (basisMatrix π) σ) ≤
      potential (purifiedOccupancy S) σ + rowWeight (fun q => w q ∈ S) σ :=
  potential_conj_le_add_rowWeight _ S (cellOccupied Y) (conjTranspose_purifiedOccupancy_mul_self S)
    (fun x _ => conjTranspose_cellOccupied x) (fun x _ => cellOccupied_mul_self x) _
    (conjTranspose_basisMatrix_mul_self π.injective) w
    (fun x _ => basisMatrix_mul_one_kronecker_mul_one_sub π hpres w x _
      fun q hq _ _ h => hread q _ _ (eq_of_cellOccupied_ne_zero h hq)) hσ

/-- **One call reading one cell, beside further registers.** Let the permutation `π` of the basis
of a query register `J`, a purified table `X → Y` and a further register `G` (seeds, labels,
banks) leave the table and `G` in place and read the table only at the cell `w q` of the query
`q`; it may read `G` arbitrarily. Then across the call the table occupancy potential of `S` grows
by at most the weight of the query rows addressing a cell of `S`. -/
theorem potential_conj_basisMatrix_le_rowWeight [Nonempty Y] {J : Type*} [Fintype J]
    [DecidableEq J] (S : Finset X) (π : Equiv.Perm (J × ((X → Y) × G))) (w : J → X)
    (hpres : ∀ z, (π z).2 = z.2)
    (hread : ∀ q H H' g, H (w q) = H' (w q) → (π (q, (H, g))).1 = (π (q, (H', g))).1)
    {σ : Matrix (J × ((X → Y) × G)) (J × ((X → Y) × G)) ℂ} (hσ : σ.PosSemidef) :
    potential (tableOccupancy G S) (MatrixMap.conj (basisMatrix π) σ) ≤
      potential (tableOccupancy G S) σ + rowWeight (fun q => w q ∈ S) σ := by
  have hP (x : X) : (cellOccupied Y x ⊗ₖ (1 : Matrix G G ℂ))ᴴ = cellOccupied Y x ⊗ₖ 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_cellOccupied]
  have hPP (x : X) : (cellOccupied Y x ⊗ₖ (1 : Matrix G G ℂ)) * (cellOccupied Y x ⊗ₖ 1) =
      cellOccupied Y x ⊗ₖ 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, cellOccupied_mul_self]
  have hK : (tableOccupancy (Y := Y) G S)ᴴ * tableOccupancy G S =
      ∑ x ∈ S, cellOccupied Y x ⊗ₖ (1 : Matrix G G ℂ) := by
    rw [conjTranspose_tableOccupancy_mul_self]
    exact Finset.sum_congr rfl fun x _ => by rw [hP, hPP]
  have hread' (x : X) (q : J) (hq : w q ≠ x) (d d' : (X → Y) × G)
      (h : (cellOccupied Y x ⊗ₖ (1 : Matrix G G ℂ)) d d' ≠ 0) :
      (π (q, d)).1 = (π (q, d')).1 := by
    obtain ⟨H, g⟩ := d
    obtain ⟨H', g'⟩ := d'
    simp only [kroneckerMap_apply] at h
    obtain rfl : g = g' := by
      by_contra hg
      exact h (by rw [Matrix.one_apply_ne hg, mul_zero])
    exact hread q H H' g (eq_of_cellOccupied_ne_zero (left_ne_zero_of_mul h) hq)
  exact potential_conj_le_add_rowWeight _ S _ hK (fun x _ => hP x) (fun x _ => hPP x) _
    (conjTranspose_basisMatrix_mul_self π.injective) w
    (fun x _ => basisMatrix_mul_one_kronecker_mul_one_sub π hpres w x _ (hread' x)) hσ

/-- The one-call bound `potential_conj_basisMatrix_le_rowWeight` charged on the mass of the state:
the table occupancy potential grows by at most the trace. -/
theorem potential_conj_basisMatrix_le [Nonempty Y] {J : Type*} [Fintype J] [DecidableEq J]
    (S : Finset X) (π : Equiv.Perm (J × ((X → Y) × G))) (w : J → X)
    (hpres : ∀ z, (π z).2 = z.2)
    (hread : ∀ q H H' g, H (w q) = H' (w q) → (π (q, (H, g))).1 = (π (q, (H', g))).1)
    {σ : Matrix (J × ((X → Y) × G)) (J × ((X → Y) × G)) ℂ} (hσ : σ.PosSemidef) :
    potential (tableOccupancy G S) (MatrixMap.conj (basisMatrix π) σ) ≤
      potential (tableOccupancy G S) σ + ENNReal.ofReal σ.trace.re :=
  (potential_conj_basisMatrix_le_rowWeight G S π w hpres hread hσ).trans
    (add_le_add le_rfl (rowWeight_le_trace _ hσ))

/-- **A call raises the occupancy by at most its weight on the cells counted.** On a positive
semidefinite input of the table oracle `|x, y⟩|H⟩ ↦ |x, y + H x⟩|H⟩`, which reads the table at
the address `x`, the occupancy potential of `S` increases by at most the weight of the query rows
whose address lies in `S`. -/
theorem potential_conj_tableOracle_le_rowWeight [AddCommGroup Y] [Nonempty Y] (S : Finset X)
    {σ : Matrix ((X × Y) × (X → Y)) ((X × Y) × (X → Y)) ℂ} (hσ : σ.PosSemidef) :
    potential (purifiedOccupancy S) (MatrixMap.conj (tableOracle (id : (X → Y) → X → Y)) σ) ≤
      potential (purifiedOccupancy S) σ + rowWeight (fun q : X × Y => q.1 ∈ S) σ :=
  potential_purifiedOccupancy_conj_basisMatrix_le_rowWeight S (tableOracleEquiv id) Prod.fst
    (fun _ => rfl) (fun q H H' h => by simp [h]) hσ

/-- **The occupancy potential across a call of the purified oracle**, charged on the call input:
at most the weight of its query rows whose address lies in `S`. -/
theorem potential_purifiedQueryStep_le_rowWeight [AddCommGroup Y] [Nonempty Y] (S : Finset X)
    {A : QReg} (E : QReg) (ports : A ≃ (qromSpec X Y).In () × E)
    {ρ : Matrix (A × (purifiedRuntime X Y).D) (A × (purifiedRuntime X Y).D) ℂ}
    (hρ : ρ.PosSemidef) :
    potential (purifiedOccupancy S) (((purifiedRuntime X Y).queryStep () E ports).branch () ρ) ≤
      potential (purifiedOccupancy S) ρ +
        rowWeight (fun q : X × Y => q.1 ∈ S) (callInput ports (purifiedRuntime X Y).D ρ) := by
  refine (potential_queryStep (purifiedRuntime X Y) (purifiedOccupancy S) () E ports () ρ).trans_le
    ?_
  have h := potential_conj_tableOracle_le_rowWeight S (posSemidef_callInput ports hρ)
  exact h.trans_eq (congrArg (· + _) (potential_callInput _ ports ρ))

/-- **The occupancy potential across a call of the purified oracle**: it grows by at most the
mass of the incoming state, one cell per basis branch. -/
theorem potential_purifiedQueryStep_le [AddCommGroup Y] (S : Finset X) {A : QReg} (E : QReg)
    (ports : A ≃ (qromSpec X Y).In () × E)
    {ρ : Matrix (A × (purifiedRuntime X Y).D) (A × (purifiedRuntime X Y).D) ℂ}
    (hρ : ρ.PosSemidef) :
    potential (purifiedOccupancy S) (((purifiedRuntime X Y).queryStep () E ports).branch () ρ) ≤
      potential (purifiedOccupancy S) ρ + ENNReal.ofReal ρ.trace.re := by
  refine (potential_purifiedQueryStep_le_rowWeight S E ports hρ).trans (add_le_add le_rfl ?_)
  rw [← trace_callInput ports ρ]
  exact rowWeight_le_trace _ (posSemidef_callInput ports hρ)

end query

/-! ## A table held through a layout

A runtime register `D` holds the counted table and the further registers in its own shape, e.g.
a seed, a label table and a base table beside a bank. A relabelling `ι : D ≃ (X → Y) × G` (a
*layout*) reads it as a table beside a further register. The occupancy of a set `S` of cells is
then counted by `layoutOccupancy G ι S`, the table occupancy read through `ι`
(`potential_layoutOccupancy`), and the facts above transport along `ι`: the retirement split
(`potential_layoutOccupancy_eq_sdiff_add`, the `split` of `potential_retire` with
`Φ := layoutOccupancy G ι`), the steps that commute with the occupancy of every counted cell
(`tsum_potential_layoutOccupancy_conj_le`, with `commute_diagonal_layoutCellOccupied` and
`commute_basisMatrix_layoutCellOccupied`), and the one-call charge of a call that reads the table
at one cell (`potential_layoutOccupancy_conj_basisMatrix_le_rowWeight`). -/

section layout

open QuantumRuntime

variable (G : Type*) [Fintype G] [DecidableEq G] {D : Type*}

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype G] [DecidableEq G] in
/-- An operator relabelled by a bijection `ι : D ≃ E`, beside the identity, is the operator
beside the identity relabelled by `id × ι`. -/
theorem one_kronecker_submatrix {A E : Type*} [DecidableEq A] (ι : D ≃ E) (M : Matrix E E ℂ) :
    (1 : Matrix A A ℂ) ⊗ₖ M.submatrix ι ι =
      ((1 : Matrix A A ℂ) ⊗ₖ M).submatrix ((Equiv.refl A).prodCongr ι)
        ((Equiv.refl A).prodCongr ι) := by
  ext ⟨a, d⟩ ⟨a', d'⟩
  rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype G] [DecidableEq G] in
/-- A permutation `π` of `D` that the bijection `ι : D ≃ E` reads as the permutation `f` of `E`
has the basis matrix of `f` relabelled by `ι`. -/
theorem basisMatrix_eq_submatrix [DecidableEq D] {E : Type*} [DecidableEq E] (ι : D ≃ E)
    {π : Equiv.Perm D} {f : Equiv.Perm E} (h : ∀ d, ι (π d) = f (ι d)) :
    basisMatrix π = (basisMatrix f).submatrix ι ι := by
  ext d' d
  simp only [basisMatrix_apply, submatrix_apply, ← h, ι.apply_eq_iff_eq]

/-- The occupancy factor of a set `S` of cells of a purified table that the register `D` holds
through the layout `ι : D ≃ (X → Y) × G`: the table occupancy `tableOccupancy G S` read through
`ι`. -/
noncomputable def layoutOccupancy (ι : D ≃ (X → Y) × G) (S : Finset X) :
    Matrix ((X × (X → Y)) × G) D ℂ :=
  tableOccupancy G S * basisMatrix ι

/-- The occupancy of the cell `x` of a purified table held through the layout `ι`:
`(1 - |u⟩⟨u|_x) ⊗ 1_G` read through `ι`. -/
noncomputable def layoutCellOccupied (ι : D ≃ (X → Y) × G) (x : X) : Matrix D D ℂ :=
  (cellOccupied Y x ⊗ₖ (1 : Matrix G G ℂ)).submatrix ι ι

/-- The occupancy potential through the layout `ι` is the table occupancy potential of the
state relabelled by `ι`. -/
theorem potential_layoutOccupancy [Fintype D] {A : Type*} [Fintype A] (ι : D ≃ (X → Y) × G)
    (S : Finset X) (ρ : Matrix (A × D) (A × D) ℂ) :
    potential (layoutOccupancy G ι S) ρ =
      potential (tableOccupancy G S) (ρ.submatrix ((Equiv.refl A).prodCongr ι).symm
        ((Equiv.refl A).prodCongr ι).symm) := by
  classical
  rw [layoutOccupancy, potential_mul, one_kronecker_basisMatrix]
  exact congrArg _ (conj_basisMatrix_equiv ((Equiv.refl A).prodCongr ι) ρ)

/-- The potential of the occupancy factor through the layout `ι` is the sum of the occupancies
of the cells of `S` read through `ι`. -/
theorem conjTranspose_layoutOccupancy_mul_self [Nonempty Y] (ι : D ≃ (X → Y) × G)
    (S : Finset X) :
    (layoutOccupancy (Y := Y) G ι S)ᴴ * layoutOccupancy G ι S =
      ∑ x ∈ S, layoutCellOccupied G ι x := by
  rw [layoutOccupancy, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (tableOccupancy G S), conjTranspose_tableOccupancy_mul_self,
    ← Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    conjTranspose_cellOccupied, cellOccupied_mul_self,
    conjTranspose_basisMatrix_mul_mul_basisMatrix, layoutCellOccupied]

/-- **Retirement through a layout.** The occupancy potential of `S` through the layout `ι`
splits into that of `S \ T` and that of `S ∩ T`. -/
theorem potential_layoutOccupancy_eq_sdiff_add [Nonempty Y] [Fintype D] (ι : D ≃ (X → Y) × G)
    (S T : Finset X) {A : Type*} [Fintype A] {ρ : Matrix (A × D) (A × D) ℂ}
    (hρ : ρ.PosSemidef) :
    potential (layoutOccupancy G ι S) ρ =
      potential (layoutOccupancy G ι (S \ T)) ρ + potential (layoutOccupancy G ι (S ∩ T)) ρ := by
  simp only [potential_layoutOccupancy]
  exact potential_tableOccupancy_eq_sdiff_add G S T ((posSemidef_submatrix_equiv _).mpr hρ)

/-- The occupancy potential through a layout is monotone in the set of cells. -/
theorem potential_layoutOccupancy_mono [Nonempty Y] [Fintype D] (ι : D ≃ (X → Y) × G)
    {S T : Finset X} (hST : S ⊆ T) {A : Type*} [Fintype A] {ρ : Matrix (A × D) (A × D) ℂ}
    (hρ : ρ.PosSemidef) :
    potential (layoutOccupancy G ι S) ρ ≤ potential (layoutOccupancy G ι T) ρ := by
  rw [potential_layoutOccupancy_eq_sdiff_add G ι T S hρ, Finset.inter_eq_right.mpr hST]
  exact le_add_self

/-- **Steps away from the counted cells, through a layout.** A trace-nonincreasing step whose
Kraus operators commute with the occupancy `1 ⊗ layoutCellOccupied G ι x` of every cell `x ∈ S`
does not raise the occupancy potential of `S` through the layout `ι`, summed over its
branches. -/
theorem tsum_potential_layoutOccupancy_conj_le [Nonempty Y] [Fintype D] [DecidableEq D]
    {J O α : Type*} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O] [Fintype α]
    (ι : D ≃ (X → Y) × G) (S : Finset X) (U : α → Matrix (O × D) (J × D) ℂ)
    (hU : (1 - ∑ r, (U r)ᴴ * U r).PosSemidef)
    (hcomm : ∀ r, ∀ x ∈ S, ((1 : Matrix O O ℂ) ⊗ₖ layoutCellOccupied G ι x) * U r =
      U r * ((1 : Matrix J J ℂ) ⊗ₖ layoutCellOccupied G ι x))
    {σ : Matrix (J × D) (J × D) ℂ} (hσ : σ.PosSemidef) :
    ∑' r, potential (layoutOccupancy G ι S) (MatrixMap.conj (U r) σ) ≤
      potential (layoutOccupancy G ι S) σ := by
  refine tsum_potential_conj_le_of_commute _ S _ (conjTranspose_layoutOccupancy_mul_self G ι S)
    (fun x _ => ?_) (fun x _ => ?_) U hU hcomm hσ
  · rw [layoutCellOccupied, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_cellOccupied]
  · rw [layoutCellOccupied, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul,
      cellOccupied_mul_self]

/-- A diagonal operator on `D` that does not read the cell `x` of the table held through the
layout `ι` commutes with the occupancy of `x`. -/
theorem commute_diagonal_layoutCellOccupied [Fintype D] [DecidableEq D] (ι : D ≃ (X → Y) × G)
    {g : D → ℂ} {x : X}
    (hg : ∀ d y, g (ι.symm (Function.update (ι d).1 x y, (ι d).2)) = g d) :
    Commute (diagonal g) (layoutCellOccupied G ι x) := by
  have h : diagonal g = (diagonal (g ∘ ι.symm)).submatrix ι ι := by
    rw [submatrix_diagonal_equiv]
    congr 1
    funext d
    simp
  have hc := commute_diagonal_cellOccupied_kronecker_one (Y := Y) (G := G) (g := g ∘ ι.symm)
    (x := x) fun H b y => by simpa using hg (ι.symm (H, b)) y
  rw [h, layoutCellOccupied]
  change _ * _ = _ * _
  rw [submatrix_mul_equiv, submatrix_mul_equiv, hc.eq]

/-- A permutation `π` of `D` that the layout `ι` reads as `f × id`, with `f` commuting with the
occupancy of the cell `x`, commutes with the occupancy of `x` through `ι`. -/
theorem commute_basisMatrix_layoutCellOccupied [Fintype D] [DecidableEq D] (ι : D ≃ (X → Y) × G)
    {π : Equiv.Perm D} {f : Equiv.Perm (X → Y)} (hπ : ∀ d, ι (π d) = (f (ι d).1, (ι d).2)) {x : X}
    (hf : Commute (basisMatrix f) (cellOccupied Y x)) :
    Commute (basisMatrix π) (layoutCellOccupied G ι x) := by
  rw [basisMatrix_eq_submatrix ι (f := f.prodCongr (Equiv.refl G)) hπ, layoutCellOccupied]
  change _ * _ = _ * _
  rw [submatrix_mul_equiv, submatrix_mul_equiv]
  congr 1
  have e : basisMatrix (f.prodCongr (Equiv.refl G)) = basisMatrix f ⊗ₖ (1 : Matrix G G ℂ) :=
    (basisMatrix_kronecker_one f).symm
  rw [e, ← mul_kronecker_mul, ← mul_kronecker_mul, hf.eq]

/-- **One call reading one cell, through a layout.** Let the register `D` hold a purified table
and a further register `G` through the layout `ι`, and let the permutation `π` of the basis of a
query register `J` and of `D` leave `D` in place and read, on the query `q`, the table only at
the cell `w q` (and `G` arbitrarily). Then across the call the occupancy potential of `S` through
`ι` grows by at most the weight of the query rows addressing a cell of `S`. -/
theorem potential_layoutOccupancy_conj_basisMatrix_le_rowWeight [Nonempty Y] [Fintype D]
    [DecidableEq D] {J : Type*} [Fintype J] [DecidableEq J] (ι : D ≃ (X → Y) × G) (S : Finset X)
    (π : Equiv.Perm (J × D)) (w : J → X) (hpres : ∀ z, (π z).2 = z.2)
    (hread : ∀ q d d', (ι d).1 (w q) = (ι d').1 (w q) → (ι d).2 = (ι d').2 →
      (π (q, d)).1 = (π (q, d')).1)
    {σ : Matrix (J × D) (J × D) ℂ} (hσ : σ.PosSemidef) :
    potential (layoutOccupancy G ι S) (MatrixMap.conj (basisMatrix π) σ) ≤
      potential (layoutOccupancy G ι S) σ + rowWeight (fun q => w q ∈ S) σ := by
  set e := (Equiv.refl J).prodCongr ι
  set π' : Equiv.Perm (J × ((X → Y) × G)) := e.symm.trans (π.trans e)
  have hconj : (MatrixMap.conj (basisMatrix π) σ).submatrix e.symm e.symm =
      MatrixMap.conj (basisMatrix π') (σ.submatrix e.symm e.symm) := by
    rw [conj_basisMatrix_equiv, conj_basisMatrix_equiv, submatrix_submatrix, submatrix_submatrix]
    congr 1 <;> funext z <;> simp [π']
  have hrow : rowWeight (fun q => w q ∈ S) (σ.submatrix e.symm e.symm) =
      rowWeight (fun q => w q ∈ S) σ := by
    rw [rowWeight_eq_sum, rowWeight_eq_sum]
    congr 1
    exact Fintype.sum_equiv e.symm _ _ fun z => rfl
  rw [potential_layoutOccupancy, potential_layoutOccupancy, hconj, ← hrow]
  refine potential_conj_basisMatrix_le_rowWeight G S π' w (fun z => ?_) (fun q H H' g h => ?_)
    ((posSemidef_submatrix_equiv _).mpr hσ)
  · simp [π', e, hpres]
  · simp only [π', e, Equiv.trans_apply]
    exact hread q _ _ (by simpa using h) (by simp)

end layout

/-! ## Amortizing the retirements of a history run -/

section retire

open QuantumRuntime

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {W : QReg → Type w}
  {H : Type z} {A D : QReg} (I : L.Interp)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H) (σ₀ : SubState D)
  (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))

omit [Fintype X] in
/-- **Amortized retirement.** A history run keeps a live set `live h` of counted cells, and the
potential `Φ (live h)` measures their occupancy, where `Φ` splits along any set `T` of retired
cells (`split`; `potential_purifiedOccupancy_eq_sdiff_add` and
`potential_tableOccupancy_eq_sdiff_add` are the instances). A call at history `h` of port `i`
retires the cells `retired h i`: across the call, the potential of the live cells afterwards is
at most that of the cells of `live h` it keeps, plus the charge `charge h i` (the mass of the
call for a direct oracle call, `potential_purifiedQueryStep_le`; zero for a step that commutes
with the occupancy). Local outcomes may only shrink the potential.

Then the occupancies of the retired cells, read at the inputs of the calls that retire them and
summed over the paths of the run, are at most the initial potential plus the charges. -/
theorem potential_retire {Z : Type*} [Fintype Z] (Φ : Finset X → Matrix Z D ℂ)
    (split : ∀ i (S T : Finset X) (σ : Matrix (spec.In i × D) (spec.In i × D) ℂ),
      σ.PosSemidef → potential (Φ S) σ = potential (Φ (S \ T)) σ + potential (Φ (S ∩ T)) σ)
    (live : H → Finset X) (retired : H → spec.Port → Finset X)
    (hlocal : ∀ {B : QReg} (o : L.Op B) b h (ρ : Matrix (L.next o b × D) (L.next o b × D) ℂ),
      ρ.PosSemidef → potential (Φ (live (localHistory o b h))) ρ ≤ potential (Φ (live h)) ρ)
    (charge : H → ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞)
    (step : ∀ h i (σ : Matrix (spec.In i × D) (spec.In i × D) ℂ), σ.PosSemidef →
      ∑' r, potential (Φ (live (queryHistory i r h))) ((s h i).branch r σ) ≤
        potential (Φ (live h \ retired h i)) σ + charge h i σ)
    (x : QuantumComp L spec W A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    historyArrivalWeight I localHistory queryHistory σ₀ s
        (fun h i σ => potential (Φ (live h ∩ retired h i)) σ) x h ρ ≤
      potential (Φ (live h)) ρ +
        historyArrivalWeight I localHistory queryHistory σ₀ s charge x h ρ :=
  historyArrivalWeight_le_potential I localHistory queryHistory σ₀ s (fun h => Φ (live h)) hlocal
    _ charge (fun h i σ hσ => by
      rw [split i (live h) (retired h i) σ hσ, add_comm (potential (Φ (live h \ retired h i)) σ),
        add_assoc]
      exact add_le_add le_rfl (step h i σ hσ)) x h hρ

end retire

end SliceOccupancy
