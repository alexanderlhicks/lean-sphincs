/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Generic.IntervalSwap
public import Proof.Quantum.Generic.SliceOccupancy
import VCVio.Quantum.Oracle.Compressed.CellRead
import VCVio.Quantum.Oracle.Compressed.GoodProjector

/-!
# Exchanging an interval of a purified table with a fresh bank

The exchange argument replaces, one slot at a time, the cells `r + L` of a queried purified
table by the same cells of a fresh table (the *bank*), with the start `r` uniformly random. This
file computes what one such swap costs and amortizes the costs over all slots.

* `swapAt L r` swaps the cells of `translate L r` between the table and the bank. Through the
  isometry `compressTable` of `SliceOccupancy`, a swap against a fresh bank becomes the exchange
  `IntervalSwap.exchange L r` of frequency vectors (`norm_sq_sub_swapAt`), and the occupancy
  potential of a pure state becomes `IntervalSwap.occupancy` of its compressed blocks
  (`potential_purifiedOccupancy_vecMulVec`). These two identities connect the frequency-space
  estimates of `IntervalSwap` with the potentials of `SliceOccupancy`.
* `swap_chord_sq`: summed over starts, the squared chord `‖ψ - swap ψ‖²` is twice the mass of
  the part of the state not uniform on `r + L`, and at most `2 · L.card` times the occupancy
  potential. Dividing by the number of starts gives the per-swap bound `2 (L/|X|) · occ`.
* `cellPerm τ` moves the content of every cell `z` of a table to the cell `τ z`. Laying out the
  table and the banks as the cells of one register, a swap with fresh bank cells is such a
  permutation, for any bank layout. On a mixed state whose cells `F` are fresh,
  `re_trace_conj_one_sub_cellPerm_eq` computes the chord `tr ((1 - U) ρ (1 - U)ᴴ)` as twice the
  weight off the uniform state on `τ F`, and `re_trace_conj_one_sub_cellPerm_le` bounds it by
  twice the occupancy potential of `τ F` (union bound,
  `re_trace_one_kronecker_one_sub_intervalUniform_le`).
* `sum_re_trace_conj_one_sub_cellPerm_le`: for a slice embedded in the cells of the register by
  `e : X ↪ C` and swaps moving fresh cells onto `e (r + L)`, the chords summed over all starts are
  at most `2 · L.card` times the occupancy potential of the slice,
  `purifiedOccupancy (univ.map e)`, the quantity amortized by `SliceOccupancy.potential_retire`.
* `controlledCellPerm c τ` is the swap whose start is read from the control cell `c` of the
  register, `∑ y, cellPerm (τ y) |y⟩⟨y|_c`. It commutes with the occupancy of every other cell
  that it fixes (`commute_basisMatrix_controlledCellPerm_cellOccupied`), and on a fresh control
  its chord is the average of the chords of the swaps `τ y`
  (`card_mul_re_trace_conj_one_sub_controlledCellPerm`). With a balanced start this gives the
  per-swap bound `2 (L.card / |X|) · occ` (`re_trace_conj_one_sub_controlledCellPerm_le`, and
  `re_trace_conj_one_sub_controlledCellPerm_kronecker_one_le` beside a further register counted
  by `tableOccupancy`). For a register `D` that a layout `ι : D ≃ (C → Y) × G` reads as the
  cells and a further register, a permutation of `D` that `ι` reads as the controlled swap has the
  same bound against `SliceOccupancy.layoutOccupancy`
  (`re_trace_conj_one_sub_basisMatrix_layout_le`) and commutes with the occupancy of the cells it
  fixes
  (`commute_basisMatrix_layoutCellOccupied_of_controlled`).
* `exchange_amortized_le`: by Cauchy–Schwarz over the `s` slots, chords `√(2 Lw occ_j / |X|)`
  with total occupancy `∑ j, occ j ≤ q` telescope to `√(2 s q Lw / |X|)`. Only the total
  occupancy is bounded; no slot is assumed to carry the worst-case support count.

A database is read as a frequency vector of `IntervalSwap` through the explicit equivalence
`freqEquiv`. The finiteness of `WithZero Y` is the scoped instance `Exchange.instFintypeWithZero`:
statements about `IntervalSwap.occupancy (compressedBlock ψ a)` need `open scoped Exchange`.
-/

@[expose] public section

open Matrix Quantum IntervalSwap SliceOccupancy
open scoped ENNReal Kronecker ComplexOrder

namespace Exchange

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! ## Databases as frequency vectors -/

/-- `WithZero Y` is finite when `Y` is. Scoped: statements about `IntervalSwap.occupancy` of a
`compressedBlock` need `open scoped Exchange`. -/
scoped instance instFintypeWithZero : Fintype (WithZero Y) :=
  inferInstanceAs (Fintype (Option Y))

omit [Fintype Y] [DecidableEq Y] in
/-- A database cell read as a frequency: the empty cell `none` (uniform) is `0` and a value
`some y` is `y`. -/
def optionEquivWithZero : Option Y ≃ WithZero Y where
  toFun u := u.elim 0 (↑)
  invFun w := WithZero.recZeroCoe (motive := fun _ => Option Y) none some w
  left_inv u := by cases u <;> rfl
  right_inv w := by induction w using WithZero.recZeroCoe <;> rfl

omit [Fintype Y] [DecidableEq Y] in
/-- A cell has frequency zero exactly when it is empty. -/
@[simp]
theorem optionEquivWithZero_eq_zero {u : Option Y} : optionEquivWithZero u = 0 ↔ u = none := by
  cases u <;> simp [optionEquivWithZero]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
variable (X Y) in
/-- A database read cell by cell as a frequency vector of `IntervalSwap`: empty cells have
frequency `0` and occupied cells their value. -/
def freqEquiv : Database X Y ≃ (X → WithZero Y) :=
  Equiv.piCongrRight fun _ => optionEquivWithZero

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The frequency of a cell is that of the database cell. -/
@[simp]
theorem freqEquiv_apply (D : Database X Y) (x : X) :
    freqEquiv X Y D x = optionEquivWithZero (D x) :=
  rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The frequency vector of a database is zero exactly when the database is empty. -/
theorem freqEquiv_eq_zero {D : Database X Y} : freqEquiv X Y D = 0 ↔ D = Database.empty := by
  simp only [funext_iff, freqEquiv_apply, Pi.zero_apply, optionEquivWithZero_eq_zero,
    Database.empty_apply]

/-- Block `a` of a joint state of a spectator and a purified table, read in the compressed
picture: the amplitude at the frequency vector `f`, whose cells are `0` (uniform) or a value
(occupied), is that of the database `(freqEquiv X Y).symm f` after tabulating and compressing. -/
noncomputable def compressedBlock {A : Type*} (ψ : A × (X → Y) → ℂ) (a : A) :
    (X → WithZero Y) → ℂ :=
  fun f => (compressTable X Y *ᵥ fun H => ψ (a, H)) ((freqEquiv X Y).symm f)

/-! ## Matrix facts -/

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The squared norm of `M v` depends on `M` only through `Mᴴ M`. -/
theorem sum_norm_sq_mulVec_eq_of_conjTranspose_mul_self_eq {m m' n : Type*} [Fintype m]
    [Fintype m'] [Fintype n] {M : Matrix m n ℂ} {N : Matrix m' n ℂ} (h : Mᴴ * M = Nᴴ * N)
    (v : n → ℂ) : ∑ i, ‖(M *ᵥ v) i‖ ^ 2 = ∑ i, ‖(N *ᵥ v) i‖ ^ 2 := by
  have hM : ((∑ i, ‖(M *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    simp [dotProduct, RCLike.conj_mul]
  have hN : ((∑ i, ‖(N *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ ((Nᴴ * N) *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    simp [dotProduct, RCLike.conj_mul]
  rw [h] at hM
  exact_mod_cast hM.trans hN.symm

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The Kronecker product is subtractive in its right factor. -/
theorem kronecker_sub {l m n p : Type*} (A : Matrix l m ℂ) (B C : Matrix n p ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j
  simp [mul_sub]

/-! ## A table and a bank in the compressed picture -/

section pair

variable [Nonempty Y]

/-- Tabulating and compressing sends the uniform superposition over tables to the empty
database. -/
theorem compressTable_mulVec_uniform :
    compressTable X Y *ᵥ (fun _ => cellAmp Y ^ Fintype.card X) =
      fun D => if D = Database.empty then 1 else 0 := by
  have h : compressTable X Y * uniformColumn X Y =
      basisMatrix fun _ : Unit => (Database.empty : Database X Y) := by
    rw [compressTable, Matrix.mul_assoc, basisMatrix_ofFun_mul_uniformColumn, ← Matrix.mul_assoc,
      compressAll_mul_self, Matrix.one_mul]
  funext D
  have hD := congrFun (congrFun h D) ()
  simp only [Matrix.mul_apply, uniformColumn_apply, basisMatrix_apply] at hD
  simpa [Matrix.mulVec, dotProduct] using hD

/-- The pair map of tabulating and compressing both the table and the bank is an isometry. -/
theorem conjTranspose_kronecker_compressTable_mul_self :
    (compressTable X Y ⊗ₖ compressTable X Y)ᴴ * (compressTable X Y ⊗ₖ compressTable X Y) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_compressTable_mul_self,
    one_kronecker_one]

omit [Nonempty Y] in
/-- The pair map applied to a product vector is the product of the compressed factors. -/
theorem kronecker_compressTable_mulVec_mul (g h : (X → Y) → ℂ) (D D' : Database X Y) :
    ((compressTable X Y ⊗ₖ compressTable X Y) *ᵥ fun p => g p.1 * h p.2) (D, D') =
      (compressTable X Y *ᵥ g) D * (compressTable X Y *ᵥ h) D' := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun H' _ => by ring

end pair

section exchange

variable [AddCommGroup X]

/-- The entry of the pair map is unchanged when the same interval is exchanged on both
sides. -/
theorem kronecker_compressTable_exchange (L : Finset X) (r : X) (Dp : Database X Y × Database X Y)
    (Hp : (X → Y) × (X → Y)) :
    (compressTable X Y ⊗ₖ compressTable X Y) (exchange L r Dp) Hp =
      (compressTable X Y ⊗ₖ compressTable X Y) Dp (exchange L r Hp) := by
  obtain ⟨D, D'⟩ := Dp
  obtain ⟨H, H'⟩ := Hp
  simp only [kronecker_apply, compressTable_apply, exchange_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  split_ifs
  · exact mul_comm _ _
  · rfl

/-- Exchanging the same interval in the purified and in the compressed picture commutes with the
pair map. -/
theorem kronecker_compressTable_mulVec_exchange (L : Finset X) (r : X)
    (w : (X → Y) × (X → Y) → ℂ) (Dp : Database X Y × Database X Y) :
    ((compressTable X Y ⊗ₖ compressTable X Y) *ᵥ fun p => w (exchange L r p)) Dp =
      ((compressTable X Y ⊗ₖ compressTable X Y) *ᵥ w) (exchange L r Dp) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (exchange L r)]
  simp only [exchange_exchange, ← kronecker_compressTable_exchange]

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- Exchanging an interval commutes with reading both databases as frequency vectors. -/
theorem exchange_map_freqEquiv (L : Finset X) (r : X) (Dp : Database X Y × Database X Y) :
    exchange L r (Prod.map (freqEquiv X Y) (freqEquiv X Y) Dp) =
      Prod.map (freqEquiv X Y) (freqEquiv X Y) (exchange L r Dp) := by
  ext x <;> simp only [exchange_apply, Prod.map_fst, Prod.map_snd, freqEquiv_apply] <;>
    split_ifs <;> rfl

/-- The swap of the cells of the translate `r + L` between a table and a bank (the first and the
second component of the joint table register): the permutation matrix of `exchange L r`. -/
noncomputable def swapAt (L : Finset X) (r : X) :
    Matrix ((X → Y) × (X → Y)) ((X → Y) × (X → Y)) ℂ :=
  basisMatrix (exchange L r)

/-- The swap is unitary. -/
theorem conjTranspose_swapAt_mul_self (L : Finset X) (r : X) :
    (swapAt (Y := Y) L r)ᴴ * swapAt L r = 1 :=
  conjTranspose_basisMatrix_mul_self (exchange L r).injective

/-- The swap beside a spectator moves the amplitudes along the exchange. -/
theorem one_kronecker_swapAt_mulVec_apply {A : Type*} [Fintype A] [DecidableEq A]
    (L : Finset X) (r : X) (w : A × ((X → Y) × (X → Y)) → ℂ) (a : A)
    (p : (X → Y) × (X → Y)) :
    (((1 : Matrix A A ℂ) ⊗ₖ swapAt L r) *ᵥ w) (a, p) = w (a, exchange L r p) := by
  rw [SliceOccupancy.one_kronecker_mulVec_apply, swapAt, basisMatrix_mulVec_apply,
    exchange_symm]

end exchange

/-- A joint state of a spectator and a purified table beside a fresh bank of the same shape,
every bank cell in the uniform state: `ψ ⊗ |u⟩^{⊗X}`. -/
noncomputable def withBank {A : Type*} (ψ : A × (X → Y) → ℂ) :
    A × ((X → Y) × (X → Y)) → ℂ :=
  fun j => ψ (j.1, j.2.1) * cellAmp Y ^ Fintype.card X

/-- **The chord of one swap in the compressed picture.** The squared displacement of a swap at
the start `r` against a fresh bank is the displacement of the exchange of `IntervalSwap` on the
compressed blocks of the state, summed over the blocks of the spectator. -/
theorem norm_sq_sub_swapAt [AddCommGroup X] [Nonempty Y] {A : Type*} [Fintype A] [DecidableEq A]
    (L : Finset X) (r : X) (ψ : A × (X → Y) → ℂ) :
    ∑ j, ‖(withBank ψ - ((1 : Matrix A A ℂ) ⊗ₖ swapAt L r) *ᵥ withBank ψ) j‖ ^ 2 =
      ∑ a, ∑ p, ‖initial (compressedBlock ψ a) p -
        initial (compressedBlock ψ a) (exchange L r p)‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  let w : (X → Y) × (X → Y) → ℂ := fun p => ψ (a, p.1) * cellAmp Y ^ Fintype.card X
  have hj (p : (X → Y) × (X → Y)) :
      (withBank ψ - ((1 : Matrix A A ℂ) ⊗ₖ swapAt L r) *ᵥ withBank ψ) (a, p) =
        (w - fun p => w (exchange L r p)) p := by
    simp only [Pi.sub_apply, one_kronecker_swapAt_mulVec_apply, withBank, w]
  let fe := (freqEquiv X Y).prodCongr (freqEquiv X Y)
  have hW (Dp : Database X Y × Database X Y) :
      ((compressTable X Y ⊗ₖ compressTable X Y) *ᵥ w) Dp =
        initial (compressedBlock ψ a) (fe Dp) := by
    obtain ⟨D, D'⟩ := Dp
    have := kronecker_compressTable_mulVec_mul (fun H => ψ (a, H))
      (fun _ => cellAmp Y ^ Fintype.card X) D D'
    rw [compressTable_mulVec_uniform] at this
    refine this.trans ?_
    simp only [initial, fe, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, freqEquiv_eq_zero,
      compressedBlock, Equiv.symm_apply_apply]
    split_ifs <;> simp
  simp only [hj]
  rw [← sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self
    conjTranspose_kronecker_compressTable_mul_self, mulVec_sub]
  refine Fintype.sum_equiv fe _ _ fun Dp => ?_
  simp only [Pi.sub_apply, kronecker_compressTable_mulVec_exchange]
  rw [hW, hW]
  simp only [fe, Equiv.prodCongr_apply, exchange_map_freqEquiv]

/-! ## The mass off the uniform state on an interval -/

section interval

omit [DecidableEq X] in
/-- Reading the weight of an empty database cell gives `|u⟩⟨u|`. -/
theorem cellRead_isNone : cellRead Y (fun u => if u = none then 1 else 0) = uniformProj Y := by
  ext y y'
  simp [cellRead, cellAmp_mul_self]

/-- The projector onto the tables whose cells in `T` are all in the uniform state:
`|u⟩⟨u|` on every cell of `T` and the identity elsewhere. -/
noncomputable def intervalUniform (T : Finset X) : Matrix (X → Y) (X → Y) ℂ :=
  piKron fun x => if x ∈ T then uniformProj Y else 1

/-- The interval projector is Hermitian. -/
theorem conjTranspose_intervalUniform (T : Finset X) :
    (intervalUniform (Y := Y) T)ᴴ = intervalUniform T := by
  rw [intervalUniform, conjTranspose_piKron]
  congr 1
  funext x
  split_ifs <;> simp [conjTranspose_uniformProj]

/-- The interval projector is idempotent. -/
theorem intervalUniform_mul_self [Nonempty Y] (T : Finset X) :
    intervalUniform (Y := Y) T * intervalUniform T = intervalUniform T := by
  rw [intervalUniform, piKron_mul]
  congr 1
  funext x
  split_ifs <;> simp [uniformProj_mul_self]

/-- The indicator that some cell of `T` of a database is occupied. -/
noncomputable def offInterval (T : Finset X) (D : Database X Y) : ℂ :=
  if ∃ x ∈ T, D x ≠ none then 1 else 0

/-- In the compressed picture, the complement of the interval projector is the diagonal
indicator that some cell of `T` is occupied. -/
theorem one_sub_intervalUniform_eq_conj [Nonempty Y] (T : Finset X) :
    1 - intervalUniform (Y := Y) T =
      (compressTable X Y)ᴴ * diagonal (offInterval T) * compressTable X Y := by
  let g (x : X) : Option Y → ℂ := if x ∈ T then fun u => if u = none then 1 else 0 else fun _ => 1
  have hP : intervalUniform (Y := Y) T =
      (compressTable X Y)ᴴ * diagonal (fun D : Database X Y => ∏ x, g x (D x)) *
        compressTable X Y := by
    rw [conjTranspose_compressTable_mul_diagonal_prod_mul, intervalUniform]
    congr 1
    funext x
    by_cases h : x ∈ T <;> simp [g, h, cellRead_isNone, cellRead_one]
  have hm : (offInterval T : Database X Y → ℂ) = fun D => 1 - ∏ x, g x (D x) := by
    funext D
    by_cases h : ∃ x ∈ T, D x ≠ none
    · obtain ⟨x, hx, hD⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [g, hx, hD]), sub_zero]
      simp only [offInterval, ite_eq_left_iff]
      exact fun h' => absurd ⟨x, hx, hD⟩ h'
    · have h' : ∀ x ∈ T, D x = none := by simpa using h
      rw [Finset.prod_eq_one fun x _ => ?_, sub_self]
      · simp only [offInterval, ite_eq_right_iff]
        exact fun h'' => absurd h'' h
      · by_cases hx : x ∈ T <;> simp [g, hx, h' x]
  have hd : (diagonal fun D : Database X Y => 1 - ∏ x, g x (D x)) =
      1 - diagonal fun D : Database X Y => ∏ x, g x (D x) := by
    rw [← diagonal_one, diagonal_sub]
  rw [hP, hm, hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    conjTranspose_compressTable_mul_self]

/-- **The mass off the uniform state on `T`.** The squared norm of the part of a state whose
cells in `T` are not all uniform is, in the compressed picture, the mass of the frequency
vectors with an occupied cell in `T`. -/
theorem sum_norm_sq_one_sub_intervalUniform_mulVec [Nonempty Y] {A : Type*} [Fintype A]
    [DecidableEq A] (T : Finset X) (ψ : A × (X → Y) → ℂ) :
    ∑ j, ‖(((1 : Matrix A A ℂ) ⊗ₖ (1 - intervalUniform T)) *ᵥ ψ) j‖ ^ 2 =
      ∑ a, ∑ f : X → WithZero Y,
        if ∃ x ∈ T, f x ≠ 0 then ‖compressedBlock ψ a f‖ ^ 2 else 0 := by
  let M := diagonal (offInterval (Y := Y) T) * compressTable X Y
  have hm (D : Database X Y) : star (offInterval T D) * offInterval T D = offInterval T D := by
    unfold offInterval
    split_ifs <;> simp
  have hMM : (1 - intervalUniform (Y := Y) T)ᴴ * (1 - intervalUniform T) = Mᴴ * M := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_intervalUniform, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, intervalUniform_mul_self, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, sub_self, sub_zero, one_sub_intervalUniform_eq_conj]
    simp only [M, conjTranspose_mul, diagonal_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    simp only [Pi.star_apply, hm]
  have hkron : (((1 : Matrix A A ℂ) ⊗ₖ (1 - intervalUniform T)))ᴴ *
      ((1 : Matrix A A ℂ) ⊗ₖ (1 - intervalUniform T)) =
        ((1 : Matrix A A ℂ) ⊗ₖ M)ᴴ * ((1 : Matrix A A ℂ) ⊗ₖ M) := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul,
      ← mul_kronecker_mul, hMM]
  rw [sum_norm_sq_mulVec_eq_of_conjTranspose_mul_self_eq hkron, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (freqEquiv X Y) _ _ fun D => ?_
  rw [SliceOccupancy.one_kronecker_mulVec_apply, ← mulVec_mulVec, mulVec_diagonal]
  simp only [offInterval, freqEquiv_apply, ne_eq, optionEquivWithZero_eq_zero, compressedBlock,
    Equiv.symm_apply_apply]
  split_ifs <;> simp

end interval

/-! ## The occupancy potential of a pure state -/

section occupancy

open QuantumRuntime

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The potential of `K` on the pure state `|ψ⟩⟨ψ|` is the squared norm of `(1 ⊗ K) ψ`. -/
theorem potential_vecMulVec {Z D A : Type*} [Fintype Z] [Fintype D] [Fintype A] [DecidableEq A]
    (K : Matrix Z D ℂ) (ψ : A × D → ℂ) :
    potential K (vecMulVec ψ (star ψ)) =
      ENNReal.ofReal (∑ j, ‖(((1 : Matrix A A ℂ) ⊗ₖ K) *ᵥ ψ) j‖ ^ 2) := by
  unfold potential
  rw [MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply, mul_vecMulVec, vecMulVec_mul,
    trace_vecMulVec, ← star_mulVec]
  congr 1
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.ofReal_re _

/-- **The occupancy potential in the compressed picture.** On a pure state, the potential of
`purifiedOccupancy univ` is the mass-weighted number of occupied cells of the compressed blocks,
`∑ a, IntervalSwap.occupancy (compressedBlock ψ a)`. -/
theorem potential_purifiedOccupancy_vecMulVec [Nonempty Y] {A : Type*} [Fintype A]
    [DecidableEq A] (ψ : A × (X → Y) → ℂ) :
    potential (purifiedOccupancy Finset.univ) (vecMulVec ψ (star ψ)) =
      ENNReal.ofReal (∑ a, occupancy (compressedBlock ψ a)) := by
  rw [potential_purifiedOccupancy_eq_compressed, potential_vecMulVec, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (freqEquiv X Y) _ _ fun D => ?_
  rw [SliceOccupancy.one_kronecker_mulVec_apply, ← mulVec_mulVec, occupancyFactor,
    mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (occupiedCount_nonneg _ _), compressedBlock, Equiv.symm_apply_apply]
  congr 1
  rw [occupiedCount, Finset.sum_boole]
  congr 2
  ext x
  simp [mem_occupied, Option.isSome_iff_ne_none]

end occupancy

/-! ## The chord of a swap with a fresh bank -/

section chord

open QuantumRuntime

variable [AddCommGroup X]

/-- The translate `r + L` of a set `L` of offsets: the cells `i` with `i - r ∈ L`. -/
def translate (L : Finset X) (r : X) : Finset X :=
  Finset.univ.filter fun i => i - r ∈ L

/-- A cell lies in the translate `r + L` exactly when its offset from `r` lies in `L`. -/
@[simp]
theorem mem_translate {L : Finset X} {r i : X} : i ∈ translate L r ↔ i - r ∈ L := by
  simp [translate]

/-- **The chord of one swap.** The squared displacement of a swap at the start `r` against a
fresh bank is twice the mass of the part of the state whose cells in `r + L` are not all in the
uniform state. -/
theorem norm_sq_sub_swapAt_eq [Nonempty Y] {A : Type*} [Fintype A] [DecidableEq A]
    (L : Finset X) (r : X) (ψ : A × (X → Y) → ℂ) :
    ∑ j, ‖(withBank ψ - ((1 : Matrix A A ℂ) ⊗ₖ swapAt L r) *ᵥ withBank ψ) j‖ ^ 2 =
      2 * ∑ j, ‖(((1 : Matrix A A ℂ) ⊗ₖ (1 - intervalUniform (translate L r))) *ᵥ ψ) j‖ ^ 2 := by
  rw [norm_sq_sub_swapAt, sum_norm_sq_one_sub_intervalUniform_mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [swap_cost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h : (∃ x ∈ translate L r, f x ≠ 0) ↔ r ∈ hits L f := by
    rw [mem_hits]
    simp only [mem_translate]
  by_cases hr : r ∈ hits L f
  · rw [ite_eq_left hr, ite_eq_left (h.mpr hr)]
  · rw [ite_eq_right hr, ite_eq_right (mt h.mp hr), mul_zero]

/-- **Swap chord.** Summed over all starts `r`, the squared displacement of the swap of the
cells of `r + L` between a purified table in the state `ψ` and a fresh bank is twice the mass of
the parts of the state whose cells in `r + L` are not all in the uniform state, and at most
`2 · L.card` times the occupancy potential of the table. The bound counts every occupied cell
`L.card` times, without any bound on the number of occupied cells. -/
theorem swap_chord_sq [Nonempty Y] {A : Type*} [Fintype A] [DecidableEq A] (L : Finset X)
    (ψ : A × (X → Y) → ℂ) :
    ∑ r, ∑ j, ‖(withBank ψ - ((1 : Matrix A A ℂ) ⊗ₖ swapAt L r) *ᵥ withBank ψ) j‖ ^ 2 =
        2 * ∑ r, ∑ j,
          ‖(((1 : Matrix A A ℂ) ⊗ₖ (1 - intervalUniform (translate L r))) *ᵥ ψ) j‖ ^ 2 ∧
      ∑ r, ∑ j, ‖(withBank ψ - ((1 : Matrix A A ℂ) ⊗ₖ swapAt L r) *ᵥ withBank ψ) j‖ ^ 2 ≤
        2 * L.card * (potential (purifiedOccupancy Finset.univ) (vecMulVec ψ (star ψ))).toReal := by
  refine ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => norm_sq_sub_swapAt_eq L r ψ,
    ?_⟩
  rw [potential_purifiedOccupancy_vecMulVec, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun a _ => occupancy_nonneg _), Finset.mul_sum]
  simp only [norm_sq_sub_swapAt]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun a _ => cost_le_occupancy L (compressedBlock ψ a)

/-- The mass off the uniform state on the translates `r + L`, summed over all starts, is at
most `L.card` times the occupancy potential. -/
theorem sum_norm_sq_one_sub_intervalUniform_le [Nonempty Y] {A : Type*} [Fintype A]
    [DecidableEq A] (L : Finset X) (ψ : A × (X → Y) → ℂ) :
    ∑ r, ∑ j, ‖(((1 : Matrix A A ℂ) ⊗ₖ (1 - intervalUniform (translate L r))) *ᵥ ψ) j‖ ^ 2 ≤
      L.card * (potential (purifiedOccupancy Finset.univ) (vecMulVec ψ (star ψ))).toReal := by
  obtain ⟨heq, hle⟩ := swap_chord_sq L ψ
  rw [heq] at hle
  linarith

end chord

/-! ## The mass off the uniform state is at most the occupancy

On every state, the weight of the tables whose cells in `T` are not all uniform is at most the
occupancy potential of `T`: some cell of `T` is occupied at most as often as cells of `T` are
occupied in total. -/

section unionBound

open QuantumRuntime

variable [Nonempty Y]

/-- In the compressed picture, the occupancy of `T` minus the projector off the uniform state on
`T` is the diagonal of the number of occupied cells of `T` minus the indicator that some cell of
`T` is occupied. -/
theorem sum_cellOccupied_sub_one_sub_intervalUniform_eq_conj (T : Finset X) :
    (∑ x ∈ T, cellOccupied Y x) - (1 - intervalUniform T) =
      (compressTable X Y)ᴴ *
        diagonal (fun D => (occupiedCount T D : ℂ) - offInterval T D) * compressTable X Y := by
  rw [← conjTranspose_purifiedOccupancy_mul_self, purifiedOccupancy_eq_conj,
    conjTranspose_occupancyFactor_mul_self, one_sub_intervalUniform_eq_conj, ← Matrix.sub_mul,
    ← Matrix.mul_sub, diagonal_sub]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] in
/-- Some cell of `T` is occupied at most as often as cells of `T` are occupied in total. -/
theorem offInterval_le_occupiedCount (T : Finset X) (D : Database X Y) :
    (offInterval T D).re ≤ occupiedCount T D ∧ (offInterval T D).im = 0 := by
  unfold offInterval
  split_ifs with h
  · obtain ⟨x, hx, hD⟩ := h
    refine ⟨?_, by simp⟩
    simp only [Complex.one_re, occupiedCount]
    calc (1 : ℝ) = if (D x).isSome then 1 else 0 := by simp [Option.isSome_iff_ne_none, hD]
      _ ≤ ∑ x ∈ T, if (D x).isSome then 1 else 0 :=
        Finset.single_le_sum (f := fun x => if (D x).isSome then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hx
  · exact ⟨by simpa using occupiedCount_nonneg T D, by simp⟩

/-- **Union bound.** On a positive semidefinite state, the weight of the part whose cells in `T`
are not all in the uniform state is at most the occupancy potential of `T`. -/
theorem re_trace_one_kronecker_one_sub_intervalUniform_le {A : Type*} [Fintype A] [DecidableEq A]
    (T : Finset X) {ρ : Matrix (A × (X → Y)) (A × (X → Y)) ℂ} (hρ : ρ.PosSemidef) :
    (((1 : Matrix A A ℂ) ⊗ₖ (1 - intervalUniform T)) * ρ).trace.re ≤
      (potential (purifiedOccupancy T) ρ).toReal := by
  rw [potential_eq, ENNReal.toReal_ofReal (re_trace_one_kronecker_mul_nonneg _ hρ),
    conjTranspose_purifiedOccupancy_mul_self, ← sub_nonneg, ← Complex.sub_re, ← trace_sub,
    ← Matrix.sub_mul, ← kronecker_sub, sum_cellOccupied_sub_one_sub_intervalUniform_eq_conj]
  have hΔ : ((1 : Matrix A A ℂ) ⊗ₖ
      diagonal fun D : Database X Y => (occupiedCount T D : ℂ) - offInterval T D).PosSemidef := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    refine posSemidef_diagonal_iff.mpr fun p => ?_
    obtain ⟨hre, him⟩ := offInterval_le_occupiedCount T p.2
    rw [one_mul, Complex.nonneg_iff]
    exact ⟨by simpa using hre, by simp [him]⟩
  have e : (1 : Matrix A A ℂ) ⊗ₖ ((compressTable X Y)ᴴ *
      diagonal (fun D => (occupiedCount T D : ℂ) - offInterval T D) * compressTable X Y) =
        ((1 : Matrix A A ℂ) ⊗ₖ compressTable X Y)ᴴ * ((1 : Matrix A A ℂ) ⊗ₖ
          diagonal fun D => (occupiedCount T D : ℂ) - offInterval T D) *
          ((1 : Matrix A A ℂ) ⊗ₖ compressTable X Y) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul]
  rw [e]
  exact (hΔ.conjTranspose_mul_mul_same _).trace_mul_re_nonneg hρ

end unionBound

/-! ## Permuting the cells of a table

A permutation `τ` of the cells moves the content of every cell `z` to the cell `τ z`
(`cellPerm`). Exchanging cells of a table with cells of a bank is such a permutation of the cells
of the joint register, so the chord of a swap against a fresh bank is computed here for an
arbitrary layout of table and bank cells, and for mixed states: if the cells `F` are fresh and
`τ` moves only `F` and `τ F`, the squared displacement of the swap is twice the weight off the
uniform state on `τ F` (`re_trace_conj_one_sub_cellPerm_eq`), hence at most twice the occupancy
of `τ F`. -/

section cellPerm

variable (Y) in
/-- The permutation of tables moving the content of every cell `z` to the cell `τ z`. -/
def cellPerm (τ : Equiv.Perm X) : Equiv.Perm (X → Y) where
  toFun H z := H (τ.symm z)
  invFun H z := H (τ z)
  left_inv H := funext fun z => by simp
  right_inv H := funext fun z => by simp

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- After the permutation, the cell `z` holds the content of the cell `τ⁻¹ z`. -/
@[simp]
theorem cellPerm_apply (τ : Equiv.Perm X) (H : X → Y) (z : X) :
    cellPerm Y τ H z = H (τ.symm z) :=
  rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- Undoing the permutation reads every cell `z` from the cell `τ z`. -/
@[simp]
theorem cellPerm_symm_apply (τ : Equiv.Perm X) (H : X → Y) (z : X) :
    (cellPerm Y τ).symm H z = H (τ z) :=
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- Permuting by a transposition exchanges the contents of its two cells. -/
theorem cellPerm_swap (a b : X) (H : X → Y) :
    cellPerm Y (Equiv.swap a b) H = Function.update (Function.update H a (H b)) b (H a) := by
  funext z
  simp only [cellPerm_apply, Equiv.symm_swap, Function.update_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- Permuting the cells is multiplicative: first `τ`, then `σ`, is `σ * τ`. -/
theorem cellPerm_mul (σ τ : Equiv.Perm X) : cellPerm Y (σ * τ) = cellPerm Y σ * cellPerm Y τ := by
  ext H z
  simp [Equiv.Perm.mul_def]

/-- **Naturality of the pi-tensor product.** Permuting the cells turns the factor at the cell
`z` into the factor at the cell `τ z`. -/
theorem basisMatrix_cellPerm_mul_piKron (τ : Equiv.Perm X) (M : X → Matrix Y Y ℂ) :
    basisMatrix (cellPerm Y τ) * piKron M =
      piKron (fun z => M (τ.symm z)) * basisMatrix (cellPerm Y τ) := by
  ext H H'
  rw [basisMatrix_equiv_mul_apply, mul_basisMatrix_apply, piKron_apply, piKron_apply]
  refine (Finset.prod_congr rfl fun z _ => ?_).trans
    (Equiv.prod_comp τ fun w => M (τ.symm w) (H w) (cellPerm Y τ H' w))
  simp

/-- Permuting the cells moves the occupancy of the cell `x` to the cell `τ x`. -/
theorem basisMatrix_cellPerm_mul_cellOccupied (τ : Equiv.Perm X) (x : X) :
    basisMatrix (cellPerm Y τ) * cellOccupied Y x =
      cellOccupied Y (τ x) * basisMatrix (cellPerm Y τ) := by
  rw [cellOccupied, basisMatrix_cellPerm_mul_piKron, cellOccupied]
  congr 2
  funext z
  simp only [Pi.mulSingle_apply, Equiv.symm_apply_eq]

/-- A permutation of the cells commutes with the occupancy of every cell it fixes. -/
theorem commute_basisMatrix_cellPerm_cellOccupied {τ : Equiv.Perm X} {x : X} (hx : τ x = x) :
    Commute (basisMatrix (cellPerm Y τ)) (cellOccupied Y x) := by
  have h := basisMatrix_cellPerm_mul_cellOccupied (Y := Y) τ x
  rwa [hx] at h

/-- Permuting the cells moves the projector onto the uniform state on `F` to the projector onto
the uniform state on `τ F`. -/
theorem basisMatrix_cellPerm_mul_intervalUniform (τ : Equiv.Perm X) (F : Finset X) :
    basisMatrix (cellPerm Y τ) * intervalUniform F =
      intervalUniform (F.map τ.toEmbedding) * basisMatrix (cellPerm Y τ) := by
  rw [intervalUniform, basisMatrix_cellPerm_mul_piKron, intervalUniform]
  congr 2
  funext z
  simp only [Finset.mem_map_equiv]

/-- On the cells of `T` the uniform projector forgets the content, so a permutation that fixes
every cell outside `T` is invisible behind the projector onto the uniform state on `T`. -/
theorem intervalUniform_mul_basisMatrix_cellPerm {τ : Equiv.Perm X} {T : Finset X}
    (hτ : ∀ z ∉ T, τ z = z) :
    intervalUniform T * basisMatrix (cellPerm Y τ) = intervalUniform T := by
  ext H H'
  rw [mul_basisMatrix_apply, intervalUniform, piKron_apply, piKron_apply]
  refine Finset.prod_congr rfl fun z _ => ?_
  by_cases hz : z ∈ T
  · simp [hz]
  · have hz' : τ.symm z = z := τ.symm_apply_eq.mpr (hτ z hz).symm
    simp only [hz, ite_false, cellPerm_apply, hz']

/-- The projectors onto the uniform state on `S` and on `T` multiply to that on `S ∪ T`. -/
theorem intervalUniform_mul_intervalUniform [Nonempty Y] (S T : Finset X) :
    intervalUniform (Y := Y) S * intervalUniform T = intervalUniform (S ∪ T) := by
  rw [intervalUniform, intervalUniform, intervalUniform, piKron_mul]
  congr 1
  funext z
  by_cases hS : z ∈ S <;> by_cases hT : z ∈ T <;> simp [hS, hT, uniformProj_mul_self]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The squared displacement of a unitary `U` on a Hermitian `ρ`:
`tr ((1 - U) ρ (1 - U)ᴴ) = 2 tr ρ - 2 Re tr (U ρ)`. -/
theorem re_trace_conj_one_sub_eq {n : Type*} [Fintype n] [DecidableEq n] {U ρ : Matrix n n ℂ}
    (hU : Uᴴ * U = 1) (hρ : ρ.IsHermitian) :
    (MatrixMap.conj (1 - U) ρ).trace.re = 2 * ρ.trace.re - 2 * (U * ρ).trace.re := by
  have e : (1 - U) * ρ * (1 - U)ᴴ = ρ - U * ρ - (U * ρ)ᴴ + U * ρ * Uᴴ := by
    rw [conjTranspose_mul, hρ.eq, conjTranspose_sub, conjTranspose_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [MatrixMap.conj_apply, e, trace_add, trace_sub, trace_sub, trace_conjTranspose,
    trace_mul_comm (U * ρ), ← Matrix.mul_assoc, hU, Matrix.one_mul]
  simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re]
  ring

/-- **The chord of a swap with fresh cells.** Let the cells `F` of a positive semidefinite (or
merely Hermitian) state `ρ` be fresh, i.e. in the uniform state (`(1 ⊗ Π_F) ρ = ρ`), and let `τ`
move only cells of `F` and of `τ F`. Then the squared displacement
`tr ((1 - U) ρ (1 - U)ᴴ)` of the cell permutation `U = 1 ⊗ cellPerm τ` is twice the weight of
the part of `ρ` whose cells in `τ F` are not all in the uniform state.

An exchange of table cells with the cells of a fresh bank is the case where `F` is the set of
bank cells and `τ` swaps each with its table cell. -/
theorem re_trace_conj_one_sub_cellPerm_eq [Nonempty Y] {A : Type*} [Fintype A] [DecidableEq A]
    (τ : Equiv.Perm X) (F : Finset X) (hτ : ∀ z ∉ F, z ∉ F.map τ.toEmbedding → τ z = z)
    {ρ : Matrix (A × (X → Y)) (A × (X → Y)) ℂ} (hρ : ρ.IsHermitian)
    (hF : ((1 : Matrix A A ℂ) ⊗ₖ intervalUniform F) * ρ = ρ) :
    (MatrixMap.conj (1 - (1 : Matrix A A ℂ) ⊗ₖ basisMatrix (cellPerm Y τ)) ρ).trace.re =
      2 * (((1 : Matrix A A ℂ) ⊗ₖ (1 - intervalUniform (F.map τ.toEmbedding))) * ρ).trace.re := by
  set U := (1 : Matrix A A ℂ) ⊗ₖ basisMatrix (cellPerm Y τ)
  set Q := (1 : Matrix A A ℂ) ⊗ₖ intervalUniform (Y := Y) F
  set Q' := (1 : Matrix A A ℂ) ⊗ₖ intervalUniform (Y := Y) (F.map τ.toEmbedding)
  have hρQ : ρ * Q = ρ := by
    have h := congrArg conjTranspose hF
    rwa [conjTranspose_mul, hρ.eq, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_intervalUniform] at h
  have hUU : Uᴴ * U = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      conjTranspose_basisMatrix_mul_self (cellPerm Y τ).injective, one_kronecker_one]
  have hQUQ : Q * U * Q = Q' * Q := by
    simp only [Q, U, Q', ← mul_kronecker_mul, Matrix.one_mul]
    congr 1
    rw [Matrix.mul_assoc, basisMatrix_cellPerm_mul_intervalUniform, ← Matrix.mul_assoc,
      intervalUniform_mul_intervalUniform, intervalUniform_mul_basisMatrix_cellPerm,
      intervalUniform_mul_intervalUniform, Finset.union_comm]
    intro z hz
    rw [Finset.mem_union, not_or] at hz
    exact hτ z hz.1 hz.2
  have htr : (U * ρ).trace = (Q' * ρ).trace := by
    calc (U * ρ).trace = (U * Q * ρ * Q).trace := by
          rw [Matrix.mul_assoc U, hF, Matrix.mul_assoc, hρQ]
      _ = (Q * U * Q * ρ).trace := by
          rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = (Q' * ρ).trace := by rw [hQUQ, Matrix.mul_assoc, hF]
  rw [re_trace_conj_one_sub_eq hUU hρ, htr, kronecker_sub, one_kronecker_one, Matrix.sub_mul,
    Matrix.one_mul, trace_sub, Complex.sub_re]
  ring

/-- **The chord of a swap with fresh cells is at most twice the occupancy it moves.** Under the
hypotheses of `re_trace_conj_one_sub_cellPerm_eq` on a positive semidefinite state, the squared
displacement is at most twice the occupancy potential of the cells `τ F`. -/
theorem re_trace_conj_one_sub_cellPerm_le [Nonempty Y] {A : Type*} [Fintype A] [DecidableEq A]
    (τ : Equiv.Perm X) (F : Finset X) (hτ : ∀ z ∉ F, z ∉ F.map τ.toEmbedding → τ z = z)
    {ρ : Matrix (A × (X → Y)) (A × (X → Y)) ℂ} (hρ : ρ.PosSemidef)
    (hF : ((1 : Matrix A A ℂ) ⊗ₖ intervalUniform F) * ρ = ρ) :
    (MatrixMap.conj (1 - (1 : Matrix A A ℂ) ⊗ₖ basisMatrix (cellPerm Y τ)) ρ).trace.re ≤
      2 * (QuantumRuntime.potential (purifiedOccupancy (F.map τ.toEmbedding)) ρ).toReal := by
  rw [re_trace_conj_one_sub_cellPerm_eq τ F hτ hρ.isHermitian hF]
  exact mul_le_mul_of_nonneg_left (re_trace_one_kronecker_one_sub_intervalUniform_le _ hρ)
    zero_le_two

end cellPerm

/-! ## Permuting the cells under the control of a cell

A swap whose start is read from a cell of the register (a label) is the controlled permutation
`∑ y, cellPerm (τ y) |y⟩⟨y|_c` of the cells, where every `τ y` fixes the control cell `c`
(`controlledCellPerm`). It commutes with the occupancy of every other cell that every `τ y`
fixes (`commute_basisMatrix_controlledCellPerm_cellOccupied`). If the control cell is fresh, i.e.
in the uniform state, its chord is the average of the chords of the permutations `τ y`
(`card_mul_re_trace_conj_one_sub_controlledCellPerm`). -/

section controlled

/-- The permutation of tables that moves the cells by the permutation `τ (H c)` selected by the
content of the control cell `c`, which every `τ y` fixes: `|H⟩ ↦ |cellPerm (τ (H c)) H⟩`. Its
matrix is `∑ y, cellPerm (τ y) |y⟩⟨y|_c` (`basisMatrix_controlledCellPerm_eq_sum`). -/
def controlledCellPerm (c : X) (τ : Y → Equiv.Perm X) (hτ : ∀ y, τ y c = c) :
    Equiv.Perm (X → Y) where
  toFun H := cellPerm Y (τ (H c)) H
  invFun H := (cellPerm Y (τ (H c))).symm H
  left_inv H := by
    have h : cellPerm Y (τ (H c)) H c = H c := by
      rw [cellPerm_apply, (τ (H c)).symm_apply_eq.mpr (hτ _).symm]
    simp only [h, Equiv.symm_apply_apply]
  right_inv H := by
    have h : (cellPerm Y (τ (H c))).symm H c = H c := by rw [cellPerm_symm_apply, hτ]
    simp only [h, Equiv.apply_symm_apply]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The controlled permutation moves the cells by the permutation selected by the control. -/
@[simp]
theorem controlledCellPerm_apply (c : X) (τ : Y → Equiv.Perm X) (hτ : ∀ y, τ y c = c)
    (H : X → Y) : controlledCellPerm c τ hτ H = cellPerm Y (τ (H c)) H :=
  rfl

/-- The diagonal projector `|y⟩⟨y|_c` onto the tables whose cell `c` holds `y`. -/
noncomputable def cellValueProj (c : X) (y : Y) : Matrix (X → Y) (X → Y) ℂ :=
  diagonal fun H => if H c = y then 1 else 0

omit [DecidableEq X] in
/-- The projectors onto the values of one cell add up to the identity. -/
theorem sum_cellValueProj (c : X) : ∑ y, cellValueProj (Y := Y) c y = 1 := by
  ext H H'
  rw [Matrix.sum_apply]
  by_cases h : H = H'
  · subst h
    simp [cellValueProj]
  · simp [cellValueProj, diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- The matrix of the controlled permutation: on the tables whose control cell holds `y` it is
`cellPerm (τ y)`. -/
theorem basisMatrix_controlledCellPerm_eq_sum (c : X) (τ : Y → Equiv.Perm X)
    (hτ : ∀ y, τ y c = c) :
    basisMatrix (controlledCellPerm c τ hτ) =
      ∑ y, basisMatrix (cellPerm Y (τ y)) * cellValueProj c y := by
  ext H' H
  rw [Matrix.sum_apply, Finset.sum_eq_single (H c)]
  · by_cases h : H' = cellPerm Y (τ (H c)) H <;> simp [cellValueProj, h]
  · intro y _ hy
    simp [cellValueProj, Ne.symm hy]
  · simp

/-- **The controlled permutation and the occupancy of a fixed cell.** The controlled permutation
commutes with the occupancy of every cell `x` other than the control cell that every `τ y`
fixes. -/
theorem commute_basisMatrix_controlledCellPerm_cellOccupied (c : X) (τ : Y → Equiv.Perm X)
    (hτ : ∀ y, τ y c = c) {x : X} (hx : x ≠ c) (hτx : ∀ y, τ y x = x) :
    Commute (basisMatrix (controlledCellPerm c τ hτ)) (cellOccupied Y x) := by
  rw [basisMatrix_controlledCellPerm_eq_sum]
  refine Commute.sum_left _ _ _ fun y _ =>
    (commute_basisMatrix_cellPerm_cellOccupied (hτx y)).mul_left ?_
  exact commute_diagonal_cellOccupied fun H y' => by
    rw [Function.update_of_ne hx.symm]

/-- **The controlled permutation through a layout.** A permutation `π` of a register `D` that the
layout `ι : D ≃ (X → Y) × G` reads as the controlled permutation beside the identity on `G`
commutes with the occupancy, read through `ι`, of every cell `x` other than the control cell that
every `τ y` fixes. -/
theorem commute_basisMatrix_layoutCellOccupied_of_controlled {G D : Type*} [Fintype G]
    [DecidableEq G] [Fintype D] [DecidableEq D] (ι : D ≃ (X → Y) × G) (c : X)
    (τ : Y → Equiv.Perm X) (hτ : ∀ y, τ y c = c) {π : Equiv.Perm D}
    (hπ : ∀ d, ι (π d) = (controlledCellPerm c τ hτ (ι d).1, (ι d).2)) {x : X} (hx : x ≠ c)
    (hτx : ∀ y, τ y x = x) :
    Commute (basisMatrix π) (layoutCellOccupied G ι x) :=
  commute_basisMatrix_layoutCellOccupied G ι hπ
    (commute_basisMatrix_controlledCellPerm_cellOccupied c τ hτ hx hτx)

/-- The projector onto the uniform state on one cell is the one-cell operator `|u⟩⟨u|`. -/
theorem intervalUniform_singleton (c : X) :
    intervalUniform (Y := Y) {c} = piKron (Pi.mulSingle c (uniformProj Y)) := by
  rw [intervalUniform]
  congr 1
  funext x
  by_cases h : x = c
  · subst h
    simp
  · simp [h]

omit [Fintype Y] in
/-- The projector `|y⟩⟨y|_c` is the one-cell operator `|y⟩⟨y|` on the cell `c`. -/
theorem cellValueProj_eq_piKron (c : X) (y : Y) :
    cellValueProj c y =
      piKron (Pi.mulSingle c (diagonal fun z : Y => if z = y then (1 : ℂ) else 0)) := by
  ext H H'
  rw [piKron_apply]
  by_cases h : H = H'
  · subst h
    rw [Finset.prod_eq_single c (fun j _ hj => by simp [Pi.mulSingle_eq_of_ne hj]) (by simp)]
    simp [cellValueProj]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [cellValueProj, diagonal_apply_ne _ h]
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    by_cases hjc : j = c
    · subst hjc
      simp [diagonal_apply_ne _ hj]
    · simp [Pi.mulSingle_eq_of_ne hjc, Matrix.one_apply_ne hj]

/-- Behind the projector onto the uniform state on the cell `c`, the value `y` of `c` has weight
`1 / |Y|`: `Π_c |y⟩⟨y|_c Π_c = |Y|⁻¹ Π_c`. -/
theorem intervalUniform_mul_cellValueProj_mul_intervalUniform (c : X) (y : Y) :
    intervalUniform {c} * cellValueProj c y * intervalUniform {c} =
      (Fintype.card Y : ℂ)⁻¹ • intervalUniform (Y := Y) {c} := by
  rw [intervalUniform_singleton, cellValueProj_eq_piKron, piKron_mulSingle_mul,
    piKron_mulSingle_mul, ← piKron_mulSingle_smul]
  congr 2
  ext a b
  rw [Matrix.mul_apply]
  simp [mul_diagonal]

/-- A permutation of the cells that fixes the cell `c` commutes with every operator acting on the
cell `c` alone. -/
theorem basisMatrix_cellPerm_mul_piKron_mulSingle {τ : Equiv.Perm X} {c : X} (hτ : τ c = c)
    (B : Matrix Y Y ℂ) :
    basisMatrix (cellPerm Y τ) * piKron (Pi.mulSingle c B) =
      piKron (Pi.mulSingle c B) * basisMatrix (cellPerm Y τ) := by
  rw [basisMatrix_cellPerm_mul_piKron]
  congr 2
  funext z
  by_cases hz : z = c
  · subst hz
    rw [τ.symm_apply_eq.mpr hτ.symm]
  · have h : τ.symm z ≠ c := fun h => hz ((τ.symm_apply_eq.mp h).trans hτ)
    rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne hz]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- Behind a projector `Q` that fixes `ρ` on both sides and commutes with `U`, an operator `P`
with `Q P Q = a Q` scales the trace of `U P ρ` by `a`. -/
private theorem trace_mul_mul_eq_mul {n : Type*} [Fintype n] [DecidableEq n]
    {Q U P ρ : Matrix n n ℂ} (a : ℂ) (hQρ : Q * ρ = ρ) (hρQ : ρ * Q = ρ) (hQU : Q * U = U * Q)
    (hQPQ : Q * P * Q = a • Q) : (U * P * ρ).trace = a * (U * ρ).trace := by
  calc (U * P * ρ).trace = (U * P * Q * ρ * Q).trace := by
        rw [Matrix.mul_assoc (U * P * Q), hρQ, Matrix.mul_assoc (U * P), hQρ]
    _ = (Q * (U * P * Q * ρ)).trace := Matrix.trace_mul_comm _ _
    _ = (U * (Q * P * Q) * ρ).trace := by simp only [← Matrix.mul_assoc, hQU]
    _ = a * (U * ρ).trace := by
        rw [hQPQ, Matrix.mul_smul, Matrix.smul_mul, trace_smul, Matrix.mul_assoc, hQρ,
          smul_eq_mul]

/-- **The trace of a controlled permutation on a fresh control.** If the control cell `c` of a
Hermitian state `ρ` is fresh (`(1 ⊗ Π_c) ρ = ρ`), the trace of `U ρ` for the controlled
permutation `U` is the average over the control values `y` of the traces of
`(1 ⊗ cellPerm (τ y)) ρ`. -/
theorem card_mul_trace_controlledCellPerm_mul [Nonempty Y] {A : Type*} [Fintype A]
    [DecidableEq A] (c : X) (τ : Y → Equiv.Perm X) (hτ : ∀ y, τ y c = c)
    {ρ : Matrix (A × (X → Y)) (A × (X → Y)) ℂ} (hρ : ρ.IsHermitian)
    (hc : ((1 : Matrix A A ℂ) ⊗ₖ intervalUniform {c}) * ρ = ρ) :
    (Fintype.card Y : ℂ) *
        (((1 : Matrix A A ℂ) ⊗ₖ basisMatrix (controlledCellPerm c τ hτ)) * ρ).trace =
      ∑ y, (((1 : Matrix A A ℂ) ⊗ₖ basisMatrix (cellPerm Y (τ y))) * ρ).trace := by
  have hN : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hρQ : ρ * ((1 : Matrix A A ℂ) ⊗ₖ intervalUniform {c}) = ρ := by
    have h := congrArg conjTranspose hc
    rwa [conjTranspose_mul, hρ.eq, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_intervalUniform] at h
  rw [basisMatrix_controlledCellPerm_eq_sum, one_kronecker_sum, Finset.sum_mul, trace_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hQU : ((1 : Matrix A A ℂ) ⊗ₖ intervalUniform {c}) *
      ((1 : Matrix A A ℂ) ⊗ₖ basisMatrix (cellPerm Y (τ y))) =
        ((1 : Matrix A A ℂ) ⊗ₖ basisMatrix (cellPerm Y (τ y))) *
          ((1 : Matrix A A ℂ) ⊗ₖ intervalUniform {c}) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, intervalUniform_singleton,
      basisMatrix_cellPerm_mul_piKron_mulSingle (hτ y)]
  have hQPQ : ((1 : Matrix A A ℂ) ⊗ₖ intervalUniform {c}) *
      ((1 : Matrix A A ℂ) ⊗ₖ cellValueProj c y) * ((1 : Matrix A A ℂ) ⊗ₖ intervalUniform {c}) =
        (Fintype.card Y : ℂ)⁻¹ • ((1 : Matrix A A ℂ) ⊗ₖ intervalUniform {c}) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      intervalUniform_mul_cellValueProj_mul_intervalUniform, kronecker_smul]
  rw [show (1 : Matrix A A ℂ) ⊗ₖ (basisMatrix (cellPerm Y (τ y)) * cellValueProj c y) =
      ((1 : Matrix A A ℂ) ⊗ₖ basisMatrix (cellPerm Y (τ y))) *
        ((1 : Matrix A A ℂ) ⊗ₖ cellValueProj c y) by rw [← mul_kronecker_mul, Matrix.one_mul],
    trace_mul_mul_eq_mul _ hc hρQ hQU hQPQ, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]

/-- **The chord of a controlled permutation on a fresh control.** If the control cell `c` of a
Hermitian state `ρ` is fresh, `|Y|` times the squared displacement `tr ((1 - U) ρ (1 - U)ᴴ)` of
the controlled permutation `U` is the sum over the control values `y` of the squared
displacements of `1 ⊗ cellPerm (τ y)`: the chord of the controlled swap is the average chord. -/
theorem card_mul_re_trace_conj_one_sub_controlledCellPerm [Nonempty Y] {A : Type*} [Fintype A]
    [DecidableEq A] (c : X) (τ : Y → Equiv.Perm X) (hτ : ∀ y, τ y c = c)
    {ρ : Matrix (A × (X → Y)) (A × (X → Y)) ℂ} (hρ : ρ.IsHermitian)
    (hc : ((1 : Matrix A A ℂ) ⊗ₖ intervalUniform {c}) * ρ = ρ) :
    (Fintype.card Y : ℝ) * (MatrixMap.conj
        (1 - (1 : Matrix A A ℂ) ⊗ₖ basisMatrix (controlledCellPerm c τ hτ)) ρ).trace.re =
      ∑ y, (MatrixMap.conj
        (1 - (1 : Matrix A A ℂ) ⊗ₖ basisMatrix (cellPerm Y (τ y))) ρ).trace.re := by
  have hU (f : Equiv.Perm (X → Y)) : ((1 : Matrix A A ℂ) ⊗ₖ basisMatrix f)ᴴ *
      ((1 : Matrix A A ℂ) ⊗ₖ basisMatrix f) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      conjTranspose_basisMatrix_mul_self f.injective, one_kronecker_one]
  have hre : (Fintype.card Y : ℝ) *
      (((1 : Matrix A A ℂ) ⊗ₖ basisMatrix (controlledCellPerm c τ hτ)) * ρ).trace.re =
        ∑ y, (((1 : Matrix A A ℂ) ⊗ₖ basisMatrix (cellPerm Y (τ y))) * ρ).trace.re := by
    have h := congrArg Complex.re (card_mul_trace_controlledCellPerm_mul c τ hτ hρ hc)
    simpa [Complex.re_sum] using h
  rw [re_trace_conj_one_sub_eq (hU _) hρ,
    Finset.sum_congr rfl fun y _ => re_trace_conj_one_sub_eq (hU (cellPerm Y (τ y))) hρ,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    ← hre]
  ring

end controlled

/-! ## Swapping the intervals of an embedded slice

The table of the game has more cells than a slice: the cells of the slice of a message are the
image of an embedding `e : X ↪ C` of the starts into the cells `C` of the whole register (table
and banks). The swap at the start `r` exchanges the cells `e (r + L)` with fresh cells; summed
over all starts, every cell of the slice is moved `L.card` times, so the chords add up to at most
`2 · L.card` times the occupancy potential of the slice, `purifiedOccupancy (univ.map e)`. This
is the occupancy that `SliceOccupancy.potential_retire` amortizes. -/

section slice

open QuantumRuntime

variable [AddCommGroup X] [Nonempty Y] {C : Type} [Fintype C] [DecidableEq C]

/-- **Every cell of a slice lies in `L.card` translates.** Summed over all starts `r`, the
occupancy potentials of the moved cells `e (r + L)` are `L.card` times the occupancy potential of
the slice. -/
theorem sum_potential_purifiedOccupancy_map_translate {A : Type*} [Fintype A] (e : X ↪ C)
    (L : Finset X) {ρ : Matrix (A × (C → Y)) (A × (C → Y)) ℂ} (hρ : ρ.PosSemidef) :
    ∑ r, potential (purifiedOccupancy ((translate L r).map e)) ρ =
      L.card * potential (purifiedOccupancy (Finset.univ.map e)) ρ := by
  simp only [potential_purifiedOccupancy_eq_sum _ hρ, Finset.sum_map, translate,
    Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine ((Equiv.subLeft x).sum_comp fun i => if i ∈ L then
    potential (cellOccupied Y (e x)) ρ else 0).trans ?_
  simp [Finset.sum_ite_mem, nsmul_eq_mul]

/-- **Swap chord of a slice.** Let `e : X ↪ C` embed a slice into the cells of a register, and
for every start `r` let the permutation `τ r` of the cells move the fresh cells `F r` (cells in
the uniform state, `(1 ⊗ Π_{F r}) ρ = ρ`) onto cells of the translate `e (r + L)`, moving no
other cell than those of `F r` and `τ r (F r)`. Then the squared displacements of the swaps,
summed over all starts, are at most `2 · L.card` times the occupancy potential of the slice. -/
theorem sum_re_trace_conj_one_sub_cellPerm_le {A : Type*} [Fintype A] [DecidableEq A]
    (e : X ↪ C) (L : Finset X) (τ : X → Equiv.Perm C) (F : X → Finset C)
    (hτ : ∀ r, ∀ z ∉ F r, z ∉ (F r).map (τ r).toEmbedding → τ r z = z)
    (hmove : ∀ r, (F r).map (τ r).toEmbedding ⊆ (translate L r).map e)
    {ρ : Matrix (A × (C → Y)) (A × (C → Y)) ℂ} (hρ : ρ.PosSemidef)
    (hF : ∀ r, ((1 : Matrix A A ℂ) ⊗ₖ intervalUniform (F r)) * ρ = ρ) :
    ∑ r, (MatrixMap.conj (1 - (1 : Matrix A A ℂ) ⊗ₖ basisMatrix (cellPerm Y (τ r))) ρ).trace.re ≤
      2 * L.card * (potential (purifiedOccupancy (Finset.univ.map e)) ρ).toReal := by
  calc _ ≤ ∑ r, 2 * (potential (purifiedOccupancy ((translate L r).map e)) ρ).toReal :=
        Finset.sum_le_sum fun r _ => (re_trace_conj_one_sub_cellPerm_le _ _ (hτ r) hρ (hF r)).trans
          (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (potential_ne_top _ _)
            (potential_purifiedOccupancy_mono (hmove r) hρ)) zero_le_two)
    _ = 2 * (∑ r, potential (purifiedOccupancy ((translate L r).map e)) ρ).toReal := by
        rw [← Finset.mul_sum, ENNReal.toReal_sum fun r _ => potential_ne_top _ _]
    _ = _ := by
        rw [sum_potential_purifiedOccupancy_map_translate e L hρ, ENNReal.toReal_mul,
          ENNReal.toReal_natCast, mul_assoc]

/-- **Swap chord of a slice under a fresh control.** Let the start of the swap be read from the
control cell `c` of the register, in the uniform state (`(1 ⊗ Π_c) ρ = ρ`): on the control value
`y` the swap is `τ (start y)`, where `start` is balanced (each start is read from
`|Y| / |X|` control values). Let every `τ r` fix `c` and move fresh cells `F r` onto cells of the
translate `e (r + L)` of the slice, as in `sum_re_trace_conj_one_sub_cellPerm_le`. Then the
squared displacement of the controlled swap is at most `2 · L.card / |X|` times the occupancy
potential of the slice. -/
theorem re_trace_conj_one_sub_controlledCellPerm_le {A : Type*} [Fintype A] [DecidableEq A]
    (e : X ↪ C) (L : Finset X) (c : C) (start : Y → X)
    (hstart : ∀ r, Fintype.card X * (Finset.univ.filter fun y => start y = r).card =
      Fintype.card Y)
    (τ : X → Equiv.Perm C) (F : X → Finset C) (hτc : ∀ r, τ r c = c)
    (hτ : ∀ r, ∀ z ∉ F r, z ∉ (F r).map (τ r).toEmbedding → τ r z = z)
    (hmove : ∀ r, (F r).map (τ r).toEmbedding ⊆ (translate L r).map e)
    {ρ : Matrix (A × (C → Y)) (A × (C → Y)) ℂ} (hρ : ρ.PosSemidef)
    (hF : ∀ r, ((1 : Matrix A A ℂ) ⊗ₖ intervalUniform (F r)) * ρ = ρ)
    (hc : ((1 : Matrix A A ℂ) ⊗ₖ intervalUniform {c}) * ρ = ρ) :
    (MatrixMap.conj (1 - (1 : Matrix A A ℂ) ⊗ₖ basisMatrix
        (controlledCellPerm c (fun y => τ (start y)) fun y => hτc (start y))) ρ).trace.re ≤
      2 * L.card / Fintype.card X *
        (potential (purifiedOccupancy (Finset.univ.map e)) ρ).toReal := by
  let ch : X → ℝ := fun r =>
    (MatrixMap.conj (1 - (1 : Matrix A A ℂ) ⊗ₖ basisMatrix (cellPerm Y (τ r))) ρ).trace.re
  have h1 : (Fintype.card Y : ℝ) * (MatrixMap.conj (1 - (1 : Matrix A A ℂ) ⊗ₖ basisMatrix
      (controlledCellPerm c (fun y => τ (start y)) fun y => hτc (start y))) ρ).trace.re =
        ∑ y, ch (start y) :=
    card_mul_re_trace_conj_one_sub_controlledCellPerm c _ _ hρ.isHermitian hc
  have h2 : (Fintype.card X : ℝ) * ∑ y, ch (start y) = Fintype.card Y * ∑ r, ch r := by
    rw [← Finset.sum_fiberwise Finset.univ start fun y => ch (start y), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2], Finset.sum_const,
      nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, hstart r]
  have h3 : ∑ r, ch r ≤ 2 * L.card * (potential (purifiedOccupancy (Finset.univ.map e)) ρ).toReal :=
    sum_re_trace_conj_one_sub_cellPerm_le e L τ F hτ hmove hρ hF
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hX]
  refine le_of_mul_le_mul_left ?_ hY
  calc _ = (Fintype.card X : ℝ) * ∑ y, ch (start y) := by rw [← h1]; ring
    _ = Fintype.card Y * ∑ r, ch r := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hY.le

/-- **Swap chord of a slice under a fresh control, beside further registers.** The form of
`re_trace_conj_one_sub_controlledCellPerm_le` for a register `(C → Y) × G` with the occupancy
counted by `tableOccupancy`: the further register `G` (e.g. a seed) is neither read nor moved by
the swap. -/
theorem re_trace_conj_one_sub_controlledCellPerm_kronecker_one_le {A G : Type*} [Fintype A]
    [DecidableEq A] [Fintype G] [DecidableEq G] (e : X ↪ C) (L : Finset X) (c : C)
    (start : Y → X)
    (hstart : ∀ r, Fintype.card X * (Finset.univ.filter fun y => start y = r).card =
      Fintype.card Y)
    (τ : X → Equiv.Perm C) (F : X → Finset C) (hτc : ∀ r, τ r c = c)
    (hτ : ∀ r, ∀ z ∉ F r, z ∉ (F r).map (τ r).toEmbedding → τ r z = z)
    (hmove : ∀ r, (F r).map (τ r).toEmbedding ⊆ (translate L r).map e)
    {ρ : Matrix (A × ((C → Y) × G)) (A × ((C → Y) × G)) ℂ} (hρ : ρ.PosSemidef)
    (hF : ∀ r, ((1 : Matrix A A ℂ) ⊗ₖ (intervalUniform (F r) ⊗ₖ (1 : Matrix G G ℂ))) * ρ = ρ)
    (hc : ((1 : Matrix A A ℂ) ⊗ₖ (intervalUniform {c} ⊗ₖ (1 : Matrix G G ℂ))) * ρ = ρ) :
    (MatrixMap.conj (1 - (1 : Matrix A A ℂ) ⊗ₖ
        (basisMatrix (controlledCellPerm c (fun y => τ (start y)) fun y => hτc (start y)) ⊗ₖ
          (1 : Matrix G G ℂ))) ρ).trace.re ≤
      2 * L.card / Fintype.card X *
        (potential (tableOccupancy G (Finset.univ.map e)) ρ).toReal := by
  have hfresh (T : Finset C)
      (h : ((1 : Matrix A A ℂ) ⊗ₖ (intervalUniform T ⊗ₖ (1 : Matrix G G ℂ))) * ρ = ρ) :
      ((1 : Matrix (A × G) (A × G) ℂ) ⊗ₖ intervalUniform T) *
          ρ.submatrix (spectatorEquiv G A (C → Y)) (spectatorEquiv G A (C → Y)) =
        ρ.submatrix (spectatorEquiv G A (C → Y)) (spectatorEquiv G A (C → Y)) := by
    rw [← submatrix_spectatorEquiv_one_kronecker_kronecker_one, submatrix_mul_equiv, h]
  have h := re_trace_conj_one_sub_controlledCellPerm_le e L c start hstart τ F hτc hτ hmove
    ((posSemidef_submatrix_equiv (spectatorEquiv G A (C → Y))).mpr hρ) (fun r => hfresh _ (hF r))
    (hfresh _ hc)
  have hsub (N : Matrix (A × ((C → Y) × G)) (A × ((C → Y) × G)) ℂ) :
      1 - N.submatrix (spectatorEquiv G A (C → Y)) (spectatorEquiv G A (C → Y)) =
        (1 - N).submatrix (spectatorEquiv G A (C → Y)) (spectatorEquiv G A (C → Y)) := by
    rw [show (1 - N).submatrix (spectatorEquiv G A (C → Y)) (spectatorEquiv G A (C → Y)) =
      (1 : Matrix _ _ ℂ).submatrix (spectatorEquiv G A (C → Y)) (spectatorEquiv G A (C → Y)) -
        N.submatrix (spectatorEquiv G A (C → Y)) (spectatorEquiv G A (C → Y)) from rfl,
      submatrix_one_equiv]
  rw [← submatrix_spectatorEquiv_one_kronecker_kronecker_one, hsub, ← submatrix_conj,
    trace_submatrix_equiv, ← potential_tableOccupancy_eq] at h
  exact h

/-- **Swap chord of a slice under a fresh control, through a layout.** Let the register `D` hold
the cells `C → Y` and a further register `G` through the layout `ι`, and let the permutation `π`
of `D` be read by `ι` as the controlled swap of `re_trace_conj_one_sub_controlledCellPerm_le`
beside the identity on `G`: its start is read from the control cell `c`, balanced over the
starts, and every `τ r` fixes `c` and moves the fresh cells `F r` onto cells of the translate
`e (r + L)` of the slice. If the cells `F r` and the control cell are fresh in `ρ` (read through
`ι`), the squared displacement of `π` is at most `2 · L.card / |X|` times the occupancy potential
of the slice through `ι`. -/
theorem re_trace_conj_one_sub_basisMatrix_layout_le {A G D : Type*} [Fintype A] [DecidableEq A]
    [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D] (ι : D ≃ (C → Y) × G) (e : X ↪ C)
    (L : Finset X) (c : C) (start : Y → X)
    (hstart : ∀ r, Fintype.card X * (Finset.univ.filter fun y => start y = r).card =
      Fintype.card Y)
    (τ : X → Equiv.Perm C) (F : X → Finset C) (hτc : ∀ r, τ r c = c)
    (hτ : ∀ r, ∀ z ∉ F r, z ∉ (F r).map (τ r).toEmbedding → τ r z = z)
    (hmove : ∀ r, (F r).map (τ r).toEmbedding ⊆ (translate L r).map e) (π : Equiv.Perm D)
    (hπ : ∀ d, ι (π d) =
      (controlledCellPerm c (fun y => τ (start y)) (fun y => hτc (start y)) (ι d).1, (ι d).2))
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (hF : ∀ r, ((1 : Matrix A A ℂ) ⊗ₖ
      (intervalUniform (F r) ⊗ₖ (1 : Matrix G G ℂ)).submatrix ι ι) * ρ = ρ)
    (hc : ((1 : Matrix A A ℂ) ⊗ₖ
      (intervalUniform {c} ⊗ₖ (1 : Matrix G G ℂ)).submatrix ι ι) * ρ = ρ) :
    (MatrixMap.conj (1 - (1 : Matrix A A ℂ) ⊗ₖ basisMatrix π) ρ).trace.re ≤
      2 * L.card / Fintype.card X *
        (potential (layoutOccupancy G ι (Finset.univ.map e)) ρ).toReal := by
  set ε := (Equiv.refl A).prodCongr ι
  have hrel (M : Matrix ((C → Y) × G) ((C → Y) × G) ℂ) :
      ((1 : Matrix A A ℂ) ⊗ₖ M.submatrix ι ι).submatrix ε.symm ε.symm =
        (1 : Matrix A A ℂ) ⊗ₖ M := by
    rw [one_kronecker_submatrix, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  have hfresh (T : Finset C)
      (h : ((1 : Matrix A A ℂ) ⊗ₖ (intervalUniform T ⊗ₖ (1 : Matrix G G ℂ)).submatrix ι ι) *
        ρ = ρ) :
      ((1 : Matrix A A ℂ) ⊗ₖ (intervalUniform T ⊗ₖ (1 : Matrix G G ℂ))) *
          ρ.submatrix ε.symm ε.symm = ρ.submatrix ε.symm ε.symm := by
    rw [← hrel, submatrix_mul_equiv, h]
  have h := re_trace_conj_one_sub_controlledCellPerm_kronecker_one_le e L c start hstart τ F hτc
    hτ hmove ((posSemidef_submatrix_equiv ε.symm).mpr hρ) (fun r => hfresh _ (hF r))
    (hfresh _ hc)
  set U := controlledCellPerm c (fun y => τ (start y)) fun y => hτc (start y)
  have hU : basisMatrix π = (basisMatrix U ⊗ₖ (1 : Matrix G G ℂ)).submatrix ι ι := by
    rw [basisMatrix_kronecker_one]
    exact basisMatrix_eq_submatrix ι (f := U.prodCongr (Equiv.refl G)) hπ
  have hsub : (1 - (1 : Matrix A A ℂ) ⊗ₖ basisMatrix π).submatrix ε.symm ε.symm =
      1 - (1 : Matrix A A ℂ) ⊗ₖ (basisMatrix U ⊗ₖ (1 : Matrix G G ℂ)) := by
    rw [show (1 - (1 : Matrix A A ℂ) ⊗ₖ basisMatrix π).submatrix ε.symm ε.symm =
        (1 : Matrix (A × D) (A × D) ℂ).submatrix ε.symm ε.symm -
          ((1 : Matrix A A ℂ) ⊗ₖ basisMatrix π).submatrix ε.symm ε.symm from rfl,
      submatrix_one_equiv, hU, hrel]
  rw [potential_layoutOccupancy, ← trace_submatrix_equiv _ ε.symm, submatrix_conj, hsub]
  exact h

end slice

/-! ## Amortizing the exchanges -/

/-- **Cauchy–Schwarz over the slots.** If the change `ΔP j` at slot `j` is at most
`√(c · occ j)` for nonnegative occupancies of total at most `q`, the total change is at most
`√(s · c · q)`. -/
theorem abs_sum_le_sqrt_of_chord {s : ℕ} (q c : ℝ) (hc : 0 ≤ c) (ΔP occ : Fin s → ℝ)
    (hocc0 : ∀ j, 0 ≤ occ j) (hocc : ∑ j, occ j ≤ q)
    (hchord : ∀ j, |ΔP j| ≤ Real.sqrt (c * occ j)) :
    |∑ j, ΔP j| ≤ Real.sqrt (s * c * q) := by
  have hsum : (∑ j, Real.sqrt (c * occ j)) ^ 2 ≤ s * ∑ j, c * occ j := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
      fun j => Real.sqrt (c * occ j)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    refine h.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (mul_nonneg hc (hocc0 j))
  have hq : s * ∑ j, c * occ j ≤ s * c * q := by
    rw [← Finset.mul_sum, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hocc (mul_nonneg (Nat.cast_nonneg s) hc)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hchord j).trans ?_)
  exact Real.le_sqrt_of_sq_le (hsum.trans hq)

/-- **Amortized exchange.** The exchanges of `s` slots telescope from `P_A` to `P_B`. If the
change at slot `j` is at most the chord `√(2 · Lw · occ j / card X)` of its exchange, with
nonnegative slice occupancies `occ j` of total at most `q`, then
`|P_A - P_B| ≤ √(2 · s · q · Lw / card X)`. No per-slot bound on the occupancies is assumed. -/
theorem exchange_amortized_le {X : Type*} [Fintype X] (s q Lw : ℕ) (P_A P_B : ℝ)
    (ΔP occ : Fin s → ℝ) (hocc0 : ∀ j, 0 ≤ occ j) (hocc : ∑ j, occ j ≤ q)
    (hchord : ∀ j, |ΔP j| ≤ Real.sqrt (2 * Lw * occ j / Fintype.card X))
    (htel : P_A - P_B = ∑ j, ΔP j) :
    |P_A - P_B| ≤ Real.sqrt (2 * s * q * Lw / Fintype.card X) := by
  have hc : (0 : ℝ) ≤ 2 * Lw / Fintype.card X := by positivity
  have h := abs_sum_le_sqrt_of_chord q (2 * Lw / Fintype.card X) hc ΔP occ hocc0 hocc
    fun j => (hchord j).trans_eq (by rw [mul_div_right_comm])
  rw [htel]
  refine h.trans_eq ?_
  congr 1
  ring

end Exchange
