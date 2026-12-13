/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import QuantumFoundations.MatrixMap.Pinching
public import VCVio.Quantum.Comp.HistoryHybrid
public import VCVio.Quantum.Comp.HistorySimulation
public import VCVio.Quantum.Oracle.Compressed.Equivalence

/-!
# Sampled tables: a classically used table register is a classical average

A history run (`Quantum.QuantumRuntime.runWithRuntimeHistory`) keeps a private register `D`. When
the steps use `D` only as a computational-basis control, the weight of every leaf depends on the
initial operator of `D` only through its diagonal, and is the average of the leaf weights from
the basis states of `D`, weighted by that diagonal. This is the bridge from a purified table (a
uniform superposition of tables) to a classically sampled table, and from a sampled table to its
fixed-table runs.

Two hypotheses give the bridge.

* `Quantum.QuantumRuntime.ClassicalControl s`: every branch of every step commutes with the
  dephasing channel `Quantum.dephase D` of the register, framed by the port register. Then the
  whole run commutes with dephasing (`Quantum.QuantumRuntime.intertwines_runWithRuntimeHistory`),
  so a leaf weight from `ρ ⊗ τ` equals the leaf weight from `ρ ⊗ dephase τ`
  (`Quantum.QuantumRuntime.trace_branch_runWithRuntimeHistory_dephase`), which is the
  `τ t t`-weighted sum of the leaf weights from the basis states `|t⟩⟨t|`
  (`Quantum.QuantumRuntime.trace_branch_runWithRuntimeHistory_eq_sum_basis`). Steps with one
  Kraus operator per outcome that maps each basis block of the register into one block, injectively,
  are classically controlled (`Quantum.QuantumRuntime.classicalControl_of_conj`); the purified
  random oracle is an instance (`Quantum.QuantumRuntime.classicalControl_purifiedRuntime`).
* Fixed-table runs: a family of steps `fixed t` over the trivial register such that reading the
  register at `t` (`Quantum.readAt D t`, the Kraus map of the row `⟨t|`) intertwines the steps
  `s` with `fixed t`. Then a leaf weight from `ρ ⊗ τ` is the `τ t t`-weighted sum of the leaf
  weights of the runs against `fixed t` from `ρ`
  (`Quantum.QuantumRuntime.trace_branch_runWithRuntimeHistory_eq_sum_fixed`). For the purified
  random oracle the fixed-table steps are the oracle unitaries
  (`Quantum.QuantumRuntime.readAt_intertwines_purifiedRuntime`), and the statement specializes to
  `Quantum.trace_jointPost_purifiedRuntime`.

The register's initial substate enters a history run only through the input operator `ρ ⊗ τ`:
`Quantum.QuantumRuntime.runWithRuntimeHistory` does not read its substate argument
(`Quantum.QuantumRuntime.runWithRuntimeHistory_init_congr`). The statements below pass the same
substate in both places.

## Main definitions

* `Quantum.dephase K`: the dephasing channel `Matrix.pinch id` of a register `K`.
* `Quantum.readAt K t`: reading the register `K` at the basis element `t`.
* `Quantum.diagState μ`: the classical mixture `∑ t, μ t |t⟩⟨t|`, and `Quantum.uniformDiagState K`.
* `Quantum.QuantumRuntime.ClassicalControl s`.

## Main statements

* `Quantum.QuantumRuntime.trace_runWithRuntimeHistory_sampled`: a run from a sampled table is the
  average of the runs from its basis tables.
* `Quantum.QuantumRuntime.purified_eq_diag`: for classically controlled steps, the uniform
  superposition over the functions `X → Y` and the uniform mixture of the functions give every
  leaf the same weight; `trace_branch_runWithRuntimeHistory_purified_eq_sum_basis` writes it as
  the average over the basis tables.
* `Quantum.QuantumRuntime.trace_branch_runWithRuntimeHistory_eq_sum_fixed`: a run is the
  diagonal-weighted sum of its fixed-table runs.
* `Quantum.QuantumRuntime.eventMass_sampled`, `Quantum.QuantumRuntime.eventMass_eq_sum_basis` and
  `Quantum.QuantumRuntime.eventMass_eq_sum_fixed`: the same averages for the mass of an event of
  the leaves, in `ℝ≥0∞`. The basis form needs only `ClassicalControl`, so it also covers steps that
  permute the register (classical updates by an injective map); the fixed-table form needs steps
  that only read the register.
-/

@[expose] public section

open Matrix
open scoped Kronecker ENNReal ComplexOrder

namespace Quantum

/-! ## Dephasing and reading a register -/

section registerMaps

variable (K : Type*) [DecidableEq K]

/-- The dephasing channel of a register `K`: it keeps the diagonal entries of an operator in the
computational basis and sets the off-diagonal entries to zero. It is the pinching
`Matrix.pinch id` by the identity labelling. -/
def dephase : MatrixMap K K where
  toFun := Matrix.pinch id
  map_add' M N := by
    ext a b
    by_cases hab : a = b <;> simp [hab]
  map_smul' c M := by
    ext a b
    by_cases hab : a = b <;> simp [hab]

variable {K}

/-- The entries of a dephased operator. -/
@[simp]
theorem dephase_apply (M : Matrix K K ℂ) (a b : K) :
    dephase K M a b = if a = b then M a b else 0 :=
  rfl

/-- The dephased operator is the sum of the diagonal entries times the basis projectors. -/
theorem dephase_eq_sum [Fintype K] (M : Matrix K K ℂ) :
    dephase K M = ∑ t, M t t • Matrix.single t t 1 := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · by_cases hab : a = b <;> simp [hab]
  · intro t _ hta
    simp [hta]
  · simp

/-- Dephasing preserves the trace. -/
theorem dephase_isTP [Fintype K] : (dephase K).IsTP := fun M => by
  simp [Matrix.trace]

/-- Dephasing leaves a basis projector unchanged. -/
@[simp]
theorem dephase_single (t : K) :
    dephase K (Matrix.single t t 1) = Matrix.single t t 1 := by
  ext a b
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, Matrix.single_apply]
    grind

/-- Dephasing leaves a diagonal operator unchanged. -/
@[simp]
theorem dephase_diagonal (d : K → ℂ) : dephase K (Matrix.diagonal d) = Matrix.diagonal d := by
  ext a b
  by_cases hab : a = b <;> simp [hab]

/-- A left amplification of a trace-preserving map preserves the trace. -/
theorem trace_amplifyLeft_of_isTP {R S : Type*} [Fintype R] [Fintype S] {V : MatrixMap R S}
    (hV : V.IsTP) {B : Type*} [Fintype B] (N : Matrix (B × R) (B × R) ℂ) :
    (V.amplifyLeft B N).trace = N.trace := by
  rw [← MatrixMap.trace_traceRight, ← LinearMap.comp_apply,
    MatrixMap.traceRight_comp_amplifyLeft hV, MatrixMap.trace_traceRight]

variable (K) in
/-- Reading the register `K` at the basis element `t`: the Kraus map of the row `⟨t|`, from
operators on `K` to operators on the trivial register. It sends `M` to its entry `M t t`. -/
noncomputable def readAt [Fintype K] (t : K) : MatrixMap K Unit :=
  MatrixMap.conj (Matrix.single () t 1)

/-- Reading at `t` keeps the diagonal entry at `t`. -/
@[simp]
theorem readAt_apply [Fintype K] (t : K) (M : Matrix K K ℂ) :
    readAt K t M = M t t • (SubState.basis ()).matrix := by
  ext ⟨⟩ ⟨⟩
  simp [readAt, MatrixMap.conj_apply, Matrix.mul_apply, Matrix.single_apply]

/-- Summing the traces of the readings at every basis element recovers the trace. -/
theorem sum_trace_amplifyLeft_readAt [Fintype K] {B : Type*} [Fintype B]
    (N : Matrix (B × K) (B × K) ℂ) :
    ∑ t, ((readAt K t).amplifyLeft B N).trace = N.trace := by
  refine MatrixMap.sum_trace_amplifyLeft_conj (fun t : K => Matrix.single () t (1 : ℂ)) ?_ N
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [Matrix.sum_apply, Matrix.single_apply]
  · simp [Matrix.sum_apply, Matrix.single_apply, hab]

/-- A Kraus operator that sends each basis block `k` of the register into the block `g k`, for an
injective `g`, commutes with dephasing the register: its Kraus map after dephasing is dephasing
after its Kraus map. -/
theorem conj_comp_amplifyLeft_dephase {K P Q : Type*} [Fintype K] [DecidableEq K] [Fintype P]
    [Fintype Q] (M : Matrix (Q × K) (P × K) ℂ) (g : K → K) (hg : Function.Injective g)
    (hM : ∀ q a p k, a ≠ g k → M (q, a) (p, k) = 0) :
    MatrixMap.conj M ∘ₗ (dephase K).amplifyLeft P =
      (dephase K).amplifyLeft Q ∘ₗ MatrixMap.conj M := by
  refine LinearMap.ext fun N => ?_
  ext ⟨q, a⟩ ⟨q', a'⟩
  simp only [LinearMap.comp_apply, MatrixMap.conj_apply, MatrixMap.amplifyLeft_apply,
    dephase_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Finset.sum_mul]
  have hterm (i j : P × K) :
      (M (q, a) i * (if i.2 = j.2 then N (i.1, i.2) (j.1, j.2) else 0)) * star (M (q', a') j) =
        if a = a' then M (q, a) i * N i j * star (M (q', a') j) else 0 := by
    by_cases hi : a = g i.2
    · by_cases hj : a' = g j.2
      · have hiff : a = a' ↔ i.2 = j.2 := by rw [hi, hj, hg.eq_iff]
        by_cases hk : i.2 = j.2
        · rw [ite_eq_left hk, ite_eq_left (hiff.mpr hk)]
        · simp [hk, mt hiff.mp hk]
      · rw [hM q' a' j.1 j.2 hj]
        simp
    · rw [hM q a i.1 i.2 hi]
      simp
  simp_rw [hterm]
  split_ifs <;> simp

end registerMaps

/-! ## Sums of traces -/

/-- The trace after a linear map is linear in the second factor of a product input. -/
theorem trace_apply_kronecker_sum {α β K ι : Type*} [Fintype α] [Fintype β] [Fintype K]
    [Fintype ι] (Φ : MatrixMap (α × K) β) (ρ : Matrix α α ℂ) (c : ι → ℂ)
    (τ : ι → Matrix K K ℂ) :
    (Φ (ρ ⊗ₖ ∑ t, c t • τ t)).trace = ∑ t, c t * (Φ (ρ ⊗ₖ τ t)).trace := by
  have hsum : ρ ⊗ₖ ∑ t, c t • τ t = ∑ t, c t • (ρ ⊗ₖ τ t) := by
    ext x y
    simp [Matrix.sum_apply, Finset.mul_sum, mul_left_comm]
  rw [hsum, map_sum, Matrix.trace_sum]
  simp [Matrix.trace_smul]

/-- The extended real of the real part of `∑ t, c t * g t`, for nonnegative coefficients `c t` and
summands `g t` of nonnegative real part, is the sum of the products of the extended reals. -/
theorem ofReal_re_sum_mul {ι : Type*} [Fintype ι] (c g : ι → ℂ) (hc : ∀ t, 0 ≤ c t)
    (hg : ∀ t, 0 ≤ (g t).re) :
    ENNReal.ofReal (∑ t, c t * g t).re =
      ∑ t, ENNReal.ofReal (c t).re * ENNReal.ofReal (g t).re := by
  have hterm (t : ι) : (c t * g t).re = (c t).re * (g t).re := by
    rw [Complex.mul_re, ← (Complex.nonneg_iff.mp (hc t)).2, zero_mul, sub_zero]
  rw [Complex.re_sum, ENNReal.ofReal_sum_of_nonneg fun t _ => by
    rw [hterm]; exact mul_nonneg (Complex.nonneg_iff.mp (hc t)).1 (hg t)]
  exact Finset.sum_congr rfl fun t _ => by
    rw [hterm, ENNReal.ofReal_mul (Complex.nonneg_iff.mp (hc t)).1]

/-- An event mass whose leaf traces are nonnegative combinations `f b = ∑ t, c t * g t b` of leaf
traces `g t b` with nonnegative real parts is the same combination of the event masses of the
`g t`. -/
theorem tsum_ite_ofReal_re_eq_sum_mul {β ι : Type*} [Fintype ι] (win : β → Bool) (f : β → ℂ)
    (c : ι → ℂ) (g : ι → β → ℂ) (hc : ∀ t, 0 ≤ c t) (hg : ∀ t b, 0 ≤ (g t b).re)
    (hf : ∀ b, f b = ∑ t, c t * g t b) :
    ∑' b, (if win b then ENNReal.ofReal (f b).re else 0) =
      ∑ t, ENNReal.ofReal (c t).re * ∑' b, (if win b then ENNReal.ofReal (g t b).re else 0) := by
  have hleaf (b : β) : ENNReal.ofReal (f b).re =
      ∑ t, ENNReal.ofReal (c t).re * ENNReal.ofReal (g t b).re := by
    rw [hf, ofReal_re_sum_mul _ _ hc fun t => hg t b]
  simp_rw [hleaf, ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun b => ?_
  split_ifs <;> simp

/-! ## Classical mixtures of basis states -/

section diagState

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The classical mixture `∑ t, μ t |t⟩⟨t|` of the basis states of a register, for nonnegative
weights of total at most one. -/
noncomputable def diagState (μ : K → ℝ) (hμ : ∀ t, 0 ≤ μ t) (hμ1 : ∑ t, μ t ≤ 1) :
    SubState K where
  matrix := Matrix.diagonal fun t => (μ t : ℂ)
  posSemidef := Matrix.PosSemidef.diagonal fun t => by
    simpa using Complex.zero_le_real.mpr (hμ t)
  trace_re_le_one := by
    simpa [Matrix.trace, Complex.re_sum] using hμ1

/-- The matrix of a classical mixture is diagonal. -/
@[simp]
theorem matrix_diagState (μ : K → ℝ) (hμ : ∀ t, 0 ≤ μ t) (hμ1 : ∑ t, μ t ≤ 1) :
    (diagState μ hμ hμ1).matrix = Matrix.diagonal fun t => (μ t : ℂ) :=
  rfl

/-- The matrix of a classical mixture is the weighted sum of the basis projectors. -/
theorem matrix_diagState_eq_sum (μ : K → ℝ) (hμ : ∀ t, 0 ≤ μ t) (hμ1 : ∑ t, μ t ≤ 1) :
    (diagState μ hμ hμ1).matrix = ∑ t, (μ t : ℂ) • (SubState.basis t).matrix := by
  rw [matrix_diagState, ← dephase_diagonal, dephase_eq_sum]
  simp

variable (K) in
/-- The uniform mixture of the basis states of a nonempty register. -/
noncomputable def uniformDiagState [Nonempty K] : SubState K :=
  diagState (fun _ => (Fintype.card K : ℝ)⁻¹) (fun _ => by positivity)
    (by simp [Finset.card_univ, Fintype.card_ne_zero])

/-- The matrix of the uniform mixture is the scalar `|K|⁻¹`. -/
theorem matrix_uniformDiagState [Nonempty K] :
    (uniformDiagState K).matrix = Matrix.diagonal fun _ => ((Fintype.card K : ℂ))⁻¹ := by
  simp [uniformDiagState]

/-- Dephasing the uniform superposition over functions gives the uniform mixture of the
functions. -/
theorem dephase_uniformFunctionState (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] :
    dephase (X → Y) (uniformFunctionState X Y).matrix = (uniformDiagState (X → Y)).matrix := by
  rw [matrix_uniformDiagState, matrix_uniformFunctionState]
  ext H H'
  by_cases hH : H = H'
  · subst hH
    simp [MatrixMap.conj_apply, Matrix.mul_apply, star_pow, ← mul_pow, cellAmp_mul_self]
  · simp [hH]

end diagState

/-! ## Classically controlled history runs -/

namespace QuantumRuntime

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A D : QReg}
  (I : L.Interp)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)

/-- A history run does not read the initial substate it is given: the register's initial state
enters only through the input operator. -/
theorem runWithRuntimeHistory_init_congr (σ σ' : SubState D)
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) :
    runWithRuntimeHistory I localHistory queryHistory σ s x h =
      runWithRuntimeHistory I localHistory queryHistory σ' s x h := by
  rw [runWithRuntimeHistory_eq, runWithRuntimeHistory_eq]
  rfl

/-- **Simulation of history runs.** If at every history each port step over `D₂` after `id ⊗ V`
is `id ⊗ V` after the matching step over `D₁`, then the two history runs of every program
intertwine through `id ⊗ V`, with `id ⊗ V` on the register of each leaf. -/
theorem intertwines_runWithRuntimeHistory {D₁ D₂ : QReg} (V : MatrixMap D₁ D₂)
    (σ₁ : SubState D₁) (σ₂ : SubState D₂)
    {s₁ : ∀ (_ : H) i, SubInstrument (spec.In i × D₁) (spec.Out i × D₁) (spec.Result i)}
    {s₂ : ∀ (_ : H) i, SubInstrument (spec.In i × D₂) (spec.Out i × D₂) (spec.Result i)}
    (hs : ∀ h i r, (s₂ h i).branch r ∘ₗ V.amplifyLeft (spec.In i) =
      V.amplifyLeft (spec.Out i) ∘ₗ (s₁ h i).branch r)
    (x : QuantumComp L spec Z A) (h : H) :
    DSubInstrument.Intertwines (V.amplifyLeft A) (fun b : H × (Σ u, Z u) => V.amplifyLeft b.2.1)
      (runWithRuntimeHistory I localHistory queryHistory σ₁ s₁ x h)
      (runWithRuntimeHistory I localHistory queryHistory σ₂ s₂ x h) := by
  rw [runWithRuntimeHistory_eq, runWithRuntimeHistory_eq]
  exact QuantumComp.intertwines_runWithHistory localHistory queryHistory V
    (fun o _ => DSubInstrument.Intertwines.frame_amplifyLeft (I o) V)
    (fun i E e h => intertwines_queryStep (R₁ := QuantumRuntime.mk D₁ σ₁ (s₁ h))
      (R₂ := QuantumRuntime.mk D₂ σ₂ (s₂ h)) (fun r => hs h i r) E e) x h

/-- Steps that use the table register only as a computational-basis control: every branch of
every step commutes with the dephasing of the register, framed by the port register. Controlled
reads of the register and classical updates by an injective map are of this form. -/
def ClassicalControl
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) : Prop :=
  ∀ h i r, (s h i).branch r ∘ₗ (dephase D).amplifyLeft (spec.In i) =
    (dephase D).amplifyLeft (spec.Out i) ∘ₗ (s h i).branch r

/-- Steps with one Kraus operator per outcome, each sending the basis block `k` of the register
into the block `g k` for an injective `g`, are classically controlled. -/
theorem classicalControl_of_conj
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    (U : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ)
    (hU : ∀ h i r, (s h i).branch r = MatrixMap.conj (U h i r))
    (g : ∀ (_ : H) i, spec.Result i → D → D) (hg : ∀ h i r, Function.Injective (g h i r))
    (hblock : ∀ h i r o a p k, a ≠ g h i r k → U h i r (o, a) (p, k) = 0) :
    ClassicalControl s := fun h i r => by
  rw [hU]
  exact conj_comp_amplifyLeft_dephase _ _ (hg h i r) (hblock h i r)

/-- The purified random oracle reads its function register only as a control, so its steps are
classically controlled at every history. -/
theorem classicalControl_purifiedRuntime (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] :
    ClassicalControl (H := H) fun _ i => (purifiedRuntime X Y).step i :=
  classicalControl_of_conj (fun _ _ _ => tableOracle (id : (X → Y) → X → Y))
    (fun _ _ _ => SubInstrument.branch_ofIsometry_apply _
      (conjTranspose_tableOracle_mul_self (id : (X → Y) → X → Y)) _)
    (fun _ _ _ => id) (fun _ _ _ => Function.injective_id) fun _ _ _ o a p k hak => by
      change tableOracle (id : (X → Y) → X → Y) (o, a) (p, k) = 0
      rw [tableOracle_apply, ite_eq_right_iff]
      intro hp
      exact (hak (congrArg Prod.snd hp)).elim

/-- Reading the function register of the purified random oracle at `H` intertwines its step with
the step of the oracle unitary of `H`: the fixed-table runs of the purified runtime are the runs
against `Quantum.additiveOracleRuntime H`. -/
theorem readAt_intertwines_purifiedRuntime {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (F : X → Y) (i : Unit) (r : Unit) :
    ((additiveOracleRuntime F).step i).branch r ∘ₗ (readAt (X → Y) F).amplifyLeft (X × Y) =
      (readAt (X → Y) F).amplifyLeft (X × Y) ∘ₗ ((purifiedRuntime X Y).step i).branch r := by
  have hread : readAt (X → Y) F = MatrixMap.conj (evalRow F) := by
    rw [readAt]
    congr 1
    ext ⟨⟩ G
    simp [evalRow, Matrix.single_apply, eq_comm]
  rw [hread]
  change (MatrixMap.conj (oracleUnitary F)).amplify Unit ∘ₗ
      (MatrixMap.conj (evalRow F)).amplifyLeft (X × Y) =
    (MatrixMap.conj (evalRow F)).amplifyLeft (X × Y) ∘ₗ
      MatrixMap.conj (tableOracle (id : (X → Y) → X → Y))
  rw [MatrixMap.amplify_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
    ← MatrixMap.conj_mul, oracleUnitary_kronecker_one_mul_one_kronecker_evalRow]

variable {I localHistory queryHistory}

/-- For classically controlled steps, the weight of every leaf from `ρ ⊗ τ` equals its weight from
`ρ ⊗ dephase τ`: only the diagonal of the register's initial operator matters. -/
theorem trace_branch_runWithRuntimeHistory_dephase
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    (hs : ClassicalControl s) (σ : SubState D) (x : QuantumComp L spec Z A) (h : H)
    (b : H × (Σ u, Z u)) (ρ : Matrix A A ℂ) (τ : Matrix D D ℂ) :
    ((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b (ρ ⊗ₖ τ)).trace =
      ((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b
        (ρ ⊗ₖ dephase D τ)).trace := by
  have key := LinearMap.congr_fun
    (intertwines_runWithRuntimeHistory I localHistory queryHistory (dephase D) σ σ hs x h b)
    (ρ ⊗ₖ τ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_kronecker] at key
  rw [key, trace_amplifyLeft_of_isTP dephase_isTP]

/-- For classically controlled steps, the weight of every leaf from `ρ ⊗ τ` is the sum over the
basis elements `t` of `τ t t` times its weight from `ρ ⊗ |t⟩⟨t|`. -/
theorem trace_branch_runWithRuntimeHistory_eq_sum_basis
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    (hs : ClassicalControl s) (σ : SubState D) (x : QuantumComp L spec Z A) (h : H)
    (b : H × (Σ u, Z u)) (ρ : Matrix A A ℂ) (τ : Matrix D D ℂ) :
    ((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b (ρ ⊗ₖ τ)).trace =
      ∑ t, τ t t * ((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b
        (ρ ⊗ₖ (SubState.basis t).matrix)).trace := by
  rw [trace_branch_runWithRuntimeHistory_dephase hs, dephase_eq_sum, trace_apply_kronecker_sum]
  rfl

/-- A history run from a classical mixture `∑ t, μ t |t⟩⟨t|` of tables: the weight of every leaf
is the `μ`-weighted sum of its weights from the basis tables. No hypothesis on the steps is
needed. -/
theorem trace_branch_runWithRuntimeHistory_sampled
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (μ : D → ℝ) (hμ : ∀ t, 0 ≤ μ t) (hμ1 : ∑ t, μ t ≤ 1) (x : QuantumComp L spec Z A) (h : H)
    (b : H × (Σ u, Z u)) (ρ : Matrix A A ℂ) :
    ((runWithRuntimeHistory I localHistory queryHistory (diagState μ hμ hμ1) s x h).branch b
        (ρ ⊗ₖ (diagState μ hμ hμ1).matrix)).trace =
      ∑ t, (μ t : ℂ) * ((runWithRuntimeHistory I localHistory queryHistory (SubState.basis t) s
        x h).branch b (ρ ⊗ₖ (SubState.basis t).matrix)).trace := by
  rw [matrix_diagState_eq_sum, trace_apply_kronecker_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [runWithRuntimeHistory_init_congr I localHistory queryHistory (diagState μ hμ hμ1)
    (SubState.basis t)]

/-- **A sampled table is an average of fixed tables.** For a history run whose table register
starts in the classical mixture `∑ t, μ t |t⟩⟨t|`, the weight of every leaf is the `μ`-weighted
average of its weights from the basis tables `|t⟩⟨t|`. -/
theorem trace_runWithRuntimeHistory_sampled
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (μ : D → ℝ) (hμ : ∀ t, 0 ≤ μ t) (hμ1 : ∑ t, μ t ≤ 1) (x : QuantumComp L spec Z A) (h : H)
    (b : H × (Σ u, Z u)) (ρ : Matrix A A ℂ) :
    (((runWithRuntimeHistory I localHistory queryHistory (diagState μ hμ hμ1) s x h).branch b
        (ρ ⊗ₖ (diagState μ hμ hμ1).matrix)).trace).re =
      ∑ t, μ t * (((runWithRuntimeHistory I localHistory queryHistory (SubState.basis t) s
        x h).branch b (ρ ⊗ₖ (SubState.basis t).matrix)).trace).re := by
  rw [trace_branch_runWithRuntimeHistory_sampled, Complex.re_sum]
  simp only [Complex.re_ofReal_mul]

/-- **The purified table is the sampled table.** For classically controlled steps, a history run
whose table register `X → Y` starts in the uniform superposition over all functions gives every
leaf the same weight as the run whose register starts in the uniform mixture of the functions. -/
theorem purified_eq_diag {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y]
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × QReg.of (X → Y)) (spec.Out i × QReg.of (X → Y))
      (spec.Result i)}
    (hs : ClassicalControl s) (x : QuantumComp L spec Z A) (h : H) (b : H × (Σ u, Z u))
    (ρ : Matrix A A ℂ) :
    ((runWithRuntimeHistory I localHistory queryHistory (uniformFunctionState X Y) s x h).branch b
        (ρ ⊗ₖ (uniformFunctionState X Y).matrix)).trace =
      ((runWithRuntimeHistory I localHistory queryHistory (uniformDiagState (X → Y)) s x h).branch
        b (ρ ⊗ₖ (uniformDiagState (X → Y)).matrix)).trace := by
  rw [trace_branch_runWithRuntimeHistory_dephase hs, dephase_uniformFunctionState,
    runWithRuntimeHistory_init_congr (D := QReg.of (X → Y)) I localHistory queryHistory
      (uniformFunctionState X Y) (uniformDiagState (X → Y))]

/-- For classically controlled steps, a history run whose table register `X → Y` starts in the
uniform superposition over all functions gives every leaf the average, over all functions `t`,
of its weights from the basis tables `|t⟩⟨t|`. -/
theorem trace_branch_runWithRuntimeHistory_purified_eq_sum_basis {X Y : Type} [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × QReg.of (X → Y)) (spec.Out i × QReg.of (X → Y))
      (spec.Result i)}
    (hs : ClassicalControl s) (x : QuantumComp L spec Z A) (h : H) (b : H × (Σ u, Z u))
    (ρ : Matrix A A ℂ) :
    ((runWithRuntimeHistory I localHistory queryHistory (uniformFunctionState X Y) s x h).branch b
        (ρ ⊗ₖ (uniformFunctionState X Y).matrix)).trace =
      ∑ t : X → Y, ((Fintype.card (X → Y) : ℂ))⁻¹ *
        ((runWithRuntimeHistory I localHistory queryHistory (SubState.basis t) s x h).branch b
          (ρ ⊗ₖ (SubState.basis t).matrix)).trace := by
  rw [purified_eq_diag hs, uniformDiagState, trace_branch_runWithRuntimeHistory_sampled]
  push_cast
  rfl

/-- **Fixed-table runs.** Let reading the register at each basis element `t` intertwine the steps
`s` with steps `fixed t` over the trivial register. Then the weight of every leaf from `ρ ⊗ τ` is
the sum over `t` of `τ t t` times the weight of that leaf in the run against `fixed t` from `ρ`.
For the purified random oracle this is `Quantum.trace_jointPost_purifiedRuntime`. -/
theorem trace_branch_runWithRuntimeHistory_eq_sum_fixed
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (fixed : D → ∀ (_ : H) i,
      SubInstrument (spec.In i × QReg.of Unit) (spec.Out i × QReg.of Unit) (spec.Result i))
    (hfixed : ∀ t h i r, (fixed t h i).branch r ∘ₗ (readAt D t).amplifyLeft (spec.In i) =
      (readAt D t).amplifyLeft (spec.Out i) ∘ₗ (s h i).branch r)
    (σ : SubState D) (x : QuantumComp L spec Z A) (h : H) (b : H × (Σ u, Z u))
    (ρ : Matrix A A ℂ) (τ : Matrix D D ℂ) :
    ((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b (ρ ⊗ₖ τ)).trace =
      ∑ t, τ t t * ((runWithRuntimeHistory I localHistory queryHistory (SubState.basis ())
        (fixed t) x h).branch b (ρ ⊗ₖ (SubState.basis ()).matrix)).trace := by
  rw [← sum_trace_amplifyLeft_readAt]
  refine Finset.sum_congr rfl fun t _ => ?_
  have key := LinearMap.congr_fun (intertwines_runWithRuntimeHistory (D₂ := QReg.of Unit) I
    localHistory queryHistory (readAt D t) σ (SubState.basis ()) (hfixed t) x h b) (ρ ⊗ₖ τ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_kronecker, readAt_apply,
    Matrix.kronecker_smul, map_smul] at key
  rw [← key, Matrix.trace_smul, smul_eq_mul]

/-! ## Event masses -/

/-- The mass of an event of the leaves of a history run from a classical mixture of tables is the
`μ`-weighted sum of its masses from the basis tables. -/
theorem eventMass_sampled (win : H × (Σ u, Z u) → Bool)
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (μ : D → ℝ) (hμ : ∀ t, 0 ≤ μ t) (hμ1 : ∑ t, μ t ≤ 1) (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    ∑' b, (if win b then ENNReal.ofReal ((runWithRuntimeHistory I localHistory queryHistory
        (diagState μ hμ hμ1) s x h).branch b (ρ ⊗ₖ (diagState μ hμ hμ1).matrix)).trace.re
        else 0) =
      ∑ t, ENNReal.ofReal (μ t) * ∑' b, (if win b then ENNReal.ofReal
        ((runWithRuntimeHistory I localHistory queryHistory (SubState.basis t) s x h).branch b
          (ρ ⊗ₖ (SubState.basis t).matrix)).trace.re else 0) := by
  simpa only [Complex.ofReal_re] using tsum_ite_ofReal_re_eq_sum_mul win _ (fun t => (μ t : ℂ))
    _ (fun t => Complex.zero_le_real.mpr (hμ t))
    (fun t b => ((runWithRuntimeHistory I localHistory queryHistory (SubState.basis t) s x
      h).posSemidef_branch_apply b (hρ.kronecker (SubState.basis t).posSemidef)).trace_re_nonneg)
    fun b => trace_branch_runWithRuntimeHistory_sampled s μ hμ hμ1 x h b ρ

/-- **Event masses of classically controlled runs.** For classically controlled steps, the mass of
an event of the leaves of a history run from `ρ ⊗ σ` is the sum over the basis elements `t` of the
diagonal entry `σ t t` times its mass in the run from the basis table, `ρ ⊗ |t⟩⟨t|`. The steps may
update the register by injective maps, so the run from `|t⟩⟨t|` need not keep the table `t`. -/
theorem eventMass_eq_sum_basis (win : H × (Σ u, Z u) → Bool)
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (hs : ClassicalControl s) (σ : SubState D) (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    ∑' b, (if win b then ENNReal.ofReal ((runWithRuntimeHistory I localHistory queryHistory σ s
        x h).branch b (ρ ⊗ₖ σ.matrix)).trace.re else 0) =
      ∑ t, ENNReal.ofReal (σ.matrix t t).re * ∑' b, (if win b then ENNReal.ofReal
        ((runWithRuntimeHistory I localHistory queryHistory (SubState.basis t) s x h).branch b
          (ρ ⊗ₖ (SubState.basis t).matrix)).trace.re else 0) :=
  tsum_ite_ofReal_re_eq_sum_mul win _ (fun t => σ.matrix t t) _
    (fun _ => σ.posSemidef.diag_nonneg)
    (fun t b => ((runWithRuntimeHistory I localHistory queryHistory (SubState.basis t) s x
      h).posSemidef_branch_apply b (hρ.kronecker (SubState.basis t).posSemidef)).trace_re_nonneg)
    fun b => by
      rw [trace_branch_runWithRuntimeHistory_eq_sum_basis hs]
      exact Finset.sum_congr rfl fun t _ => by
        rw [runWithRuntimeHistory_init_congr I localHistory queryHistory σ (SubState.basis t)]

/-- **Event masses of fixed-table runs.** The mass of an event of the leaves of a history run from
`ρ ⊗ σ`, under the hypotheses of `trace_branch_runWithRuntimeHistory_eq_sum_fixed`, is the sum
over the basis elements `t` of the diagonal entry `σ t t` times its mass in the run against
`fixed t` from `ρ`. -/
theorem eventMass_eq_sum_fixed (win : H × (Σ u, Z u) → Bool)
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (fixed : D → ∀ (_ : H) i,
      SubInstrument (spec.In i × QReg.of Unit) (spec.Out i × QReg.of Unit) (spec.Result i))
    (hfixed : ∀ t h i r, (fixed t h i).branch r ∘ₗ (readAt D t).amplifyLeft (spec.In i) =
      (readAt D t).amplifyLeft (spec.Out i) ∘ₗ (s h i).branch r)
    (σ : SubState D) (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix A A ℂ}
    (hρ : ρ.PosSemidef) :
    ∑' b, (if win b then ENNReal.ofReal ((runWithRuntimeHistory I localHistory queryHistory σ s
        x h).branch b (ρ ⊗ₖ σ.matrix)).trace.re else 0) =
      ∑ t, ENNReal.ofReal (σ.matrix t t).re * ∑' b, (if win b then ENNReal.ofReal
        ((runWithRuntimeHistory I localHistory queryHistory (SubState.basis ()) (fixed t) x
          h).branch b (ρ ⊗ₖ (SubState.basis ()).matrix)).trace.re else 0) :=
  tsum_ite_ofReal_re_eq_sum_mul win _ (fun t => σ.matrix t t) _
    (fun _ => σ.posSemidef.diag_nonneg)
    (fun t b => ((runWithRuntimeHistory I localHistory queryHistory (SubState.basis ()) (fixed t)
      x h).posSemidef_branch_apply b (hρ.kronecker (SubState.basis ()).posSemidef)).trace_re_nonneg)
    fun b => trace_branch_runWithRuntimeHistory_eq_sum_fixed s fixed hfixed σ x h b ρ σ.matrix

end QuantumRuntime

end Quantum
