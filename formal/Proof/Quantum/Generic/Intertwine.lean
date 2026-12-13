/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.Combinators
public import VCVio.Quantum.Comp.HistoryHybrid

/-!
# Intertwining of rank prefixes

The rank-prefix instrument `Quantum.QuantumComp.rankPrefix` stops a run with classical history
immediately before the selected call of a given rank. This file transports simulations of
runtimes to these prefixes and uses them for registers that the runtime never touches.

* `Quantum.QuantumComp.rankPrefix_intertwines`: if a map `id ⊗ V` on the runtime register
  intertwines every local step and every call, it intertwines the prefix at every rank, with
  `id ⊗ V` on the register of each arrival.
* `Quantum.QuantumRuntime.rankPrefix_simulation`: the same statement for runtimes indexed by the
  history, from an intertwining of their steps alone.
* `Quantum.QuantumRuntime.rankPrefix_conj`: the case of a Kraus operator `V`, typically an
  isometry `J` embedding one register into another.
* `Quantum.QuantumRuntime.branch_intertwines_comp`: step intertwinings compose, so a map such as
  `tensorRight D M ∘ conj K` is assembled from its factors.
* `Quantum.QuantumRuntime.rankPrefix_addRegister`: a register `G` adjoined by
  `Quantum.QuantumRuntime.addRegister` stays in product with the rest. A prefix run from
  `ρ ⊗ M` reaches each arrival in the state `ρ' ⊗ M`, where `ρ'` is the arrival state of the run
  without `G`. `Quantum.QuantumRuntime.rankPrefix_addRegister_branch_apply` states the general
  operator identity: on any input, entangled with `G` or not, the prefix with `G` adjoined is the
  prefix without `G`, framed by `G`.
* `Quantum.QuantumRuntime.rankKrausWeight_intertwines_le`: if `id ⊗ V` intertwines the steps of
  a source run with those of a target run, and a Kraus difference has weight at most `δ · tr ρ`
  on every call input `(id ⊗ V) ρ` of the target, then its rank weight from `(id ⊗ V) ρ` is at
  most `δ` times the mass of the rank prefix of the source run from `ρ`
  (`Quantum.QuantumRuntime.rankMass`). `rankKrausWeight_tensorRight_le` and
  `rankKrausWeight_product_le` are the cases `V = tensorRight D M` and `M = σ_G`.
* `Quantum.QuantumRuntime.rankMass_intertwines_le`, `rankMass_intertwines_eq`: a trace
  nonincreasing (preserving) intertwining map does not increase (preserves) the rank mass; with
  their Kraus forms `rankMass_conj_le` (`Vᴴ V ≤ 1`) and `rankMass_conj_isometry` (`Vᴴ V = 1`).
* `Quantum.QuantumRuntime.rankMass_le_trace`: the rank mass is at most the trace of the input.
* `Quantum.QuantumRuntime.rankKrausWeight_congr_of_live`: two families of runtimes that agree on
  the calls leading to live histories give the same rank weight of a Kraus difference that
  vanishes at the other histories. A hybrid that runs a reference step below a rank threshold
  recorded in the history is thereby replaced by the reference family itself.

`Quantum.MatrixMap.tensorRight D M` is the map `ρ ↦ ρ ⊗ₖ M` from operators on `D` to operators on
`D × G`, and `(tensorRight D M).amplifyLeft A` is the same map on `A × D`, with the result
reassociated to `A × (D × G)` (`Quantum.MatrixMap.amplifyLeft_tensorRight_apply`). On a product
`ρ ⊗ σ` it gives `ρ ⊗ (σ ⊗ M)` (`Quantum.MatrixMap.amplifyLeft_tensorRight_kronecker`), so the
initial state `ρ ⊗ (σ ⊗ σ_G)` of a run against `σ.prod σ_G` is the image of `ρ ⊗ σ`.
-/

@[expose] public section

open Matrix
open scoped ENNReal ComplexOrder Kronecker

namespace Quantum

universe u v u₁ v₁ w z

/-! ## Adjoining a fixed operator on the right -/

namespace MatrixMap

variable (D : Type*) {G : Type*}

/-- The map `ρ ↦ ρ ⊗ₖ M`, which adjoins the fixed operator `M` on a new right factor `G`. -/
noncomputable def tensorRight (M : Matrix G G ℂ) : MatrixMap D (D × G) where
  toFun ρ := ρ ⊗ₖ M
  map_add' ρ τ := Matrix.add_kronecker ρ τ M
  map_smul' c ρ := by simp [Matrix.smul_kronecker]

variable {D}

/-- `tensorRight D M` sends `ρ` to `ρ ⊗ₖ M`. -/
@[simp]
theorem tensorRight_apply (M : Matrix G G ℂ) (ρ : Matrix D D ℂ) :
    tensorRight D M ρ = ρ ⊗ₖ M :=
  rfl

/-- The left amplification of `tensorRight D M` by `A` is the product `ρ ⊗ₖ M`, reassociated from
`(A × D) × G` to `A × (D × G)`. -/
theorem amplifyLeft_tensorRight_apply {A : Type*} (M : Matrix G G ℂ)
    (ρ : Matrix (A × D) (A × D) ℂ) :
    (tensorRight D M).amplifyLeft A ρ =
      (ρ ⊗ₖ M).submatrix (Equiv.prodAssoc A D G).symm (Equiv.prodAssoc A D G).symm := by
  ext ⟨a, d, g⟩ ⟨a', d', g'⟩
  rfl

/-- A map `Φ` from `B × D` to `C × D`, framed by `G` after reassociation, sends `ρ ⊗ M` to
`Φ ρ ⊗ M`. -/
theorem amplify_assoc_amplifyLeft_tensorRight {B C : Type*} (Φ : MatrixMap (B × D) (C × D))
    (M : Matrix G G ℂ) (ρ : Matrix (B × D) (B × D) ℂ) :
    (Φ.amplify G (((tensorRight D M).amplifyLeft B ρ).submatrix (Equiv.prodAssoc B D G)
        (Equiv.prodAssoc B D G))).submatrix (Equiv.prodAssoc C D G).symm
        (Equiv.prodAssoc C D G).symm =
      (tensorRight D M).amplifyLeft C (Φ ρ) := by
  rw [amplifyLeft_tensorRight_apply, amplifyLeft_tensorRight_apply, Matrix.submatrix_submatrix,
    Equiv.symm_comp_self, Matrix.submatrix_id_id, amplify_kronecker]

/-- On a product `ρ ⊗ τ`, the left amplification of `tensorRight D M` adjoins `M` to the right
factor: the result is `ρ ⊗ (τ ⊗ M)`. -/
theorem amplifyLeft_tensorRight_kronecker {A : Type*} (M : Matrix G G ℂ) (ρ : Matrix A A ℂ)
    (τ : Matrix D D ℂ) : (tensorRight D M).amplifyLeft A (ρ ⊗ₖ τ) = ρ ⊗ₖ (τ ⊗ₖ M) := by
  rw [amplifyLeft_kronecker, tensorRight_apply]

/-- The trace of a left amplification is the sum, over the left factor, of the traces of the map
on the diagonal blocks. -/
theorem trace_amplifyLeft_apply {A R S : Type*} [Fintype A] [Fintype S] (V : MatrixMap R S)
    (ρ : Matrix (A × R) (A × R) ℂ) :
    (V.amplifyLeft A ρ).trace = ∑ a, (V (ρ.submatrix (a, ·) (a, ·))).trace := by
  simp [Matrix.trace, Fintype.sum_prod_type]

/-- The trace of an operator on `A × R` is the sum of the traces of its diagonal blocks over
`A`. -/
private theorem trace_eq_sum_trace_submatrix_left {A R : Type*} [Fintype A] [Fintype R]
    (ρ : Matrix (A × R) (A × R) ℂ) : ρ.trace = ∑ a, (ρ.submatrix (a, ·) (a, ·)).trace := by
  simp [Matrix.trace, Fintype.sum_prod_type]

/-- Left amplification preserves trace preservation. -/
protected theorem IsTP.amplifyLeft {A R S : Type*} [Fintype A] [Fintype R] [Fintype S]
    {V : MatrixMap R S} (hV : V.IsTP) : (V.amplifyLeft A).IsTP := fun ρ ↦ by
  rw [trace_amplifyLeft_apply, trace_eq_sum_trace_submatrix_left]
  exact Finset.sum_congr rfl fun a _ ↦ hV _

/-- Left amplification preserves trace nonincrease. -/
protected theorem IsTNI.amplifyLeft {A R S : Type*} [Fintype A] [Fintype R] [Fintype S]
    {V : MatrixMap R S} (hV : V.IsTNI) : (V.amplifyLeft A).IsTNI := fun ρ hρ ↦ by
  rw [trace_amplifyLeft_apply, trace_eq_sum_trace_submatrix_left, Complex.re_sum, Complex.re_sum]
  exact Finset.sum_le_sum fun a _ ↦ hV _ (hρ.submatrix _)

end MatrixMap

/-! ## Failing instruments -/

namespace DSubInstrument

variable {X X' : Type*} [Fintype X] [Fintype X'] {ι : Type*} {B B' : ι → Type*}
  [∀ i, Fintype (B i)] [∀ i, Fintype (B' i)]

/-- The failing instrument intertwines with itself through any maps. -/
theorem Intertwines.fail (L₁ : MatrixMap X X') (L₂ : ∀ i, MatrixMap (B i) (B' i)) :
    Intertwines L₁ L₂ (DSubInstrument.fail : DSubInstrument X ι B) DSubInstrument.fail :=
  fun i ↦ by rw [branch_fail, branch_fail, Pi.zero_apply, Pi.zero_apply, LinearMap.zero_comp,
    LinearMap.comp_zero]

end DSubInstrument

/-! ## Rank prefixes under a simulation -/

namespace QuantumComp

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {D D' : QReg}
  (select : spec.Port → Bool)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)

/-- **Rank-prefix simulation.** If `id ⊗ V` intertwines every local step and every call of two
interpretations on the runtime registers `D` and `D'`, then it intertwines their rank prefixes at
every rank: on every arrival `a`, the prefix on `D'` after `id_A ⊗ V` is `id_{a.input} ⊗ V` after
the prefix on `D`. -/
theorem rankPrefix_intertwines (V : MatrixMap D D')
    (localStep : ∀ {B : QReg} (o : L.Op B), H →
      DSubInstrument (B × D) (L.Outcome o) (fun b => L.next o b × D))
    (queryStep : ∀ {B : QReg} (i : spec.Port) (E : QReg), (B ≃ spec.In i × E) → H →
      SubInstrument (B × D) ((spec.Out i × E) × D) (spec.Result i))
    (localStep' : ∀ {B : QReg} (o : L.Op B), H →
      DSubInstrument (B × D') (L.Outcome o) (fun b => L.next o b × D'))
    (queryStep' : ∀ {B : QReg} (i : spec.Port) (E : QReg), (B ≃ spec.In i × E) → H →
      SubInstrument (B × D') ((spec.Out i × E) × D') (spec.Result i))
    (hlocal : ∀ {B : QReg} (o : L.Op B) h,
      DSubInstrument.Intertwines (V.amplifyLeft B) (fun b => V.amplifyLeft (L.next o b))
        (localStep o h) (localStep' o h))
    (hquery : ∀ {B : QReg} (i : spec.Port) (E : QReg) (e : B ≃ spec.In i × E) h,
      DSubInstrument.Intertwines (V.amplifyLeft B)
        (fun _ => V.amplifyLeft (QReg.of (spec.Out i × E))) (queryStep i E e h)
        (queryStep' i E e h))
    {A : QReg} (x : QuantumComp L spec Z A) (h : H) (n : ℕ) :
    DSubInstrument.Intertwines (V.amplifyLeft A)
      (fun a : QueryArrival spec H => V.amplifyLeft a.input)
      (rankPrefix D select localHistory queryHistory localStep queryStep x h n)
      (rankPrefix D' select localHistory queryHistory localStep' queryStep' x h n) := by
  induction x using QuantumComp.inductionOn generalizing h n with
  | pure A y =>
    rw [rankPrefix_pure, rankPrefix_pure]
    exact DSubInstrument.Intertwines.fail _ _
  | primBind A o k ih =>
    rw [rankPrefix_primBind, rankPrefix_primBind]
    exact (hlocal o h).bind fun b => ih b _ n
  | queryBind A i E e k ih =>
    rw [rankPrefix_queryBind, rankPrefix_queryBind]
    cases select i && n == 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hquery i E e h).bind fun r => ih r _ _
    · simp only [↓reduceIte]
      exact DSubInstrument.Intertwines.ret (B := fun a : QueryArrival spec H => a.input × D)
        (B' := fun a : QueryArrival spec H => a.input × D')
        (fun a => V.amplifyLeft a.input) ⟨h, A, i, E, e⟩

end QuantumComp

/-! ## Runtimes indexed by the history -/

namespace QuantumRuntime

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A D D' : QReg}
  (I : L.Interp) (select : spec.Port → Bool)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)

/-- The trace that reaches the selected call of rank `n` in the history run of `x` against the
runtimes `QuantumRuntime.mk D σ (s h)`: the total trace of the arrival states reported by the rank
prefix. The run starts from the joint operator `ρ` on `A × D`, so the value does not depend on the
initial substate `σ`, which a call never reads (`rankMass_congr_init`); `σ` is kept for symmetry
with `QuantumRuntime.rankKrausWeight`. -/
noncomputable def rankMass (σ : SubState D)
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) (n : ℕ) : ℝ≥0∞ :=
  (QuantumComp.rankPrefix D select localHistory queryHistory (fun o _ => (I o).frame D)
    (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h n).branchWeight
    (fun _ M => ENNReal.ofReal M.trace.re) ρ

/-- The rank mass sums the traces of the arrival states at that rank. -/
theorem rankMass_eq_tsum (σ : SubState D)
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) (n : ℕ) :
    rankMass I select localHistory queryHistory σ s x h ρ n =
      ∑' a, ENNReal.ofReal ((QuantumComp.rankPrefix D select localHistory queryHistory
        (fun o _ => (I o).frame D) (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e)
        x h n).branch a ρ).trace.re := by
  rw [rankMass, DSubInstrument.branchWeight_eq_tsum]

/-- The rank mass does not depend on the initial substate of the runtimes. -/
theorem rankMass_congr_init (σ σ' : SubState D)
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) (n : ℕ) :
    rankMass I select localHistory queryHistory σ s x h ρ n =
      rankMass I select localHistory queryHistory σ' s x h ρ n :=
  rfl

/-- **The rank mass is at most the input trace.** The arrival states at one rank are the
branches of a trace-nonincreasing instrument, so their total trace is at most the trace of the
positive semidefinite input. -/
theorem rankMass_le_trace (σ : SubState D)
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (n : ℕ) :
    rankMass I select localHistory queryHistory σ s x h ρ n ≤ ENNReal.ofReal ρ.trace.re := by
  set P := QuantumComp.rankPrefix D select localHistory queryHistory (fun o _ => (I o).frame D)
    (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h n
  rw [rankMass_eq_tsum, ← ENNReal.ofReal_tsum_of_nonneg
    (fun a => P.trace_re_branch_apply_nonneg a hρ) (P.isCPTNIFamily.summable_trace_re_apply hρ)]
  exact ENNReal.ofReal_le_ofReal (P.tsum_trace_re_le hρ)

/-- **Rank-prefix simulation for runtimes.** If `id ⊗ V` intertwines every branch of the steps
`s h` on `D` with the matching branch of the steps `s' h` on `D'`, for every history `h`, then it
intertwines the rank prefixes of every program against the two families of runtimes. The local
instruments act on the program register only, so they commute with `id ⊗ V`. -/
theorem rankPrefix_simulation (σ : SubState D) (σ' : SubState D') (V : MatrixMap D D')
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {s' : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)}
    (hs : ∀ h i r, (s' h i).branch r ∘ₗ V.amplifyLeft (spec.In i) =
      V.amplifyLeft (spec.Out i) ∘ₗ (s h i).branch r)
    (x : QuantumComp L spec Z A) (h : H) (n : ℕ) :
    DSubInstrument.Intertwines (V.amplifyLeft A)
      (fun a : QueryArrival spec H => V.amplifyLeft a.input)
      (QuantumComp.rankPrefix D select localHistory queryHistory (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h n)
      (QuantumComp.rankPrefix D' select localHistory queryHistory (fun o _ => (I o).frame D')
        (fun i E e h => (QuantumRuntime.mk D' σ' (s' h)).queryStep i E e) x h n) :=
  QuantumComp.rankPrefix_intertwines select localHistory queryHistory V _ _ _ _
    (fun o _ => DSubInstrument.Intertwines.frame_amplifyLeft (I o) V)
    (fun i E e h => intertwines_queryStep (R₁ := QuantumRuntime.mk D σ (s h))
      (R₂ := QuantumRuntime.mk D' σ' (s' h)) (V := V) (fun r => hs h i r) E e) x h n

/-- **Rank prefixes under conjugation.** If conjugation by `1 ⊗ V` intertwines every branch of
the steps `s h` on `D` with the matching branch of the steps `s' h` on `D'`, then on every arrival
`a` the rank prefix against `s'` after conjugation by `1_A ⊗ V` is conjugation by
`1_{a.input} ⊗ V` after the rank prefix against `s`. The identity holds for every operator `V`;
a contraction does not increase the rank mass (`rankMass_conj_le`) and an isometry preserves it
(`rankMass_conj_isometry`). -/
theorem rankPrefix_conj (σ : SubState D) (σ' : SubState D') (V : Matrix D' D ℂ)
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {s' : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)}
    (hs : ∀ h i r, (s' h i).branch r ∘ₗ
        MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ V) =
      MatrixMap.conj ((1 : Matrix (spec.Out i) (spec.Out i) ℂ) ⊗ₖ V) ∘ₗ (s h i).branch r)
    (x : QuantumComp L spec Z A) (h : H) (n : ℕ) (a : QueryArrival spec H) :
    (QuantumComp.rankPrefix D' select localHistory queryHistory (fun o _ => (I o).frame D')
        (fun i E e h => (QuantumRuntime.mk D' σ' (s' h)).queryStep i E e) x h n).branch a ∘ₗ
        MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ V) =
      MatrixMap.conj ((1 : Matrix a.input a.input ℂ) ⊗ₖ V) ∘ₗ
        (QuantumComp.rankPrefix D select localHistory queryHistory (fun o _ => (I o).frame D)
          (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h n).branch a := by
  simp_rw [← MatrixMap.amplifyLeft_conj] at hs ⊢
  exact rankPrefix_simulation I select localHistory queryHistory σ σ' (MatrixMap.conj V) hs x h n a

/-- The arrival state of the target prefix from `(id ⊗ V) ρ` is `(id ⊗ V)` of the arrival state of
the source prefix from `ρ`, when `id ⊗ V` intertwines the steps. -/
private theorem rankPrefix_branch_amplifyLeft (σ : SubState D) (σ' : SubState D')
    (V : MatrixMap D D')
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {s' : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)}
    (hs : ∀ h i r, (s' h i).branch r ∘ₗ V.amplifyLeft (spec.In i) =
      V.amplifyLeft (spec.Out i) ∘ₗ (s h i).branch r)
    (x : QuantumComp L spec Z A) (h : H) (n : ℕ) (a : QueryArrival spec H)
    (ρ : Matrix (A × D) (A × D) ℂ) :
    (QuantumComp.rankPrefix D' select localHistory queryHistory (fun o _ => (I o).frame D')
        (fun i E e h => (QuantumRuntime.mk D' σ' (s' h)).queryStep i E e) x h n).branch a
        (V.amplifyLeft A ρ) =
      V.amplifyLeft a.input ((QuantumComp.rankPrefix D select localHistory queryHistory
        (fun o _ => (I o).frame D) (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e)
        x h n).branch a ρ) :=
  LinearMap.congr_fun (rankPrefix_simulation I select localHistory queryHistory σ σ' V hs x h n a)
    ρ

/-- **Rank mass under a trace-nonincreasing simulation.** If `id ⊗ V` intertwines the steps `s h`
on `D` with the steps `s' h` on `D'` and `V` does not increase the trace, the rank mass of
`(id ⊗ V) ρ` against `s'` is at most the rank mass of `ρ` against `s`, for every positive
semidefinite `ρ`. -/
theorem rankMass_intertwines_le (σ : SubState D) (σ' : SubState D') {V : MatrixMap D D'}
    (hV : V.IsTNI)
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {s' : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)}
    (hs : ∀ h i r, (s' h i).branch r ∘ₗ V.amplifyLeft (spec.In i) =
      V.amplifyLeft (spec.Out i) ∘ₗ (s h i).branch r)
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (n : ℕ) :
    rankMass I select localHistory queryHistory σ' s' x h (V.amplifyLeft A ρ) n ≤
      rankMass I select localHistory queryHistory σ s x h ρ n := by
  rw [rankMass_eq_tsum, rankMass_eq_tsum]
  refine tsum_le_tsum fun a => ?_
  rw [rankPrefix_branch_amplifyLeft I select localHistory queryHistory σ σ' V hs]
  exact ENNReal.ofReal_le_ofReal (hV.amplifyLeft _
    ((QuantumComp.rankPrefix D select localHistory queryHistory (fun o _ => (I o).frame D)
      (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h n).posSemidef_branch_apply
      a hρ))

/-- **Rank mass under a trace-preserving simulation.** If `id ⊗ V` intertwines the steps `s h`
on `D` with the steps `s' h` on `D'` and `V` preserves the trace, the rank mass of `(id ⊗ V) ρ`
against `s'` is the rank mass of `ρ` against `s`. -/
theorem rankMass_intertwines_eq (σ : SubState D) (σ' : SubState D') {V : MatrixMap D D'}
    (hV : V.IsTP)
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {s' : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)}
    (hs : ∀ h i r, (s' h i).branch r ∘ₗ V.amplifyLeft (spec.In i) =
      V.amplifyLeft (spec.Out i) ∘ₗ (s h i).branch r)
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) (n : ℕ) :
    rankMass I select localHistory queryHistory σ' s' x h (V.amplifyLeft A ρ) n =
      rankMass I select localHistory queryHistory σ s x h ρ n := by
  rw [rankMass_eq_tsum, rankMass_eq_tsum]
  refine tsum_congr fun a => ?_
  rw [rankPrefix_branch_amplifyLeft I select localHistory queryHistory σ σ' V hs,
    hV.amplifyLeft]

/-- **Rank mass under a contraction.** If conjugation by `1 ⊗ V` intertwines the steps, with
`Vᴴ V ≤ 1` (that is, `1 - Vᴴ V` positive semidefinite), the rank mass of the conjugated input
against `s'` is at most the rank mass of the input against `s`. This covers partial isometries
such as an isometry composed with a projection. -/
theorem rankMass_conj_le (σ : SubState D) (σ' : SubState D') {V : Matrix D' D ℂ}
    (hV : (1 - Vᴴ * V).PosSemidef)
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {s' : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)}
    (hs : ∀ h i r, (s' h i).branch r ∘ₗ
        MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ V) =
      MatrixMap.conj ((1 : Matrix (spec.Out i) (spec.Out i) ℂ) ⊗ₖ V) ∘ₗ (s h i).branch r)
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (n : ℕ) :
    rankMass I select localHistory queryHistory σ' s' x h
        (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ V) ρ) n ≤
      rankMass I select localHistory queryHistory σ s x h ρ n := by
  simp_rw [← MatrixMap.amplifyLeft_conj] at hs ⊢
  exact rankMass_intertwines_le I select localHistory queryHistory σ σ' (MatrixMap.isTNI_conj hV)
    hs x h hρ n

/-- **Rank mass under an isometry.** If conjugation by `1 ⊗ V` intertwines the steps, with
`Vᴴ V = 1`, the rank mass of the conjugated input against `s'` is the rank mass of the input
against `s`. -/
theorem rankMass_conj_isometry (σ : SubState D) (σ' : SubState D') {V : Matrix D' D ℂ}
    (hV : Vᴴ * V = 1)
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {s' : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)}
    (hs : ∀ h i r, (s' h i).branch r ∘ₗ
        MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ V) =
      MatrixMap.conj ((1 : Matrix (spec.Out i) (spec.Out i) ℂ) ⊗ₖ V) ∘ₗ (s h i).branch r)
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) (n : ℕ) :
    rankMass I select localHistory queryHistory σ' s' x h
        (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ V) ρ) n =
      rankMass I select localHistory queryHistory σ s x h ρ n := by
  simp_rw [← MatrixMap.amplifyLeft_conj] at hs ⊢
  exact rankMass_intertwines_eq I select localHistory queryHistory σ σ' (MatrixMap.isTP_conj hV)
    hs x h ρ n

/-- **Composition of step simulations.** If `id ⊗ V` intertwines the steps `s₀` with `s₁` and
`id ⊗ W` intertwines `s₁` with `s₂`, then `id ⊗ (W ∘ V)` intertwines `s₀` with `s₂`. With
`MatrixMap.amplifyLeft_conj`, this builds the intertwining through `tensorRight D M ∘ conj K` from
`addRegister_step_branch_comp_tensorRight` and an intertwining by conjugation. -/
theorem branch_intertwines_comp {D'' : QReg} {V : MatrixMap D D'} {W : MatrixMap D' D''}
    {s₀ : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {s₁ : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)}
    {s₂ : ∀ (_ : H) i, SubInstrument (spec.In i × D'') (spec.Out i × D'') (spec.Result i)}
    (hV : ∀ h i r, (s₁ h i).branch r ∘ₗ V.amplifyLeft (spec.In i) =
      V.amplifyLeft (spec.Out i) ∘ₗ (s₀ h i).branch r)
    (hW : ∀ h i r, (s₂ h i).branch r ∘ₗ W.amplifyLeft (spec.In i) =
      W.amplifyLeft (spec.Out i) ∘ₗ (s₁ h i).branch r)
    (h : H) (i : spec.Port) (r : spec.Result i) :
    (s₂ h i).branch r ∘ₗ MatrixMap.amplifyLeft (W ∘ₗ V) (spec.In i) =
      MatrixMap.amplifyLeft (W ∘ₗ V) (spec.Out i) ∘ₗ (s₀ h i).branch r := by
  rw [MatrixMap.amplifyLeft_comp, MatrixMap.amplifyLeft_comp, ← LinearMap.comp_assoc, hW h i r,
    LinearMap.comp_assoc, hV h i r, LinearMap.comp_assoc]

/-! ## A register that the runtime never touches -/

/-- The input of a call commutes with a map `id ⊗ V` on the runtime register. -/
theorem callInput_comp_amplifyLeft {B J E R S : Type*} [Fintype B] [Fintype J] [Fintype E]
    [DecidableEq B] [DecidableEq J] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype S]
    [DecidableEq S] (ℓ : B ≃ J × E) (V : MatrixMap R S) :
    callInput ℓ S ∘ₗ V.amplifyLeft B = V.amplifyLeft J ∘ₗ callInput ℓ R := by
  rw [callInput, callInput, LinearMap.comp_assoc, intertwines_relabel_queryEquivIn V ℓ (),
    ← LinearMap.comp_assoc, MatrixMap.traceRight_comp_amplify, LinearMap.comp_assoc]

/-- A step of a runtime with an added register `G`, on a product input `ρ ⊗ M`, is the step of the
original runtime on `ρ`, tensored with `M`. -/
theorem addRegister_step_branch_comp_tensorRight (R : QuantumRuntime spec) (G : QReg)
    (σG : SubState G) (M : Matrix G G ℂ) (i : spec.Port) (r : spec.Result i) :
    ((R.addRegister G σG).step i).branch r ∘ₗ
        (MatrixMap.tensorRight R.D M).amplifyLeft (spec.In i) =
      (MatrixMap.tensorRight R.D M).amplifyLeft (spec.Out i) ∘ₗ (R.step i).branch r := by
  refine LinearMap.ext fun ρ => ?_
  change ((R.addRegister G σG).step i).branch r
      ((MatrixMap.tensorRight R.D M).amplifyLeft (spec.In i) ρ) =
    (MatrixMap.tensorRight R.D M).amplifyLeft (spec.Out i) ((R.step i).branch r ρ)
  exact (addRegister_step_branch_apply R G σG i r _).trans
    (MatrixMap.amplify_assoc_amplifyLeft_tensorRight _ M ρ)

/-- **Rank prefixes with an added register.** Adjoin a register `G` to every runtime of the
history run by `QuantumRuntime.addRegister`. For every operator `M` on `G`, the prefix with `G`,
run from `ρ ⊗ M`, reaches each arrival in the state `ρ' ⊗ M`, where `ρ'` is the arrival state of
the prefix without `G` run from `ρ`. With `M` the state `σG` of the added register, the incoming
state at every selected call of every rank is a product with `σG`, whatever the program, its
local instruments and the steps. -/
theorem rankPrefix_addRegister (σ : SubState D) (G : QReg) (σG : SubState G) (M : Matrix G G ℂ)
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) (n : ℕ) :
    DSubInstrument.Intertwines ((MatrixMap.tensorRight D M).amplifyLeft A)
      (fun a : QueryArrival spec H => (MatrixMap.tensorRight D M).amplifyLeft a.input)
      (QuantumComp.rankPrefix D select localHistory queryHistory (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h n)
      (QuantumComp.rankPrefix (QReg.of (D × G)) select localHistory queryHistory
        (fun o _ => (I o).frame (D × G))
        (fun i E e h => ((QuantumRuntime.mk D σ (s h)).addRegister G σG).queryStep i E e)
        x h n) :=
  QuantumComp.rankPrefix_intertwines select localHistory queryHistory
    (D' := QReg.of (D × G)) (MatrixMap.tensorRight D M) _ _ _ _
    (fun o _ => DSubInstrument.Intertwines.frame_amplifyLeft (I o) _)
    (fun i E e h => intertwines_queryStep (R₁ := QuantumRuntime.mk D σ (s h))
      (R₂ := (QuantumRuntime.mk D σ (s h)).addRegister G σG) (V := MatrixMap.tensorRight D M)
      (fun r => addRegister_step_branch_comp_tensorRight _ G σG M i r) E e) x h n

/-- **Rank prefixes with an added register, on any input.** The rank prefix with an added
register `G` is the rank prefix without it, framed by `G`: on every arrival and every operator
`Γ` on `A × (D × G)`, including operators entangled across `G`, its branch is the branch of the
prefix without `G`, amplified by `G` after reassociation. -/
theorem rankPrefix_addRegister_branch_apply (σ : SubState D) (G : QReg) (σG : SubState G)
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) (n : ℕ) (a : QueryArrival spec H)
    (Γ : Matrix (A × (D × G)) (A × (D × G)) ℂ) :
    (QuantumComp.rankPrefix (QReg.of (D × G)) select localHistory queryHistory
        (fun o _ => (I o).frame (D × G))
        (fun i E e h => ((QuantumRuntime.mk D σ (s h)).addRegister G σG).queryStep i E e)
        x h n).branch a Γ =
      (((QuantumComp.rankPrefix D select localHistory queryHistory (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h n).branch a).amplify G
        (Γ.submatrix (Equiv.prodAssoc A D G) (Equiv.prodAssoc A D G))).submatrix
        (Equiv.prodAssoc a.input D G).symm (Equiv.prodAssoc a.input D G).symm := by
  set P := QuantumComp.rankPrefix D select localHistory queryHistory (fun o _ => (I o).frame D)
    (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h n
  let Ψ : MatrixMap (A × (D × G)) (a.input × (D × G)) :=
    (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.prodAssoc a.input D G)
      (Equiv.prodAssoc a.input D G)).toLinearMap ∘ₗ (P.branch a).amplify G ∘ₗ
      (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.prodAssoc A D G).symm
        (Equiv.prodAssoc A D G).symm).toLinearMap
  have hΨ : ((P.branch a).amplify G (Γ.submatrix (Equiv.prodAssoc A D G)
      (Equiv.prodAssoc A D G))).submatrix (Equiv.prodAssoc a.input D G).symm
      (Equiv.prodAssoc a.input D G).symm = Ψ Γ := by
    simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.coe_reindexLinearEquiv,
      Matrix.reindex_apply, Equiv.symm_symm]
  rw [hΨ, MatrixMap.apply_eq_sum_single _ Γ, MatrixMap.apply_eq_sum_single Ψ Γ]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  congr 1
  have hsingle : (Matrix.single y y' 1 : Matrix (A × (D × G)) (A × (D × G)) ℂ) =
      (MatrixMap.tensorRight D (Matrix.single y.2.2 y'.2.2 1)).amplifyLeft A
        (Matrix.single (y.1, y.2.1) (y'.1, y'.2.1) 1) := by
    rw [MatrixMap.amplifyLeft_tensorRight_apply, Matrix.single_kronecker_single, mul_one,
      Matrix.submatrix_single_equiv]
    simp only [Equiv.symm_symm, Equiv.prodAssoc_apply, Prod.mk.eta]
  have step := LinearMap.congr_fun (rankPrefix_addRegister I select localHistory queryHistory σ G
    σG (Matrix.single y.2.2 y'.2.2 1) s x h n a) (Matrix.single (y.1, y.2.1) (y'.1, y'.2.1) 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at step
  rw [hsingle, step]
  simp only [Ψ, P, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.coe_reindexLinearEquiv,
    Matrix.reindex_apply, Equiv.symm_symm, MatrixMap.amplify_assoc_amplifyLeft_tensorRight]

/-- **Rank weight under a simulation.** Let `id ⊗ V` intertwine every branch of the source steps
`s₀ h` on `D` with the matching branch of the target steps `s₀' h` on `D'`. If the Kraus
difference `F` on `D'` has weight at most `δ · tr ρ` on every call input `(id ⊗ V) ρ` with `ρ`
positive semidefinite, then the rank weight of `F` from `(id ⊗ V) ρ` against `s₀'` is at most `δ`
times the rank mass of `ρ` against `s₀`.

The bound `hF` is only required on the image of `id ⊗ V`. When the target run differs from the
source run outside that image, `V` must carry the map into it: for a reference runtime that acts as
the identity off the range of an embedding `J`, the source is the run before embedding and `V`
includes the conjugation by `J`, since the per-call bound fails for the reference run itself on
the complement of the range. -/
theorem rankKrausWeight_intertwines_le (σ : SubState D) (σ' : SubState D') (V : MatrixMap D D')
    {s₀ : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {s₀' : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)}
    (hs : ∀ h i r, (s₀' h i).branch r ∘ₗ V.amplifyLeft (spec.In i) =
      V.amplifyLeft (spec.Out i) ∘ₗ (s₀ h i).branch r)
    (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D') (spec.In i × D') ℂ)
    (δ : ℝ≥0∞)
    (hF : ∀ h i (ρ : Matrix (spec.In i × D) (spec.In i × D) ℂ), ρ.PosSemidef →
      krausWeight (F h) i (V.amplifyLeft (spec.In i) ρ) ≤ δ * ENNReal.ofReal ρ.trace.re)
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (n : ℕ) :
    rankKrausWeight I select localHistory queryHistory σ' (s₀ := s₀') F
        x h (V.amplifyLeft A ρ) n ≤
      δ * rankMass I select localHistory queryHistory σ s₀ x h ρ n := by
  rw [rankKrausWeight_eq, DSubInstrument.branchWeight_eq_tsum, rankMass_eq_tsum,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  set P := QuantumComp.rankPrefix D select localHistory queryHistory (fun o _ => (I o).frame D)
    (fun i E e h => (QuantumRuntime.mk D σ (s₀ h)).queryStep i E e) x h n
  have call := LinearMap.congr_fun (callInput_comp_amplifyLeft a.expose V) (P.branch a ρ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at call
  rw [rankPrefix_branch_amplifyLeft I select localHistory queryHistory σ σ' V hs,
    arrivalKrausWeight_eq, call]
  refine (hF _ _ _ (posSemidef_callInput _ (P.posSemidef_branch_apply a hρ))).trans_eq ?_
  rw [trace_callInput]

/-- **Rank weight against a product state.** Let the steps `s₀'` on `D × G` act on product inputs
`ρ ⊗ M` as the steps `s₀` on `D` act on `ρ`, with `M` carried along. If the Kraus difference `F`
has weight at most `δ · tr ρ` on every call input `ρ ⊗ M`, then the rank weight of `F` from the
product input `ρ ⊗ M` is at most `δ` times the rank mass of the run without `G` from `ρ`. This is
`rankKrausWeight_intertwines_le` with `V = tensorRight D M`. -/
theorem rankKrausWeight_tensorRight_le {G : QReg} (σ : SubState D)
    (σ' : SubState (QReg.of (D × G))) (M : Matrix G G ℂ)
    {s₀ : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {s₀' : ∀ (_ : H) i,
      SubInstrument (spec.In i × (D × G)) (spec.Out i × (D × G)) (spec.Result i)}
    (hs : ∀ h i r, (s₀' h i).branch r ∘ₗ (MatrixMap.tensorRight D M).amplifyLeft (spec.In i) =
      (MatrixMap.tensorRight D M).amplifyLeft (spec.Out i) ∘ₗ (s₀ h i).branch r)
    (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × (D × G)) (spec.In i × (D × G)) ℂ)
    (δ : ℝ≥0∞)
    (hF : ∀ h i (ρ : Matrix (spec.In i × D) (spec.In i × D) ℂ), ρ.PosSemidef →
      krausWeight (D := QReg.of (D × G)) (F h) i
        ((MatrixMap.tensorRight D M).amplifyLeft (spec.In i) ρ) ≤ δ * ENNReal.ofReal ρ.trace.re)
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (n : ℕ) :
    rankKrausWeight (D := QReg.of (D × G)) I select localHistory queryHistory σ' (s₀ := s₀') F
        x h ((MatrixMap.tensorRight D M).amplifyLeft A ρ) n ≤
      δ * rankMass I select localHistory queryHistory σ s₀ x h ρ n :=
  rankKrausWeight_intertwines_le I select localHistory queryHistory (D' := QReg.of (D × G)) σ σ'
    (MatrixMap.tensorRight D M) hs F δ hF x h hρ n

/-- **Rank weight with an added register.** Adjoin a register `G` in the state `σG` to every
reference runtime by `QuantumRuntime.addRegister`. If the Kraus difference `F` has weight at most
`δ · tr ρ` on every call input `ρ ⊗ σG`, then its rank weight from `ρ ⊗ σG` is at most `δ` times
the rank mass of the reference run without `G` from `ρ`. The input `(tensorRight D σG).amplifyLeft
A ρ` is `ρ_A ⊗ (σ ⊗ σG)` when `ρ = ρ_A ⊗ σ` (`MatrixMap.amplifyLeft_tensorRight_kronecker`).

The bound `hF` is required on every call input `ρ ⊗ σG`. When the reference run agrees with the
real run only on a subspace, use `rankKrausWeight_intertwines_le` with a map `V` into that
subspace instead. -/
theorem rankKrausWeight_product_le (σ : SubState D) (G : QReg) (σG : SubState G)
    {s₀ : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × (D × G)) (spec.In i × (D × G)) ℂ)
    (δ : ℝ≥0∞)
    (hF : ∀ h i (ρ : Matrix (spec.In i × D) (spec.In i × D) ℂ), ρ.PosSemidef →
      krausWeight (D := QReg.of (D × G)) (F h) i
        ((MatrixMap.tensorRight D σG.matrix).amplifyLeft (spec.In i) ρ) ≤
          δ * ENNReal.ofReal ρ.trace.re)
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (n : ℕ) :
    rankKrausWeight (D := QReg.of (D × G)) I select localHistory queryHistory (σ.prod σG)
        (s₀ := fun h i => ((QuantumRuntime.mk D σ (s₀ h)).addRegister G σG).step i) F
        x h ((MatrixMap.tensorRight D σG.matrix).amplifyLeft A ρ) n ≤
      δ * rankMass I select localHistory queryHistory σ s₀ x h ρ n :=
  rankKrausWeight_tensorRight_le I select localHistory queryHistory σ (σ.prod σG) σG.matrix
    (fun _ i r => addRegister_step_branch_comp_tensorRight _ G σG σG.matrix i r) F δ hF x h hρ n

/-! ## Live histories -/

/-- **Rank weights depend only on the live histories.** Let `live` be a predicate on histories
that no local outcome or call result makes true (a history after a step is live only if the
history before it was), and let the steps `s₀` and `s₀'` have the same branch on every call
whose resulting history is live. If the Kraus difference `F` vanishes at every history that is
not live, the two families of runtimes give the same rank weight of `F`, at every rank and from
every input.

The rank prefix reaches a live arrival only through live histories, where the two runs agree; at
the other arrivals `F` contributes nothing. A typical use is a hybrid family that runs a reference
step below a rank threshold recorded in the history: it agrees with the reference family on the
histories below the threshold, and the Kraus difference of a block of ranks vanishes above it. -/
theorem rankKrausWeight_congr_of_live (σ σ' : SubState D)
    {s₀ s₀' : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    (live : H → Prop)
    (hlocal : ∀ {B : QReg} (o : L.Op B) b h, live (localHistory o b h) → live h)
    (hquery : ∀ i r h, live (queryHistory i r h) → live h)
    (hs : ∀ h i r, live (queryHistory i r h) → (s₀ h i).branch r = (s₀' h i).branch r)
    (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ)
    (hF : ∀ h, ¬ live h → ∀ i r, F h i r = 0)
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) (n : ℕ) :
    rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀) F x h ρ n =
      rankKrausWeight I select localHistory queryHistory σ' (s₀ := s₀') F x h ρ n := by
  rw [rankKrausWeight_eq, rankKrausWeight_eq, DSubInstrument.branchWeight_eq_tsum,
    DSubInstrument.branchWeight_eq_tsum]
  refine tsum_congr fun a => ?_
  by_cases ha : live a.history
  · rw [QuantumComp.rankPrefix_branch_eq_of_hidden _ _ _ _ _ _ _ _ live hlocal hquery
      (fun _ _ _ _ => rfl) (fun i E e r h' hr => ?_) x h n a ha]
    refine LinearMap.ext fun M => ?_
    rw [QuantumRuntime.queryStep_branch_apply, QuantumRuntime.queryStep_branch_apply,
      DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply]
    rw [hs h' i r hr]
  · simp [arrivalKrausWeight_eq, krausWeight, hF _ ha]

end QuantumRuntime

end Quantum
