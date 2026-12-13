/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryHybrid
public import VCVio.Quantum.Oracle.ClassicalCalls
public import VCVio.Quantum.Oracle.DeterministicCalls

/-!
# Leaf masses of history runs

The mass of a weight on the leaves of a history run
(`Quantum.QuantumRuntime.runWithRuntimeHistory`) of a program of instruments (`Quantum.QComp`):
the sum over the leaves of the weight of the final history and returned value, times the trace of
the leaf's branch on the input substate (`leafMass`). It unfolds along the program:

* a returned value has the trace of the input times its weight (`leafMass_pure`);
* a local instrument sums, over its outcomes, the masses of the continuations on the post-branch
  substates, at the same history (`leafMass_act_bind`);
* a call sums, over its results, the masses of the continuations on the post-call substates, at the
  history updated by the result (`leafMass_queryBind`);
* a basis call against a step that maps the prepared input to one basis output, with one result,
  is the mass of the continuation at that reading, on the same substate
  (`leafMass_callBasis_bind`).

The masses are sums of nonnegative terms, so the unfolding needs no summability side condition: it
goes through the outcome measures of the dependent subinstruments
(`DSubInstrument.outcomeMeasure_bind`).
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal Kronecker

namespace leanSphincs.QuantumProof

open Quantum

/-! ## Weighted outcome masses -/

section outcomeMass

variable {X ι κ : Type*} [Fintype X] {Bf : ι → Type*} [∀ i, Fintype (Bf i)] {C : κ → Type*}
  [∀ c, Fintype (C c)]

/-- The mass of a weight `g` on the outcomes of a dependent subinstrument `p` from the substate
`ρ`: the sum over the outcomes of the trace of the branch times the weight. -/
noncomputable def outcomeMass (p : DSubInstrument X ι Bf) (ρ : SubState X) (g : ι → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (p.branch i ρ.matrix).trace.re * g i

/-- **Chain rule.** The mass of a weight on a composite sums, over the outcomes of the first
dependent subinstrument, the masses of the weight on the continuation from the post-branch
substate. -/
theorem outcomeMass_bind (p : DSubInstrument X ι Bf) (k : (i : ι) → DSubInstrument (Bf i) κ C)
    (ρ : SubState X) (g : κ → ℝ≥0∞) :
    outcomeMass (p.bind k) ρ g = ∑' i, outcomeMass (k i) (p.post ρ i) g := by
  let : MeasurableSpace κ := ⊤
  have branch (c : κ) := congrArg (fun m : Measure κ => m {c})
    (DSubInstrument.outcomeMeasure_bind p k ρ)
  simp only [Measure.sum_apply _ (measurableSet_singleton _),
    DSubInstrument.outcomeMeasure_apply_singleton] at branch
  unfold outcomeMass
  simp_rw [branch, ← ENNReal.tsum_mul_right]
  exact tsum_comm

/-- The mass of a weight on a return is the trace of the substate times the weight of the
returned outcome. -/
theorem outcomeMass_ret (i : ι) (ρ : SubState (Bf i)) (g : ι → ℝ≥0∞) :
    outcomeMass (DSubInstrument.ret Bf i) ρ g = ENNReal.ofReal ρ.matrix.trace.re * g i := by
  classical
  unfold outcomeMass
  rw [tsum_eq_single i fun j hj => by
    rw [DSubInstrument.branch_ret_of_ne Bf hj, LinearMap.zero_apply, Matrix.trace_zero,
      Complex.zero_re, ENNReal.ofReal_zero, zero_mul]]
  rw [DSubInstrument.branch_ret_self, LinearMap.id_apply]

/-- A zero substate has no mass. -/
theorem outcomeMass_of_matrix_eq_zero (p : DSubInstrument X ι Bf) {ρ : SubState X}
    (hρ : ρ.matrix = 0) (g : ι → ℝ≥0∞) : outcomeMass p ρ g = 0 := by
  unfold outcomeMass
  simp [hρ]

/-- The mass from a substate depends only on its matrix. -/
theorem outcomeMass_congr (p : DSubInstrument X ι Bf) {ρ ρ' : SubState X}
    (hρ : ρ.matrix = ρ'.matrix) (g : ι → ℝ≥0∞) : outcomeMass p ρ g = outcomeMass p ρ' g := by
  rw [SubState.ext hρ]

/-- Scaling the substate by a nonnegative real scales the mass. -/
theorem outcomeMass_of_matrix_eq_smul (p : DSubInstrument X ι Bf) {ρ ρ' : SubState X} {c : ℝ}
    (hc : 0 ≤ c) (hρ : ρ'.matrix = (c : ℂ) • ρ.matrix) (g : ι → ℝ≥0∞) :
    outcomeMass p ρ' g = ENNReal.ofReal c * outcomeMass p ρ g := by
  unfold outcomeMass
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [hρ, map_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    ENNReal.ofReal_mul hc, mul_assoc]

end outcomeMass

/-! ## Leaf masses of history runs -/

section leafMass

universe u₁ v₁

variable {spec : QuantumOracleSpec.{u₁, v₁}} {H : Type} {D : QReg}
  (qh : ∀ i, spec.Result i → H → H) (σ : SubState D)
  (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
  {A B C : QReg} {α β : Type}

/-- A program on a fixed final register, as a program with the leaves of that register. -/
def toLeafComp (x : QComp spec A B α) : QuantumComp LocalSig.instruments spec (QuantumComp₂.Leaf B α) A :=
  x

/-- A returned value, as a leaf. -/
theorem toLeafComp_pure (a : α) :
    toLeafComp (QuantumComp₂.pure a : QComp spec A A α) = QuantumComp.pure ⟨rfl, a⟩ :=
  rfl

/-- A local instrument followed by a continuation, as the command with that continuation. -/
theorem toLeafComp_act_bind (p : SubInstrument A B β) (k : β → QComp spec B C α) :
    toLeafComp ((QComp.act p).bind k) =
      QuantumComp.primBind (L := LocalSig.instruments) ⟨β, fun _ => B, p⟩
        fun i => toLeafComp (k i) :=
  rfl

/-- A call followed by a continuation, as the call with that continuation. -/
theorem toLeafComp_queryBind (i : spec.Port) (E : QReg) (ℓ : A ≃ spec.In i × E)
    (k : spec.Result i → QComp spec (QReg.of (spec.Out i × E)) B α) :
    toLeafComp (QuantumComp₂.queryBind i E ℓ k) =
      QuantumComp.queryBind i E ℓ fun r => toLeafComp (k r) :=
  rfl

/-- The history run of a program of instruments, whose local operations keep the history and
whose calls update it by `qh`, against the steps `s` on the private register `D`. -/
noncomputable def instrRun (x : QComp spec A B α) (h : H) :
    DSubInstrument (A × D) (H × Σ u, QuantumComp₂.Leaf B α u) fun b => b.2.1 × D :=
  QuantumRuntime.runWithRuntimeHistory LocalSig.Interp.instruments (fun _ _ h => h) qh σ s
    (toLeafComp x) h

/-- The history run unfolds to the history run of the program's tree. -/
theorem instrRun_eq (x : QComp spec A B α) (h : H) :
    instrRun qh σ s x h = QuantumComp.runWithHistory D (fun _ _ h => h) qh
      (fun o _ => (LocalSig.Interp.instruments o).frame D)
      (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) (toLeafComp x) h :=
  QuantumRuntime.runWithRuntimeHistory_eq _ _ _ _ _ _ _

/-- The mass of a weight `f` of the final history and the returned value on the leaves of the
history run of `x` from the history `h` and the substate `ρ`. -/
noncomputable def leafMass (x : QComp spec A B α) (h : H) (ρ : SubState (A × D))
    (f : H → α → ℝ≥0∞) : ℝ≥0∞ :=
  outcomeMass (instrRun qh σ s x h) ρ fun b => f b.1 b.2.2.2

/-- A returned value has the trace of the substate times its weight. -/
theorem leafMass_pure (a : α) (h : H) (ρ : SubState (A × D)) (f : H → α → ℝ≥0∞) :
    leafMass qh σ s (QuantumComp₂.pure a : QComp spec A A α) h ρ f =
      ENNReal.ofReal ρ.matrix.trace.re * f h a := by
  rw [leafMass, instrRun_eq, toLeafComp_pure, QuantumComp.runWithHistory_pure_eq]
  exact outcomeMass_ret (Bf := fun b : H × (Σ u, QuantumComp₂.Leaf A α u) => b.2.1 × D)
    (h, ⟨A, rfl, a⟩) ρ _

/-- A local instrument followed by a continuation sums, over the outcomes of the instrument, the
masses of the continuations from the post-branch substates. -/
theorem leafMass_act_bind (p : SubInstrument A B β) (k : β → QComp spec B C α) (h : H)
    (ρ : SubState (A × D)) (f : H → α → ℝ≥0∞) :
    leafMass qh σ s ((QComp.act p).bind k) h ρ f =
      ∑' i, leafMass qh σ s (k i) h ((p.frame D).post ρ i) f := by
  rw [leafMass, instrRun_eq, toLeafComp_act_bind, QuantumComp.runWithHistory_primBind,
    outcomeMass_bind]
  refine tsum_congr fun i => ?_
  rw [leafMass, instrRun_eq]
  rfl

/-- A call followed by a continuation sums, over the results of the call, the masses of the
continuations from the post-call substates, at the histories updated by the results. -/
theorem leafMass_queryBind (i : spec.Port) (E : QReg) (ℓ : A ≃ spec.In i × E)
    (k : spec.Result i → QComp spec (QReg.of (spec.Out i × E)) B α) (h : H)
    (ρ : SubState (A × D)) (f : H → α → ℝ≥0∞) :
    leafMass qh σ s (QuantumComp₂.queryBind i E ℓ k) h ρ f =
      ∑' r, leafMass qh σ s (k r) (qh i r h)
        (((QuantumRuntime.mk D σ (s h)).queryStep i E ℓ).post ρ r) f := by
  rw [leafMass, instrRun_eq, toLeafComp_queryBind, QuantumComp.runWithHistory_queryBind,
    outcomeMass_bind]
  refine tsum_congr fun r => ?_
  rw [leafMass, instrRun_eq]

/-- A zero substate has no leaf mass. -/
theorem leafMass_of_matrix_eq_zero (x : QComp spec A B α) (h : H) {ρ : SubState (A × D)}
    (hρ : ρ.matrix = 0) (f : H → α → ℝ≥0∞) : leafMass qh σ s x h ρ f = 0 :=
  outcomeMass_of_matrix_eq_zero _ hρ _

/-- The leaf mass from a substate depends only on its matrix. -/
theorem leafMass_congr (x : QComp spec A B α) (h : H) {ρ ρ' : SubState (A × D)}
    (hρ : ρ.matrix = ρ'.matrix) (f : H → α → ℝ≥0∞) :
    leafMass qh σ s x h ρ f = leafMass qh σ s x h ρ' f :=
  outcomeMass_congr _ hρ _

/-- The leaf mass from a scaled substate is the scaled leaf mass. -/
theorem leafMass_of_matrix_eq_smul (x : QComp spec A B α) (h : H) {ρ ρ' : SubState (A × D)}
    {c : ℝ} (hc : 0 ≤ c) (hρ : ρ'.matrix = (c : ℂ) • ρ.matrix) (f : H → α → ℝ≥0∞) :
    leafMass qh σ s x h ρ' f = ENNReal.ofReal c * leafMass qh σ s x h ρ f :=
  outcomeMass_of_matrix_eq_smul _ hc hρ _

/-- **A uniform coin.** A coin on `Fin (n + 1)` followed by a continuation is the average of the
continuations over the coin's values. -/
theorem leafMass_coin_bind (n : ℕ) (k : Fin (n + 1) → QComp spec A B α) (h : H)
    (ρ : SubState (A × D)) (f : H → α → ℝ≥0∞) :
    leafMass qh σ s ((QComp.coinImpl spec A n).bind k) h ρ f =
      ∑ i, ((n : ℝ≥0∞) + 1)⁻¹ * leafMass qh σ s (k i) h ρ f := by
  rw [QComp.coinImpl_apply, leafMass_act_bind, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leafMass_of_matrix_eq_smul qh σ s _ _ (c := ((n : ℝ) + 1)⁻¹) (by positivity) ?_,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [DSubInstrument.matrix_post, DSubInstrument.branch_frame_apply]
  ext x y
  simp [SubInstrument.branch_uniform_apply, MatrixMap.amplify_apply]

/-- **A deterministic basis call.** Against a step that relabels the port register by `e` beside
the private register and returns `r₀`, a basis call at `a` followed by a continuation is the
continuation at the reading `read (e a) r₀`, from the same substate, at the history updated by
`r₀`. -/
theorem leafMass_callBasis_bind (p : spec.Port) (W : QReg) (a : spec.In p) {γ : Type}
    (read : spec.Out p → spec.Result p → γ) (k : γ → QComp spec W C α) (h : H)
    (ρ : SubState (W × D)) (f : H → α → ℝ≥0∞) (e : spec.In p ≃ spec.Out p)
    (r₀ : spec.Result p)
    (hs : s h p = (SubInstrument.relabel (e.prodCongr (Equiv.refl D))).bind
      fun _ => SubInstrument.pure r₀) :
    leafMass qh σ s ((QComp.callBasis p W a read).bind k) h ρ f =
      leafMass qh σ s (k (read (e a) r₀)) (qh p r₀ h) ρ f := by
  classical
  set R : QuantumRuntime spec := QuantumRuntime.mk D σ (s h) with hR
  have hq := R.queryStep_eq_relabel_bind_pure (A := QReg.of (spec.In p × W)) p W
    (Equiv.refl _) _ r₀ hs
  have hrun := QComp.run₂_callBasis_of_relabel R p W a e r₀ hs read
  rw [QComp.run₂_callBasis, hq, SubInstrument.bind_assoc] at hrun
  simp only [SubInstrument.pure_bind] at hrun
  rw [QComp.callBasis, QuantumComp₂.bind_assoc, leafMass_act_bind,
    tsum_eq_single PUnit.unit fun u hu => absurd (Subsingleton.elim u _) hu]
  rw [QuantumComp₂.query_bind, QuantumComp₂.queryBind_bind, leafMass_queryBind, tsum_eq_single r₀ fun r hr => ?_]
  · simp only [leafMass_act_bind]
    rw [tsum_eq_single (read (e a) r₀) fun c hc => ?_]
    · refine leafMass_congr _ _ _ _ _ ?_ _
      have hb := congrArg (fun P : SubInstrument _ _ γ => P.branch (read (e a) r₀) ρ.matrix) hrun
      simp only [DSubInstrument.branch_bind_unit, SubInstrument.bind_pure, LinearMap.comp_apply,
        SubInstrument.branch_pure_self, LinearMap.id_apply] at hb
      rw [DSubInstrument.matrix_post, DSubInstrument.matrix_post, DSubInstrument.matrix_post, hq,
        DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self, LinearMap.id_comp]
      exact hb
    · refine leafMass_of_matrix_eq_zero _ _ _ _ _ ?_ _
      have hb := congrArg (fun P : SubInstrument _ _ γ => P.branch c ρ.matrix) hrun
      simp only [DSubInstrument.branch_bind_unit, SubInstrument.bind_pure, LinearMap.comp_apply,
        SubInstrument.branch_pure_of_ne hc, LinearMap.zero_apply] at hb
      rw [DSubInstrument.matrix_post, DSubInstrument.matrix_post, DSubInstrument.matrix_post, hq,
        DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self, LinearMap.id_comp]
      exact hb
  · refine leafMass_of_matrix_eq_zero _ _ _ _ _ ?_ _
    rw [DSubInstrument.matrix_post, hq, DSubInstrument.branch_bind_unit,
      SubInstrument.branch_pure_of_ne hr, LinearMap.zero_comp, LinearMap.zero_apply]

end leafMass

end leanSphincs.QuantumProof
