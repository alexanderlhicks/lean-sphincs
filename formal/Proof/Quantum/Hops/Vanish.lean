/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.State
public import VCVio.Quantum.Comp.HistorySimulation

/-!
# Transporting rejection from fixed allowed tables

If a winning leaf of the routed run has zero trace then its whole
positive matrix is zero. The channel simulation transports that zero
to the embedded reference. Dephasing the source table only in the
probability computation reduces the premise to individual allowed tables.
-/

@[expose] public section
open Quantum QuantumRuntime Matrix
open scoped ComplexOrder ENNReal Kronecker
namespace leanSphincs.QuantumProof.Routed
open QuantumGame Hybrid _root_.AllowedTable
variable [Params] {B L : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (v : Visible signatureLimit L) (a : Adversary B E)

noncomputable def sourceMass (σ : SubState (Free B L)) : ℝ≥0∞ :=
  ∑' b, if win (B := B) (E := E) b then
    ENNReal.ofReal (((runWithRuntimeHistory (spec := gameSpec B) LocalSig.Interp.instruments
      (fun _ _ h => h) tick σ (source B v) (compile a v.publicKey) start).branch b
        ((SubState.basis ()).matrix ⊗ₖ σ.matrix)).trace.re) else 0

theorem lift_zero (σ : SubState (Free B L))
    (hi : liftTable B v σ.matrix = (init B L).matrix) (hz : sourceMass v a σ = 0) :
    event (init B L) (reference B v) (compile a v.publicKey) (joint B L).matrix
      (win (B := B) (E := E)) = 0 := by
  let σ' := init B L
  let V := liftTable B v
  let x := compile a v.publicKey
  let run := runWithRuntimeHistory (spec := gameSpec B) LocalSig.Interp.instruments
      (fun _ _ h => h) tick σ (source B v) x start
  let target := runWithRuntimeHistory (spec := gameSpec B) LocalSig.Interp.instruments
      (fun _ _ h => h) tick σ' (reference B v).step x start
  have he : DSubInstrument.Intertwines (V.amplifyLeft Unit)
      (fun b : History × (Σ u, leaf B E u) => V.amplifyLeft b.2.1) run target := by
    unfold run target
    erw [runWithRuntimeHistory_eq, runWithRuntimeHistory_eq]
    exact QuantumComp.intertwines_runWithHistory (spec := gameSpec B)
      (fun _ _ h => h) tick V
      (fun o _ => DSubInstrument.Intertwines.frame_amplifyLeft (LocalSig.Interp.instruments o) V)
      (fun i F e h => intertwines_queryStep (R₁ := QuantumRuntime.mk (Free B L) σ (source B v h))
        (R₂ := QuantumRuntime.mk (Reg B L) σ' ((reference B v).step h)) (V := V)
        (fun r => intertwine B v h i r) F e) x start
  let ρ := (SubState.basis ()).prod σ
  have hv : V.amplifyLeft Unit ρ.matrix = (joint B L).matrix := by
    rw [SubState.matrix_prod, MatrixMap.amplifyLeft_kronecker, show V σ.matrix = _ from hi]
    rfl
  rw [sourceMass, tsum_eq_zero_iff] at hz
  unfold Hybrid.event
  rw [tsum_eq_zero_iff]
  intro b
  specialize hz b
  split
  · rename_i hw
    rw [ite_eq_left hw, ENNReal.ofReal_eq_zero] at hz
    have hp := run.posSemidef_branch_apply b ρ.posSemidef
    obtain ⟨hr,him⟩ := Complex.nonneg_iff.mp hp.trace_nonneg
    have h0 := hp.trace_eq_zero_iff.mp (Complex.ext (le_antisymm hz hr) him.symm)
    have hc := LinearMap.congr_fun (he b) ρ.matrix
    change target.branch b (V.amplifyLeft Unit ρ.matrix) =
      V.amplifyLeft b.2.1 (run.branch b ρ.matrix) at hc
    rw [hv, h0, map_zero] at hc
    change ENNReal.ofReal (target.branch b (joint B L).matrix).trace.re = 0
    rw [hc]
    simp
  · rfl

theorem control (B : ℕ) : ClassicalControl (spec := gameSpec B) (source B v) := by
  intro h i r
  cases i with
  | direct =>
    exact Overflow.xor_control (D := (Free B L).carrier) (X := Port B)
      (routedRead (route v h ∘ windowCell)) r
  | ver =>
    exact Overflow.xor_control (D := (Free B L).carrier) (X := AnalysisDom B)
      (routedRead (route v h ∘ id)) r
  | sign m =>
    change SignReply at r
    have hp (x : SignReply) :
        (SubInstrument.pure x : SubInstrument (Unit × Free B L) (Unit × Free B L) SignReply).branch r
          ∘ₗ (dephase (Free B L)).amplifyLeft Unit =
        (dephase (Free B L)).amplifyLeft Unit ∘ₗ
          (SubInstrument.pure x : SubInstrument (Unit × Free B L) (Unit × Free B L) SignReply).branch r := by
      by_cases h : r = x
      · subst r
        rw [SubInstrument.branch_pure_self]
        rfl
      · rw [SubInstrument.branch_pure_of_ne h]
        simp
    exact hp (plantReply v h.1 m)

def FixedReject : Prop := ∀ f : Table B L, (∀ c, f c ∈ allowed v c) →
    leafMass (spec := gameSpec B) tick (SubState.basis f) (source B v)
      (compile a v.publicKey) start ((SubState.basis ()).prod (SubState.basis f))
      (fun h => Stop.score false h.1) = 0

theorem reject (ha : Available B v) (hf : FixedReject v a) :
    event (init B L) (reference B v) (compile a v.publicKey) (joint B L).matrix
      (win (B := B) (E := E)) = 0 := by
  let σ := initial (allowed v) ha
  refine lift_zero v a σ (initial_eq (G := HiddenTable) (allowed v) ha) ?_
  have he := eventMass_eq_sum_basis (spec := gameSpec B)
    (I := LocalSig.Interp.instruments) (localHistory := fun _ _ h => h) (queryHistory := tick)
    (win (B := B) (E := E)) (source B v) (control v B) σ (compile a v.publicKey)
    start (SubState.basis ()).posSemidef
  refine he.trans (Finset.sum_eq_zero fun f _ => ?_)
  by_cases h : ∀ c, f c ∈ allowed v c
  · apply mul_eq_zero_of_right
    refine Eq.trans ?_ (hf f h)
    refine tsum_congr fun b => ?_
    simp only [win, Stop.score, Bool.false_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero]
    rfl
  · have h0 : σ.matrix f f = 0 := density_zero _ _ h _
    rw [h0]
    simp

end leanSphincs.QuantumProof.Routed
