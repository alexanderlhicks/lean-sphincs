/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Terminal.Walk

/-!
# Deterministic rejection on every allowed table

Every accepting candidate is a recorded signature. No conditioning on
search success or restriction to previously unsigned messages is needed.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.Terminal
open Security Concrete Completeness QuantumGame ScanBank
variable [Params] {B L : ℕ}
variable (v : Visible signatureLimit L) (h : SlotHistory) (f : AllowedTable v B)

theorem opening_of_verify (shape : KeyShape) (wf : v.WellFormed)
    (m : Message) (σ : Signature)
    (he : evalWithAnswerFn (routedAnswers v h f) (verify v.publicKey m σ) = true) :
    Opening v (digestAnswer v h f m σ.randomness) σ := by
  let z := digestAnswer v h f m σ.randomness
  let x := parseIndex z
  let key := evalWithAnswerFn (routedAnswers v h f)
    (forsRecover v.publicKey.parameter x (parseLeaves z) σ.fors)
  obtain ⟨ht,hs⟩ := verified_layers _ _ _ _ he
  have hh (j : ℕ) (hj : j < numLayers) := (hs j hj).1
  simp only [verificationMessage, verificationIndex, verificationFors, digest_read] at ht hh
  have hx : Landed x := walk_landed v h f σ key wf x
    (hh _ (Nat.sub_lt Params.numLayers_pos Nat.one_pos)) ht
  let i : Kept := ⟨x,hx⟩
  obtain ⟨hk,hsel,hparts⟩ := all_layers v h f i σ key wf hh ht
  obtain ⟨hc,hf⟩ := fors_roots v h f shape i (parseLeaves z) σ.fors hk
  exact ⟨hx,hc,hf,selected v i σ,hsel,hparts⟩

theorem replay (shape : KeyShape) (wf : v.WellFormed) : Routed.Replay B v := by
  intro a g hl _ z hv
  exact signed v g a hl z (opening_of_verify v g a shape wf z.message z.signature hv)

/-- The actual reference satisfies both the per-rank estimate and zero terminal success. -/
theorem reference {E : Type} [Fintype E] [DecidableEq E] (shape : KeyShape)
    (a : Adversary B E) (w : ℕ) : Hybrid.Reference a w :=
  Routed.sufficient shape a (fun t _ ω => replay _ shape (visibleOf_wellFormed t ω))

end leanSphincs.QuantumProof.Terminal
