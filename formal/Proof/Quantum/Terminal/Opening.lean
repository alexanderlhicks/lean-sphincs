/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Prices
public import Proof.Quantum.Terminal.Targets

/-!
# Replay at the digest landing

A covered digest identifies one actual signing slot. The optional reply
of that slot is stable under every later request. The trial lemma recovers
the selected counter even when the verifier starts with an arbitrary message.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.Terminal
open Security Concrete Completeness QuantumGame ScanBank
variable [Params] {B L : ℕ}
variable (v : Visible signatureLimit L) (h : SlotHistory) (f : AllowedTable v B)

theorem trial_selected (wf : v.WellFormed) (k : ActiveKey) {msg : HashInput}
    (hl : msg.length = hashBytes) (c : Counter)
    (he : TargetSum.decodeOutput (routedAnswers v h f
      (Wots.encodingInput v.publicKey.parameter k.1.1 k.1.2.1 k.1.2.2 msg c)) =
        some (v.prepared k)) :
    msg = v.keyMessage k ∧ v.selection k = some (c, v.prepared k) := by
  have hb := encodingInput_length v.publicKey.parameter k.1.1 k.1.2.1 k.1.2.2 hl c
  have hn := hashBytes_eq
  have hb' := hb.trans_le (show 2 * hashBytes + 26 ≤ 688 by omega)
  rw [routedAnswers_apply v h f hb'] at he
  have ht := trialAnswer_of_row_encoding v h f (row_encodingInput v k hl c) he
  rw [domCell_bytes hb', Visible.trialAnswer] at ht
  obtain ⟨trial,hfind,heq⟩ := Option.map_eq_some_iff.mp ht
  have hp := List.find?_some hfind
  have hx := Wots.encodingInput_injective _ _ _ _ (of_decide_eq_true hp)
  obtain ⟨a,ha⟩ := wf.trials k
  have hd : TargetSum.decodeOutput (lowAnswer trial.2) = some (v.prepared k) := by
    rw [heq]; exact he
  exact ⟨hx.1.symm, by rw [← hx.2]; exact (v.selection_of_mem_trials ha
    (List.mem_of_find?_eq_some hfind) hd).1⟩

theorem same_slot (g : SlotHistory) (m : Message) (he : h.slotOf m = g.slotOf m) :
    v.signVisible h.log m = v.signVisible g.log m := by
  unfold Visible.signVisible
  dsimp only
  simp only [he]

theorem recorded (hl : Routed.Live v h) (m : Message) (hm : h.Signed m) :
    (⟨m,v.signVisible h.log m⟩ : Sigma SigningSpec) ∈ h.log := by
  induction hl with
  | empty => simp [SlotHistory.Signed, SlotHistory.messages] at hm
  | @extend a n σ _ _ hr ih =>
    have hp : a.log <+: (record a n σ).log := ⟨_,rfl⟩
    by_cases hx : a.Signed m
    · rw [same_slot v _ a m (slot_prefix hp hx).2]
      exact hp.subset (ih hx)
    · have he : m = n := by
        unfold SlotHistory.Signed at hm
        rw [messages_record] at hm
        split at hm
        · exact (hx hm).elim
        exact List.mem_singleton.mp ((List.mem_append.mp hm).resolve_left hx)
      subst n
      have hs : (record a m σ).slotOf m = a.slotOf m :=
        (first_slot a m σ hx).trans (List.idxOf_eq_length_iff.mpr hx).symm
      have he : v.signVisible a.log m = σ := by
        unfold plantReply at hr
        split_ifs at hr <;> exact SignReply.reply.inj hr
      rw [same_slot v _ a m hs, he]
      exact List.mem_append_right _ (List.mem_singleton_self _)

noncomputable def digestAnswer (m : Message) (r : Randomness) :=
  wideAt v h f (messageDigestInput v.publicKey.parameter v.publicKey.root m r)

theorem digest_read (m : Message) (σ : Signature) :
    verificationDigest (routedAnswers v h f) v.publicKey m σ =
      parseDigest (digestAnswer v h f m σ.randomness) := by
  have hb := messageDigestInput_length' v.publicKey.parameter v.publicKey.root m σ.randomness
  have hn := hashBytes_eq
  rw [verificationDigest, PlantGraph.digest, routedAnswers_apply v h f (hb.trans_le (by omega))]
  rfl

def Opening (z : ShakeOutput) (σ : Signature) : Prop :=
  ∃ hl : Landed (parseIndex z),
    let i : Kept := ⟨_,hl⟩
    (∀ tr, parseLeaves z tr ∈ openedLeaves v.tape i tr) ∧
    σ.fors = v.forsOpening i (parseLeaves z) ∧
    ∃ found : Layer → Counter × Encoding,
      (∀ lay, v.selection (keyAt i lay) = some (found lay)) ∧
      σ.layers = GraphView.layerSignatures v.data i.1 found (fun lay c =>
        answerLabel (v.revealed (.chain (keyAt i lay) c ((found lay).2 c))))

theorem selections {α : Type} {g : Layer → Option α} {u : Layer → α}
    (hs : ∀ l, g l = some (u l)) : allSome g = some u := by
  rw [funext hs, allSome]
  split
  · rfl
  · rename_i hn
    exact (hn (fun _ => rfl)).elim

attribute [local irreducible] landing parseIndex GraphView.layerSignatures Visible.forsOpening

theorem opened_reply (m : Message) (σ : Signature) (j : Fin signatureLimit)
    (hj : h.slotOf m = j.val) (hr : landingRandomness (v.tape j) = σ.randomness)
    (ho : Opening v (landingValue (v.tape j)) σ) :
    v.signVisible h.log m = some σ := by
  have hs : h.slotOf m < signatureLimit := hj.trans_lt j.isLt
  have he : (⟨h.slotOf m,hs⟩ : Fin signatureLimit) = j := Fin.ext hj
  obtain ⟨hk,_,hfors,found,hsel,hlayers⟩ := ho
  let i := keptOf (landing (v.tape j))
  have ha := selections (g := fun l => v.selection (keyAt i l)) (u := found) hsel
  simp only [Visible.signVisible, dite_eq_left hs, he]
  change Option.map (fun a : Layer → Counter × Encoding =>
    Signature.mk (landingRandomness (v.tape j))
      (v.forsOpening i (parseLeaves (landingValue (v.tape j))))
      (GraphView.layerSignatures v.data i.1 a fun l c =>
        answerLabel (v.revealed (.chain (keyAt i l) c ((a l).2 c)))))
    (allSome (fun l => v.selection (keyAt i l))) = some σ
  rw [ha, Option.map_some]
  exact congrArg some (congr (congrArg₂ Signature.mk hr hfors.symm) hlayers.symm)

theorem signed (hl : Routed.Live v h) (g : SignedMessage)
    (ho : Opening v (digestAnswer v h f g.message g.signature.randomness) g.signature) :
    SigningTranscript.Contains h.log g := by
  have hmem : digestAnswer v h f g.message g.signature.randomness ∈ v.digestForbidden :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho.choose,ho.choose_spec.1⟩
  have e := landing_of_row_digest v h f (m := g.message) (r := g.signature.randomness)
    (row_messageDigestInput v g.message g.signature.randomness) hmem
  obtain ⟨j,hm,hj,hr,hd⟩ := e
  change digestAnswer v h f g.message g.signature.randomness = landingValue (v.tape j) at hd
  rw [hd] at ho
  exact ⟨_, recorded v h hl g.message hm, rfl, opened_reply v h _ _ j hj hr ho⟩

end leanSphincs.QuantumProof.Terminal
