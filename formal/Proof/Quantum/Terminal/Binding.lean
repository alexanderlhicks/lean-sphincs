/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Terminal.Opening

/-!
# Recovering the preimage at a visible output

At a planted position whose output is visible, a verifier call returning
the correct label must use the canonical payload and a visible input.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.Terminal
open Security Concrete Completeness QuantumGame ScanBank
variable [Params] {B L : ℕ}
variable (v : Visible signatureLimit L) (h : SlotHistory) (f : AllowedTable v B)

open Graph

noncomputable def slots (p : Position) :=
  canonicalGraphSlots (v.chainStart v.revealed) (v.forsSecret v.revealed)
    (fun q => lowAnswer (v.labelAt v.revealed q)) p

noncomputable def read (p : Position) (b : HashInput) : Digest :=
  truncateHash (routedAnswers v h f (tweakableHashInput v.publicKey.parameter p.domain b))

theorem bind_payload (p : Position) (hp : Planted p)
    (hv : v.hiddenForbidden p = labelSet (v.labelAt v.revealed p))
    (b : HashInput) (hn : b.length ≠ 2 * hashBytes + 56) (hs : b.length ≤ 648)
    (he : read v h f p b = answerLabel (v.labelAt v.revealed p)) :
    v.hiddenEdge p = none ∧ b = (slots v p).flatMap (bytesLE hashBytes) := by
  have hb : (tweakableHashInput v.publicKey.parameter p.domain b).length ≤ 688 := by
    rw [tweakableHashInput_length_eq, hashBytes_eq]
    omega
  have hr := row_tweakable (B := B) v p hn hb
  rw [positionRow, ite_eq_left hp] at hr
  rw [read, truncateHash_routedAnswers v h f hb] at he
  cases hi : v.hiddenEdge p with
  | some i =>
    rw [hi] at hr
    have hx := refAnswer_notMem_hiddenForbidden v h f hr
    rw [hv] at hx
    exact (hx (mem_labelSet.mpr he)).elim
  | none =>
    rw [hi] at hr
    have hx := input_eq_of_row_visible v h f hr he
    rw [domCell_bytes hb] at hx
    exact ⟨rfl, (tweakableInput_injective hx).2.2⟩

theorem public_payload (p : Position) (hp : Planted p)
    (hc : ∀ l t i c j, p ≠ .chain l t i c j)
    (b : HashInput) (hn : b.length ≠ 2 * hashBytes + 56) (hs : b.length ≤ 648)
    (he : read v h f p b = answerLabel (v.labels p)) :
    v.hiddenEdge p = none ∧ b = (slots v p).flatMap (bytesLE hashBytes) := by
  have hl : v.labelAt v.revealed p = v.labels p := by
    cases p with
    | chain => exact (hc _ _ _ _ _ rfl).elim
    | _ => rfl
  refine bind_payload v h f p hp ?_ b hn hs (by rw [hl]; exact he)
  rw [hl]
  cases p with
  | chain => exact (hc _ _ _ _ _ rfl).elim
  | _ => rfl

theorem revealed_value (i : HiddenSlot) : v.slotValue v.revealed i = v.revealed i := by
  simp [Visible.slotValue]

noncomputable def digitValue (k : ActiveKey) (c : ChainIndex) (d : Digit) :=
  answerLabel (v.revealed (.chain k c d))

abbrev chainPos (k : ActiveKey) (c : ChainIndex) (j : ChainStep) :=
  Position.chain k.1.1 k.1.2.1 k.1.2.2 c j

theorem chain_slots (k : ActiveKey) (c : ChainIndex) (j : ChainStep) :
    slots v (chainPos k c j) = [digitValue v k c (ChainStep.input j)] := by
  obtain ⟨⟨l,t,i⟩,hk⟩ := k
  change PrunedGraph.KeyActive l t i at hk
  simp only [slots, canonicalGraphSlots]
  split
  · rename_i hz
    have h0 : ChainStep.input j = ⟨0, by have := two_le_chainLength; omega⟩ := Fin.ext hz
    simp [Visible.chainStart, hk, h0, digitValue, revealed_value]
  · rename_i hz
    have hj : 0 < j.val := Nat.pos_of_ne_zero hz
    simp only [Position.children, dite_eq_left hj, List.map_cons, List.map_nil,
      Visible.labelAt, dite_eq_left hk, revealed_value]
    have hi : ChainStep.next ⟨j.val-1, by have := j.isLt; omega⟩ =
        ChainStep.input j := Fin.ext (Nat.sub_add_cancel hj)
    rw [hi]
    rfl

theorem chain_label (k : ActiveKey) (c : ChainIndex) (j : ChainStep) :
    answerLabel (v.labelAt v.revealed (chainPos k c j)) =
      digitValue v k c (ChainStep.next j) := by
  obtain ⟨⟨l,t,i⟩,hk⟩ := k
  change PrunedGraph.KeyActive l t i at hk
  simp [Visible.labelAt, hk, revealed_value, digitValue]

theorem chain_step (k : ActiveKey) (c : ChainIndex) (j : ChainStep) (d : Digest)
    (hvis : v.prepared k c ≤ ChainStep.next j)
    (he : read v h f (chainPos k c j) (bytesLE hashBytes d) = digitValue v k c (ChainStep.next j)) :
    v.prepared k c ≤ ChainStep.input j ∧ d = digitValue v k c (ChainStep.input j) := by
  rw [← chain_label] at he
  have hv : v.hiddenForbidden (chainPos k c j) =
      labelSet (v.labelAt v.revealed (chainPos k c j)) := by
    simp [chainPos, Visible.hiddenForbidden, show PrunedGraph.KeyActive k.1.1 k.1.2.1 k.1.2.2 from k.2,
      Visible.isHidden, not_lt.mpr hvis]
  have hl : (bytesLE hashBytes d).length = hashBytes := bytesLE_length _ _
  have h18 := hashBytes_eq
  obtain ⟨hi,hb⟩ := bind_payload v h f (chainPos k c j) k.2 hv (bytesLE hashBytes d)
    (by omega) (by omega) he
  simp [Visible.hiddenEdge, show PrunedGraph.KeyActive k.1.1 k.1.2.1 k.1.2.2 from k.2,
    Visible.isHidden] at hi
  rw [chain_slots] at hb
  change bytesLE hashBytes d = bytesLE hashBytes (digitValue v k c (ChainStep.input j)) ++ [] at hb
  rw [List.append_nil] at hb
  exact ⟨hi,bytesLE_injective hb⟩

end leanSphincs.QuantumProof.Terminal
