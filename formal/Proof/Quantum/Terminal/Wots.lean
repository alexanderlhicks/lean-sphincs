/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Terminal.Tree

/-!
# The verifier's WOTS+C keys under an allowed table

The verifier recovers the public key of each layer's WOTS+C key from the signed message, the
counter and the chain values: it decodes the encoding of the message under the counter, walks each
chain from the signed digit to its end and hashes the chain ends (`layerLeaf`, `layerLeaf_eq_some`).
Under an allowed table, a recovered public key with the planted label of an active key's public
key pins the signature at that layer:

* **The frontier excludes lower digits** (`chain_descent`). A chain end with its planted label is
  reached only from the revealed chain value of the start digit, and only from a digit at or above
  the prepared digit: the step into the prepared digit, at the frontier, never answers the label of
  its visible output.
* **The antichain** (`word_eq_prepared`). A codeword that dominates the prepared word digitwise has
  the same digit sum (340), so it is the prepared word.
* **Encodings** (`trial_of_decode_prepared`). An encoding that decodes to the prepared word is a
  planted trial: its message is the key's message and its counter the planted counter of the key's
  successful trial. A key whose planted search is exhausted accepts no encoding
  (`exhausted_rejects`).
* **The layer** (`wots_canonical`). The signed message is the key's message, the counter is the
  planted counter, and the chain values are the revealed values at the prepared digits.
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.QuantumProof.Terminal

variable [Params]

open Security Concrete QuantumGame GraphCorrectness

variable {s w B : ℕ}

/-! ## The verifier's recovery of a public key -/

/-- The verifier's recovery of a layer's WOTS+C public key: the encoding decodes to a word, and the
public key is the hash of the chain ends walked from the signed values at the word's digits. -/
theorem layerLeaf_eq_some {g : QueryImpl HashSpec Id} {parameter : PublicParameter}
    {index : Index} {signature : Signature} {lay : Layer} {message : HashInput} {value : Digest}
    (hleaf : layerLeaf g parameter index signature lay message = some value) :
    ∃ word : Encoding,
      TargetSum.decodeOutput (g (Wots.encodingInput parameter lay (treeIndexAt index lay)
        (leafIndexAt index lay) message (signature.layers lay).counter)) = some word ∧
      value = truncateHash (g (tweakableHashInput parameter
        (.leaf lay (treeIndexAt index lay) (leafIndexAt index lay))
        (leafPayload fun chain => Chain.walkValue g parameter lay (treeIndexAt index lay)
          (leafIndexAt index lay) chain (word chain).val ((signature.layers lay).chainValues chain)
          (chainLength - 1 - (word chain).val)))) := by
  simp only [layerLeaf, otsLeaf, encode, evalWithAnswerFn_bind, Completeness.eval_oracleHash,
    evalWithAnswerFn_pure] at hleaf
  cases hword : TargetSum.decodeOutput (g (tweakableHashInput parameter
      (.encoding lay (treeIndexAt index lay) (leafIndexAt index lay))
      (message ++ bytesBE 4 (signature.layers lay).counter))) with
  | none =>
      rw [hword] at hleaf
      cases hleaf
  | some word =>
      rw [hword] at hleaf
      simp only [evalWithAnswerFn_bind, Completeness.eval_sequenceFin, leafHash,
        Completeness.eval_tweakableHash, evalWithAnswerFn_pure, Option.some.injEq] at hleaf
      exact ⟨word, hword, hleaf.symm⟩

/-! ## Chain positions -/

/-- The chain position of an active key at chain `i` and step `step`. -/
abbrev chainPosition (key : ActiveKey) (i : ChainIndex) (step : ChainStep) : Position :=
  .chain key.1.1 key.1.2.1 key.1.2.2 i step

/-- The value of a revealed secret slot. -/
theorem slotValue_revealed (v : Visible s w) (slot : HiddenSlot) :
    v.slotValue v.revealed slot = v.revealed slot := by
  unfold Visible.slotValue
  split <;> rfl

/-- The planted label of a chain position of an active key is the value of the digit its step
outputs. -/
theorem labelAt_chainPosition (v : Visible s w) (x : HiddenTable) (key : ActiveKey)
    (i : ChainIndex) (step : ChainStep) :
    v.labelAt x (chainPosition key i step) = v.slotValue x (.chain key i (ChainStep.next step)) := by
  simp only [Visible.labelAt, key.2, ↓reduceDIte]

/-- A chain position of an active key is planted. -/
theorem planted_chainPosition (key : ActiveKey) (i : ChainIndex) (step : ChainStep) :
    Planted (chainPosition key i step) :=
  key.2

/-- The hidden slot a chain position of an active key reads: the digit its step reads, when that
digit is below the prepared digit. -/
theorem hiddenEdge_chainPosition (v : Visible s w) (key : ActiveKey) (i : ChainIndex)
    (step : ChainStep) :
    v.hiddenEdge (chainPosition key i step) =
      if (ChainStep.input step).val < (v.prepared key i).val then
        some (.chain key i (ChainStep.input step))
      else none := by
  simp only [Visible.hiddenEdge, key.2, ↓reduceDIte, Visible.isHidden,
    decide_eq_true_eq, Fin.lt_def]

/-- The answers a hidden chain position of an active key forbids: the label of its output, unless
the digit its step outputs is hidden too. -/
theorem hiddenForbidden_chainPosition (v : Visible s w) (key : ActiveKey) (i : ChainIndex)
    (step : ChainStep) :
    v.hiddenForbidden (chainPosition key i step) =
      if (ChainStep.next step).val < (v.prepared key i).val then ∅
      else labelSet (v.labelAt v.revealed (chainPosition key i step)) := by
  simp only [Visible.hiddenForbidden, key.2, ↓reduceDIte, Visible.isHidden,
    decide_eq_true_eq, Fin.lt_def]

/-- The canonical input of a chain position of an active key: the value of the digit its step
reads. -/
theorem input_chainPosition (v : Visible s w) (x : HiddenTable) (key : ActiveKey)
    (i : ChainIndex) (step : ChainStep) :
    v.input x (chainPosition key i step) =
      tweakableHashInput v.publicKey.parameter (chainPosition key i step).domain
        (bytesLE hashBytes (answerLabel (v.slotValue x (.chain key i (ChainStep.input step))))) := by
  obtain ⟨j, hj⟩ := step
  cases j with
  | zero =>
      simp only [Visible.input, Graph.canonicalGraphInput, Graph.canonicalGraphSlots, chainPosition,
        ↓reduceIte, Visible.chainStart, key.2, ↓reduceDIte]
      erw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
  | succ j =>
      have hstep : ChainStep.next (⟨j, by omega⟩ : ChainStep) = ChainStep.input (⟨j + 1, hj⟩ : ChainStep) :=
        Fin.ext rfl
      simp only [Visible.input, Graph.canonicalGraphInput, Graph.canonicalGraphSlots, chainPosition,
        Position.children, Nat.add_one_ne_zero, ↓reduceIte, Nat.succ_pos, ↓reduceDIte,
        Nat.add_sub_cancel, List.map_cons, List.map_nil, labelAt_chainPosition, hstep]
      erw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl

/-- The last digit of a chain: its end. -/
def lastDigit : Digit := ⟨chainLength - 1, by have := two_le_chainLength; omega⟩

/-- The canonical input of the WOTS+C public key of an active key: the values of its chain
ends. -/
theorem input_keyLeaf (v : Visible s w) (x : HiddenTable) (key : ActiveKey) :
    v.input x (.leaf key.1.1 key.1.2.1 key.1.2.2) =
      tweakableHashInput v.publicKey.parameter (.leaf key.1.1 key.1.2.1 key.1.2.2)
        (leafPayload fun i => answerLabel (v.slotValue x (.chain key i lastDigit))) := by
  have hlast : ChainStep.next Position.lastChainStep = lastDigit := by
    apply Fin.ext
    simp only [ChainStep.next, Position.lastChainStep, lastDigit]
    have := two_le_chainLength
    omega
  simp only [Visible.input, Graph.canonicalGraphInput, Graph.canonicalGraphSlots,
    Position.children, Position.domain, List.map_ofFn, leafPayload]
  congr 2
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, answerLabel]
  rw [labelAt_chainPosition, hlast]

/-! ## The frontier -/

/-- **The frontier excludes lower digits.** A walk of chain `i` of an active key from digit `start`
that reaches the revealed value of a digit at or above the prepared digit starts at or above the
prepared digit, from the revealed value of `start`. -/
theorem chain_descent (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B) (key : ActiveKey)
    (i : ChainIndex) (start : Digit) (value : Digest) :
    ∀ (steps : ℕ) (target : Digit), target.val = start.val + steps →
      (v.prepared key i).val ≤ target.val →
      Chain.walkValue (routedAnswers v h f) v.publicKey.parameter key.1.1 key.1.2.1 key.1.2.2 i
          start.val value steps = answerLabel (v.revealed (.chain key i target)) →
      (v.prepared key i).val ≤ start.val ∧ value = answerLabel (v.revealed (.chain key i start)) := by
  intro steps
  induction steps with
  | zero =>
      intro target htarget hprepared hwalk
      obtain rfl : target = start := Fin.ext htarget
      exact ⟨hprepared, hwalk⟩
  | succ steps ih =>
      intro target htarget hprepared hwalk
      have hrange : start.val + steps < chainLength - 1 := by have := target.isLt; omega
      set step : ChainStep := ⟨start.val + steps, hrange⟩
      have hnext : (ChainStep.next step) = target := Fin.ext (by simp [step, ChainStep.next, htarget]; omega)
      have hn := hashBytes_eq
      have hlen : (bytesLE hashBytes (Chain.walkValue (routedAnswers v h f) v.publicKey.parameter
          key.1.1 key.1.2.1 key.1.2.2 i start.val value steps)).length ≠ 2 * hashBytes + 56 := by
        erw [bytesLE_length]; omega
      have hfit : (tweakableHashInput v.publicKey.parameter (chainPosition key i step).domain
          (bytesLE hashBytes (Chain.walkValue (routedAnswers v h f) v.publicKey.parameter
            key.1.1 key.1.2.1 key.1.2.2 i start.val value steps))).length ≤ 688 := by
        rw [tweakableHashInput_length_eq]; erw [bytesLE_length]; omega
      rw [Chain.walkValue_succ _ _ _ _ _ _ _ _ _ hrange] at hwalk
      change truncateHash (routedAnswers v h f (tweakableHashInput v.publicKey.parameter
        (chainPosition key i step).domain _)) = _ at hwalk
      have hlabel : answerLabel (v.revealed (.chain key i target)) =
          answerLabel (v.labelAt v.revealed (chainPosition key i step)) := by
        rw [labelAt_chainPosition, slotValue_revealed, hnext]
      by_cases hhidden : start.val + steps < (v.prepared key i).val
      · have hedge : v.hiddenEdge (chainPosition key i step) =
            some (.chain key i (ChainStep.input step)) := by
          rw [hiddenEdge_chainPosition, ite_eq_left (show (ChainStep.input step).val < _ from hhidden)]
        have hforbidden : v.hiddenForbidden (chainPosition key i step) =
            labelSet (v.labelAt v.revealed (chainPosition key i step)) := by
          rw [hiddenForbidden_chainPosition, hnext, ite_eq_right (by omega)]
        exact (truncateHash_ne_of_hiddenEdge v h f (planted_chainPosition key i step) hedge
          hforbidden hlen hfit (hwalk.trans hlabel)).elim
      · have hedge : v.hiddenEdge (chainPosition key i step) = none := by
          rw [hiddenEdge_chainPosition, ite_eq_right (show ¬(ChainStep.input step).val < _ from hhidden)]
        have heq := tweakable_eq_input v h f (planted_chainPosition key i step) hedge hlen hfit
          (hwalk.trans hlabel)
        rw [input_chainPosition, slotValue_revealed] at heq
        have hprev := bytesLE_injective (tweakableInput_injective heq).2.2
        exact ih ⟨start.val + steps, by omega⟩ rfl (Nat.le_of_not_lt hhidden) (by
          rw [hprev]
          rfl)

/-! ## The prepared word -/

/-- The prepared word of a key is a codeword. -/
theorem prepared_valid (v : Visible s w) (key : ActiveKey) :
    TargetSum.Valid (v.prepared key) := by
  unfold Visible.prepared
  cases hsel : v.selection key with
  | none => exact ReferenceChoice.dummyWord_valid
  | some found =>
      obtain ⟨trial, -, htrial⟩ := List.exists_of_findSome?_eq_some hsel
      obtain ⟨word, hword, rfl⟩ := Option.map_eq_some_iff.mp htrial
      exact EncodingCode.decode_valid hword

/-- **The antichain.** A codeword that dominates the prepared word digitwise is the prepared
word: both have the digit sum `T`. -/
theorem word_eq_prepared (v : Visible s w) (key : ActiveKey) {word : Encoding}
    (hvalid : TargetSum.Valid word) (hge : ∀ i, (v.prepared key i).val ≤ (word i).val) :
    word = v.prepared key := by
  have hsum : ∑ i, (v.prepared key i).val = ∑ i, (word i).val :=
    (prepared_valid v key).trans hvalid.symm
  have hall := (Finset.sum_eq_sum_iff_of_le fun i _ => hge i).mp hsum
  exact funext fun i => Fin.ext (hall i (Finset.mem_univ i)).symm

/-! ## Encodings -/

/-- **Encodings.** An encoding of an active key, on an `n`-byte message, whose answer decodes to the
prepared word is a planted trial of well-formed visible data: the message is the key's message,
and the key's successful trial has the counter. -/
theorem trial_of_decode_prepared (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    (hv : v.WellFormed) (key : ActiveKey) {message : HashInput}
    (hmsg : message.length = hashBytes) {counter : Counter}
    (hdecode : TargetSum.decodeOutput (routedAnswers v h f (Wots.encodingInput
      v.publicKey.parameter key.1.1 key.1.2.1 key.1.2.2 message counter)) =
        some (v.prepared key)) :
    message = v.keyMessage key ∧ v.selection key = some (counter, v.prepared key) := by
  have hn := hashBytes_eq
  have hlen := encodingInput_length v.publicKey.parameter key.1.1 key.1.2.1 key.1.2.2 hmsg counter
  have hfit : (Wots.encodingInput v.publicKey.parameter key.1.1 key.1.2.1 key.1.2.2 message
      counter).length ≤ 688 := by
    omega
  rw [routedAnswers_apply v h f hfit] at hdecode
  have htrial := trialAnswer_of_row_encoding v h f (row_encodingInput v key hmsg counter) hdecode
  rw [domCell_bytes hfit, Visible.trialAnswer] at htrial
  obtain ⟨trial, hfind, hanswer⟩ := Option.map_eq_some_iff.mp htrial
  have hinput := List.find?_some hfind
  simp only [decide_eq_true_eq] at hinput
  obtain ⟨hmessage, hcounter⟩ := Wots.encodingInput_injective _ _ _ _ hinput
  have hword : TargetSum.decodeOutput (lowAnswer trial.2) = some (v.prepared key) := by
    rw [hanswer]; exact hdecode
  obtain ⟨hsel, -⟩ := v.selection_of_mem_trials (hv.trials key).choose_spec
    (List.mem_of_find?_eq_some hfind) hword
  exact ⟨hmessage.symm, hcounter ▸ hsel⟩

/-- **Exhausted keys reject.** No encoding of an active key whose planted search is exhausted
decodes to its prepared word under an allowed table. -/
theorem exhausted_rejects (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    (hv : v.WellFormed) (key : ActiveKey) (hexhausted : v.selection key = none)
    {message : HashInput} (hmsg : message.length = hashBytes) (counter : Counter) :
    TargetSum.decodeOutput (routedAnswers v h f (Wots.encodingInput
      v.publicKey.parameter key.1.1 key.1.2.1 key.1.2.2 message counter)) ≠
        some (v.prepared key) := fun hdecode => by
  have := (trial_of_decode_prepared v h f hv key hmsg hdecode).2
  rw [hexhausted] at this
  cases this

/-! ## The layer -/

/-- **A WOTS+C layer.** A recovered public key, on an `n`-byte message, with the planted label of
the public key of the key of layer `lay` on the path of a kept instance `i` pins the layer's
signature: the message is the key's message, the counter is the planted counter of the key's
successful trial, and each chain value is the revealed value at the prepared digit. -/
theorem wots_canonical (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    (hv : v.WellFormed) (i : Kept) {signature : Signature} {lay : Layer} {message : HashInput}
    (hmsg : message.length = hashBytes) {value : Digest}
    (hleaf : layerLeaf (routedAnswers v h f) v.publicKey.parameter i.1 signature lay message =
      some value)
    (hvalue : value = answerLabel (v.labels
      (.leaf lay (treeIndexAt i.1 lay) (leafIndexAt i.1 lay)))) :
    message = v.keyMessage (keyAt i lay) ∧
      v.selection (keyAt i lay) = some ((signature.layers lay).counter, v.prepared (keyAt i lay)) ∧
      (signature.layers lay).chainValues =
        fun c => answerLabel (v.revealed (.chain (keyAt i lay) c (v.prepared (keyAt i lay) c))) := by
  set key := keyAt i lay
  obtain ⟨word, hdecode, hread⟩ := layerLeaf_eq_some hleaf
  have hn := hashBytes_eq
  have hpayload : ∀ endpoints : ChainIndex → Digest,
      (leafPayload endpoints).length = hashBytes * numChains := fun endpoints => by
    simp only [leafPayload, Graph.flatMap_digests_length, List.length_ofFn]
  have hchains := numChains_eq
  have hlen := hpayload fun chain => Chain.walkValue (routedAnswers v h f) v.publicKey.parameter
    lay (treeIndexAt i.1 lay) (leafIndexAt i.1 lay) chain (word chain).val
    ((signature.layers lay).chainValues chain) (chainLength - 1 - (word chain).val)
  have hfit : (tweakableHashInput v.publicKey.parameter (.leaf key.1.1 key.1.2.1 key.1.2.2)
      (leafPayload fun chain => Chain.walkValue (routedAnswers v h f) v.publicKey.parameter
        lay (treeIndexAt i.1 lay) (leafIndexAt i.1 lay) chain (word chain).val
        ((signature.layers lay).chainValues chain)
        (chainLength - 1 - (word chain).val))).length ≤ 688 := by
    rw [tweakableHashInput_length_eq, hlen, hn, hchains]
  have heq := tweakable_eq_input (p := .leaf key.1.1 key.1.2.1 key.1.2.2) v h f key.2 rfl
    (by rw [hlen, hn, hchains]; omega) hfit (hread.symm.trans hvalue)
  rw [input_keyLeaf] at heq
  have hends := Wots.leafPayload_injective (tweakableInput_injective heq).2.2
  have hchain : ∀ i, (v.prepared key i).val ≤ (word i).val ∧
      (signature.layers lay).chainValues i = answerLabel (v.revealed (.chain key i (word i))) := by
    intro i
    have hend := congrFun hends i
    rw [slotValue_revealed] at hend
    exact chain_descent v h f key i (word i) _ _ lastDigit
      (by simp only [lastDigit]; have := (word i).isLt; omega) (by
        have := (v.prepared key i).isLt; simp only [lastDigit]; omega) hend
  have hword := word_eq_prepared v key (EncodingCode.decode_valid hdecode) fun i => (hchain i).1
  rw [hword] at hdecode hchain
  obtain ⟨hmessage, hsel⟩ := trial_of_decode_prepared v h f hv key hmsg hdecode
  exact ⟨hmessage, hsel, funext fun i => (hchain i).2⟩

end leanSphincs.QuantumProof.Terminal
