/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Terminal.Binding

/-!
# Recovering a WOTS+C opening

Walking back from the endpoints bounds every candidate digit below by its
prepared digit. Equality of target sums then identifies the entire word.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.Terminal
open Security Concrete Completeness QuantumGame ScanBank
variable [Params] {B L : ℕ}
variable (v : Visible signatureLimit L) (h : SlotHistory) (f : AllowedTable v B)

theorem valid_prepared_word (k : ActiveKey) : TargetSum.Valid (v.prepared k) := by
  unfold Visible.prepared
  cases hs : v.selection k with
  | none => exact ReferenceChoice.dummyWord_valid
  | some pair =>
    unfold Visible.selection at hs
    obtain ⟨a,_,ha⟩ := List.exists_of_findSome?_eq_some hs
    obtain ⟨word,hd,rfl⟩ := Option.map_eq_some_iff.mp ha
    exact EncodingCode.decode_valid hd

theorem same_word (k : ActiveKey) (word : Encoding) (hv : TargetSum.Valid word)
    (hle : ∀ c, v.prepared k c ≤ word c) : word = v.prepared k := by
  have he : (∑ c, (v.prepared k c).val) = ∑ c, (word c).val :=
    (valid_prepared_word v k).trans hv.symm
  funext c
  exact Fin.ext (((Finset.sum_eq_sum_iff_of_le (fun i _ => Fin.le_def.mp (hle i))).mp he
    c (Finset.mem_univ _)).symm)

noncomputable abbrev walk (k : ActiveKey) (c : ChainIndex) (d : Digit) (val : Digest) :=
  Chain.walkValue (routedAnswers v h f) v.publicKey.parameter k.1.1 k.1.2.1 k.1.2.2 c d.val val

theorem walk_back (k : ActiveKey) (c : ChainIndex) (d : Digit) (val : Digest) (n : ℕ)
    (hn : d.val + n < chainLength) (hv : v.prepared k c ≤ (⟨d.val + n,hn⟩ : Digit))
    (he : walk v h f k c d val n = digitValue v k c ⟨d.val + n,hn⟩) :
    v.prepared k c ≤ d ∧ val = digitValue v k c d := by
  induction n with
  | zero =>
    refine ⟨hv,?_⟩
    simpa only [walk, Chain.walkValue, chainWalk, evalWithAnswerFn_pure, Nat.add_zero] using he
  | succ n ih =>
    have hj : d.val + n < chainLength - 1 := by omega
    rw [walk, Chain.walkValue_succ _ _ _ _ _ _ _ _ _ hj] at he
    have e := chain_step v h f k c ⟨d.val+n,hj⟩ (walk v h f k c d val n) hv he
    exact ih (by omega) e.1 e.2

def last : Digit := ⟨chainLength - 1, by have := two_le_chainLength; omega⟩

theorem recover_value (k : ActiveKey) (c : ChainIndex) (d : Digit) (val : Digest)
    (he : evalWithAnswerFn (routedAnswers v h f)
      (recoverChain v.publicKey.parameter k.1.1 k.1.2.1 k.1.2.2 c d val) = digitValue v k c last) :
    v.prepared k c ≤ d ∧ val = digitValue v k c d := by
  let n := chainLength - 1 - d.val
  have hn : d.val + n < chainLength := by unfold n; omega
  have heq : (⟨d.val + n,hn⟩ : Digit) = last := by
    apply Fin.ext
    simp only [last, n]
    omega
  apply walk_back v h f k c d val n hn
  · rw [heq, Fin.le_def]
    simp only [last]
    omega
  · rw [heq]
    exact he

abbrev leafPos (k : ActiveKey) := Position.leaf k.1.1 k.1.2.1 k.1.2.2

theorem leaf_slots (k : ActiveKey) :
    slots v (leafPos k) = List.ofFn (fun c => digitValue v k c last) := by
  simp only [slots, Graph.canonicalGraphSlots, Position.children, List.map_ofFn]
  congr 1
  funext c
  have e : ChainStep.next Position.lastChainStep = last := by
    apply Fin.ext
    simp only [ChainStep.next, Position.lastChainStep, last]
    have := two_le_chainLength
    omega
  exact (chain_label v k c Position.lastChainStep).trans (congrArg (digitValue v k c) e)

theorem endpoints (k : ActiveKey) (ends : ChainIndex → Digest)
    (he : read v h f (leafPos k) (leafPayload ends) = answerLabel (v.labels (leafPos k))) :
    ends = fun c => digitValue v k c last := by
  have hn := hashBytes_eq
  have hl : (leafPayload ends).length = 648 := by
    rw [leafPayload, Graph.flatMap_digests_length, List.length_ofFn, numChains_eq, hn]
  have hb := (public_payload v h f (leafPos k) k.2 (by intro _ _ _ _ _ e; cases e)
    (leafPayload ends) (by omega) hl.le he).2
  rw [leaf_slots] at hb
  exact Wots.leafPayload_injective hb

theorem ots (wf : v.WellFormed) (k : ActiveKey) (m : HashInput) (hm : m.length = hashBytes)
    (counter : Counter) (vals : ChainIndex → Digest)
    (he : evalWithAnswerFn (routedAnswers v h f) (otsLeaf v.publicKey.parameter
      k.1.1 k.1.2.1 k.1.2.2 m counter vals) = some (answerLabel (v.labels (leafPos k)))) :
    m = v.keyMessage k ∧ v.selection k = some (counter, v.prepared k) ∧
      vals = fun c => digitValue v k c (v.prepared k c) := by
  let a := routedAnswers v h f
  let p := v.publicKey.parameter
  cases hc : evalWithAnswerFn a (encode p k.1.1 k.1.2.1 k.1.2.2 m counter) with
  | none =>
    change evalWithAnswerFn a (otsLeaf p _ _ _ m counter vals) = _ at he
    simp only [otsLeaf, evalWithAnswerFn_bind, hc, evalWithAnswerFn_pure] at he
    contradiction
  | some word =>
    let ends := fun c => evalWithAnswerFn a
      (recoverChain p k.1.1 k.1.2.1 k.1.2.2 c (word c) (vals c))
    have hends : read v h f (leafPos k) (leafPayload ends) =
        answerLabel (v.labels (leafPos k)) := by
      change evalWithAnswerFn a (otsLeaf p _ _ _ m counter vals) = _ at he
      simp only [otsLeaf, evalWithAnswerFn_bind, hc, eval_sequenceFin,
        evalWithAnswerFn_pure, Option.some.injEq, leafHash, eval_tweakableHash] at he
      exact he
    have ha := endpoints v h f k ends hends
    have hv (c : ChainIndex) := recover_value v h f k c (word c) (vals c) (congrFun ha c)
    have hd := Wots.decode_of_encode _ _ _ _ _ _ _ _ hc
    have hw := same_word v k word (EncodingCode.decode_valid hd) (fun c => (hv c).1)
    rw [hw] at hd
    have ht := trial_selected v h f wf k hm counter hd
    exact ⟨ht.1,ht.2,funext fun c => (hv c).2.trans (congrArg (digitValue v k c) (congrFun hw c))⟩

end leanSphincs.QuantumProof.Terminal
