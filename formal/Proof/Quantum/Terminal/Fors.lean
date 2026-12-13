/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Terminal.Paths

/-!
# Recovering the FORS opening

Matching the committed FORS key determines all selected roots, the path
of each root, and a revealed secret at every selected leaf.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.Terminal
open Security Concrete Completeness QuantumGame ScanBank
variable [Params] {B L : ℕ}
variable (v : Visible signatureLimit L) (h : SlotHistory) (f : AllowedTable v B)

theorem fors_leaf (i : Kept) (tr : FTree) (u : FLeaf) (s : Digest)
    (he : Fors.leafValue (routedAnswers v h f) v.publicKey.parameter i.1 tr u s =
      label v (.fleaf i.1 tr u)) :
    u ∈ openedLeaves v.tape i tr ∧ s = answerLabel (v.revealed (.fors i tr u)) := by
  rw [Fors.leafValue, forsLeafHash, eval_tweakableHash] at he
  have hl : (bytesLE hashBytes s).length = hashBytes := bytesLE_length _ _
  have hn := hashBytes_eq
  obtain ⟨hh,hb⟩ := public_payload v h f (.fleaf i.1 tr u) i.2
    (by intro _ _ _ _ _ e; cases e) (bytesLE hashBytes s) (by omega) (by omega) he
  simp [Visible.hiddenEdge, i.2, Visible.isHidden] at hh
  simp only [slots, Graph.canonicalGraphSlots, Visible.forsSecret, dite_eq_left i.2,
    revealed_value] at hb
  change bytesLE hashBytes s = bytesLE hashBytes (answerLabel (v.revealed (.fors i tr u))) ++ [] at hb
  rw [List.append_nil] at hb
  exact ⟨hh, bytesLE_injective hb⟩

theorem fors_path_label (i : Kept) (tr : FTree) (u : FLeaf) (j : Fin forsHeight) :
    label v (forsSibling i tr u j.val j.isLt) =
      GraphView.treePathOf v.data i.1 tr u (answerLabel (v.labels (.fleaf i.1 tr (sib u)))) j := by
  obtain ⟨j,hj⟩ := j
  cases j with
  | zero =>
    simp only [GraphView.treePathOf, ↓reduceIte, forsSibling, ancestor, pow_zero,
      Nat.div_one]
    rfl
  | succ j =>
    simp only [GraphView.treePathOf, Nat.succ_ne_zero, ↓reduceIte, Visible.data,
      GraphView.publicData]
    rfl

theorem fors_tree (i : Kept) (tr : FTree) (u : FLeaf) (a : TreeOpening)
    (he : Fors.rootReached (routedAnswers v h f) v.publicKey.parameter i.1 tr u a.secret a.path =
      label v (Position.froot i.1 tr)) :
    u ∈ openedLeaves v.tape i tr ∧
    a = ⟨answerLabel (v.revealed (.fors i tr u)), GraphView.treePathOf v.data i.1 tr u
      (answerLabel (v.labels (.fleaf i.1 tr (sib u))))⟩ := by
  let d := Fors.leafValue (routedAnswers v h f) v.publicKey.parameter i.1 tr u a.secret
  rw [Fors.rootReached, ← Fors.merkleFold_forsFold _ _ _ _ _ _ le_rfl, ← fors_last i tr u] at he
  obtain ⟨_,hl,hp⟩ := path_back v h f (forsPath v i tr u) (Fors.extendPath a.path)
    d forsHeight le_rfl (Or.inl (fors_active i tr u _ _)) he
  change d = label v (forsAt i tr u 0 (Nat.zero_le _)) at hl
  have hz : ancestor u 0 = u := Fin.ext (by simp [ancestor])
  rw [forsAt, hz, GraphCorrectness.forsPosition] at hl
  obtain ⟨hm,hs⟩ := fors_leaf v h f i tr u a.secret hl
  refine ⟨hm,congrArg₂ TreeOpening.mk hs ?_⟩
  funext j
  have e := hp j.val j.isLt
  rw [Fors.extendPath, dite_eq_left j.isLt] at e
  exact e.trans (fors_path_label v i tr u j)

theorem fors_roots (shape : KeyShape) (i : Kept) (leaves : FTree → FLeaf)
    (a : FTree → TreeOpening)
    (he : evalWithAnswerFn (routedAnswers v h f)
      (forsRecover v.publicKey.parameter i.1 leaves a) = v.data.forsKey i.1) :
    (∀ tr, leaves tr ∈ openedLeaves v.tape i tr) ∧ a = v.forsOpening i leaves := by
  let roots := Fors.roots (routedAnswers v h f) v.publicKey.parameter i.1 leaves a
  rw [Fors.eval_forsRecover] at he
  have hn := hashBytes_eq
  have hl : (rootsPayload roots).length = 288 := by
    rw [rootsPayload, Graph.flatMap_digests_length, List.length_ofFn, shape.forsTrees_eq, hn]
  have hb := (public_payload v h f (.froots i.1) i.2 (by intro _ _ _ _ _ e; cases e)
    (rootsPayload roots) (by omega) (by omega) he).2
  simp only [slots, Graph.canonicalGraphSlots, Position.children, List.map_ofFn] at hb
  have hr : roots = fun tr => label v (Position.froot i.1 tr) :=
    rootsPayload_injective hb
  have hx (tr : FTree) := fors_tree v h f i tr (leaves tr) (a tr) (congrFun hr tr)
  exact ⟨fun tr => (hx tr).1,funext fun tr => (hx tr).2⟩

end leanSphincs.QuantumProof.Terminal
