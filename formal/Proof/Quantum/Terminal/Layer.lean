/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Terminal.Fors

/-!
# Recovering one verified hypertree layer

Backward traversal of a matching tree root reaches a planted leaf. At
the top layer this also proves that the digest selected a kept index.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.Terminal
open Security Concrete Completeness QuantumGame ScanBank
variable [Params] {B L : ℕ}
variable (v : Visible signatureLimit L) (h : SlotHistory) (f : AllowedTable v B)

open GraphCorrectness

theorem leaf_active (l : Layer) (t : TreeIndex) (a : LeafIndex)
    (hr : Reach (.leaf l t a)) (m : HashInput) (c : Counter) (vals : ChainIndex → Digest)
    (he : evalWithAnswerFn (routedAnswers v h f) (otsLeaf v.publicKey.parameter
      l t a m c vals) = some (label v (.leaf l t a))) :
    PrunedGraph.KeyActive l t a := by
  cases hc : evalWithAnswerFn (routedAnswers v h f)
      (encode v.publicKey.parameter l t a m c) with
  | none =>
    simp only [otsLeaf, evalWithAnswerFn_bind, hc, evalWithAnswerFn_pure] at he
    contradiction
  | some word =>
    let ends := fun j => evalWithAnswerFn (routedAnswers v h f)
      (recoverChain v.publicKey.parameter l t a j (word j) (vals j))
    have hn := hashBytes_eq
    have hl : (leafPayload ends).length = 648 := by
      rw [leafPayload, Graph.flatMap_digests_length, List.length_ofFn, numChains_eq, hn]
    simp only [otsLeaf, evalWithAnswerFn_bind, hc, eval_sequenceFin, evalWithAnswerFn_pure,
      Option.some.injEq, leafHash, eval_tweakableHash] at he
    exact reach_planted v h f _ hr (leafPayload ends) (by omega) hl.le he

def treeTop (l : Layer) (t : TreeIndex) :=
  treePosition l t (layerHeight l) (layerHeight_le _) ⟨0, Nat.two_pow_pos _⟩

theorem at_root (x : Index) (l : Layer) (t : TreeIndex) :
    treeAt l t (leafIndexAt x l) (layerHeight l) le_rfl = treeTop l t := by
  have e : ancestor (leafIndexAt x l) (layerHeight l) =
      (⟨0,Nat.two_pow_pos _⟩ : LeafIndex) := Fin.ext (Nat.div_eq_of_lt (leafIndexAt_lt x l))
  rw [treeAt, e]
  rfl

theorem tree_label (l : Layer) (t : TreeIndex) :
    label v (treeTop l t) = v.data.treeRoot l t := by
  change label v (treePosition l t (layerHeight l) (layerHeight_le _) _) =
    answerLabel (v.labels (treePosition l t (layerHeight l) (layerHeight_le _) _))
  suffices ∀ n (hn : n ≤ maxLayerHeight) (a : LeafIndex),
      label v (treePosition l t n hn a) = answerLabel (v.labels (treePosition l t n hn a)) from
    this _ _ _
  intro n hn a
  cases n <;> rfl

theorem sibling_label (l : Layer) (t : TreeIndex) (a : LeafIndex) (j : Fin (layerHeight l)) :
    label v (treeSibling l t a j.val j.isLt) = v.data.treePath l t a j := by
  obtain ⟨n,hn⟩ := j
  cases n <;> rfl

variable (x : Index) (σ : Signature) (l : Layer) (m : HashInput)

theorem fold_back (ht : Planted (treeTop l (treeIndexAt x l)))
    (hs : ∃ d, layerLeaf (routedAnswers v h f) v.publicKey.parameter x σ l m = some d)
    (he : layerFold (routedAnswers v h f) v.publicKey.parameter x σ l
      ((layerLeaf (routedAnswers v h f) v.publicKey.parameter x σ l m).getD 0) =
      v.data.treeRoot l (treeIndexAt x l)) :
    PrunedGraph.KeyActive l (treeIndexAt x l) (leafIndexAt x l) ∧
    layerLeaf (routedAnswers v h f) v.publicKey.parameter x σ l m =
      some (label v (.leaf l (treeIndexAt x l) (leafIndexAt x l))) ∧
    (σ.layers l).path = v.data.treePath l (treeIndexAt x l) (leafIndexAt x l) := by
  obtain ⟨d,hd⟩ := hs
  rw [hd, Option.getD_some, layerFold, ← merkleFold_treeFold, ← tree_label,
    ← at_root x] at he
  rw [← at_root x] at ht
  obtain ⟨hr,hv,hp⟩ := path_back v h f (treePath v l (treeIndexAt x l) (leafIndexAt x l))
    (signaturePath σ l) d _ le_rfl (Or.inl ht) he
  have hz : ancestor (leafIndexAt x l) 0 = leafIndexAt x l := Fin.ext (by simp [ancestor])
  change Reach (treeAt l (treeIndexAt x l) (leafIndexAt x l) 0 (Nat.zero_le _)) at hr
  change d = label v (treeAt l (treeIndexAt x l) (leafIndexAt x l) 0 (Nat.zero_le _)) at hv
  rw [treeAt, hz, treePosition] at hr hv
  rw [hv] at hd
  refine ⟨leaf_active v h f _ _ _ hr m _ _ hd, hd, ?_⟩
  funext j
  have e := hp j.val j.isLt
  rw [signaturePath, dite_eq_left j.isLt] at e
  exact e.trans (sibling_label v _ _ _ j)

theorem top_landed (wf : v.WellFormed)
    (hs : ∃ d, layerLeaf (routedAnswers v h f) v.publicKey.parameter x σ topLayer m = some d)
    (he : layerFold (routedAnswers v h f) v.publicKey.parameter x σ topLayer
      ((layerLeaf (routedAnswers v h f) v.publicKey.parameter x σ topLayer m).getD 0) =
      v.publicKey.root) : Landed x := by
  have ht : Planted (treeTop topLayer (treeIndexAt x topLayer)) := by
    rw [treeIndexAt_top, treeTop, PlantGraph.tree_planted]
    simpa only [spineIndex, Nat.zero_div] using spinePosition_active _ (keptHeight_le topLayer)
      (layerHeight_le _)
  have er : v.publicKey.root = v.data.treeRoot topLayer (treeIndexAt x topLayer) := by
    rw [treeIndexAt_top, wf.root]
    rfl
  have hk := (fold_back v h f x σ topLayer m ht hs (he.trans er)).1
  exact landed_of_kept_top x ((PrunedGraph.keyActive_iff _ _ _).mp hk).2.1

end leanSphincs.QuantumProof.Terminal
