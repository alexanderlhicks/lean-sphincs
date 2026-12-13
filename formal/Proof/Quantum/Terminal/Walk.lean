/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Terminal.Layer

/-!
# From the public root to the FORS key

The verifier walks up the layers. Induction in the opposite direction
recovers each selected counter, chain value and authentication path.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.Terminal
open Security Concrete Completeness QuantumGame ScanBank
variable [Params] {B L : ℕ}
variable (v : Visible signatureLimit L) (h : SlotHistory) (f : AllowedTable v B)

variable (i : Kept) (σ : Signature) (key : ForsKey)

noncomputable def selected (l : Layer) : Counter × Encoding :=
  ((σ.layers l).counter, v.prepared (keyAt i l))

noncomputable def parts : (l : Layer) → LayerSignature l :=
  GraphView.layerSignatures v.data i.1 (selected v i σ)
    (fun l c => digitValue v (keyAt i l) c (v.prepared (keyAt i l) c))

structure Checked (n : ℕ) : Prop where
  message : walkMessage (routedAnswers v h f) v.publicKey.parameter i.1 σ key n =
    v.keyMessage (keyAt i (layerUp n))
  counter : v.selection (keyAt i (layerUp n)) = some (selected v i σ (layerUp n))
  part : σ.layers (layerUp n) = parts v i σ (layerUp n)

def Success (x : Index) (n : ℕ) : Prop :=
  ∃ d, layerLeaf (routedAnswers v h f) v.publicKey.parameter x σ (layerUp n)
    (walkMessage (routedAnswers v h f) v.publicKey.parameter x σ key n) = some d

theorem walk_landed (wf : v.WellFormed) (x : Index)
    (hs : Success v h f σ key x (numLayers-1))
    (he : walkFold (routedAnswers v h f) v.publicKey.parameter x σ key (numLayers-1) =
      v.publicKey.root) : Landed x := by
  rw [Success, layerUp_top] at hs
  rw [walkFold, layerUp_top] at he
  exact top_landed v h f x σ _ wf hs he

theorem check_layer (wf : v.WellFormed) (n : ℕ)
    (hs : Success v h f σ key i.1 n)
    (he : walkFold (routedAnswers v h f) v.publicKey.parameter i.1 σ key n =
      v.data.treeRoot (layerUp n) (treeIndexAt i.1 (layerUp n))) :
    Checked v h f i σ key n := by
  let l := layerUp n
  let k := keyAt i l
  let m := walkMessage (routedAnswers v h f) v.publicKey.parameter i.1 σ key n
  have ht : Planted (treeTop l (treeIndexAt i.1 l)) := by
    rw [← at_root i.1, treeAt, PlantGraph.tree_planted]
    exact GraphCorrectness.tree_path_active l _ _ k.2 _ le_rfl
  obtain ⟨_,hleaf,hpath⟩ := fold_back v h f i.1 σ l m ht hs he
  have hm : m.length = hashBytes := by
    unfold m
    cases n <;> rw [walkMessage] <;> exact bytesLE_length _ _
  obtain ⟨hmsg,hcounter,hvals⟩ := ots v h f wf k m hm (σ.layers l).counter
    (σ.layers l).chainValues hleaf
  refine ⟨hmsg,hcounter,?_⟩
  exact congrArg₂ (LayerSignature.mk (lay := l) (σ.layers l).counter) hvals hpath

theorem next_message (n : ℕ) (hn : n < numLayers-1) :
    v.keyMessage (keyAt i (layerUp (n+1))) =
      rootPayload (v.data.treeRoot (layerUp n) (treeIndexAt i.1 (layerUp n))) := by
  let l := layerUp (n+1)
  have hl : l.val + 1 < numLayers := by simp only [l,layerUp]; omega
  have hl' : (⟨l.val + 1,hl⟩ : Layer) = layerUp n := by
    apply Fin.ext
    simp only [l,layerUp]
    omega
  change v.data.keyMessage l (treeIndexAt i.1 l) (leafIndexAt i.1 l) = _
  rw [GraphView.PublicData.keyMessage, dite_eq_left hl, childTree_path_above _ _ hl, hl']

theorem bottom_message :
    v.keyMessage (keyAt i (layerUp 0)) = rootPayload (v.data.forsKey i.1) := by
  have hl : ¬bottomLayer.val + 1 < numLayers := by simp only [bottomLayer]; omega
  change v.data.keyMessage bottomLayer (treeIndexAt i.1 bottomLayer) (leafIndexAt i.1 bottomLayer) = _
  rw [GraphView.PublicData.keyMessage, dite_eq_right hl, childTree_path_bottom]

theorem all_layers (wf : v.WellFormed)
    (hs : ∀ n, n < numLayers → Success v h f σ key i.1 n)
    (he : walkFold (routedAnswers v h f) v.publicKey.parameter i.1 σ key (numLayers-1) =
      v.publicKey.root) :
    key = v.data.forsKey i.1 ∧
      (∀ l, v.selection (keyAt i l) = some (selected v i σ l)) ∧ σ.layers = parts v i σ := by
  have hn := Params.numLayers_pos
  have good (n : ℕ) (hN : n < numLayers) : Checked v h f i σ key n := by
    refine Nat.decreasingInduction' (motive := Checked v h f i σ key) (n := numLayers-1)
      ?_ (by omega) ?_
    · intro j hj _ ih
      apply check_layer v h f i σ key wf j (hs j (by omega))
      have e := ih.message.trans (next_message v i j hj)
      rw [walkMessage_succ] at e
      exact bytesLE_injective e
    · apply check_layer v h f i σ key wf _ (hs _ (by omega))
      rw [he, layerUp_top, treeIndexAt_top, wf.root]
      rfl
  have every (l : Layer) : v.selection (keyAt i l) = some (selected v i σ l) ∧
      σ.layers l = parts v i σ l := by
    obtain ⟨j,rfl⟩ := layerUp_bijective.2 l
    exact ⟨(good _ j.isLt).counter,(good _ j.isLt).part⟩
  have e := (good 0 hn).message.trans (bottom_message v i)
  rw [walkMessage] at e
  exact ⟨bytesLE_injective e,fun l => (every l).1,funext fun l => (every l).2⟩

end leanSphincs.QuantumProof.Terminal
