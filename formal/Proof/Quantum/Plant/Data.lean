/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Tables

/-!
# Honest data used by the visible signer

Only the graph data reached by landed indices need to match. Boundary
siblings use the surrogate values, and FORS siblings use the planted leaves.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.PlantGraph
open Security Security.Graph Security.PrunedGraph Security.GraphCorrectness Concrete QuantumGame
variable [Params] {B L : ℕ}

noncomputable abbrev data (d : SeededReg B) := GraphView.publicData (labels d)

noncomputable abbrev coords (d : SeededReg B) :=
  HiddenGraph.coordinates d.chainStarts d.forsSecrets (labels d)

theorem tag_at (d : SeededReg B) (pad : Labels) (p : Position) (hp : Planted p)
    (hn : ∀ l t i c j, p ≠ .chain l t i c j) :
    lowAnswer (plantedLabels d pad p) = labels d p := by
  rw [labels, keep d _ (fun he => he.2 hp)]
  cases p with
  | chain => exact absurd rfl (hn _ _ _ _ _)
  | _ => simp [plantedLabels, hp]

theorem surrogate_label (d : SeededReg B) (pad : Labels) (sp : SurrogatePosition) :
    answerLabel (plantedLabels d pad (surrogatePosition sp)) =
      truncateHash (labels d (surrogatePosition sp)) := by
  let _ := shake d
  have hb : boundary (surrogates d.parameter d.1) (surrogatePosition sp) =
      some (surrogates d.parameter d.1 sp.1) := by
    rw [boundary_eq, surrogateAt_surrogatePosition]
    rfl
  have hn : ¬ Planted (surrogatePosition sp) := by
    rw [surrogatePosition, tree_planted]
    exact boundary_inactive _ _ _ hb
  have hs := surrogateAt_surrogatePosition sp
  have hp : plantedLabels d pad (surrogatePosition sp) =
      withLabel (pad (surrogatePosition sp)) (d.surrogateValues sp.1.val) := by
    generalize surrogatePosition sp = p at *
    cases p <;> first | contradiction | simp [plantedLabels, hn, hs]
  rw [hp, answer_withLabel, surrogate]
  exact (correct_boundary d _ _ hb).symm

variable (hfin : SlotHistory) (z : ExchangeReg B L × PlantAux signatureLimit L B)

theorem root_data : (data z.1.1).root = z.1.1.keys.1.root := by
  let _ := shake z.1.1
  exact (correct z.1.1).root.trans
    (congrArg (fun k => k.1.root) (key_material z.1.1)).symm

theorem tree_root (l : Layer) (t : TreeIndex) (ha : TreeActive l t) :
    (vis hfin z).data.treeRoot l t = (data z.1.1).treeRoot l t := by
  obtain ⟨i,hi,ht⟩ := ha
  have hk : KeyActive l t (leafIndexAt i l) := ⟨i,hi,ht,rfl⟩
  have hp := tree_path_active l t _ hk (layerHeight l) le_rfl
  have he := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mpr (leaf_lt_of_key l t _ hk)
  simp only [he] at hp
  exact congrArg truncateHash (tree_label z.1.1 z.2.labels _ _ _ _ _ hp)

theorem message (i : Kept) (l : Layer) :
    (vis hfin z).keyMessage (keyAt i l) =
      (data z.1.1).keyMessage l (treeIndexAt i.1 l) (leafIndexAt i.1 l) := by
  let t := treeIndexAt i.1 l
  let j := leafIndexAt i.1 l
  change (vis hfin z).data.keyMessage l t j = _
  unfold GraphView.PublicData.keyMessage
  split
  · rename_i hl
    rw [tree_root hfin z _ _ (treeActive_child l t j (keyAt i l).2 hl)]
  · rename_i hl
    have hb : l = bottomLayer := Fin.ext (by change l.val = numLayers - 1; omega)
    dsimp only [t,j]
    subst l
    rw [Completeness.childTree_path_bottom]
    exact congrArg rootPayload (congrArg truncateHash
      (tag_at z.1.1 z.2.labels (.froots i.1) i.2 (by simp)))

theorem path (l : Layer) (t : TreeIndex) (i : LeafIndex) (hk : KeyActive l t i) :
    (vis hfin z).data.treePath l t i = (data z.1.1).treePath l t i := by
  funext n
  have hkept := kept_of_key _ _ _ hk
  by_cases hb : n.val < keptHeight l
  · have ha := treePosition_active_below l t (treeActive_of_key _ _ _ hk) n.val
      (n.isLt.trans_le (layerHeight_le _)).le hb.le
      ⟨Nat.xor (i.val / 2 ^ n.val) 1,
        Nat.xor_lt_two_pow ((Nat.div_le_self _ _).trans_lt i.isLt) one_lt_leaf_capacity⟩
      (Nat.xor_lt_two_pow (quotient_range _ _ _ n.isLt.le (leaf_lt_of_key _ _ _ hk))
        (Nat.one_lt_two_pow (by omega))) (pathSibling_kept l i hkept n.val hb)
    exact congrArg truncateHash (tree_label z.1.1 z.2.labels _ _ _ _ _ ha)
  · have ht := top_of_above_kept l (n.val+1) n.isLt (by omega)
    subst l
    have htr := treeActive_top t (treeActive_of_key _ _ _ hk)
    subst t
    have hl := le_of_not_gt hb
    have hd : i.val / 2 ^ n.val = 0 := by
      rw [show n.val = keptHeight topLayer + (n.val - keptHeight topLayer) by omega,
        pow_add, ← Nat.div_div_eq_div_mul, show i.val / 2 ^ keptHeight topLayer = 0 from hkept,
        Nat.zero_div]
    rw [Visible.data_treePath_boundary _ _ _ hl hkept]
    refine (surrogate_label z.1.1 z.2.labels _).trans ?_
    simp only [surrogatePosition, data, GraphView.publicData, boundaryIndex, spineIndex, hd, Nat.zero_div]

theorem fors_path (i : Kept) (tr : FTree) (l : FLeaf) :
    (vis hfin z).data.forsPath i.1 tr l = (data z.1.1).forsPath i.1 tr l := by
  funext n
  unfold Visible.data data
  simp only [GraphView.publicData, vis_labels]
  split
  · rfl
  apply congrArg truncateHash
  apply tag_at
  · generalize_proofs
    unfold forsPosition
    split <;> exact i.2
  · intro _ _ _ _ _
    unfold forsPosition
    split <;> simp

theorem reveal (k : HiddenSlot) (h : (vis hfin z).isHidden k = false) :
    (vis hfin z).revealed k = honestSlot z.1.1 z.2.pads k := by
  have he := slot hfin z k
  simpa only [Visible.slotValue, h, Bool.false_eq_true, ↓reduceIte] using he

theorem fors_open (j : Fin signatureLimit) :
    let v := vis hfin z
    let i := landIdx v.tape j
    let ls := parseLeaves (landingValue (v.tape j))
    v.forsOpening i ls = GraphView.assembledFors (data z.1.1) (coords z.1.1) i.1 ls := by
  intro v i ls
  funext tr
  have hm : ls tr ∈ openedLeaves v.tape i tr :=
    Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  have hr := reveal hfin z (.fors i tr (ls tr)) (by
    change v.isHidden _ = false
    simp [Visible.isHidden, hm])
  have hc : answerLabel (v.revealed (.fors i tr (ls tr))) =
      coords z.1.1 (.fors i.1 tr (ls tr) 0) := by
    unfold v
    rw [hr, honestSlot, answer_withLabel]
    rfl
  have hs : answerLabel (v.labels (.fleaf i.1 tr (sib (ls tr)))) =
      coords z.1.1 (.fors i.1 tr (sib (ls tr)) 1) :=
    congrArg truncateHash (tag_at z.1.1 z.2.labels _ i.2 (by simp))
  have hp : GraphView.treePathOf v.data i.1 tr (ls tr)
      (answerLabel (v.labels (.fleaf i.1 tr (sib (ls tr))))) =
      GraphView.treePathOf (data z.1.1) i.1 tr (ls tr)
        (coords z.1.1 (.fors i.1 tr (sib (ls tr)) 1)) := by
    rw [hs]
    funext n
    simp only [v, GraphView.treePathOf, fors_path]
  exact congrArg₂ TreeOpening.mk hc hp

theorem chain_value_at (k : ActiveKey) (c : ChainIndex) (j : Digit)
    (hj : (vis hfin z).prepared k c ≤ j) :
    answerLabel ((vis hfin z).revealed (.chain k c j)) =
      coords z.1.1 (.chain k.1.1 k.1.2.1 k.1.2.2 c j) := by
  rw [reveal hfin z _ (by simp [Visible.isHidden, not_lt.mpr hj])]
  obtain ⟨j,hj'⟩ := j
  cases j with
  | zero =>
    rw [honestSlot, answer_withLabel]
    rfl
  | succ j =>
    let p := Position.chain k.1.1 k.1.2.1 k.1.2.2 c ⟨j,by omega⟩
    have hp : Planted p := k.2
    have he : full z.1.1 p = z.1.1.wideLabels p := keep _ _ (fun e => e.2 hp)
    rw [honestSlot]
    exact congrArg answerLabel he.symm

omit [Params] in
theorem all_some {n : ℕ} {α : Type} (g : Fin n → Option α) {a : Fin n → α}
    (h : Completeness.allSome g = some a) (i : Fin n) : g i = some (a i) := by
  unfold Completeness.allSome at h
  split at h
  · cases h
    exact (Option.some_get _).symm
  · contradiction

theorem layers (i : Kept) (found : Layer → Counter × Encoding)
    (hf : Completeness.allSome (fun l => (vis hfin z).selection (keyAt i l)) = some found) :
    GraphView.layerSignatures (vis hfin z).data i.1 found
      (fun l c => answerLabel ((vis hfin z).revealed (.chain (keyAt i l) c ((found l).2 c)))) =
    GraphView.layerSignatures (data z.1.1) i.1 found
      (GraphView.assembledValues (coords z.1.1) i.1 found) := by
  funext l
  have he := all_some _ hf l
  have hm : (vis hfin z).prepared (keyAt i l) = (found l).2 := by
    rw [Visible.prepared, he]
    rfl
  have hc := funext fun c => chain_value_at hfin z (keyAt i l) c ((found l).2 c) (by rw [hm])
  exact congrArg₂ (LayerSignature.mk (found l).1) hc (path hfin z _ _ _ (keyAt i l).2)

end leanSphincs.QuantumProof.PlantGraph
