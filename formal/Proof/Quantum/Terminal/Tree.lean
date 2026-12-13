/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Terminal.Targets

/-!
# The verifier's layer trees under an allowed table

The verifier folds the leaf of each layer up its tree (`merkleValue` over the node domains of the
tree). Under an allowed table, a fold that reaches the planted label of the tree's root descends
the planted path:

* **Planted nodes bind** (`fold_step`). A planted node answers its planted label only at its
  canonical input, the labels of its two children; so the fold's value one level down is the label
  of the path's child, and the path's entry is the label of its sibling.
* **Descent** (`fold_descent`). Along the path of an active key every node is planted, so the
  layer's leaf value is the label of the key's WOTS+C public key and the signature's path is the
  public path of the key (`foldPath_eq_treePath`).
* **Surrogates force a kept leaf** (`kept_of_fold_root`). Above the kept subtree of the top layer,
  the path off the spine meets the boundary node of a level, which never answers its surrogate. A
  fold of the top layer that reaches the public root therefore stays on the spine down to the kept
  subtree, whose leaves are the leaves of kept instances (`Completeness.landed_of_kept_top`).
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.QuantumProof.Terminal

variable [Params]

open Security Concrete QuantumGame GraphCorrectness

variable {s w B : ℕ}

/-! ## Positions of a path -/

/-- The node domains of tree `tree` of layer `lay`, as the verifier's fold addresses them. -/
abbrev nodeDomain (lay : Layer) (tree : TreeIndex) : ℕ → ℕ → HashDomain :=
  fun level index => .node lay tree level index

/-- The position at `level` of the path of `leaf` in tree `tree` of layer `lay`: the leaf itself at
level `0`, its ancestor at `level` above. -/
def pathPosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (level : ℕ)
    (hlevel : level ≤ maxLayerHeight) : Position :=
  treePosition lay tree level hlevel ⟨leaf.val / 2 ^ level, (Nat.div_le_self _ _).trans_lt leaf.isLt⟩

/-- The sibling at `level` of the path of `leaf` in tree `tree` of layer `lay`. -/
def siblingPosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (level : ℕ)
    (hlevel : level ≤ maxLayerHeight) : Position :=
  treePosition lay tree level hlevel ⟨Nat.xor (leaf.val / 2 ^ level) 1,
    Nat.xor_lt_two_pow ((Nat.div_le_self _ _).trans_lt leaf.isLt) one_lt_leaf_capacity⟩

/-- A position of a layer's tree is planted exactly when the honest pruned key computes it. -/
theorem planted_treePosition_iff (lay : Layer) (tree : TreeIndex) (level : ℕ)
    (hlevel : level ≤ maxLayerHeight) (index : LeafIndex) :
    Planted (treePosition lay tree level hlevel index) ↔
      PrunedGraph.active (treePosition lay tree level hlevel index) := by
  cases level <;> exact Iff.rfl

/-- Every position on the path of an active key is planted. -/
theorem planted_pathPosition {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex}
    (hkey : PrunedGraph.KeyActive lay tree leaf) (level : ℕ) (hlevel : level ≤ layerHeight lay) :
    Planted (pathPosition lay tree leaf level (hlevel.trans (layerHeight_le lay))) :=
  (planted_treePosition_iff _ _ _ _ _).2 (tree_path_active lay tree leaf hkey level hlevel)

/-- A position of a layer's tree reads no hidden slot. -/
theorem hiddenEdge_treePosition (v : Visible s w) (lay : Layer) (tree : TreeIndex) (level : ℕ)
    (hlevel : level ≤ maxLayerHeight) (index : LeafIndex) :
    v.hiddenEdge (treePosition lay tree level hlevel index) = none := by
  cases level <;> rfl

/-- The planted label of a position of a layer's tree is its label. -/
theorem labelAt_treePosition (v : Visible s w) (x : HiddenTable) (lay : Layer) (tree : TreeIndex)
    (level : ℕ) (hlevel : level ≤ maxLayerHeight) (index : LeafIndex) :
    v.labelAt x (treePosition lay tree level hlevel index) =
      v.labels (treePosition lay tree level hlevel index) := by
  cases level <;> rfl

/-- The planted label of a position on a path is its label. -/
theorem labelAt_pathPosition (v : Visible s w) (x : HiddenTable) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (level : ℕ) (hlevel : level ≤ maxLayerHeight) :
    v.labelAt x (pathPosition lay tree leaf level hlevel) =
      v.labels (pathPosition lay tree leaf level hlevel) :=
  labelAt_treePosition v x lay tree level hlevel _

/-- The canonical input of a node of a layer's tree: its address and the labels of its children. -/
theorem input_treePosition (v : Visible s w) (x : HiddenTable) (lay : Layer) (tree : TreeIndex)
    (level : ℕ) (hlevel : level + 1 ≤ maxLayerHeight) (index : LeafIndex)
    (hindex : 2 * index.val + 1 < 2 ^ maxLayerHeight) :
    v.input x (treePosition lay tree (level + 1) hlevel index) =
      tweakableHashInput v.publicKey.parameter (.node lay tree (level + 1) index.val)
        (nodePayload
          (answerLabel (v.labels (treePosition lay tree level (by omega) ⟨2 * index.val, by omega⟩)))
          (answerLabel (v.labels (treePosition lay tree level (by omega)
            ⟨2 * index.val + 1, hindex⟩)))) := by
  cases level <;>
    · simp only [treePosition, Visible.input, Graph.canonicalGraphInput, Graph.canonicalGraphSlots,
        Position.children, Position.domain, hindex, dite_true, Nat.lt_irrefl, Nat.succ_pos,
        Nat.add_one_sub_one, List.map_cons, List.map_nil, nodePayload, Visible.labelAt]
      erw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl

/-- The canonical input of the parent of a node, with its children ordered as the fold orders the
current node and its sibling. -/
theorem input_treePosition_ordered (v : Visible s w) (x : HiddenTable) (lay : Layer)
    (tree : TreeIndex) (level : ℕ) (hlevel : level + 1 ≤ maxLayerHeight) (current : LeafIndex) :
    v.input x (treePosition lay tree (level + 1) hlevel
        ⟨current.val / 2, (Nat.div_le_self _ _).trans_lt current.isLt⟩) =
      tweakableHashInput v.publicKey.parameter (.node lay tree (level + 1) (current.val / 2))
        (orderedPayload (current.val.testBit 0)
          (answerLabel (v.labels (treePosition lay tree level (by omega) current)))
          (answerLabel (v.labels (treePosition lay tree level (by omega)
            ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt one_lt_leaf_capacity⟩)))) := by
  have hglobal : 2 * (current.val / 2) + 1 < 2 ^ maxLayerHeight := by
    have hc := current.isLt
    have h2 : 2 ^ maxLayerHeight = 2 * 2 ^ (maxLayerHeight - 1) := by
      rw [← Nat.pow_succ']; congr 1; have := maxLayerHeight_pos; omega
    omega
  rw [input_treePosition v x lay tree level hlevel _ hglobal]
  cases hb : current.val.testBit 0 with
  | false =>
      have hm := Nat.mod_two_eq_zero_iff_testBit_zero.mpr hb
      have hcurrent : (⟨2 * (current.val / 2), by omega⟩ : LeafIndex) = current :=
        Fin.ext (by dsimp only; omega)
      have hsibling : (⟨2 * (current.val / 2) + 1, hglobal⟩ : LeafIndex) =
          ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt one_lt_leaf_capacity⟩ := by
        apply Fin.ext
        change 2 * (current.val / 2) + 1 = current.val ^^^ 1
        rw [Nat.xor_one_of_even (Nat.even_iff.mpr hm)]
        omega
      simp only [orderedPayload, Bool.false_eq_true, ↓reduceIte, hcurrent, hsibling]
  | true =>
      have hm := Nat.mod_two_eq_one_iff_testBit_zero.mpr hb
      have hcurrent : (⟨2 * (current.val / 2) + 1, hglobal⟩ : LeafIndex) = current :=
        Fin.ext (by dsimp only; omega)
      have hsibling : (⟨2 * (current.val / 2), by omega⟩ : LeafIndex) =
          ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt one_lt_leaf_capacity⟩ := by
        apply Fin.ext
        change 2 * (current.val / 2) = current.val ^^^ 1
        rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr hm)]
        omega
      simp only [orderedPayload, ↓reduceIte, hcurrent, hsibling]

/-- The canonical input of a node on the path of a leaf: its address and, in the fold's order, the
labels of the path's child and of its sibling. -/
theorem input_pathPosition (v : Visible s w) (x : HiddenTable) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (level : ℕ) (hlevel : level + 1 ≤ maxLayerHeight) :
    v.input x (pathPosition lay tree leaf (level + 1) hlevel) =
      tweakableHashInput v.publicKey.parameter (.node lay tree (level + 1) (leaf.val / 2 ^ (level + 1)))
        (orderedPayload (leaf.val.testBit level)
          (answerLabel (v.labels (pathPosition lay tree leaf level (by omega))))
          (answerLabel (v.labels (siblingPosition lay tree leaf level (by omega))))) := by
  have hdiv : leaf.val / 2 ^ level / 2 = leaf.val / 2 ^ (level + 1) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have hpos : pathPosition lay tree leaf (level + 1) hlevel = treePosition lay tree (level + 1) hlevel
      ⟨leaf.val / 2 ^ level / 2, (Nat.div_le_self _ _).trans_lt
        ((Nat.div_le_self _ _).trans_lt leaf.isLt)⟩ := by
    simp only [pathPosition, hdiv]
  have hbit : (leaf.val / 2 ^ level).testBit 0 = leaf.val.testBit level := by
    rw [Nat.testBit_div_two_pow, Nat.zero_add]
  rw [hpos, input_treePosition_ordered v x lay tree level hlevel
    ⟨leaf.val / 2 ^ level, (Nat.div_le_self _ _).trans_lt leaf.isLt⟩, hdiv, hbit]
  rfl

/-- The path of a leaf starts at the leaf. -/
theorem domain_pathPosition_zero (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hlevel : 0 ≤ maxLayerHeight) :
    (pathPosition lay tree leaf 0 hlevel).domain = .leaf lay tree leaf := by
  simp only [pathPosition, treePosition, Position.domain]
  congr 1
  exact Fin.ext (by simp)

/-! ## The fold of a layer's tree -/

/-- An ordered payload is two hash values. -/
theorem orderedPayload_length (bit : Bool) (current sibling : Digest) :
    (orderedPayload bit current sibling).length = 2 * hashBytes := by
  cases bit <;>
    · simp only [orderedPayload, nodePayload, Bool.false_eq_true, ↓reduceIte, List.length_append]
      erw [bytesLE_length, bytesLE_length]
      omega

/-- A node input of a fold fits the analysis domain and is no digest input. -/
theorem orderedPayload_fits (parameter : PublicParameter) (domain : HashDomain) (bit : Bool)
    (current sibling : Digest) :
    (orderedPayload bit current sibling).length ≠ 2 * hashBytes + 56 ∧
      (tweakableHashInput parameter domain (orderedPayload bit current sibling)).length ≤ 688 := by
  have hn := hashBytes_eq
  rw [tweakableHashInput_length_eq, orderedPayload_length]
  omega

/-- Every value of a fold is read at the fold's position of its level: the leaf's value at the
leaf's tweakable input, each node's at the node input the fold queries. -/
theorem merkleValue_eq_read (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
    {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex} {path : ℕ → Digest} {payload : HashInput}
    (hlen : payload.length ≠ 2 * hashBytes + 56)
    (hfit : (tweakableHashInput parameter (.leaf lay tree leaf) payload).length ≤ 688)
    (level : ℕ) (hlevel : level ≤ maxLayerHeight) :
    ∃ read : HashInput, read.length ≠ 2 * hashBytes + 56 ∧
      (tweakableHashInput parameter (pathPosition lay tree leaf level hlevel).domain read).length ≤
        688 ∧
      merkleValue g parameter (nodeDomain lay tree) leaf.val path
          (truncateHash (g (tweakableHashInput parameter (.leaf lay tree leaf) payload))) level =
        truncateHash (g (tweakableHashInput parameter (pathPosition lay tree leaf level hlevel).domain
          read)) := by
  cases level with
  | zero =>
      rw [domain_pathPosition_zero]
      exact ⟨payload, hlen, hfit, rfl⟩
  | succ level =>
      obtain ⟨hlen', hfit'⟩ := orderedPayload_fits parameter
        (.node lay tree (level + 1) (leaf.val / 2 ^ (level + 1))) (leaf.val.testBit level)
        (merkleValue g parameter (nodeDomain lay tree) leaf.val path
          (truncateHash (g (tweakableHashInput parameter (.leaf lay tree leaf) payload))) level)
        (path level)
      exact ⟨_, hlen', hfit', merkleValue_succ _ _ _ _ _ _ _⟩

/-- **Planted nodes bind.** A fold that reaches the planted label of a planted node on its path
reaches, one level down, the label of the path's child, and reads the label of its sibling. -/
theorem fold_step (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B) {lay : Layer}
    {tree : TreeIndex} {leaf : LeafIndex} {path : ℕ → Digest} {value : Digest} {level : ℕ}
    (hlevel : level + 1 ≤ maxLayerHeight)
    (hplanted : Planted (pathPosition lay tree leaf (level + 1) hlevel))
    (hfold : merkleValue (routedAnswers v h f) v.publicKey.parameter (nodeDomain lay tree)
      leaf.val path value (level + 1) =
        answerLabel (v.labels (pathPosition lay tree leaf (level + 1) hlevel))) :
    merkleValue (routedAnswers v h f) v.publicKey.parameter (nodeDomain lay tree) leaf.val path
        value level = answerLabel (v.labels (pathPosition lay tree leaf level (by omega))) ∧
      path level = answerLabel (v.labels (siblingPosition lay tree leaf level (by omega))) := by
  obtain ⟨hlen, hfit⟩ := orderedPayload_fits v.publicKey.parameter
    (pathPosition lay tree leaf (level + 1) hlevel).domain (leaf.val.testBit level)
    (merkleValue (routedAnswers v h f) v.publicKey.parameter (nodeDomain lay tree) leaf.val path
      value level) (path level)
  rw [merkleValue_succ] at hfold
  have heq := tweakable_eq_input v h f hplanted (hiddenEdge_treePosition _ _ _ _ _ _) hlen hfit
    (by rw [labelAt_pathPosition]; exact hfold)
  rw [input_pathPosition] at heq
  exact orderedPayload_injective _ (tweakableInput_injective heq).2.2

/-- **Descent.** A fold along the path of an active key that reaches the planted label of the
path's node at `levels` starts from the label of the key's WOTS+C public key and reads the labels
of the path's siblings below `levels`. -/
theorem fold_descent (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B) {lay : Layer}
    {tree : TreeIndex} {leaf : LeafIndex} (hkey : PrunedGraph.KeyActive lay tree leaf)
    {path : ℕ → Digest} {value : Digest} :
    ∀ (levels : ℕ) (hlevels : levels ≤ layerHeight lay),
      merkleValue (routedAnswers v h f) v.publicKey.parameter (nodeDomain lay tree) leaf.val path
          value levels =
        answerLabel (v.labels (pathPosition lay tree leaf levels
          (hlevels.trans (layerHeight_le lay)))) →
      value = answerLabel (v.labels (.leaf lay tree leaf)) ∧
        ∀ (level : ℕ) (hlevel : level < levels), path level =
          answerLabel (v.labels (siblingPosition lay tree leaf level
            ((hlevel.trans_le hlevels).le.trans (layerHeight_le lay)))) := by
  intro levels
  induction levels with
  | zero =>
      intro _ hfold
      refine ⟨?_, fun _ hlevel => absurd hlevel (Nat.not_lt_zero _)⟩
      simpa only [merkleValue_zero, pathPosition, treePosition, pow_zero, Nat.div_one, Fin.eta]
        using hfold
  | succ levels ih =>
      intro hlevels hfold
      obtain ⟨hvalue, hpath⟩ := fold_step v h f _ (planted_pathPosition hkey (levels + 1) hlevels)
        hfold
      obtain ⟨hstart, hbelow⟩ := ih (by omega) hvalue
      refine ⟨hstart, fun level hlevel => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlevel with hlt | rfl
      · exact hbelow level hlt
      · exact hpath

/-! ## The verifier's layers -/

/-- The verifier's fold of a layer is the fold of the analysis along the layer's tree. -/
theorem layerFold_eq_merkleValue (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (signature : Signature) (lay : Layer) (value : Digest) :
    layerFold g parameter index signature lay value =
      merkleValue g parameter (nodeDomain lay (treeIndexAt index lay)) (leafIndexAt index lay).val
        (signaturePath signature lay) value (layerHeight lay) := by
  rw [layerFold, merkleValue, merkleFold_treeFold]

/-- The public root of a tree is the label of its root position. -/
theorem data_treeRoot (v : Visible s w) (lay : Layer) (tree : TreeIndex) :
    v.data.treeRoot lay tree =
      answerLabel (v.labels (treePosition lay tree (layerHeight lay) (layerHeight_le lay)
        ⟨0, Nat.two_pow_pos _⟩)) :=
  rfl

/-- The path of a leaf of a layer ends at the root of the layer's tree. -/
theorem pathPosition_layerHeight (lay : Layer) (tree : TreeIndex) {leaf : LeafIndex}
    (hleaf : leaf.val < 2 ^ layerHeight lay) :
    pathPosition lay tree leaf (layerHeight lay) (layerHeight_le lay) =
      treePosition lay tree (layerHeight lay) (layerHeight_le lay) ⟨0, Nat.two_pow_pos _⟩ := by
  unfold pathPosition
  congr 1
  exact Fin.ext (Nat.div_eq_of_lt hleaf)

/-- **A planted layer.** The fold of the layer of an active key on the path of `index` that reaches
the public root of the key's tree starts from the label of the key's WOTS+C public key and reads the
public path of the key. -/
theorem layer_canonical (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B) {index : Index}
    {signature : Signature} {lay : Layer} {value : Digest}
    (hkey : PrunedGraph.KeyActive lay (treeIndexAt index lay) (leafIndexAt index lay))
    (hroot : layerFold (routedAnswers v h f) v.publicKey.parameter index signature lay value =
      v.data.treeRoot lay (treeIndexAt index lay)) :
    value = answerLabel (v.labels (.leaf lay (treeIndexAt index lay) (leafIndexAt index lay))) ∧
      (signature.layers lay).path =
        v.data.treePath lay (treeIndexAt index lay) (leafIndexAt index lay) := by
  rw [layerFold_eq_merkleValue, data_treeRoot,
    ← pathPosition_layerHeight lay _ (Completeness.leafIndexAt_lt index lay)] at hroot
  obtain ⟨hvalue, hpath⟩ := fold_descent v h f hkey (layerHeight lay) le_rfl hroot
  refine ⟨hvalue, funext fun level => ?_⟩
  have hsig := hpath level.val level.isLt
  rw [signaturePath, dite_eq_left level.isLt] at hsig
  exact hsig

/-! ## Surrogates force a kept leaf -/

/-- The boundary node of a surrogate is not planted. -/
theorem not_planted_of_surrogateAt {p : Position} {sp : SurrogatePosition}
    (h : surrogateAt p = some sp) : ¬Planted p := by
  have hboundary : PrunedGraph.boundary (fun _ => 0) p = some 0 := by
    cases p with
    | leaf lay tree leaf =>
        simp only [surrogateAt] at h
        split_ifs at h with hp
        simp only [PrunedGraph.boundary, hp, and_self, ↓reduceIte]
    | node lay tree level index =>
        simp only [surrogateAt] at h
        split_ifs at h with hlevel hp
        simp only [PrunedGraph.boundary, hlevel, hp, and_self, ↓reduceIte, ↓reduceDIte]
    | chain | fleaf | fnode | froots => cases h
  have hinactive := PrunedGraph.boundary_inactive _ p 0 hboundary
  cases p <;> first | exact hinactive | cases h

/-- Off the spine of the top layer at or above the kept subtree, the path of a leaf meets the
boundary node of the level. -/
theorem pathPosition_eq_surrogatePosition {leaf : LeafIndex} {level : ℕ}
    (hlevel : level < maxLayerHeight) (hlower : keptHeight topLayer ≤ level)
    (hone : leaf.val / 2 ^ level = 1) :
    pathPosition topLayer rootTree leaf level hlevel.le =
      surrogatePosition ⟨⟨level, hlevel⟩, hlower⟩ := by
  unfold pathPosition surrogatePosition
  congr 1
  exact Fin.ext (by simp [hone, boundaryIndex, spineIndex])

/-- Above the kept subtree of the top layer, the spine node of a level is planted. -/
theorem planted_spine {leaf : LeafIndex} {level : ℕ} (hlevel : level + 1 ≤ maxLayerHeight)
    (hlower : keptHeight topLayer ≤ level) (hzero : leaf.val / 2 ^ (level + 1) = 0) :
    Planted (pathPosition topLayer rootTree leaf (level + 1) hlevel) := by
  change PrunedGraph.NodeActive topLayer rootTree (level + 1) (leaf.val / 2 ^ (level + 1))
  rw [hzero]
  unfold PrunedGraph.NodeActive KeptNode
  simp [show ¬level + 1 ≤ keptHeight topLayer by omega, spineIndex]

/-- **Surrogates force a kept leaf.** A fold of the top layer from a leaf's tweakable read that
reaches the public root has a leaf of the kept subtree. -/
theorem kept_of_fold_root (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    {leaf : LeafIndex} {path : ℕ → Digest} {payload : HashInput}
    (hlen : payload.length ≠ 2 * hashBytes + 56)
    (hfit : (tweakableHashInput v.publicKey.parameter (.leaf topLayer rootTree leaf)
      payload).length ≤ 688)
    (hroot : merkleValue (routedAnswers v h f) v.publicKey.parameter
      (nodeDomain topLayer rootTree) leaf.val path
      (truncateHash (routedAnswers v h f (tweakableHashInput v.publicKey.parameter
        (.leaf topLayer rootTree leaf) payload))) (layerHeight topLayer) =
      answerLabel (v.labels (pathPosition topLayer rootTree leaf (layerHeight topLayer)
        (layerHeight_le _)))) :
    leanSphincs.Kept topLayer leaf := by
  set g := routedAnswers v h f
  set value := truncateHash (g (tweakableHashInput v.publicKey.parameter
    (.leaf topLayer rootTree leaf) payload))
  have htop := Completeness.layerHeight_top
  have hkept := Completeness.keptHeight_le topLayer
  have key : ∀ (d level : ℕ) (hlevel : level ≤ layerHeight topLayer),
      layerHeight topLayer - level = d → keptHeight topLayer ≤ level →
      leaf.val / 2 ^ level = 0 ∧
        merkleValue g v.publicKey.parameter (nodeDomain topLayer rootTree) leaf.val path value
          level = answerLabel (v.labels (pathPosition topLayer rootTree leaf level
            (hlevel.trans (layerHeight_le _)))) := by
    intro d
    induction d with
    | zero =>
        intro level hlevel hd _
        obtain rfl : level = layerHeight topLayer := by omega
        exact ⟨Nat.div_eq_of_lt (by rw [htop]; exact leaf.isLt), hroot⟩
    | succ d ih =>
        intro level hlevel hd hlower
        obtain ⟨hzero, hfold⟩ := ih (level + 1) (by omega) (by omega) (by omega)
        have hmax : level + 1 ≤ maxLayerHeight := by omega
        obtain ⟨hvalue, -⟩ := fold_step v h f hmax (planted_spine hmax hlower hzero) hfold
        refine ⟨?_, hvalue⟩
        have hlt : leaf.val / 2 ^ level < 2 := by
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hzero
          omega
        by_contra hne
        have hone : leaf.val / 2 ^ level = 1 := by
          generalize leaf.val / 2 ^ level = q at hlt hne
          omega
        obtain ⟨read, hlen', hfit', hread⟩ :=
          merkleValue_eq_read g v.publicKey.parameter (path := path) hlen hfit level (by omega)
        have hpos := pathPosition_eq_surrogatePosition (by omega) hlower hone
        rw [hpos] at hfit' hread
        refine truncateHash_ne_surrogate v h f
          (not_planted_of_surrogateAt (surrogateAt_surrogatePosition _))
          (surrogateAt_surrogatePosition _) hlen' hfit' ?_
        rw [← hread, hvalue, hpos]
        rfl
  exact (key _ (keptHeight topLayer) hkept rfl le_rfl).1

/-- **A kept index.** A fold of the top layer on the path of `index`, from a tweakable read of the
leaf, that reaches the public root selects a kept instance. -/
theorem landed_of_root (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B) {index : Index}
    {signature : Signature} {payload : HashInput} (hlen : payload.length ≠ 2 * hashBytes + 56)
    (hfit : (tweakableHashInput v.publicKey.parameter
      (.leaf topLayer (treeIndexAt index topLayer) (leafIndexAt index topLayer)) payload).length ≤
        688)
    (hroot : layerFold (routedAnswers v h f) v.publicKey.parameter index signature topLayer
      (truncateHash (routedAnswers v h f (tweakableHashInput v.publicKey.parameter
        (.leaf topLayer (treeIndexAt index topLayer) (leafIndexAt index topLayer)) payload))) =
      v.data.root) :
    Landed index := by
  have hroot' : v.data.root = v.data.treeRoot topLayer (treeIndexAt index topLayer) := by
    rw [Completeness.treeIndexAt_top]
    rfl
  rw [hroot', layerFold_eq_merkleValue, data_treeRoot,
    ← pathPosition_layerHeight topLayer _ (Completeness.leafIndexAt_lt index topLayer)] at hroot
  rw [Completeness.treeIndexAt_top] at hfit hroot
  exact Completeness.landed_of_kept_top index (kept_of_fold_root v h f hlen hfit hroot)

end leanSphincs.QuantumProof.Terminal
