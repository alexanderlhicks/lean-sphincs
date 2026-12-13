/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Graph

/-!
# Inputs and labels of the planted graph

The children of an active tree node are active or on the surrogate boundary.
This suffices to reconstruct every planted input from the two secret tables.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.PlantGraph
open Security Security.Graph Security.PrunedGraph Security.GraphCorrectness Concrete QuantumGame
variable [Params] {B L : ℕ}

theorem answer_withLabel (pad : ShakeOutput) (v : Digest) :
    answerLabel (withLabel pad v) = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [answerLabel, truncateHash, lowAnswer, withLabel, BitVec.extractLsb'_toNat,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 digestBits_le_output),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2
      (digestBits_le_output.trans hashOutputBits_le_shakeOutputBits)),
    Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]

theorem tree_planted (l : Layer) (t : TreeIndex) (n : ℕ) (hn : n ≤ maxLayerHeight)
    (i : LeafIndex) : Planted (treePosition l t n hn i) ↔ active (treePosition l t n hn i) := by
  cases n <;> rfl

omit [Params] in
theorem twice {n j i : ℕ} (hj : j < 2 ^ (n - 1)) (hn : 0 < n) (hi : i ≤ 2*j+1) :
    i < 2 ^ n := by
  cases n with
  | zero => omega
  | succ n => rw [pow_succ]; simp only [Nat.add_sub_cancel] at hj; omega

theorem node_child (l : Layer) (t : TreeIndex) (n : Fin maxLayerHeight) (j i : LeafIndex)
    (ha : NodeActive l t (n.val + 1) j.val)
    (hi : i.val = 2*j.val ∨ i.val = 2*j.val+1) :
    Planted (treePosition l t n.val n.isLt.le i) ∨
      ∃ sp, surrogateAt (treePosition l t n.val n.isLt.le i) = some sp := by
  rw [tree_planted]
  unfold NodeActive at ha
  split at ha
  · rename_i ht
    subst l
    obtain ⟨rfl,hj⟩ := ha
    unfold KeptNode at hj
    split at hj
    · rename_i hk
      have he := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hj
      have hi' : i.val < 2 ^ (keptHeight topLayer - n.val) := by
        apply twice (j := j.val) _ (by omega) (by omega)
        rwa [Nat.sub_sub]
      have hl := Completeness.keptHeight_le topLayer
      exact Or.inl (treePosition_active_below _ _ treeActive_rootTree _ _ (by omega) _
        (hi'.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mpr hi'))
    · rename_i hk
      have hl : keptHeight topLayer ≤ n.val := by omega
      simp only [spineIndex, Nat.zero_div] at hj
      rcases hi with hi | hi
      · left
        have he : i = (⟨spineIndex n.val, by simp [spineIndex]⟩ : LeafIndex) :=
          Fin.ext (by simp [hi,hj,spineIndex])
        rw [he]
        exact spinePosition_active _ hl _
      · right
        refine ⟨⟨n,hl⟩, ?_⟩
        have he : i.val = boundaryIndex n.val := by simp [hi,hj,boundaryIndex,spineIndex]
        obtain ⟨n,hn⟩ := n
        cases n <;> simp_all [treePosition, surrogateAt]
  · rename_i h
    obtain ⟨hn, leaf, hk, he⟩ := ha
    have hl := Completeness.keptHeight_of_ne_top l (fun e => h (Fin.ext e))
    have hj := quotient_range _ _ _ hn (leaf_lt_of_key _ _ _ hk)
    rw [he] at hj
    have hi' : i.val < 2 ^ (layerHeight l - n.val) := by
      apply twice (j := j.val) _ (by omega) (by omega)
      rwa [Nat.sub_sub]
    left
    exact treePosition_active_below _ _ (treeActive_of_key _ _ _ hk) _ _ (by omega) _ hi'
      (by rw [hl]; exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mpr hi')

theorem covered {p q : Position} (hp : Planted p) (hq : q ∈ p.children) :
    Planted q ∨ ∃ sp, surrogateAt q = some sp := by
  cases p with
  | node l t n j =>
    by_cases hi : 2*j.val + 1 < 2 ^ maxLayerHeight
    · have he := node_child l t n j ⟨_,Nat.lt_of_succ_lt hi⟩ hp (Or.inl rfl)
      have ho := node_child l t n j ⟨_,hi⟩ hp (Or.inr rfl)
      obtain ⟨n,hn⟩ := n
      cases n <;> simp [Position.children,hi] at hq <;>
        rcases hq with rfl | rfl <;> first | exact he | exact ho
    · simp [Position.children,hi] at hq
  | _ =>
    simp only [Position.children] at hq
    (try split_ifs at hq) <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
        List.mem_ofFn] at hq
    all_goals
      first | subst q | (rcases hq with rfl | rfl) | obtain ⟨i, rfl⟩ := hq
    all_goals exact Or.inl hp

variable (hfin : SlotHistory) (z : ExchangeReg B L × PlantAux signatureLimit L B)

noncomputable abbrev vis := (plantedOf hfin z).1
noncomputable abbrev hidden := (plantedOf hfin z).2.2
noncomputable abbrev free := (plantedOf hfin z).2.1

theorem slot (k : HiddenSlot) :
    (vis hfin z).slotValue (hidden hfin z) k = honestSlot z.1.1 z.2.pads k := by
  classical
  let v := vis hfin z
  let w := honestSlot z.1.1 z.2.pads k
  let b := v.isHidden k
  suffices (if b then (if b then w else z.2.slots k) else (if b then z.2.slots k else w)) = w by
    exact this
  split <;> simp_all

theorem vis_labels : (vis hfin z).labels = plantedLabels z.1.1 z.2.labels := rfl

theorem at_position (p : Position) (hp : Planted p) :
    (vis hfin z).labelAt (hidden hfin z) p = z.1.1.wideLabels p := by
  cases p with
  | chain l t i c step =>
    rw [Visible.labelAt, dite_eq_left (show KeyActive l t i from hp), slot]
    rfl
  | _ =>
    simp [Visible.labelAt, vis_labels, plantedLabels, hp]

theorem at_child {p q : Position} (hp : Planted p) (hq : q ∈ p.children) :
    answerLabel ((vis hfin z).labelAt (hidden hfin z) q) = answerLabel (z.1.1.wideLabels q) := by
  rcases covered hp hq with h | ⟨sp,h⟩
  · rw [at_position _ _ _ h]
  by_cases ha : Planted q
  · rw [at_position _ _ _ ha]
  have hn : z.1.1.wideLabels q = z.1.1.initialLabels q :=
    outside _ (graphOrder Planted) _ _ (fun hm => ha ((mem_graphOrder _ _).mp hm))
  have he : (vis hfin z).labelAt (hidden hfin z) q = plantedLabels z.1.1 z.2.labels q := by
    rw [← surrogatePosition_of_surrogateAt h, Visible.labelAt_surrogatePosition]
    rfl
  rw [he, hn, SeededReg.initialLabels, h]
  have hl : plantedLabels z.1.1 z.2.labels q =
      withLabel (z.2.labels q) (z.1.1.surrogateValues sp.1.val) := by
    cases q <;> first | contradiction | simp [plantedLabels, ha, h]
  rw [hl, answer_withLabel]
  symm
  apply BitVec.eq_of_toNat_eq
  simp only [answerLabel, truncateHash, lowAnswer, BitVec.extractLsb'_toNat,
    BitVec.toNat_setWidth, Nat.shiftRight_zero]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 digestBits_le_output),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2
      (digestBits_le_output.trans hashOutputBits_le_shakeOutputBits)),
    Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem canonical (p : Position) (hp : Planted p) :
    (vis hfin z).input (hidden hfin z) p =
      canonicalGraphInput z.1.1.parameter z.1.1.chainStarts z.1.1.forsSecrets p
        (fun q => lowAnswer (z.1.1.wideLabels q)) := by
  let v := vis hfin z
  let x := hidden hfin z
  have he := canonicalGraphInput_congr v.publicKey.parameter (v.chainStart x) (v.forsSecret x) p
    (fun q => lowAnswer (v.labelAt x q)) (fun q => lowAnswer (z.1.1.wideLabels q))
    (fun _ h => at_child hfin z hp h)
  refine he.trans ?_
  change canonicalGraphInput z.1.1.parameter ((vis hfin z).chainStart (hidden hfin z))
    ((vis hfin z).forsSecret (hidden hfin z)) p _ = _
  unfold canonicalGraphInput
  congr 2
  cases p with
  | chain l t i c step =>
    simp only [canonicalGraphSlots, Visible.chainStart, dite_eq_left (show KeyActive l t i from hp),
      slot, honestSlot, answer_withLabel]
    rfl
  | fleaf i tr l =>
    simp only [canonicalGraphSlots, Visible.forsSecret, dite_eq_left (show Landed i from hp),
      slot, honestSlot, answer_withLabel]
    rfl
  | _ => rfl

theorem edge (p : Position) (hp : Planted p) :
    (vis hfin z).labelAt (hidden hfin z) p =
      z.1.1.view (domCell B .keccak ((vis hfin z).input (hidden hfin z) p)) := by
  rw [at_position _ _ _ hp, canonical _ _ _ hp]
  exact wide _ _ hp

end leanSphincs.QuantumProof.PlantGraph
