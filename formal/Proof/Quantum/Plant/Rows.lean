/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Labels

/-!
# Reading a planted row

An unhidden chain edge reads a disclosed digit and outputs another disclosed
digit. The last position of every chain is always disclosed. Hence a visible
row has the same canonical input and output on all hidden tables.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.PlantGraph
open Security Security.Graph Security.PrunedGraph Concrete QuantumGame
variable [Params] {B L s w : ℕ}
variable (v : Visible s w) (x y : HiddenTable)

theorem chain_agree (l : Layer) (t : TreeIndex) (i : LeafIndex) (c : ChainIndex) (j : ChainStep)
    (hk : KeyActive l t i)
    (h : v.prepared ⟨(l,t,i),hk⟩ c ≤ ChainStep.next j) :
    v.labelAt x (.chain l t i c j) = v.labelAt y (.chain l t i c j) := by
  simp [Visible.labelAt, hk, Visible.slotValue, Visible.isHidden, not_lt.mpr h]

theorem last (l : Layer) (t : TreeIndex) (i : LeafIndex) (c : ChainIndex) (hk : KeyActive l t i) :
    v.labelAt x (.chain l t i c Position.lastChainStep) =
      v.labelAt y (.chain l t i c Position.lastChainStep) := by
  apply chain_agree _ _ _ _ _ _ _ _ hk
  have := (v.prepared ⟨(l,t,i),hk⟩ c).isLt
  have := two_le_chainLength
  simp only [Fin.le_def, ChainStep.next, Position.lastChainStep]
  omega

theorem visible_children (p : Position) (hp : Planted p) (hv : v.hiddenEdge p = none)
    (q : Position) (hq : q ∈ p.children) : v.labelAt x q = v.labelAt y q := by
  cases p with
  | chain l t i c j =>
    change KeyActive l t i at hp
    simp [Visible.hiddenEdge, hp, Visible.isHidden] at hv
    simp only [Position.children] at hq
    split at hq
    · rename_i hj
      simp only [List.mem_singleton] at hq
      subst q
      apply chain_agree _ _ _ _ _ _ _ _ hp
      simpa [ChainStep.next, ChainStep.input, Fin.le_def, Nat.sub_add_cancel hj] using hv
    · contradiction
  | leaf l t i =>
    obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hq
    exact last v x y l t i c hp
  | _ =>
    simp only [Position.children] at hq
    (try split_ifs at hq) <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn] at hq
    all_goals first | (rcases hq with rfl | rfl) | obtain ⟨i, rfl⟩ := hq
    all_goals rfl

theorem visible_input (p : Position) (hp : Planted p) (hv : v.hiddenEdge p = none) :
    v.input x p = v.input y p := by
  refine (canonicalGraphInput_congr _ _ _ p (fun q => lowAnswer (v.labelAt x q))
    (fun q => lowAnswer (v.labelAt y q)) (fun q hq => by rw [visible_children v x y p hp hv q hq])).trans ?_
  unfold Visible.input canonicalGraphInput
  congr 2
  cases p with
  | chain l t i c j =>
    change KeyActive l t i at hp
    simp [Visible.hiddenEdge, hp] at hv
    simp only [canonicalGraphSlots]
    split
    · rename_i hz
      have he : (ChainStep.input j).val = 0 := hz
      rw [show ChainStep.input j = ⟨0, by have := two_le_chainLength; omega⟩ from Fin.ext he] at hv
      simp [Visible.chainStart, hp, Visible.slotValue, hv]
      rfl
    · rfl
  | fleaf i tr l =>
    change Landed i at hp
    simp [Visible.hiddenEdge, hp] at hv
    simp [canonicalGraphSlots, Visible.forsSecret, hp, Visible.slotValue, hv]
    rfl
  | _ => rfl

theorem visible_output (p : Position) (hp : Planted p) (hv : v.hiddenEdge p = none) :
    v.labelAt x p = v.labelAt y p := by
  cases p with
  | chain l t i c j =>
    change KeyActive l t i at hp
    simp [Visible.hiddenEdge, hp, Visible.isHidden] at hv
    apply chain_agree _ _ _ _ _ _ _ _ hp
    exact hv.trans (Fin.le_def.mpr (Nat.le_succ _))
  | _ => rfl

omit [Params] in
theorem through_congr {α β : Type} (p : β → Bool) (f g : α → β) (l : List α)
    (he : ∀ a, f a ∈ takeThrough p (l.map f) → g a = f a) :
    takeThrough p (l.map g) = takeThrough p (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := he a (by simp only [List.map_cons, takeThrough]; split <;> simp)
    simp only [List.map_cons, takeThrough, ha]
    split
    · rfl
    · rename_i hn
      congr 1
      exact ih fun b hb => he b (by simp only [List.map_cons, takeThrough, hn]; exact List.mem_cons_of_mem _ hb)

omit [Params] in
theorem through_sub {α : Type} (p : α → Bool) (l : List α) : takeThrough p l ⊆ l := by
  induction l with
  | nil => exact List.Subset.refl _
  | cons a l ih =>
    rw [takeThrough]
    split
    · simp
    · exact List.cons_subset_cons _ ih

attribute [local irreducible] encodingAttemptLimit
set_option maxRecDepth 8000

theorem trials_mask (a b : Counter → ShakeOutput) :
    stopTrials (fun c => if c ∈ (stopTrials a).map Prod.fst then a c else b c) = stopTrials a := by
  unfold stopTrials allTrials
  apply through_congr
  intro i hi
  have hm : BitVec.ofNat counterBits i ∈ (stopTrials a).map Prod.fst :=
    List.mem_map_of_mem (f := Prod.fst) hi
  unfold stopTrials allTrials at hm
  simp only [hm, ↓reduceIte]

theorem trial_mem (a : Counter → ShakeOutput) (r : Counter × ShakeOutput) (h : r ∈ stopTrials a) :
    a r.1 = r.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (through_sub _ _ h)
  rfl

def enc (key : ActiveKey) (c : Counter) :=
  Wots.encodingInput v.publicKey.parameter key.1.1 key.1.2.1 key.1.2.2 (v.keyMessage key) c

theorem enc_len (key : ActiveKey) (c : Counter) : (enc v key c).length = 62 := by
  have hm : (v.keyMessage key).length = hashBytes := by
    unfold Visible.keyMessage GraphView.PublicData.keyMessage
    split <;> exact Cost.rootPayload_length _
  rw [enc, Wots.encodingInput, tweakableHashInput_length', List.length_append, hm,
    show (bytesBE 4 c).length = 4 from bytesBE_length _ _, hashBytes_eq]

theorem input_len (p : Position) :
    (v.input x p).length ≠ 128 ∧ (v.input x p).length ≠ 132 := by
  rw [Visible.input, canonicalGraphInput, tweakableHashInput_length', flatMap_digests_length,
    hashBytes_eq]
  omega

variable (hfin : SlotHistory) (z : ExchangeReg B L × PlantAux signatureLimit L B)

noncomputable def encAnswers (k : ActiveKey) (c : Counter) :=
  z.1.1.view (domCell B .keccak (enc (vis hfin z) k c))

theorem trials (k : ActiveKey) :
    (vis hfin z).trials k = stopTrials (encAnswers hfin z k) :=
  trials_mask (encAnswers hfin z k) (z.2.trials k)

theorem trial {k : ActiveKey} {b : HashInput} {o : ShakeOutput}
    (h : (vis hfin z).trialAnswer k b = some o) :
    o = z.1.1.view (domCell B .keccak b) ∧ b.length = 62 := by
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
  have he : enc (vis hfin z) k r.1 = b := by
    have hx := List.find?_some hr
    exact of_decide_eq_true hx
  have hm := List.mem_of_find?_eq_some hr
  rw [trials] at hm
  rw [← he]
  exact ⟨(trial_mem _ _ hm).symm,enc_len _ _ _⟩

end leanSphincs.QuantumProof.PlantGraph
