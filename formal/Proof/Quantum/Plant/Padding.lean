/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Reads

/-!
# Padding the digest-sized secrets

Only the low bits of a secret are fixed by key derivation. Exchanging
those bits with independent padding is an involution.
-/

@[expose] public section
namespace leanSphincs.QuantumProof.PlantLaw
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv uniformOfFintype_apply)
open QuantumGame Security Concrete
open OracleComp OracleSpec
set_option synthInstance.maxSize 512
open SeedModel
variable [Params] {B L : ℕ}

theorem restore_label (w : ShakeOutput) (a : Digest) :
    withLabel (withLabel w a) (answerLabel w) = w := by
  have hx := digestBits_le_output.trans hashOutputBits_le_shakeOutputBits
  have ha : (answerLabel w).toNat = w.toNat % 2 ^ digestBits := by
    simp only [answerLabel, truncateHash, lowAnswer, BitVec.extractLsb'_toNat,
      BitVec.toNat_setWidth, Nat.shiftRight_zero]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 digestBits_le_output)]
  have h : (w.toNat / 2 ^ digestBits + 1) * 2 ^ digestBits ≤ 2 ^ shakeOutputBits := by
    obtain ⟨n,hn⟩ := Nat.pow_dvd_pow 2 hx
    rw [hn, mul_comm _ n]
    apply Nat.mul_le_mul_right
    rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by positivity), mul_comm n, ← hn]
    exact w.isLt
  have hl : w.toNat / 2 ^ digestBits * 2 ^ digestBits + a.toNat <
      (w.toNat / 2 ^ digestBits + 1) * 2 ^ digestBits := by
    rw [add_mul,one_mul]
    exact Nat.add_lt_add_left a.isLt _
  have hh : (withLabel w a).toNat / 2 ^ digestBits = w.toNat / 2 ^ digestBits := by
    rw [withLabel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hl.trans_le h)]
    exact Nat.div_eq_of_lt_le (Nat.le_add_right _ _) hl
  apply BitVec.eq_of_toNat_eq
  rw [withLabel, BitVec.toNat_ofNat, hh, ha, mul_comm, Nat.div_add_mod, Nat.mod_eq_of_lt w.isLt]

abbrev Coord := Position ⊕ HiddenSlot
abbrev Wide := Coord → ShakeOutput

open Classical in
noncomputable def chosen : Coord → Option SecretPosition
  | .inl p => if Planted p then none else (surrogateAt p).map (fun sp => .inr (.inr sp.1))
  | .inr (.chain k c ⟨0,_⟩) => some (.inl (k.1.1,k.1.2.1,k.1.2.2,c))
  | .inr (.chain _ _ ⟨_+1,_⟩) => none
  | .inr (.fors i tr l) => some (.inr (.inl (i.1,tr,l)))

open Classical in
noncomputable def dest : SecretPosition → Option Coord
  | .inl (l,t,i,c) =>
    if hk : PrunedGraph.KeyActive l t i then
      some (.inr (.chain ⟨(l,t,i),hk⟩ c ⟨0,by have := two_le_chainLength; omega⟩))
    else none
  | .inr (.inl (i,tr,u)) =>
    if hi : Landed i then some (.inr (.fors ⟨i,hi⟩ tr u)) else none
  | .inr (.inr n) =>
    if hn : keptHeight topLayer ≤ n.val then some (.inl (surrogatePosition ⟨n,hn⟩)) else none

theorem dest_chosen {i : Coord} {s : SecretPosition} (hi : chosen i = some s) :
    dest s = some i := by
  rcases i with p | ⟨k,c,⟨_|n,hn⟩⟩ | ⟨x,tr,u⟩ <;> simp only [chosen] at hi
  · split at hi
    · contradiction
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hi
    rw [dest, dite_eq_left a.2]
    exact congrArg (some ∘ Sum.inl) (surrogatePosition_of_surrogateAt ha)
  · cases hi
    rw [dest, dite_eq_left k.2]
  · contradiction
  · cases hi
    rw [dest, dite_eq_left x.2]

theorem chosen_inj {i j : Coord} {s : SecretPosition} (hi : chosen i = some s)
    (hj : chosen j = some s) : i = j :=
  Option.some.inj ((dest_chosen hi).symm.trans (dest_chosen hj))

noncomputable def fill (w : Wide) (s : Values) (i : Coord) : ShakeOutput :=
  match chosen i with
  | some a => withLabel (w i) (s a)
  | none => w i

open Classical in
noncomputable def discarded (w : Wide) (s : Values) (a : SecretPosition) : Digest :=
  if h : ∃ i, chosen i = some a then answerLabel (w h.choose) else s a

theorem discarded_at (w : Wide) (s : Values) (i : Coord) (a : SecretPosition)
    (h : chosen i = some a) : discarded w s a = answerLabel (w i) := by
  have he : ∃ j, chosen j = some a := ⟨i,h⟩
  rw [discarded, dite_eq_left he, chosen_inj he.choose_spec h]

noncomputable def padSwap (q : Wide × Values) := (fill q.1 q.2,discarded q.1 q.2)

theorem padSwap_twice : Function.Involutive padSwap := by
  rintro ⟨w,s⟩
  refine Prod.ext (funext fun i => ?_) (funext fun a => ?_)
  · change fill (fill w s) (discarded w s) i = _
    cases he : chosen i with
    | none => simp [fill,he]
    | some a => simp [fill,he,discarded_at w s i a he, restore_label]
  · change discarded (fill w s) (discarded w s) a = _
    by_cases he : ∃ i, chosen i = some a
    · obtain ⟨i,hi⟩ := he
      rw [discarded_at _ _ i _ hi, fill, hi]
      exact PlantGraph.answer_withLabel _ _
    simp [discarded, he]

end leanSphincs.QuantumProof.PlantLaw
