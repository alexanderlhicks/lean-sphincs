/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Replay
public import Proof.MultiUser.Reduction.Points

/-!
# Finite densities of the forbidden answers

Encoding collisions require equality of one digest label. For a message digest
the exact density counts the product of the opened leaf sets at each kept index.
-/

@[expose] public section
open scoped ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
namespace leanSphincs.QuantumProof.Routed
open Completeness Security QuantumGame Concrete
variable [Params] {B L : ℕ}

theorem uniform_label :
    (uniformOfFintype ShakeOutput).map answerLabel = uniformOfFintype Digest := by
  let s := splitHashOutputEquiv digestBits digestBits_le_output
  have f : answerLabel = Prod.fst ∘ s ∘ Prod.fst ∘ splitAnswer := rfl
  rw [f, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp,
    uniformOfFintype_map_equiv, map_fst_uniformOfFintype, uniformOfFintype_map_equiv,
    map_fst_uniformOfFintype]

theorem label_card {X : Type} [Fintype X] [Nonempty X] (f : X → Digest)
    (hf : (uniformOfFintype X).map f = uniformOfFintype Digest) (d : Digest) :
    (Finset.univ.filter fun x => f x = d).card * 2 ^ 144 = Fintype.card X := by
  have h := card_fiber_mul_card_of_map hf d
  rw [Fintype.card_subtype, show Fintype.card Digest = 2 ^ 144 by
    rw [Fintype.card_bitVec, digestBits_eq]] at h
  exact h

theorem uniform_slot (i : HiddenSlot) :
    (uniformOfFintype HiddenTable).map (fun g => answerLabel (g i)) =
      uniformOfFintype Digest := by
  rw [Resample.refresh (Resample.swap i) (Resample.twice i) answerLabel uniform_label
    (fun g : HiddenTable => answerLabel (g i)) (fun _ => id)
    (fun _ _ => by simp [Resample.swap]), PMF.map_id, PMF.bind_const]

def Thin (S : Finset ShakeOutput) : Prop := S.card * 2 ^ 144 ≤ Fintype.card ShakeOutput

theorem thin_empty : Thin ∅ := by simp [Thin]

theorem thin_label (u : ShakeOutput) : Thin (labelSet u) :=
  (label_card answerLabel uniform_label (answerLabel u)).le

theorem thin_encoding (e : Encoding) :
    Thin (Finset.univ.filter fun z => TargetSum.decodeOutput (lowAnswer z) = some e) := by
  unfold Thin
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (label_card answerLabel uniform_label (pack e)).le
  intro z hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, truncateHash_of_decode (Finset.mem_filter.mp hz).2⟩

variable (v : Visible signatureLimit L)

theorem thin_hidden (p : Position) : Thin (v.hiddenForbidden p) := by
  cases p with
  | chain =>
    simp only [Visible.hiddenForbidden]
    split
    · split
      · exact thin_empty
      · exact thin_label _
    · exact thin_empty
  | _ => exact thin_label _

abbrev Point := Index × (FTree → FLeaf)

def covered (d : Point) : Prop :=
  ∃ h : Landed d.1, ∀ tr, d.2 tr ∈ openedLeaves v.tape ⟨_,h⟩ tr

def coveredEquiv : {d // covered v d} ≃
    (Σ i : Kept, ∀ tr, ↥(openedLeaves v.tape i tr)) where
  toFun d := ⟨⟨d.1.1,d.2.choose⟩,fun tr => ⟨d.1.2 tr,d.2.choose_spec tr⟩⟩
  invFun d := ⟨(d.1.1,fun tr => (d.2 tr).1),d.1.2,fun tr => (d.2 tr).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem point_count (shape : KeyShape) : Fintype.card Point = 2 ^ 188 := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    shape.totalHeight_eq, shape.forsHeight_eq, shape.forsTrees_eq]
  norm_num

theorem parsed (y : ShakeOutput) :
    leanSphincs.MultiUser.Core.ptD (lowAnswer y) = (parseIndex y, parseLeaves y) := by
  unfold leanSphincs.MultiUser.Core.ptD leanSphincs.MultiUser.Core.digestOfAnswer parseIndex parseLeaves parseDigest
  rw [truncateMessageDigest, leanSphincs.digestValue,
    Finset.sum_eq_single firstCall (fun i _ hi => absurd (digestCall_eq_first i) hi)
      (fun hn => absurd (Finset.mem_univ _) hn)]
  simp only [firstCall, mul_zero, pow_zero, mul_one]

open leanSphincs.MultiUser in
theorem count_low (shape : KeyShape) [DecidablePred (covered v)] :
    Fintype.card {u : HashOutput // covered v (Core.ptD u)} * 2 ^ 188 =
      (∑ i : Kept, ∏ tr, (openedLeaves v.tape i tr).card) * Fintype.card HashOutput := by
  have h := Core.average_ptD (fun d => if covered v d then (1 : ℝ≥0∞) else 0)
  rw [Cover.average_indicator, Cover.average_indicator,
    ENNReal.div_eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj, ← Fintype.card_subtype,
    ← Fintype.card_subtype, Fintype.card_congr (coveredEquiv v), Fintype.card_sigma] at h
  simp only [Fintype.card_pi, Fintype.card_coe] at h
  rw [← point_count shape, mul_comm, mul_comm _ (Fintype.card HashOutput)]
  exact h

theorem count_digest (shape : KeyShape) :
    v.digestForbidden.card * 2 ^ 188 =
      (∑ i : Kept, ∏ tr, (openedLeaves v.tape i tr).card) * Fintype.card ShakeOutput := by
  classical
  let P := fun u => covered v (leanSphincs.MultiUser.Core.ptD u)
  have e : v.digestForbidden = Finset.univ.filter (fun y => P (lowAnswer y)) := by
    ext y
    simp only [Visible.digestForbidden, Finset.mem_filter, P, parsed]
    rfl
  rw [e, ← Fintype.card_subtype,
    Fintype.card_congr (splitAnswer.subtypeEquiv (p := fun y => P (lowAnswer y))
      (q := fun p => P p.1) fun y => by rw [splitAnswer_fst]),
    Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (β := WideAncilla) (p := P)),
    Fintype.card_prod, mul_right_comm]
  unfold P
  rw [count_low v shape, mul_assoc, ← Fintype.card_prod, Fintype.card_congr splitAnswer]

theorem digest_density (shape : KeyShape) :
    (v.digestForbidden.card : ℝ) = coverage v.tape / 2 ^ 144 * Fintype.card ShakeOutput := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (count_digest v shape)
  unfold coverage
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_prod] at h
  push_cast
  rw [div_div, ← pow_add, div_mul_eq_mul_div]
  exact (eq_div_iff (by positivity)).mpr h

end leanSphincs.QuantumProof.Routed
