/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Counts

/-!
# Hidden input incidence

A canonical input to a hidden row determines one 144-bit label in the hidden
table. A digest row has no hidden override.
-/

@[expose] public section
open scoped ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
namespace leanSphincs.QuantumProof.Routed
open Completeness Security QuantumGame Concrete
variable [Params] {B L : ℕ}

open Graph
variable (v : Visible signatureLimit L)

section
attribute [local irreducible] TargetAssignment.parseFields Graph.positionAt encodingKeyAt
  Visible.hiddenEdge surrogateAt Visible.digestCell

theorem row_hidden (y : AnalysisDom B) (p : Position) (i : HiddenSlot)
    (hy : v.row y = .hidden p i) : v.hiddenEdge p = some i := by
  obtain ⟨tag,a⟩ := y
  cases tag with
  | shake => contradiction
  | keccak =>
    unfold Visible.row at hy
    dsimp only at hy
    split at hy
    · contradiction
    split at hy
    · contradiction
    split at hy
    · split at hy
      · split at hy
        · cases hy
          assumption
        · contradiction
      · split at hy <;> contradiction
    · split at hy <;> contradiction
end

theorem slots_input (p : Position) (i : HiddenSlot) (he : v.hiddenEdge p = some i)
    (g : HiddenTable) :
    canonicalGraphSlots (v.chainStart g) (v.forsSecret g)
      (fun q => lowAnswer (v.labelAt g q)) p = [answerLabel (g i)] := by
  cases p with
  | fleaf index tr l =>
    simp only [Visible.hiddenEdge] at he
    split at he
    · rename_i hl
      split at he
      · rename_i hh
        cases he
        simp [canonicalGraphSlots, Visible.forsSecret, hl, Visible.slotValue, hh]
      · contradiction
    · contradiction
  | chain l t leaf c j =>
    simp only [Visible.hiddenEdge] at he
    split at he
    · rename_i hk
      split at he
      · rename_i hh
        cases he
        simp only [canonicalGraphSlots]
        split
        · rename_i hz
          have h0 : ChainStep.input j = ⟨0, by have := two_le_chainLength; omega⟩ := Fin.ext hz
          rw [h0] at hh ⊢
          simp [Visible.chainStart, hk, Visible.slotValue, hh]
        · rename_i hz
          have hj : 0 < j.val := Nat.pos_of_ne_zero hz
          simp only [Position.children, dite_eq_left hj, List.map_cons, List.map_nil,
            Visible.labelAt, dite_eq_left hk]
          have hi : ChainStep.next ⟨j.val-1, by have := j.isLt; omega⟩ =
              ChainStep.input j := Fin.ext (Nat.sub_add_cancel hj)
          rw [hi, Visible.slotValue, ite_eq_left hh]
          rfl
      · contradiction
    · contradiction
  | _ => contradiction

theorem same_label (p : Position) (i : HiddenSlot) (he : v.hiddenEdge p = some i)
    (g g' : HiddenTable) (h : v.input g p = v.input g' p) :
    answerLabel (g i) = answerLabel (g' i) := by
  have h' := (tweakableInput_injective h).2.2
  rw [slots_input v p i he, slots_input v p i he] at h'
  apply bytesLE_injective (n := hashBytes)
  change bytesLE hashBytes (answerLabel (g i)) ++ [] =
    bytesLE hashBytes (answerLabel (g' i)) ++ [] at h'
  simpa only [List.append_nil] using h'

noncomputable def hits (y : AnalysisDom B) := Finset.univ.filter fun g => hit v g y = true

theorem incidence (y : AnalysisDom B) :
    (hits v y).card * 2 ^ 144 ≤ Fintype.card HiddenTable := by
  by_cases h : (hits v y).Nonempty
  · obtain ⟨g,hg⟩ := h
    have hx (u : HiddenTable) (hu : u ∈ hits v y) : hit v u y = true :=
      (Finset.mem_filter.mp hu).2
    have e := hx g hg
    unfold hit hiddenCanonical at e
    cases hr : v.row y <;> rw [hr] at e <;> try contradiction
    rename_i p i
    have he := row_hidden v y p i hr
    have get (u : HiddenTable) (hu : u ∈ hits v y) : y.2.bytes = v.input u p := by
      have hc := hx u hu
      simpa [hit, hiddenCanonical, hr] using hc
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
      (label_card _ (uniform_slot i) (answerLabel (g i))).le
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      same_label v p i he u g ((get u hu).symm.trans (get g hg))⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end leanSphincs.QuantumProof.Routed
