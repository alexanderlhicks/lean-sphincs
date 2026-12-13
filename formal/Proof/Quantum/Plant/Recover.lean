/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Residue

/-!
# The output and the unused table determine the input

For each position or secret slot, either a graph call displaced its
initial value or the seed still carries it. The stopped trials determine
exactly the encoding pads that were displaced.
-/

@[expose] public section
namespace leanSphincs.QuantumProof.PlantLaw
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv uniformOfFintype_apply)
open QuantumGame Security Concrete
open OracleComp OracleSpec
set_option synthInstance.maxSize 512
open SeedModel
variable [Params] {B L : ℕ}

open PlantGraph
variable (t : Tape signatureLimit L) (z : Source B)

def saved (o : Output B) : Wide := Sum.elim o.1.2.1 o.1.2.2.2

theorem saved_label (p : Position) (hn : ∀ q, Planted q → outCoord q ≠ .inl p) :
    saved (project t z) (.inl p) = supply z (.inl p) := by
  classical
  change plantedLabels z.1 z.2.1 p = fill _ _ (.inl p)
  by_cases hp : Planted p
  · rw [fill, chosen, ite_eq_left hp]
    cases p with
    | chain => rfl
    | _ => exact (hn _ hp rfl).elim
  rw [fill, chosen, ite_eq_right hp]
  cases hs : surrogateAt p with
  | none =>
    cases p <;> simp only [plantedLabels, hp, hs, ↓reduceIte, Option.map_none, Sum.elim_inl]
  | some sp =>
    have h : plantedLabels z.1 z.2.1 p =
        withLabel (z.2.1 p) (z.1.surrogateValues sp.1.val) := by
      cases p <;> first | contradiction | simp [plantedLabels,hp,hs]
    rw [h, read_boundary]
    rfl

theorem saved_slot (i : HiddenSlot) (hn : ∀ q, Planted q → outCoord q ≠ .inr i) :
    saved (project t z) (.inr i) = supply z (.inr i) := by
  change honestSlot z.1 z.2.2.2.2.1 i = fill _ _ (.inr i)
  rcases i with ⟨k,c,⟨_|j,hj⟩⟩ | ⟨i,tr,l⟩
  · simp only [honestSlot, read_chain z.1 k c, fill, chosen, Sum.elim_inr]
  · let step : ChainStep := ⟨j, by omega⟩
    apply False.elim
    apply hn (.chain k.1.1 k.1.2.1 k.1.2.2 c step) k.2
    rw [outCoord, dite_eq_left k.2]
    rfl
  · simp only [honestSlot, read_fors z.1 i tr l, fill, chosen, Sum.elim_inr]

attribute [local irreducible] encodingAttemptLimit stopTrials

theorem saved_trial (k : ActiveKey) (c : Counter) (hc : c ∉ ((V t z).trials k).map Prod.fst) :
    (project t z).1.2.2.1 k c = z.2.2.1 k c := by
  have ht : (V t z).trials k = stopTrials (answers z.1 z.2 k) :=
    trials_mask _ _
  rw [ht] at hc
  change (if c ∈ (stopTrials (answers z.1 z.2 k)).map Prod.fst then answers z.1 z.2 k c
    else z.2.2.1 k c) = _
  exact ite_eq_right hc

noncomputable def complete : Big B := (project t z,residue t z)

variable {z} {y : Source B}

theorem supply_eq (shape : KeyShape) (he : complete t z = complete t y) : supply z = supply y := by
  have hp : project t z = project t y := congrArg Prod.fst he
  have hv : V t z = V t y := congrArg (visible t) hp
  have hx : X t z = X t y := congrArg (privateTable t) hp
  have hr : residue t z = residue t y := congrArg Prod.snd he
  funext i
  by_cases hi : ∃ p, Planted p ∧ outCoord p = i
  · obtain ⟨p,hp',rfl⟩ := hi
    rw [← residue_edge t z shape p hp', ← residue_edge t y shape p hp', hv, hx, hr]
  push Not at hi
  cases i with
  | inl p => rw [← saved_label t z p hi, ← saved_label t y p hi, hp]
  | inr j => rw [← saved_slot t z j hi, ← saved_slot t y j hi, hp]

theorem trial_eq (he : complete t z = complete t y) : z.2.2.1 = y.2.2.1 := by
  have hp : project t z = project t y := congrArg Prod.fst he
  have hv : V t z = V t y := congrArg (visible t) hp
  have hr : residue t z = residue t y := congrArg Prod.snd he
  funext k c
  by_cases hc : c ∈ ((V t z).trials k).map Prod.fst
  · have hc' := hc
    rw [hv] at hc'
    rw [← residue_trial t z k c hc, ← residue_trial t y k c hc', hv, hr]
  · have hc' := hc
    rw [hv] at hc'
    rw [← saved_trial t z k c hc, ← saved_trial t y k c hc', hp]

open Classical in
theorem pad_at (a : AnalysisDom B) :
    z.2.2.2.2.2 a = if plantedCell (V t z) (X t z) a then (project t z).2.1 a else residue t z a := by
  rw [project_cell, residue]
  split <;> rfl

theorem recover (shape : KeyShape) (he : complete t z = complete t y) : initial z = initial y := by
  have hp : project t z = project t y := congrArg Prod.fst he
  have hv : V t z = V t y := congrArg (visible t) hp
  have hx : X t z = X t y := congrArg (privateTable t) hp
  have hr : residue t z = residue t y := congrArg Prod.snd he
  have h₁ : z.1.parameter = y.1.parameter := congrArg (fun o => o.1.1) hp
  have h₂ : z.1.2.2 = y.1.2.2 := (base_eq t z).symm.trans
    ((congrArg (unpackBase t) hp).trans (base_eq t y))
  have h₃ : z.2.2.2.1 = y.2.2.2.1 := congrArg (fun o => o.2.2) hp
  have h₄ : z.2.2.2.2.2 = y.2.2.2.2.2 := by
    funext a
    rw [pad_at t (z := z) a, pad_at t (z := y) a, hv, hx, hp, hr]
  rw [initial, initial, h₁, h₂, h₃, h₄, supply_eq t shape he, trial_eq t he]

/-- Uniformity of the full graph and free and hidden tables conditional on any tape. -/
theorem graphLaw (shape : KeyShape) (B L : ℕ) : GraphLaw B L := by
  classical
  intro t
  have hu := recover_uniform (initial_uniform B) (complete t) rfl (fun _ _ => recover t shape)
  have e : project (B := B) t = Prod.fst ∘ complete t := rfl
  rw [e, ← PMF.map_comp, hu, map_fst_uniformOfFintype]

end leanSphincs.QuantumProof.PlantLaw
