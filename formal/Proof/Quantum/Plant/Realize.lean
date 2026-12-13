/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Supply
public import Proof.Quantum.Terminal.Targets

/-!
# Realizing a fixed tape in the graph construction

The inverse tape splice supplies a witness for the planted-table equations.
The signing history is empty, so all starts come from auxiliary randomness.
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

noncomputable def preTape := (tapeSpliceEquiv signatureLimit L).symm (t,fun _ => 0)

noncomputable def witness : Input B L :=
  let u := preTape t
  ((z.1,fun j => (u.1 j.1).answers j.2),
    ⟨fun j => (u.1 j).start,fun j => (u.1 j).filler,u.2,z.2.1,z.2.2.1,z.2.2.2.1,
      z.2.2.2.2.1,z.2.2.2.2.2⟩)

noncomputable def visible (o : Output B) :=
  visibleOf t (divide t o.1 o.2.2).1

noncomputable def privateTable (o : Output B) := (divide t o.1 o.2.2).2

noncomputable abbrev V := visible t (project t z)
noncomputable abbrev X := privateTable t (project t z)

attribute [local irreducible] encodingAttemptLimit stopTrials tapeSpliceEquiv

theorem tape_witness :
    (tapeSpliceEquiv signatureLimit L
      (rawTape ⟨[]⟩ (witness t z).1 (witness t z).2,(witness t z).2.repl)).1 = t := by
  have e : rawTape ⟨[]⟩ (witness t z).1 (witness t z).2 = (preTape t).1 := by
    funext j
    have hn : ¬ j.val < (SlotHistory.mk []).messages.length := Nat.not_lt_zero _
    rw [rawTape]
    rw [dite_eq_right hn]
    rfl
  rw [e]
  exact congrArg Prod.fst ((tapeSpliceEquiv signatureLimit L).apply_symm_apply (t,fun _ => 0))

theorem visible_witness : vis ⟨[]⟩ (witness t z) = V t z := by
  unfold vis plantedOf plantCoords
  dsimp only
  rw [tape_witness]
  rfl

theorem private_witness : hidden ⟨[]⟩ (witness t z) = X t z := by
  unfold PlantGraph.hidden plantedOf plantCoords
  dsimp only
  rw [tape_witness]
  rfl

open Classical in
theorem project_cell (a : AnalysisDom B) :
    (project t z).2.1 a = if plantedCell (V t z) (X t z) a then z.2.2.2.2.2 a else z.1.2.2 a := rfl

noncomputable def unpackBase (o : Output B) : Base B :=
  (visible t o).answer (privateTable t o) ⟨[]⟩ (Sum.elim o.2.1 (fun _ => 0))

theorem base_eq : unpackBase t (project t z) = z.1.2.2 := by
  classical
  have hu (a : AnalysisDom B) (hn : ¬plantedCell (V t z) (X t z) a) :
      (project t z).2.1 a = z.1.2.2 a := by rw [project_cell, ite_eq_right hn]
  funext a
  by_cases hh : ∃ m r, (V t z).row a = .digest m r
  · obtain ⟨m,r,hr⟩ := hh
    have hn : ¬ (SlotHistory.mk []).Signed m := by simp [SlotHistory.Signed,SlotHistory.messages]
    have he : (V t z).route ⟨[]⟩ a = .cell (.inl a) := by
      simp [Visible.route, hr, hn]
    have hx : ¬plantedCell (V t z) (X t z) a := by simp [plantedCell,hr,he]
    change (V t z).answer (X t z) _ _ a = _
    rw [Visible.answer, hr, Visible.refAnswer, he]
    exact hu a hx
  change (V t z).answer (X t z) _ _ a = _
  refine read_static _ z.1 _ _ hu ?_ ?_ _ _ (fun m r e => hh ⟨m,r,e⟩)
  · rw [← visible_witness, ← private_witness]
    exact graph_cell ⟨[]⟩ (witness t z)
  · rw [← visible_witness]
    exact trial_cell ⟨[]⟩ (witness t z)

end leanSphincs.QuantumProof.PlantLaw
