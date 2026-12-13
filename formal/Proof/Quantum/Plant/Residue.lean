/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Realize

/-!
# Recovering displaced randomness

A graph call displaces one pad at its output coordinate. Each stopped
encoding trial displaces one counter pad. Their addresses identify which
pad to store, and all remaining cells retain their free-table pad.
-/

@[expose] public section
namespace leanSphincs.QuantumProof.PlantLaw
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv uniformOfFintype_apply)
open QuantumGame Security Concrete
open OracleComp OracleSpec
set_option synthInstance.maxSize 512
open SeedModel
variable [Params] {B L : ℕ}

open PlantGraph Terminal Graph

def outCoord : Position → Coord
  | .chain l t i c j =>
    if hk : PrunedGraph.KeyActive l t i then
      .inr (.chain ⟨(l,t,i),hk⟩ c (ChainStep.next j))
    else .inl (.chain l t i c j)
  | p => .inl p

variable (v : Visible signatureLimit L) (x : HiddenTable)

noncomputable def trialAt (k : ActiveKey) (b : HashInput) :=
  (v.trials k).find? (fun r => enc v k r.1 = b)

noncomputable def replaced (w : Wide) (u : Trials) (y : AnalysisDom B) : ShakeOutput :=
  match v.row y with
  | .hidden p _ | .visible p => w (outCoord p)
  | .encoding k => ((trialAt v k y.2.bytes).map (fun r => u k r.1)).getD 0
  | _ => 0

noncomputable def edgeCell (B : ℕ) (p : Position) := domCell B .keccak (v.input x p)

theorem input_fit (shape : KeyShape) (p : Position) : (v.input x p).length ≤ 688 := by
  rw [Visible.input, canonicalGraphInput, tweakableHashInput_length_eq, flatMap_digests_length,
    hashBytes_eq]
  suffices ∀ a b g, (canonicalGraphSlots a b g p).length ≤ 36 by
    have := this (v.chainStart x) (v.forsSecret x) (fun q => lowAnswer (v.labelAt x q))
    omega
  intro a b g
  cases p <;> simp only [canonicalGraphSlots, Position.children] <;>
    (try split_ifs) <;> simp [numChains_eq, shape.forsTrees_eq]

theorem edge_marked (shape : KeyShape) (p : Position) (hp : Planted p)
    (w : Wide) (u : Trials) :
    plantedCell v x (edgeCell v x B p) ∧
      replaced v w u (edgeCell v x B p) = w (outCoord p) := by
  have hb := input_fit v x shape p
  have hrow : v.row (edgeCell v x B p) = positionRow v p :=
    row_tweakable v p (canonicalPayload_ne _ _ _ p) hb
  have he : (edgeCell v x B p).2.bytes = v.input x p := domCell_bytes hb
  rw [positionRow, ite_eq_left hp] at hrow
  cases hh : v.hiddenEdge p with
  | none =>
    rw [hh] at hrow
    have hv := he.trans (visible_input v x v.revealed p hp hh)
    simp [plantedCell, Visible.route, hrow, hv, replaced]
  | some i =>
    rw [hh] at hrow
    simp [plantedCell, hrow, he, replaced]

def trialCell (B : ℕ) (k : ActiveKey) (c : Counter) :=
  domCell B .keccak (enc v k c)

theorem trial_marked (k : ActiveKey) (c : Counter) (hc : c ∈ (v.trials k).map Prod.fst)
    (w : Wide) (u : Trials) :
    plantedCell v x (trialCell v B k c) ∧ replaced v w u (trialCell v B k c) = u k c := by
  have hl : (v.keyMessage k).length = hashBytes := by
    unfold Visible.keyMessage GraphView.PublicData.keyMessage
    split <;> exact Cost.rootPayload_length _
  have hr : v.row (trialCell v B k c) = .encoding k := row_encodingInput v k hl c
  have he : (trialCell v B k c).2.bytes = enc v k c :=
    domCell_bytes ((enc_len v k c).trans_le (by decide))
  have hs : (trialAt v k (enc v k c)).isSome := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact List.find?_isSome.mpr ⟨a,ha,decide_eq_true rfl⟩
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hs
  have hd : enc v k a.1 = enc v k c := of_decide_eq_true (List.find?_some
    (p := fun r : Counter × ShakeOutput => decide (enc v k r.1 = enc v k c)) ha)
  have hcounter := (Wots.encodingInput_injective _ _ _ _ hd).2
  have ht : v.trialAnswer k (enc v k c) = some a.2 :=
    congrArg (Option.map Prod.snd) ha
  simp [plantedCell, Visible.route, hr, he, ht, replaced, ha, hcounter]

variable (t : Tape signatureLimit L) (z : Source B)

open Classical in
noncomputable def residue (y : AnalysisDom B) : ShakeOutput :=
  if plantedCell (V t z) (X t z) y then replaced (V t z) (supply z) z.2.2.1 y
  else z.2.2.2.2.2 y

theorem residue_edge (shape : KeyShape) (p : Position) (hp : Planted p) :
    residue t z (edgeCell (V t z) (X t z) B p) = supply z (outCoord p) := by
  have he := edge_marked (B := B) (V t z) (X t z) shape p hp (supply z) z.2.2.1
  rw [residue, ite_eq_left he.1, he.2]

theorem residue_trial (k : ActiveKey) (c : Counter) (hc : c ∈ ((V t z).trials k).map Prod.fst) :
    residue t z (trialCell (V t z) B k c) = z.2.2.1 k c := by
  have he := trial_marked (B := B) (V t z) (X t z) k c hc (supply z) z.2.2.1
  rw [residue, ite_eq_left he.1, he.2]

end leanSphincs.QuantumProof.PlantLaw
