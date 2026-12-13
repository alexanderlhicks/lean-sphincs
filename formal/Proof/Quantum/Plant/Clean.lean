/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Average
public import Proof.Quantum.Plant.Resample

/-!
# Data independent of the scan starts

The public parameter, the full graph and the encoding answers use no
randomizer labels. The graph induction keeps full SHAKE answers even where
only a truncation of the answer enters the next input.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.PlantLaw
open Security Security.Graph Concrete QuantumGame
variable [Params] {B L : ℕ}
variable (d : SeededReg B) (p : PublicParameter) (m : Message) (u : ShakeOutput)


theorem parameter : (Deferred.install p m u d).parameter = d.parameter :=
  congrArg (fun z => z.1.parameter) (Deferred.keys p m u d)

def derivations : HashesSpec.Domain → Prop := Sum.elim (fun _ => False) (fun _ => True)

theorem shakeOnly {α : Type} {x : OracleComp HashesSpec α}
    (hx : AllQueriesSatisfy x derivations) : (Deferred.install p m u d).runView x = d.runView x := by
  apply Deferred.simulate_eq hx
  rintro (b|b) h
  · exact False.elim h
  · exact Deferred.shake p m u d b

theorem admissible : ShakeAdmits HashesSpec derivations d.1 :=
  shakeAdmits_hashes fun _ _ => trivial

theorem chains : (Deferred.install p m u d).chainStarts = d.chainStarts := by
  funext l t i
  rw [SeededReg.chainStarts, SeededReg.chainStarts, parameter]
  unfold Seeded.otsSecrets
  exact shakeOnly d p m u (allQueriesSatisfy_bind (admissible d _ _ _) fun _ =>
    allQueriesSatisfy_pure _ _)

theorem secrets : (Deferred.install p m u d).forsSecrets = d.forsSecrets := by
  funext i tr
  simp only [SeededReg.forsSecrets, parameter]
  unfold Seeded.forsSecrets
  exact shakeOnly d p m u (allQueriesSatisfy_bind (admissible d _ _ _) fun _ =>
    allQueriesSatisfy_pure _ _)

theorem surrogate : (Deferred.install p m u d).surrogateValues = d.surrogateValues := by
  rw [SeededReg.surrogateValues, SeededReg.surrogateValues, parameter]
  change (Deferred.install p m u d).runView (Seeded.surrogates d.parameter d.1 topLayer) = _
  apply shakeOnly
  unfold Seeded.surrogates
  split
  · exact allQueriesSatisfy_bind (admissible d _ _ _) fun _ => allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

theorem view (b : HashInput) (hb : b.length ≠ 128) :
    (Deferred.install p m u d).view (domCell B .keccak b) = d.view (domCell B .keccak b) := by
  apply Deferred.view
  by_cases h : b.length ≤ max B 688
  · rw [domCell_of_le .keccak h]
    simp [keyedRole, addressOf_bytes, hb]
  simp [domCell, h, keyedRole, Address.bytes]

theorem wide : (Deferred.install p m u d).wideLabels = d.wideLabels := by
  have he : (Deferred.install p m u d).initialLabels = d.initialLabels := by
    funext q
    simp only [SeededReg.initialLabels, surrogate]
  have hw : PlantGraph.write (Deferred.install p m u d) = PlantGraph.write d := by
    funext lab q
    simp only [PlantGraph.write, PlantGraph.answer, parameter, chains, secrets]
    rw [view _ _ _ _ _ (by
      rw [canonicalGraphInput, tweakableHashInput_length', flatMap_digests_length, hashBytes_eq]
      omega)]
  change (graphOrder Planted).foldl (PlantGraph.write (Deferred.install p m u d)) (Deferred.install p m u d).initialLabels =
    (graphOrder Planted).foldl (PlantGraph.write d) d.initialLabels
  rw [hw, he]

theorem labels (pad : Position → ShakeOutput) :
    plantedLabels (Deferred.install p m u d) pad = plantedLabels d pad := by
  funext q
  cases q <;> simp only [plantedLabels, wide, surrogate]

theorem slots (pad : HiddenTable) : honestSlot (Deferred.install p m u d) pad = honestSlot d pad := by
  funext q
  rcases q with ⟨k,c,⟨_|n,hn⟩⟩|⟨i,tr,l⟩ <;> simp only [honestSlot, chains, secrets, wide]

abbrev Base (B : ℕ) := AnalysisDom B → ShakeOutput
abbrev Pads (B : ℕ) := PlantGraph.Labels × (ActiveKey → Counter → ShakeOutput) ×
  HiddenTable × HiddenTable × Base B

def pads (a : PlantAux signatureLimit L B) : Pads B :=
  (a.labels,a.trials,a.slots,a.pads,a.free)

def queryBytes (P : PublicParameter) (lab : PlantGraph.Labels) (k : ActiveKey) (c : Counter) :=
  Wots.encodingInput P k.1.1 k.1.2.1 k.1.2.2
    ((GraphView.publicData fun q => lowAnswer (lab q)).keyMessage k.1.1 k.1.2.1 k.1.2.2) c

theorem query_length (P : PublicParameter) (lab : PlantGraph.Labels)
    (k : ActiveKey) (c : Counter) : (queryBytes P lab k c).length = 62 := by
  rw [show 62 = 2 * hashBytes + 26 by rw [hashBytes_eq]]
  unfold queryBytes
  apply Terminal.encodingInput_length
  unfold GraphView.PublicData.keyMessage
  split <;> exact Cost.rootPayload_length _

noncomputable def answers (a : Pads B) (k : ActiveKey) (c : Counter) :=
  d.view (domCell B .keccak (queryBytes d.parameter (plantedLabels d a.1) k c))

theorem answers_eq (a : Pads B) : answers (Deferred.install p m u d) a = answers d a := by
  funext k c
  rw [answers, answers, parameter, labels]
  apply view
  rw [query_length]
  decide

noncomputable def seed (a : Pads B) : VisibleSeed :=
  (d.parameter, plantedLabels d a.1,
    fun k c => if c ∈ (stopTrials (answers d a k)).map Prod.fst then answers d a k c else a.2.1 k c,
    honestSlot d a.2.2.2.1)

theorem seed_eq (a : Pads B) : seed (Deferred.install p m u d) a = seed d a := by
  simp only [seed, parameter, labels, answers_eq, slots]

end leanSphincs.QuantumProof.PlantLaw
