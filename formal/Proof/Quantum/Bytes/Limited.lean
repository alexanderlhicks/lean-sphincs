/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.CounterTail
public import Proof.Quantum.Bytes.AutomatedCost

/-! # Bounded auxiliary signing on the same table

Only the non-target simulation shortens the WOTS+C counter search. The
target key runs the original signer. All layer paths and all optional
results of the auxiliary signer agree outside one common event.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.CounterTail
open Concrete QuantumGame Rpm Rpm.Cost QuantumBytes.Aux
variable [Params]

section
open Seeded
variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery ShakeCallSpec m]

def layer (secretKey : SecretKey) (index : Index) (lay : Layer) : m (Option (LayerSignature lay)) := do
  let tree := treeIndexAt index lay
  let leaf := leafIndexAt index lay
  let message ← layerMessage secretKey index lay
  let some (counter, values) ← otsSignFrom secretKey.parameter lay tree leaf secretKey.seed message trials 0
    | return none
  let path ← layerPath secretKey lay tree leaf
  return some ⟨counter, values, path⟩

def limited (secretKey : SecretKey) (message : Message)
    (attempts : ℕ := digestAttemptLimit) : m (Option Signature) := do
  let base ← deriveRandomizer secretKey.prf secretKey.parameter message
  let some (randomness, _) ← signDigestLoop secretKey message attempts base
    | return none
  let digest ← messageDigest secretKey.parameter secretKey.root message randomness
  let index := digestIndex digest
  let opening ← forsOpen secretKey.parameter index (digestLeaves digest) secretKey.seed
  let some layers ← sequenceLayers (fun lay => layer secretKey index lay) | return none
  return some ⟨randomness, opening, layers⟩

end

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit trials

section
open Security.Natural SchemeHom Seeded

variable {m n : Type → Type} [Monad m] [Monad n]
  [HasQuery HashSpec m] [HasQuery ShakeCallSpec m] [HasQuery HashSpec n] [HasQuery ShakeCallSpec n]
  (φ : SchemeHom m n)

theorem map_layer (secretKey : SecretKey) (index : Index) (lay : Layer) :
    φ.map (layer secretKey index lay) = layer secretKey index lay := by
  simp only [layer, φ.map_bind, map_layerMessage, map_otsSignFrom]
  congr 1
  funext message
  congr 1
  funext result
  cases result with
  | none => simp only [φ.map_pure]
  | some pair => simp only [φ.map_bind, φ.map_pure, map_layerPath]

theorem map_limited (secretKey : SecretKey) (message : Message) (k : ℕ) :
    φ.map (limited secretKey message k) = limited secretKey message k := by
  simp only [limited, φ.map_bind, map_deriveRandomizer, map_signDigestLoop]
  congr 1
  funext base
  congr 1
  funext landed
  cases landed with
  | none => simp only [φ.map_pure]
  | some pair =>
      simp only [φ.map_bind, map_messageDigest, map_forsOpen, map_sequenceLayers, map_layer φ]
      congr 1
      funext digest
      congr 1
      funext opening
      congr 1
      funext layers
      cases layers <;> simp only [φ.map_pure]

end

section
variable {B : ℕ} (T : AnalysisDom B → ShakeOutput) (good : T ∉ bad B)
include good

theorem layer_eq (sk : Seeded.SecretKey) (index : Index) (l : Layer) :
    simulateQ (tableImpl T) (layer sk index l) =
      simulateQ (tableImpl T) (Seeded.signLayer sk index l) := by
  unfold layer Seeded.signLayer Seeded.layerMessage Seeded.keyMessage
  split <;> simp only [bind_assoc, pure_bind, simulateQ_bind]
  all_goals
    simp only [otsSign_eq T _ _ _ _ _ _ good (Cost.rootPayload_length _)]
    rfl

theorem limited_eq_of_digest (sk : Seeded.SecretKey) (m : Message) (k : ℕ)
    (hd : ∀ r, simulateQ (tableImpl T) (Seeded.signDigestLoop sk m k r) =
      simulateQ (tableImpl T) (Seeded.signDigestLoop sk m digestAttemptLimit r)) :
    simulateQ (tableImpl T) (limited sk m k) =
      simulateQ (tableImpl T) (Seeded.sign sk m) := by
  have hl (index : Index) :
      simulateQ (tableImpl T) (sequenceLayers fun l => layer sk index l) =
        simulateQ (tableImpl T) (sequenceLayers fun l => Seeded.signLayer sk index l) := by
    let := idHash (ByteQrom.keccak T)
    let := idShake (ByteQrom.shake T)
    let φ := ByteQrom.hom T
    change φ.map _ = φ.map _
    rw [φ.map_sequenceLayers, φ.map_sequenceLayers]
    exact congrArg sequenceLayers (funext fun l => layer_eq T good sk index l)
  unfold limited Seeded.sign
  rw [simulateQ_bind, simulateQ_bind]
  congr 1
  funext base
  rw [simulateQ_bind, simulateQ_bind, hd]
  congr 1
  funext landed
  cases landed with
  | none => rfl
  | some pair => simp only [simulateQ_bind, hl]; rfl

theorem limited_eq (sk : Seeded.SecretKey) (m : Message) :
    simulateQ (tableImpl T) (limited sk m) =
      simulateQ (tableImpl T) (Seeded.sign sk m) :=
  limited_eq_of_digest T good sk m digestAttemptLimit (fun _ => rfl)

end

/-! ## Query lengths -/

section
variable {ι : Type} {spec : OracleSpec ι} [HasQuery HashSpec (OracleComp spec)]
  [HasQuery ShakeCallSpec (OracleComp spec)] {Q : ι → Prop} {L : Finset ℕ} {seed : MasterSeed}
  (hK : KeccakAdmits spec Q L)

variable (hL : tweakLengths ⊆ L) (hS : ShakeAdmits spec Q seed)
include hK hL hS

theorem layer_queries (sk : Seeded.SecretKey) (hseed : sk.seed = seed) (index : Index)
    (lay : Layer) :
    AllQueriesSatisfy (layer sk index lay :
      OracleComp spec (Option (LayerSignature lay))) Q := by
  subst hseed
  have tail : ∀ root : Digest, AllQueriesSatisfy (do
      let some (counter, values) ← Seeded.otsSignFrom sk.parameter lay (treeIndexAt index lay)
          (leafIndexAt index lay) sk.seed (rootPayload root) trials 0 | return none
      let path ← Seeded.layerPath sk lay (treeIndexAt index lay) (leafIndexAt index lay)
      return some ⟨counter, values, path⟩ :
        OracleComp spec (Option (LayerSignature lay))) Q := by
    intro root
    refine allQueriesSatisfy_bind
      (hK.otsSignFrom hL hS _ _ _ _ _ (Cost.rootPayload_length root) _ _) fun signature => ?_
    rcases signature with _ | ⟨counter, values⟩
    · exact allQueriesSatisfy_pure _ _
    · refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
      unfold Seeded.layerPath
      split
      · exact allQueriesSatisfy_pure _ _
      · exact hK.treePath hL hS _ _ _ _
  unfold layer Seeded.layerMessage Seeded.keyMessage
  split
  · simp only [bind_assoc, pure_bind]
    exact allQueriesSatisfy_bind (hK.treeRoot hL hS _ _ _) tail
  · simp only [bind_assoc, pure_bind]
    exact allQueriesSatisfy_bind (hK.forsKey hL hS _ _) tail

/-- Signing with a key whose seed is `seed` asks only queries satisfying `Q`, as soon as the digest
calls and the randomizer calls of the key do. -/
theorem limited_queries (k : ℕ) (sk : Seeded.SecretKey) (hseed : sk.seed = seed) (h132 : 132 ∈ L)
    (hR : ∀ m, AllQueriesSatisfy (oracleHash (randomizerHashInput sk.prf sk.parameter m) :
      OracleComp spec HashOutput) Q) (m : Message) :
    AllQueriesSatisfy (limited sk m k : OracleComp spec (Option Signature)) Q := by
  subst hseed
  unfold limited deriveRandomizer
  refine allQueriesSatisfy_bind
    (allQueriesSatisfy_bind (hR m) fun _ => allQueriesSatisfy_pure _ _) fun base => ?_
  refine allQueriesSatisfy_bind (hK.signDigestLoop h132 sk m _ _) fun found => ?_
  rcases found with _ | ⟨randomness, _⟩
  · exact allQueriesSatisfy_pure _ _
  · refine allQueriesSatisfy_bind (hK.messageDigest h132 _ _ _ _) fun digest => ?_
    refine allQueriesSatisfy_bind (hK.forsOpen hL hS _ _ _) fun _ => ?_
    refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceDep _ fun lay =>
      layer_queries hK hL hS sk rfl _ lay) fun layers => ?_
    cases layers <;> exact allQueriesSatisfy_pure _ _

end

theorem limited_inputs (k : ℕ) (sk : Seeded.SecretKey) (m : Message) :
    AllQueriesSatisfy (limited sk m k : OracleComp HashesSpec (Option Signature))
      (Sum.elim (fun x => x.length ∈ verifyInputLengths ∨ IsPrfInput sk.prf x)
        (IsSeedInput sk.seed)) :=
  limited_queries (keccakAdmits_hashes fun _ h => Or.inl h)
    tweakLengths_subset_verifyInputLengths
    (shakeAdmits_hashes (isSeedInput_keygenHashInput · · sk.seed)) k sk rfl
    (Finset.mem_insert_self _ _)
    (fun m => (allQueriesSatisfy_query_iff (spec := HashesSpec) (.inl _) _).2
      (Or.inr (isPrfInput_randomizerHashInput _ _ m))) m

def fastReply (s : MasterSeed) (m : Message) : OracleComp HashesSpec (Option Signature) := do
  let z ← derive s
  limited z.2 m

theorem limited_fits (shape : KeyShape) (sk : Seeded.SecretKey) (m : Message)
    (k : ℕ := digestAttemptLimit) :
    AllQueriesSatisfy (limited sk m k : OracleComp HashesSpec _) (Eager.fits 0) := by
  apply (limited_inputs k sk m).mono
  rintro (b | b) hb
  · rcases hb with h | h
    · exact Eager.le_of_mem_verifyInputLengths shape b h
    exact h.1.trans_le (by omega : 128 ≤ max 0 688)
  exact hb.1.trans_le (by omega : 72 ≤ max 0 688)

theorem fastReply_fits (shape : KeyShape) (s : MasterSeed) (m : Message) :
    AllQueriesSatisfy (fastReply s m) (Eager.fits 0) :=
  allQueriesSatisfy_bind (derive_fits shape s) fun z => limited_fits shape z.2 m

theorem fastReply_eq {B : ℕ} (T : AnalysisDom B → ShakeOutput) (good : T ∉ bad B)
    (s : MasterSeed) (m : Message) :
    Id.run (simulateQ (tableImpl T) (fastReply s m)) = signAt T (keygenAt T s).2 m := by
  rw [fastReply, simulateQ_bind]
  simp only [limited_eq T good]
  rfl

/-! ## Query counts -/

open leanSphincs.Cost Transfer

def layerCost (lay : Layer) : ℕ :=
  keyMessageCost lay + (trials * encodeCost + otsKeyCost) + layerPathCost lay

theorem cost_layer (secretKey : Seeded.SecretKey) (index : Index) (lay : Layer) :
    CostAtMost (layer secretKey index lay :
      OracleComp TwoHash (Option (LayerSignature lay))) (layerCost lay) := by
  unfold layer Seeded.layerMessage Seeded.keyMessage
  dsimp only
  generalize treeIndexAt index lay = tree
  generalize leafIndexAt index lay = leaf
  have hrest : ∀ message : HashInput, message.length = hashBytes →
      CostAtMost (do
        let some (counter, values) ← Seeded.otsSignFrom secretKey.parameter lay tree leaf
          secretKey.seed message trials 0 | return none
        let path ← Seeded.layerPath secretKey lay tree leaf
        return some (⟨counter, values, path⟩ : LayerSignature lay) :
        OracleComp TwoHash (Option (LayerSignature lay))) (trials * encodeCost + otsKeyCost + layerPathCost lay) := by
    intro message hmsg
    refine (CostAtMost.otsSignFrom _ _ _ _ _ _ hmsg _ _).bind (b := layerPathCost lay)
      (fun result ↦ ?_) le_rfl
    rcases result with _ | ⟨counter, values⟩
    · exact CostAtMost.pure _ _
    · exact (CostAtMost.layerPath _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) le_rfl
  split
  · next hbelow =>
    simp only [bind_assoc, pure_bind]
    exact (CostAtMost.treeRoot _ _ _ _).bind (fun root ↦ hrest _ (bytesLE_length _ _))
      (by simp [layerCost, keyMessageCost, hbelow]; omega)
  · next hbelow =>
    simp only [bind_assoc, pure_bind]
    exact (CostAtMost.forsKey _ _ _).bind (fun key ↦ hrest _ (bytesLE_length _ _))
      (by simp [layerCost, keyMessageCost, hbelow]; omega)

end leanSphincs.QuantumProof.CounterTail

namespace leanSphincs.QuantumProof.CounterTail
open QuantumGame Concrete Rpm Rpm.Cost QuantumBytes.Aux leanSphincs.Cost Transfer
attribute [local instance] automatedUsersKey

def limitedCost : ℕ :=
  randomizerCost + digestCallCost + digestCalls * digestCallCost +
    forsTrees * treeOpenCost + ∑ lay : Layer, layerCost lay

theorem cost_limited (secretKey : Seeded.SecretKey) (message : Message) :
    CostAtMost (limited secretKey message : OracleComp TwoHash (Option Signature)) limitedCost := by
  have hbase : CostAtMost (leanSphincs.deriveRandomizer secretKey.prf secretKey.parameter message :
      OracleComp TwoHash Randomness) randomizerCost := by
    unfold leanSphincs.deriveRandomizer
    refine (CostAtMost.oracleHash _).bind (fun _ ↦ CostAtMost.pure _ 0) ?_
    rw [Security.randomizerHashInput_length]
    simp [randomizerCost]
  unfold limited Concrete.sequenceLayers
  refine hbase.bind (b := digestCallCost + (digestCalls * digestCallCost +
      (forsTrees * treeOpenCost + ∑ lay : Layer, layerCost lay))) (fun base ↦
    (one_digest _ _ _).bind (fun found ↦ ?_) le_rfl)
    (by simp only [limitedCost]; omega)
  rcases found with _ | ⟨randomness, _⟩
  · exact CostAtMost.pure _ _
  · refine (CostAtMost.messageDigest _ _ _ _).bind
      (b := forsTrees * treeOpenCost + ∑ lay : Layer, layerCost lay) (fun digest ↦
      (CostAtMost.forsOpen _ _ _ _).bind (b := ∑ lay : Layer, layerCost lay) (fun _ ↦
        (CostAtMost.sequenceDep _ layerCost fun lay ↦ cost_layer _ _ _).bind
          (b := 0) (fun layers ↦ ?_) (Nat.add_zero _).le) le_rfl) le_rfl
    rcases layers with _ | layers <;> exact CostAtMost.pure _ _

theorem limitedCost_eq : limitedCost = 2446149 := by decide +kernel

theorem limited_bound (sk : Seeded.SecretKey) (m : Message) :
    IsTotalQueryBound (limited sk m : OracleComp HashesSpec _) limitedCost := by
  rw [← map_limited directHom]
  exact isWeightBound_simulateQ direct _ (fun _ => 1) direct_cost (cost_limited sk m)

theorem fastReply_bound (s : MasterSeed) (m : Message) :
    IsTotalQueryBound (fastReply s m) (Rpm.Cost.keygenCost + limitedCost) :=
  isTotalQueryBound_bind (key_bound s) fun z => limited_bound z.2 m

end leanSphincs.QuantumProof.CounterTail
