/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Derive

/-!
# Reading the seeded derivations

The concrete signer obtains each chain start, FORS secret and boundary
surrogate from its designated digest slot.
-/

@[expose] public section
namespace leanSphincs.QuantumProof.PlantLaw
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv uniformOfFintype_apply)
open QuantumGame Security Concrete
open OracleComp OracleSpec
set_option synthInstance.maxSize 512
open SeedModel
variable [Params] {B L : ℕ}

variable (d : SeededReg B)

theorem derived_at (s : SecretPosition) :
    derived d.2.1 s = secretOf (secretSlot s).val
      (d.2.1 (derivationRole d.parameter (secretDomain s))) := by
  simp only [derived, values, address, flatten_key, SeededReg.parameter, SeededReg.keys_fst_parameter]
  exact (secretOf_eq (secretSlot s).isLt _).symm

theorem shake_read (r : ShakeRead) (u : KeygenDomain) :
    simulateQ (tableImpl d.view) (deriveSecrets r d.parameter u d.1 : OracleComp HashesSpec ShakeOutput) =
      pure (shakePrefix r (d.2.1 (derivationRole d.parameter u))) := by
  change simulateQ (tableImpl d.view) (shakePrefix r <$>
    (liftM (HashesSpec.query (.inr (keygenHashInput d.parameter u d.1))) :
      OracleComp HashesSpec ShakeOutput)) = _
  rw [simulateQ_map, simulateQ_spec_query]
  change shakePrefix r (d.view (domCell B .shake (keygenHashInput d.parameter u d.1))) = _
  rw [SeededReg.view_keygenHashInput]
  rfl

theorem read_chain (k : ActiveKey) (c : ChainIndex) :
    d.chainStarts k.1.1 k.1.2.1 k.1.2.2 c =
      derived d.2.1 (.inl (k.1.1,k.1.2.1,k.1.2.2,c)) := by
  rw [derived_at]
  simp only [SeededReg.chainStarts, SeededReg.runView, Seeded.otsSecrets, simulateQ_bind,
    shake_read, pure_bind, simulateQ_pure, Id.run]
  exact secretOf_shakePrefix_chains _ _

theorem read_fors (i : Kept) (tr : FTree) (l : FLeaf) :
    d.forsSecrets i.1 tr l = derived d.2.1 (.inr (.inl (i.1,tr,l))) := by
  rw [derived_at]
  simp only [SeededReg.forsSecrets, SeededReg.runView, Seeded.forsSecrets, simulateQ_bind,
    shake_read, pure_bind, simulateQ_pure, Id.run]
  exact secretOf_shakePrefix_leaves _ _

theorem read_boundary (sp : SurrogatePosition) :
    d.surrogateValues sp.1.val = derived d.2.1 (.inr (.inr sp.1)) := by
  have hh := sp.1.isLt
  have hl := sp.2
  have le : keptHeight topLayer < layerHeight topLayer := by
    rw [Completeness.layerHeight_top]
    omega
  rw [derived_at]
  simp only [SeededReg.surrogateValues, SeededReg.runView, Seeded.surrogates, le, ↓reduceIte,
    simulateQ_bind, shake_read, pure_bind, simulateQ_pure, Id.run, secretSlot, secretDomain,
    surrogateSlot_of_le hl hh]
  apply secretOf_shakePrefix_surrogates
  rw [← maxLayerHeight_sub_keptHeight]
  omega

end leanSphincs.QuantumProof.PlantLaw
