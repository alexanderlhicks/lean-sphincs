/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Transport

/-!
# Independent digest slots in the derivation table

The parameter selects the role of each secret. These roles avoid the key
row, and each secret uses a distinct pair of role and slot.
-/

@[expose] public section
namespace leanSphincs.QuantumProof.PlantLaw
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv uniformOfFintype_apply)
open QuantumGame Security Concrete
open OracleComp OracleSpec
set_option synthInstance.maxSize 512
open SeedModel
variable [Params] {B L : ℕ}

abbrev Bits := Role × Fin shakeSlots → Digest
abbrev Values := SecretPosition → Digest
abbrev Roles := Role → ShakeOutput

def flatten : Roles ≃ Bits :=
  (Equiv.piCongrRight fun _ => slotEquiv).trans (Equiv.curry _ _ _).symm

def key : Role × Fin shakeSlots :=
  (keysRole,⟨0, (Nat.two_pow_pos _).trans_le (le_max_right _ _)⟩)

def address (p : PublicParameter) (s : SecretPosition) :=
  (derivationRole p (secretDomain s),secretSlot s)

theorem distinct (p : PublicParameter) (s : SecretPosition) : address p s ≠ key := by
  intro he
  have h : secretDomain s ≠ .keys := by
    rcases s with ⟨_,_,_,_⟩ | ⟨_,_,_⟩ | _ <;> exact fun e => by cases e
  exact derivationRole_ne_keysRole p h (congrArg Prod.fst he)

theorem role_inj (p : PublicParameter) {u w : KeygenDomain}
    (he : derivationRole p u = derivationRole p w) : u = w := by
  have hc := (eq_keyedCell_of_keyedRole (keyedRole_keygenHashInput (B := 0) 0 0 p u)).trans
    ((congrArg (keyedCell 0 0 0) he).trans (eq_keyedCell_of_keyedRole
      (keyedRole_keygenHashInput (B := 0) 0 0 p w)).symm)
  have hb := congrArg (fun y : AnalysisDom 0 => y.2.bytes) hc
  have e (d : KeygenDomain) : (domCell 0 .shake (keygenHashInput p d 0)).2.bytes =
      keygenHashInput p d 0 := by
    rw [domCell_of_le .shake ((isSeedInput_keygenHashInput _ _ _).1.trans_le (by decide)),
      addressOf_bytes]
  simp only [e] at hb
  exact (keygenInput_injective hb).2.1

theorem address_inj (p : PublicParameter) : Function.Injective (address p) := by
  intro s t he
  exact secretDomain_slot_injective (role_inj p (congrArg Prod.fst he)) (congrArg Prod.snd he)

def values (b : Bits) : Values := fun s => b (address (b key) s)

def renewBit (s : SecretPosition) (q : Bits × Digest) := Resample.swap (address (q.1 key) s) q

theorem same_key (s : SecretPosition) (q : Bits × Digest) : (renewBit s q).1 key = q.1 key :=
  Function.update_of_ne (distinct _ _).symm _ _

theorem renewBit_twice (s : SecretPosition) : Function.Involutive (renewBit s) := by
  intro q
  change Resample.swap (address ((renewBit s q).1 key) s) (renewBit s q) = _
  rw [same_key]
  exact Resample.twice _ q

theorem parameter_law :
    (uniformOfFintype Bits).map (fun b => b key) = uniformOfFintype Digest := by
  rw [Resample.refresh (Resample.swap key) (Resample.twice key) id (PMF.map_id _)
    (fun b : Bits => b key) (fun _ => id) (fun _ _ => by simp [Resample.swap]),
    PMF.map_id, PMF.bind_const]

theorem values_fresh : Resample.Fresh (fun b : Bits => b key) values := by
  apply Resample.family
  intro s
  refine Resample.refresh (renewBit s) (renewBit_twice s) id (PMF.map_id _) _ _ ?_
  intro b d
  refine Prod.ext (Prod.ext (same_key s (b,d)) (funext fun ⟨t,ht⟩ => ?_)) ?_
  · simp only [values, same_key]
    exact Function.update_of_ne (fun e => ht (address_inj _ e)) _ _
  · simp only [values, same_key]
    exact Function.update_self _ _ _

def derived (r : Roles) : Values := values (flatten r)

theorem flatten_key (r : Roles) : flatten r key = keyParameter (r keysRole) := by
  have he := secretOf_eq key.2.isLt (r keysRole)
  exact he.symm

theorem derived_law : (uniformOfFintype Roles).map
    (fun r => (keyParameter (r keysRole), derived r)) = uniformOfFintype (PublicParameter × Values) := by
  have hv : (uniformOfFintype Bits).map (fun b => (b key,values b)) =
      uniformOfFintype (Digest × Values) := by
    rw [show _ = _ from values_fresh]
    have he := attach parameter_law Values
    rw [← bind_map_uniformOfFintype (fun b : Bits => fun s : Values => (b key,s))] at he
    exact he
  have e := chain (uniformOfFintype_map_equiv flatten) hv
  simp only [Function.comp_def, flatten_key] at e
  exact e

end leanSphincs.QuantumProof.PlantLaw
