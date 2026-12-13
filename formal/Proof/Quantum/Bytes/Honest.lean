/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Spec.Main
public import Proof.Quantum.Hops.Compile

/-!
# Byte algorithms on the shared QROM table

Key generation, signing and verification use the hash-parametric algorithms of
`Spec.Gen`. Every SHAKE request reads a prefix of the very same full response.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.ByteQrom
open QuantumGame QuantumProof Rpm
abbrev Request := Vector UInt8 Spec.MSG_LEN
abbrev Reply := Option Spec.Bytes
abbrev Log := List (Spec.Bytes × Reply)
abbrev Candidate := Request × Spec.Bytes

section
variable [Params] {B : ℕ} (T : AnalysisDom B → ShakeOutput)

def keccak : QueryImpl HashSpec Id := ⟨fun x => lowAnswer (T (domCell B .keccak x))⟩
def shake (x : HashInput) : ShakeOutput := T (domCell B .shake x)

def hashes : Spec.Hashes Id where
  keccak256 x := bytesLE 32 (keccak T x)
  shake256 x n := (bytesLE shakeBytes (shake T x)).take n

theorem agree : Spec.HashesAgree (hashes T) (keccak T) (shake T) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

open Security.Natural in
def hom : @SchemeHom _ (OracleComp HashesSpec) Id _ _ _ _ (idHash (keccak T)) (idShake (shake T)) :=
  letI := idHash (keccak T)
  letI := idShake (shake T)
  { map := fun x => simulateQ (tableImpl T) x
    map_pure := fun a => simulateQ_pure _ a
    map_bind := fun x g => simulateQ_bind _ x g
    map_hash := fun x => simulateQ_spec_query (tableImpl T) (.inl x)
    map_shake := fun c => by
      show simulateQ (tableImpl T) (shakePrefix c.2 <$>
        (liftM (HashesSpec.query (.inr c.1)) : OracleComp HashesSpec ShakeOutput)) =
          shakePrefix c.2 (shake T c.1)
      rw [simulateQ_map, simulateQ_spec_query]
      rfl }

theorem key_eq (seed : MasterSeed) :
    keygenAt T seed = @Seeded.keygenFromSeed _ Id _ (idHash (keccak T)) (idShake (shake T)) seed :=
  @Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _ _ (idHash (keccak T)) (idShake (shake T)) (hom T) seed

theorem sign_eq (sk : Seeded.SecretKey) (m : Message) :
    signAt T sk m = @Seeded.sign _ Id _ (idHash (keccak T)) (idShake (shake T)) sk m :=
  @Security.Natural.SchemeHom.map_sign _ _ _ _ _ _ _ (idHash (keccak T)) (idShake (shake T)) (hom T) sk m

theorem verify_eq (pk : PublicKey) (g : SignedMessage) :
    verifyAt T pk g = @Concrete.verify _ Id _ (idHash (keccak T)) pk g.message g.signature :=
  @Security.Natural.SchemeHom.map_verify _ _ _ _ _ _ (@shakeTableCall _ ⟨shake T⟩)
    (idHash (keccak T)) (idShake (shake T)) (tableEvalHom (keccak T) (shake T)) pk g.message g.signature

def encodeLog (log : QueryLog SigningSpec) : Log :=
  log.map fun x => (Spec.encMessage x.1, Option.map Spec.encSignature x.2)


variable (p : Spec.Profile) (seed : MasterSeed)

/-- The seed and public and secret keys are all used in their byte encodings. -/
def keys := Id.run (Spec.Gen.keygen (hashes T) (Spec.encSeed seed) p.b)

def winning (pk : Spec.Bytes) (log : Log) (g : Candidate) : Prop :=
  log.length ≤ p.limit ∧ (g.1.toList, some g.2) ∉ log ∧
    Id.run (Spec.Gen.verify (hashes T) pk g.1.toList g.2) = true

structure Agreement (decode : Candidate → SignedMessage) : Prop where
  pk : (keys T p seed).1 = Spec.encPublicKey (keygenAt T seed).1
  reply (m : Request) :
    Id.run (Spec.Gen.sign (hashes T) (keys T p seed).2 m.toList) =
      Option.map Spec.encSignature (signAt T (keygenAt T seed).2 (Spec.decMessage m))
  accept (g : Candidate) (log : QueryLog SigningSpec) :
    winning T p (keys T p seed).1 (encodeLog log) g →
    wins (decode g) log (verifyAt T (keygenAt T seed).1 (decode g)) = 1

end

def decode (p : Spec.Profile) (g : Candidate) : @SignedMessage p.params :=
  @SignedMessage.mk p.params (Spec.decMessage g.1) (Spec.decSignature p g.2)

attribute [local irreducible] Spec.Gen.sign Seeded.sign Seeded.keygenFromSeed Spec.Gen.verify

theorem agreement (p : Spec.Profile) {B : ℕ} (T : AnalysisDom B → @ShakeOutput p.params)
    (seed : MasterSeed) : @Agreement p.params B T p seed (decode p) := by
  let _ := p.params
  have hk : keys T p seed =
      (Spec.encPublicKey (keygenAt T seed).1, Spec.encSecretKey p.b (keygenAt T seed).2) := by
    rw [key_eq]
    exact Spec.keygen_bridge p _ _ _ (agree T) seed
  refine ⟨congrArg Prod.fst hk, ?_, ?_⟩
  · intro m
    rw [hk, sign_eq, key_eq]
    have h := Spec.sign_bridge p _ _ _ (agree T) seed (Spec.decMessage m)
    rw [Spec.encMessage_decMessage] at h
    simpa only [Id.run] using h
  · intro g log h
    obtain ⟨hl, fresh, hv⟩ := h
    rw [hk] at hv
    have len := (Spec.verify_lengths _ _ _ _ hv).2
    have round := Spec.encSignature_decSignature p g.2 len
    have valid : SigningTranscript.Valid log := by
      have he : p.limit = signatureLimit := by cases p <;> rfl
      simpa only [encodeLog, List.length_map, he, SigningTranscript.Valid] using hl
    have hn : ¬ SigningTranscript.Contains log (decode p g) := by
      rintro ⟨x,hx,hm,hs⟩
      apply fresh
      refine List.mem_map.mpr ⟨x,hx,?_⟩
      rw [hm, hs]
      simp only [decode, Spec.encMessage_decMessage, Option.map_some, round]
    have hv' : verifyAt T (keygenAt T seed).1 (decode p g) = true := by
      rw [verify_eq]
      change @Concrete.verify p.params Id _ (idHash (keccak T)) (keygenAt T seed).1
        (Spec.decMessage g.1) (Spec.decSignature p g.2) = true
      rw [← Spec.verify_bridge p _ _ _ (agree T), Spec.encMessage_decMessage, round]
      exact hv
    simp [wins, hv', valid, hn]

end leanSphincs.ByteQrom
