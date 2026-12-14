/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.ManyKeys
public import Proof.Rpm.Cost

/-!
# Explicit work bounds for simulating auxiliary users

A Keccak call and a SHAKE prefix request each use one point in the hash game.
Their classical permutation costs are upper bounds on this charge on every path.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumBytes.Aux
open Model Transfer Rpm Security.Natural ByteQrom

variable [Params]

def direct : QueryImpl TwoHash (OracleComp HashesSpec) := ⟨fun
  | .inl x => liftM (HashesSpec.query (.inl x))
  | .inr (x,r) => shakePrefix r <$> (liftM (HashesSpec.query (.inr x)) :
      OracleComp HashesSpec ShakeOutput)⟩

def directHom : SchemeHom (OracleComp TwoHash) (OracleComp HashesSpec) where
  map := fun x => simulateQ direct x
  map_pure := fun a => simulateQ_pure _ a
  map_bind := fun x f => simulateQ_bind _ x f
  map_hash := fun input => simulateQ_spec_query direct (.inl input)
  map_shake := fun call => simulateQ_spec_query direct (.inr call)

theorem direct_cost (i : TwoHash.Domain) :
    QueryCostAtMost (direct i) (fun _ => 1) (hashPermutationCost ShakeRead.bytes i) := by
  rcases i with x | ⟨x,r⟩
  · exact (isWeightBound_query (spec := HashesSpec) (fun _ => 1) (.inl x)).mono
      (by simp [hashPermutationCost])
  · exact (isWeightBound_map (shakePrefix r)
      (isWeightBound_query (spec := HashesSpec) (fun _ => 1) (.inr x))).mono
        (by simp [hashPermutationCost]; omega)

theorem key_bound (s : MasterSeed) : IsTotalQueryBound (derive s) Rpm.Cost.keygenCost := by
  unfold derive
  rw [← directHom.map_keygenFromSeed]
  exact isWeightBound_simulateQ direct _ (fun _ => 1) direct_cost
    (Rpm.Cost.CostAtMost.keygenFromSeed s)

theorem sign_bound (sk : Seeded.SecretKey) (m : Message) :
    IsTotalQueryBound (Seeded.sign sk m : OracleComp HashesSpec _) Rpm.Cost.signCost := by
  rw [← directHom.map_sign]
  exact isWeightBound_simulateQ direct _ (fun _ => 1) direct_cost
    (Rpm.Cost.CostAtMost.sign sk m)

theorem cost_min {α : Type} {o : OracleComp HashesSpec α} {q : ℕ}
    (h : IsTotalQueryBound o q) : cost o ≤ q := by
  classical
  exact Nat.find_min' (bounded o) h

theorem keyCost_le : keyCost ≤ Rpm.Cost.keygenCost := by
  apply Finset.sup_le
  intro s _
  apply cost_min
  rw [map_eq_bind_pure_comp]
  exact isTotalQueryBound_bind (key_bound s) (n₂ := 0) fun _ => trivial

theorem replyCost_le : replyCost ≤ Rpm.Cost.keygenCost + Rpm.Cost.signCost := by
  apply Finset.sup_le
  intro z _
  apply cost_min
  exact isTotalQueryBound_bind (key_bound z.1) fun sk => sign_bound sk.2 z.2

theorem work_le (n : ℕ) (b : Budget) :
    Many.work n b ≤ (n-1) * Rpm.Cost.keygenCost +
      (b.total + b.requests * (Rpm.Cost.keygenCost + Rpm.Cost.signCost)) :=
  Nat.add_le_add (Nat.mul_le_mul_left _ keyCost_le)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ replyCost_le) _)

end leanSphincs.QuantumBytes.Aux
