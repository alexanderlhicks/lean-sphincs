/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.Auxiliary

/-! # Retaining non-target keys in the reduction

The initial block returns public keys and a private cache to its classical
continuation. The target entry contains only the challenge public key.
Producing both components costs the same queries as projecting public keys.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumBytes.Aux
open ByteQrom QuantumGame QuantumProof
variable [Params] {n B : ℕ}

abbrev CacheKeys (n : ℕ) := Fin n → Option Seeded.SecretKey

def prepare (j : Fin n) (pk : PublicKey) (seeds : Fin n → MasterSeed) :
    OracleComp HashesSpec (Fin n → PublicKey × Option Seeded.SecretKey) :=
  Fin.mOfFn n fun i => if i = j then pure (pk, none)
    else (fun k => (k.1, some k.2)) <$> derive (seeds i)

def cacheAt (j : Fin n) (seeds : Fin n → MasterSeed) (T : AnalysisDom B → ShakeOutput) :
    CacheKeys n := fun i => if i = j then none else some (keygenAt T (seeds i)).2

theorem prepare_bound (shape : KeyShape) (j : Fin n) (pk : PublicKey)
    (seeds : Fin n → MasterSeed) :
    IsTotalQueryBound (prepare j pk seeds) ((n-1) * keyCost) ∧
    AllQueriesSatisfy (prepare j pk seeds) (Eager.fits 0) := by
  have he : (∑ i : Fin n, if i = j then 0 else keyCost) = (n-1) * keyCost := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte, zero_add]
    calc
      _ = ∑ _i ∈ Finset.univ.erase j, keyCost :=
        Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
      _ = _ := by simp
  rw [← he]
  refine collect _ _ (fun i => ?_) (fun i => ?_)
  · split
    · trivial
    · have h : IsTotalQueryBound (Prod.fst <$> derive (seeds i)) keyCost :=
        (cost_le _).mono (Finset.le_sup (f := fun s : MasterSeed =>
          cost (Prod.fst <$> derive s)) (Finset.mem_univ (seeds i)))
      unfold IsTotalQueryBound at h ⊢
      rw [isQueryBound_map_iff] at h ⊢
      exact h
  · split
    · exact allQueriesSatisfy_pure _ _
    · rw [map_eq_bind_pure_comp]
      exact allQueriesSatisfy_bind (derive_fits shape _) fun _ => allQueriesSatisfy_pure _ _

theorem prepare_eq (j : Fin n) (s : MasterSeed) (seeds : Fin n → MasterSeed)
    (T : AnalysisDom B → ShakeOutput) :
    Id.run (simulateQ (tableImpl T) (prepare j (keygenAt T s).1 seeds)) =
      fun i => ((keygenAt T (Function.update seeds j s i)).1, cacheAt j seeds T i) := by
  apply collect_eq
  intro i
  by_cases hi : i = j
  · simp only [cacheAt, hi, ↓reduceIte, Function.update_self, simulateQ_pure]
  · simp only [cacheAt, hi, ↓reduceIte, Function.update_of_ne hi, simulateQ_map]
    rfl

end leanSphincs.QuantumBytes.Aux
