/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.HashExperiment
public import Proof.Quantum.Bytes.Transfer
public import Proof.Quantum.Bytes.Window

/-!
# Classical computation for auxiliary signers

The single-key simulator can generate other public keys and answer signing
requests under those keys using only direct calls to the same hash table.
Each such call counts against the work budget and leaves the target log intact.
-/

@[expose] public section
open Quantum OracleComp OracleSpec
open scoped ENNReal
namespace leanSphincs.QuantumBytes.Aux
open ByteQrom QuantumGame QuantumProof

variable [Params] {α : Type} {n B : ℕ}

theorem bounded (o : OracleComp HashesSpec α) : ∃ q, IsTotalQueryBound o q := by
  classical
  induction o using OracleComp.inductionOn with
  | pure => exact ⟨0, trivial⟩
  | query_bind i k ih =>
    choose f hf using ih
    refine ⟨Finset.univ.sup f + 1, ?_⟩
    rw [isTotalQueryBound_query_bind_iff]
    exact ⟨Nat.succ_pos _, fun j => (hf j).mono (Finset.le_sup (f := f) (Finset.mem_univ j))⟩

/-- Maximum number of hash calls on a syntactic path through this finite tree. -/
noncomputable def cost (o : OracleComp HashesSpec α) : ℕ := by
  classical
  exact Nat.find (bounded o)

theorem cost_le (o : OracleComp HashesSpec α) : IsTotalQueryBound o (cost o) := by
  classical
  exact Nat.find_spec (bounded o)

def calls (o : OracleComp HashesSpec α) : OracleComp (HashWorld + SigningSpec) α :=
  simulateQ (⟨fun i => liftM ((HashWorld + SigningSpec).query (.inl (.inr i)))⟩ :
    QueryImpl HashesSpec (OracleComp (HashWorld + SigningSpec))) o

theorem calls_bind (i : HashesSpec.Domain) (k : HashesSpec.Range i → OracleComp HashesSpec α) :
    calls (liftM (HashesSpec.query i) >>= k) =
      liftM ((HashWorld + SigningSpec).query (.inl (.inr i))) >>= fun x => calls (k x) := by
  unfold calls
  rw [simulateQ_bind, simulateQ_spec_query]
  rfl

theorem calls_fits {o : OracleComp HashesSpec α} (hB : 688 ≤ B)
    (h : AllQueriesSatisfy o (Eager.fits 0)) : Fits B (calls o) := by
  induction o using OracleComp.inductionOn with
  | pure => rw [calls, simulateQ_pure]; exact allQueriesSatisfy_pure _ _
  | query_bind i k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [calls_bind, Fits, allQueriesSatisfy_query_bind_iff]
    refine ⟨?_, fun i => ih i (h.2 i)⟩
    cases i <;> exact Nat.le_trans h.1 hB

theorem calls_cost {o : OracleComp HashesSpec α} {q : ℕ} (h : IsTotalQueryBound o q) :
    IsQueryBoundP (calls o) IsHashQuery q ∧ IsQueryBoundP (calls o) IsSignQuery 0 := by
  induction o using OracleComp.inductionOn generalizing q with
  | pure =>
    rw [calls, simulateQ_pure]
    exact ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
  | query_bind i k ih =>
    rw [isTotalQueryBound_query_bind_iff] at h
    rw [calls_bind, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
    exact ⟨⟨.inr h.1, fun x => (ih x (h.2 x)).1⟩,
      ⟨.inl id, fun x => (ih x (h.2 x)).2⟩⟩

theorem observe_calls (T : AnalysisDom B → ShakeOutput) (sk : Seeded.SecretKey)
    (o : OracleComp HashesSpec α) (f : α × QueryLog SigningSpec → ℝ≥0∞) :
    observeAt T (runBlock sk (calls o)) f = f (Id.run (simulateQ (tableImpl T) o), []) := by
  induction o using OracleComp.inductionOn with
  | pure => rw [calls, simulateQ_pure, simulateQ_pure, observeAt_runBlock_pure]; rfl
  | query_bind i k ih =>
    rw [calls_bind, observeAt_runBlock_hash, simulateQ_bind, simulateQ_spec_query]
    exact ih _

def derive (s : MasterSeed) : OracleComp HashesSpec (PublicKey × Seeded.SecretKey) :=
  Seeded.keygenFromSeed s

def reply (s : MasterSeed) (m : Message) : OracleComp HashesSpec (Option Signature) := do
  let z ← derive s
  Seeded.sign z.2 m

def keysAt (j : Fin n) (pk : PublicKey) (seeds : Fin n → MasterSeed) :
    OracleComp HashesSpec (Fin n → PublicKey) :=
  Fin.mOfFn n fun i => if i = j then pure pk else Prod.fst <$> derive (seeds i)

theorem derive_fits (shape : KeyShape) (s : MasterSeed) :
    AllQueriesSatisfy (derive s) (Eager.fits 0) := by
  apply (keygenFromSeed_queries s).mono
  rintro (x | x) hx
  · exact Eager.le_of_mem_verifyInputLengths shape x (tweakLengths_subset_verifyInputLengths hx)
  exact hx.1.trans_le (by decide : 72 ≤ max 0 688)

theorem reply_fits (shape : KeyShape) (s : MasterSeed) (m : Message) :
    AllQueriesSatisfy (reply s m) (Eager.fits 0) :=
  allQueriesSatisfy_bind (derive_fits shape s) (fun _ => Eager.sign_fits shape _ _)

theorem reply_eq (T : AnalysisDom B → ShakeOutput) (s : MasterSeed) (m : Message) :
    Id.run (simulateQ (tableImpl T) (reply s m)) = signAt T (keygenAt T s).2 m := by
  rw [reply, simulateQ_bind]
  rfl


theorem collect (o : Fin n → OracleComp HashesSpec α) (q : Fin n → ℕ)
    (h : ∀ i, IsTotalQueryBound (o i) (q i))
    (hf : ∀ i, AllQueriesSatisfy (o i) (Eager.fits 0)) :
    IsTotalQueryBound (Fin.mOfFn n o) (∑ i, q i) ∧
      AllQueriesSatisfy (Fin.mOfFn n o) (Eager.fits 0) := by
  induction n with
  | zero => rw [Fin.mOfFn_zero]; exact ⟨trivial, allQueriesSatisfy_pure _ _⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i => o i.succ) (fun i => q i.succ)
      (fun i => h i.succ) (fun i => hf i.succ)
    rw [Fin.mOfFn_succ, Fin.sum_univ_succ]
    refine ⟨isTotalQueryBound_bind (h 0) (fun _ => ?_),
      allQueriesSatisfy_bind (hf 0) fun _ => allQueriesSatisfy_bind b
        fun _ => allQueriesSatisfy_pure _ _⟩
    refine IsTotalQueryBound.mono (n₁ := _ + 0) ?_ (by exact le_rfl)
    exact isTotalQueryBound_bind a (fun _ => trivial)

theorem collect_eq (o : Fin n → OracleComp HashesSpec α) (T : AnalysisDom B → ShakeOutput)
    (f : Fin n → α) (h : ∀ i, simulateQ (tableImpl T) (o i) = pure (f i)) :
    simulateQ (tableImpl T) (Fin.mOfFn n o) = pure f := by
  induction n with
  | zero => rw [Fin.mOfFn_zero, simulateQ_pure]; exact congrArg pure (Subsingleton.elim _ _)
  | succ n ih =>
    have e := ih (fun j => o j.succ) (fun j => f j.succ) (fun j => h j.succ)
    rw [Fin.mOfFn_succ, simulateQ_bind, h 0, pure_bind, simulateQ_bind, e,
      pure_bind, simulateQ_pure]
    refine congrArg pure (funext fun j => ?_)
    cases j using Fin.cases <;> simp

noncomputable def keyCost : ℕ :=
  Finset.univ.sup fun s : MasterSeed => cost (Prod.fst <$> derive s)

noncomputable def replyCost : ℕ :=
  Finset.univ.sup fun z : MasterSeed × Message => cost (reply z.1 z.2)

attribute [local irreducible] reply

theorem reply_bound (s : MasterSeed) (m : Message) :
    IsTotalQueryBound (reply s m) replyCost :=
  (cost_le (reply s m)).mono (Finset.le_sup (f := fun z : MasterSeed × Message =>
    cost (reply z.1 z.2)) (Finset.mem_univ (s,m)))

theorem keys_bound (shape : KeyShape) (j : Fin n) (pk : PublicKey)
    (seeds : Fin n → MasterSeed) :
    IsTotalQueryBound (keysAt j pk seeds) ((n-1) * keyCost) ∧
    AllQueriesSatisfy (keysAt j pk seeds) (Eager.fits 0) := by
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
    · exact (cost_le _).mono (Finset.le_sup (f := fun s : MasterSeed =>
        cost (Prod.fst <$> derive s)) (Finset.mem_univ (seeds i)))
  · split
    · exact allQueriesSatisfy_pure _ _
    · rw [map_eq_bind_pure_comp]
      exact allQueriesSatisfy_bind (derive_fits shape _) fun _ => allQueriesSatisfy_pure _ _

theorem keys_eq (j : Fin n) (s : MasterSeed) (seeds : Fin n → MasterSeed)
    (T : AnalysisDom B → ShakeOutput) :
    Id.run (simulateQ (tableImpl T) (keysAt j (keygenAt T s).1 seeds)) =
      fun i => (keygenAt T (Function.update seeds j s i)).1 := by
  apply collect_eq
  intro i
  by_cases hi : i = j
  · simp only [hi, ↓reduceIte, Function.update_self, simulateQ_pure]
  · simp only [hi, ↓reduceIte, Function.update_of_ne hi, simulateQ_map]
    rfl

end leanSphincs.QuantumBytes.Aux
