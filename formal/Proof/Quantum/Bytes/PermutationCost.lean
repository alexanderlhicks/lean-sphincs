/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.PermutationExperiment
public import Proof.Spec.Costs

/-!
# Counting shared permutation calls along an adaptive branch

The counter includes honest sponge calls, all attempted searches, direct
batches and final verification. It bounds work even on branches with no
successful signature. Local quantum operations use no permutation calls.
-/

@[expose] public section
open Quantum OracleComp OracleSpec
namespace leanSphincs.QuantumBytes.Meter
open Model ByteQrom Spec

variable (H : Hashes Id) (sk : SecretKey) (m : Bytes)

theorem digest_le (a r : ℕ) : randomizerTries H sk m a r ≤ a := by
  induction a generalizing r with
  | zero => rw [randomizerTries]
  | succ a ih =>
    rw [randomizerTries]
    split
    · omega
    · rw [Nat.add_comm]
      exact Nat.succ_le_succ (ih _)

theorem layer_le (i l : ℕ) : layerTries H sk i l m ≤ ATTEMPTS := by
  unfold layerTries
  generalize ATTEMPTS = a
  generalize (0 : ℕ) = c
  induction a generalizing c with
  | zero => rw [counterTries]
  | succ a ih =>
    rw [counterTries]
    split
    · omega
    · rw [Nat.add_comm]
      exact Nat.succ_le_succ (ih _)

attribute [local irreducible] Gen.randomizer Gen.signLayer Gen.forsSign randomizerTries
  layerTries ATTEMPTS

theorem attempts_le : signTries H sk m ≤ 4 * ATTEMPTS := by
  have run (x : ℕ) : Id.run (pure x) = x := rfl
  unfold signTries
  simp only [sign_bind_id]
  generalize he : toNat _ = r
  have h := digest_le H sk m ATTEMPTS r
  split
  · rename_i z i js _
    generalize (Gen.forsSign H sk.P sk.S (position i 0).1 (position i 0).2 js).1 = M
    have h₀ := layer_le H sk M i 0
    split
    · rename_i _ M' _
      have h₁ := layer_le H sk M' i 1
      split
      · rename_i _ M'' _
        have h₂ := layer_le H sk M'' i 2
        rw [run]
        omega
      · rw [run]
        omega
    · rw [run]
      omega
  · rw [run]
    omega

def signLimit : ℕ := signFixed + 4 * ATTEMPTS

variable (p : Profile) (σ : Equiv.Perm KeccakState) (s : Vector UInt8 32)

def secret : SecretKey := (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).2

def signCount (msg : Request) : ℕ :=
  (Gen.sign (counted (hashesOf σ)) (secret p σ s) msg.toList).run.2

def verifyCount (pk : Bytes) (g : Candidate) : ℕ :=
  (Gen.verify (counted (hashesOf σ)) pk g.1.toList g.2).run.2

theorem sign_le (msg : Request) : signCount p σ s msg ≤ signLimit :=
  (sign_calls_le _ (hashesOf_sized σ) _ (keygen_wellFormed _ (hashesOf_sized σ)
    s.toList (by simp) p.b) msg.toList (by simp)).trans
      (Nat.add_le_add_left (attempts_le _ _ _) _)

theorem verify_le (pk : Bytes) (g : Candidate) : verifyCount σ pk g ≤ verifyCalls :=
  verify_calls_le _ (hashesOf_sized σ) _ _ _


attribute [local irreducible] Gen.verify Gen.sign Gen.keygen

/-- The exact permutation counts refer to the same values used by the game. -/
theorem counted_scheme (msg : Request) (g : Candidate) :
    let h := signer p (hashesOf σ) s.toList
    simulateQ (permutationImpl σ) (withQueryCost permutationCallCost
      ((scheme p).generateKeys s)) = pure ((h.pk, secret p σ s), keygenCalls p.b) ∧
    simulateQ (permutationImpl σ) (withQueryCost permutationCallCost
      ((scheme p).sign (secret p σ s) msg)) = pure (h.sign msg, signCount p σ s msg) ∧
    simulateQ (permutationImpl σ) (withQueryCost permutationCallCost
      ((scheme p).verify h.pk g.1 g.2)) = pure (h.verify g, verifyCount σ h.pk g) := by
  have first (pk : Bytes) :
      (Gen.verify (counted (hashesOf σ)) pk g.1.toList g.2).run.1 =
      Id.run (Gen.verify (hashesOf σ) pk g.1.toList g.2) := by
    have h : Prod.fst <$> simulateQ (permutationImpl σ)
        (withQueryCost permutationCallCost (Spec.verify pk g.1.toList g.2)) =
        simulateQ (permutationImpl σ) (Spec.verify pk g.1.toList g.2) := by
      rw [← simulateQ_map, Signing.fst_map_withQueryCost]
    rw [simulateQ_verify_cost, map_pure, simulateQ_verify] at h
    have he := congrArg support h
    rw [support_pure, support_pure] at he
    apply Set.mem_singleton_iff.mp
    rw [← he]
    exact Set.mem_singleton _
  dsimp only [scheme]
  rw [simulateQ_keygen_cost, simulateQ_sign_cost, simulateQ_verify_cost]
  refine ⟨congrArg pure (Prod.ext ?_ ?_), congrArg pure (Prod.ext ?_ rfl),
    congrArg pure (Prod.ext ?_ rfl)⟩
  · exact keygen_counted_fst _ _ _
  · exact keygen_calls _ (hashesOf_sized σ) _ (by simp) _ (by cases p <;> decide)
  · simp only [sign_counted_fst, secret, signer]
  · simp only [signer, first]

variable {I A : Type} [Fintype A] (seeds : I → Vector UInt8 32)

/-- Calls along any execution prefix. A prefix may stop before an overrun or
when a local instrument loses mass. Every outcome of a local instrument is allowed. -/
inductive Uses : Program I Lane A → Budget → ℕ → Prop where
  | stop (x b) : Uses x b 0
  | finish (i g b) :
    Uses (.finish i g) b (verifyCount σ (signer p (hashesOf σ) (seeds i).toList).pk g)
  | act {k : ℕ} (op : SubInstrument A A (Fin k)) (next : Fin k → Program I Lane A)
      (i : Fin k) {b t} : Uses (next i) b t → Uses (.act op next) b t
  | sign (i m) (next : Reply → Program I Lane A) {b : Budget} {t : ℕ}
      (ok : 0 < b.requests) :
    Uses (next ((signer p (hashesOf σ) (seeds i).toList).sign m)) b.request t →
      Uses (.sign i m next) b (signCount p σ (seeds i) m + t)
  | batch {k : ℕ} {F : QReg} (l : A ≃ (Fin k → Lane) × F)
      (next : Program I Lane A) {b : Budget} {t : ℕ} (ok : b.permits k) :
    Uses next (b.spend k) t → Uses (.batch l next) b (k + t)

theorem uses_le {x : Program I Lane A} {b : Budget} {t : ℕ} (h : Uses p σ seeds x b t) :
    t ≤ b.total + b.requests * signLimit + verifyCalls := by
  induction h with
  | stop => exact Nat.zero_le _
  | finish => exact (verify_le _ _ _).trans (Nat.le_add_left _ _)
  | act _ _ _ _ ih => exact ih
  | @sign i m next b t ok h ih =>
    have hc := sign_le p σ (seeds i) m
    have he : b.request.requests * signLimit + signLimit = b.requests * signLimit := by
      rw [← Nat.succ_mul, show b.request.requests.succ = b.requests by
        unfold Budget.request; dsimp; omega]
    have ht : b.request.total = b.total := rfl
    omega
  | @batch k F l next b t ok h ih =>
    have hw := Budget.total_spend ok
    rw [show (b.spend k).requests = b.requests from rfl] at ih
    omega

theorem total_le [Fintype I] {x : Program I Lane A} {b : Budget} {t : ℕ}
    (h : Uses p σ seeds x b t) :
    (∑ i : I, (Gen.keygen (counted (hashesOf σ)) (seeds i).toList p.b).run.2) + t ≤
      Fintype.card I * keygenCalls p.b + (b.total + b.requests * signLimit + verifyCalls) := by
  have hk (i : I) := keygen_calls _ (hashesOf_sized σ) (seeds i).toList (by simp)
    p.b (by cases p <;> decide)
  simp only [hk, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Nat.add_le_add_left (uses_le _ _ _ h) _


/-- Concrete overhead of the honest algorithms including all four searches. -/
theorem constants :
    keygenCalls Profile.standard.b = 565258 ∧ keygenCalls Profile.automated.b = 144703488 ∧
    signLimit = 17179940477 ∧ verifyCalls = 829 := by decide +kernel

variable [DecidableEq I] [DecidableEq A]

/-- Run with a single fuel counter shared by the verifier, signers and direct gates.
Fuel runs out before a call whose cost exceeds what remains. -/
noncomputable def run :
    Program I Lane A → Budget → (I → Log) → SubState A → ℕ → ENNReal
  | .finish i g, b, logs, ρ, f =>
      let S := (permutationWorld p (seeds, σ)).1
      if verifyCount σ (S i).pk g ≤ f then
        (Program.finish i g).eval p S (permutationGate σ) (fun _ => True) b logs ρ
      else 0
  | .sign i m next, b, logs, ρ, f =>
      let z := ((permutationWorld p (seeds, σ)).1 i).sign m
      let c := signCount p σ (seeds i) m
      if 0 < b.requests then
        if c ≤ f then
          run (next z) b.request (Function.update logs i (logs i ++ [(m.toList,z)])) ρ (f-c)
        else 0
      else 0
  | @Program.batch _ _ _ _ k _ l next, b, logs, ρ, f =>
      if b.permits k then
        if k ≤ f then
          run next (b.spend k) logs
            ((SubInstrument.relabel (parallel l (permutationGate σ))).post ρ ()) (f-k)
        else 0
      else 0
  | .act op next, b, logs, ρ, f =>
      ∑ i, run (next i) b logs (op.post ρ i) f

theorem run_eq (x : Program I Lane A) (b : Budget) (logs : I → Log) (ρ : SubState A)
    (f : ℕ) (h : ∀ t, Uses p σ seeds x b t → t ≤ f) :
    run p σ seeds x b logs ρ f =
      x.eval p (permutationWorld p (seeds, σ)).1 (permutationGate σ) (fun _ => True) b logs ρ := by
  induction x generalizing b logs ρ f with
  | finish i g =>
    rw [run]
    exact ite_eq_left (h _ (.finish i g b))
  | sign i m next ih =>
    rw [run, Program.eval]
    dsimp only
    split
    · rename_i ok
      have hs := h _ (.sign i m next ok (.stop _ _))
      rw [Nat.add_zero] at hs
      rw [ite_eq_left hs]
      refine ih _ _ _ _ _ fun t ht => ?_
      have := h _ (.sign i m next ok ht)
      omega
    · rfl
  | @batch k F l next ih =>
    rw [run, Program.eval]
    split
    · rename_i ok
      have hs := h _ (.batch l next ok (.stop _ _))
      rw [Nat.add_zero] at hs
      rw [ite_eq_left hs]
      refine ih _ _ _ _ fun t ht => ?_
      have := h _ (.batch l next ok ht)
      omega
    · rfl
  | act op next ih =>
    rw [run, Program.eval]
    exact Finset.sum_congr rfl fun i _ => ih i _ _ _ _ fun t ht => h t (.act op next i ht)

variable [Fintype I]

def allowance (p : Profile) (n : ℕ) (b : Budget) :=
  n * keygenCalls p.b + (b.total + b.requests * signLimit + verifyCalls)

/-- Sampling the same permutation and keys, first charge key generation for all users. -/
noncomputable def metered (a : Adversary I Lane A) (b : Budget) (f : ℕ) : ENNReal :=
  let Ω := (I → Vector UInt8 32) × Equiv.Perm KeccakState
  ∑ d : Ω, (Fintype.card Ω : ENNReal)⁻¹ *
    let k := ∑ i, (Gen.keygen (counted (hashesOf d.2)) (d.1 i).toList p.b).run.2
    if k ≤ f then
      run p d.2 d.1 (a.main fun i => ((permutationWorld p d).1 i).pk)
        b (fun _ => []) a.initial (f-k)
    else 0

theorem metered_eq (a : Adversary I Lane A) (b : Budget) (f : ℕ)
    (h : allowance p (Fintype.card I) b ≤ f) :
    metered p a b f = permutationAdvantage p a b := by
  unfold metered permutationAdvantage experiment
  refine Finset.sum_congr rfl fun d _ => ?_
  let x := a.main fun i => ((permutationWorld p d).1 i).pk
  have he := (total_le p d.2 d.1 (.stop x b)).trans h
  rw [Nat.add_zero] at he
  dsimp only
  rw [ite_eq_left he]
  refine congrArg (_ * ·) (run_eq p d.2 d.1 x b _ _ _ ?_)
  intro t ht
  exact Nat.le_sub_of_add_le' ((total_le p d.2 d.1 ht).trans h)

end leanSphincs.QuantumBytes.Meter
