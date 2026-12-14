/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.Prepared
public import Proof.Quantum.Hops.Certified

/-!
# Reduction from many users to one shared-table challenge

Fix the target and all other seeds before running the single-key attacker.
A direct hash block generates the other public keys. To service a non-target
request, the simulator may retain the signing key and run its signer. The number
of lanes, including all repetitions, pays for serializing coherent batches.
-/

@[expose] public section
open Quantum OracleComp OracleSpec
open scoped ENNReal
namespace leanSphincs.QuantumBytes.Many
open ByteQrom QuantumGame QuantumProof Aux

variable [Params] {B n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- A simulation of non-target signing with a pathwise query bound.
Agreement on the sampled table is required only by the comparison theorem. -/
structure Service where
  run : MasterSeed → Option Seeded.SecretKey → Message → OracleComp HashesSpec (Option Signature)
  limit : ℕ
  fits : KeyShape → ∀ s sk m, AllQueriesSatisfy (run s sk m) (Eager.fits 0)
  bound : ∀ s sk m, IsTotalQueryBound (run s sk m) limit

noncomputable def full : Service :=
  ⟨fun s _ => reply s, replyCost, fun shape s _ => reply_fits shape s, fun s _ => reply_bound s⟩

def Service.Correct (op : Service) (T : AnalysisDom B → ShakeOutput) : Prop :=
  ∀ s m, Id.run (simulateQ (tableImpl T) (op.run s (some (keygenAt T s).2) m)) = signAt T (keygenAt T s).2 m

variable (svc : Service)
variable (shape : KeyShape) (wide : 688 ≤ B) (j : Fin n) (seeds : Fin n → MasterSeed)
    (read : Candidate → SignedMessage) (cache : CacheKeys n)

noncomputable def play : QuantumBytes.Program (Fin n) (Wire B) (Workspace B E) →
    Budget → QuantumGame.Program B E
  | .finish _ g, _ => .finish (read g)
  | .sign i m next, b =>
    if 0 < b.requests then
      if i = j then .block (ask m) (ask_fits m) fun z =>
        play (next (z.map Spec.encSignature)) b.request
      else .block (calls (svc.run (seeds i) (cache i) (Spec.decMessage m)))
        (calls_fits wide (svc.fits shape _ _ _)) fun z =>
          play (next (z.map Spec.encSignature)) b.request
    else serialLoss
  | @QuantumBytes.Program.batch _ _ _ _ k _ l next, b =>
    if b.permits k then Serial.slots l (play next (b.spend k)) (List.finRange k)
    else serialLoss
  | .act op next, b => .act op fun i => play (next i) b

noncomputable def workWith (n : ℕ) (b : Budget) : ℕ :=
  (n-1) * keyCost + (b.total + b.requests * svc.limit)

theorem play_within (x : QuantumBytes.Program (Fin n) (Wire B) (Workspace B E)) (b : Budget) :
    (play svc shape wide j seeds read cache x b).Within (b.total + b.requests * svc.limit) b.requests := by
  induction x generalizing b with
  | finish => trivial
  | act op next ih => exact fun i => ih i _
  | @batch k F l next ih =>
    rw [play]
    split
    · rename_i h
      have hm := Budget.total_spend h
      refine Serial.within _ _ (by rw [List.length_finRange]; omega) ?_
      rw [List.length_finRange]
      exact (ih (b.spend k)).mono (by
        change (b.spend k).total + b.requests * svc.limit ≤ _
        omega)
    · exact serialLoss_within _ _
  | sign i m next ih =>
    rw [play]
    split
    · rename_i h
      have he : b.request.requests * svc.limit + svc.limit = b.requests * svc.limit := by
        rw [← Nat.succ_mul, show b.request.requests.succ = b.requests by
          unfold Budget.request; dsimp; omega]
      have hc (z : Reply) := ih z b.request
      have ht : b.request.total = b.total := rfl
      split
      · exact ⟨0, Nat.zero_le _, 1, h, (ask_cost m).1, (ask_cost m).2, fun z =>
          (hc (z.map Spec.encSignature)).mono (by omega)⟩
      · obtain ⟨hh,hs⟩ := calls_cost (svc.bound (seeds i) (cache i) (Spec.decMessage m))
        exact ⟨svc.limit, by omega, 0, Nat.zero_le _, hh, hs, fun z =>
          (hc (z.map Spec.encSignature)).mono_of_le (by omega) (Nat.sub_le _ _)⟩
    · exact serialLoss_within _ _

noncomputable def reduceWith (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E))
    (b : Budget) : QuantumGame.Adversary B E where
  initial := a.initial
  main pk := .block (calls (prepare j pk seeds))
    (calls_fits wide (prepare_bound shape j pk seeds).2) fun keys =>
      play svc shape wide j seeds read (fun i => (keys i).2)
        (a.main (fun i => Spec.encPublicKey (keys i).1)) b

theorem withinWith (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E)) (b : Budget)
    (pk : PublicKey) :
    ((reduceWith svc shape wide j seeds read a b).main pk).Within (workWith svc n b) b.requests := by
  obtain ⟨hh,hs⟩ := calls_cost (prepare_bound shape j pk seeds).1
  refine ⟨_, Nat.le_add_right _ _, 0, Nat.zero_le _, hh, hs, fun keys => ?_⟩
  unfold workWith
  rw [Nat.add_sub_cancel_left]
  exact play_within svc _ _ _ _ _ _ _ _

def services (p : Spec.Profile) (T : AnalysisDom B → ShakeOutput) (s : MasterSeed)
    (i : Fin n) : Signer :=
  signer p (hashes T) (Spec.encSeed (Function.update seeds j s i))

attribute [local irreducible] Spec.Gen.keygen Spec.Gen.verify Spec.Gen.sign
  Seeded.keygenFromSeed Seeded.sign

theorem play_le (p : Spec.Profile) (T : AnalysisDom B → ShakeOutput)
    (ok : svc.Correct T) (agree : ∀ t, Agreement T p t read) (s : MasterSeed)
    (x : QuantumBytes.Program (Fin n) (Wire B) (Workspace B E)) (b : Budget)
    (logs : Fin n → Log) (log : QueryLog SigningSpec) (ρ : SubState (Workspace B E))
    (hl : logs j = encodeLog log) :
    x.eval p (services j seeds p T s) (queryPerm (narrowRead T)) (· = j) b logs ρ ≤
      (play svc shape wide j seeds read (cacheAt j seeds T) x b).evalAt T (narrowRead T)
        (keygenAt T s).1 (keygenAt T s).2 wins log ρ := by
  classical
  induction x generalizing b logs log ρ with
  | finish i g =>
    rw [QuantumBytes.Program.eval, play, QuantumGame.Program.evalAt]
    split
    · rename_i h
      obtain ⟨rfl,hall,hfresh,hv⟩ := h
      have len := hall i
      rw [hl] at len hfresh
      rw [services, Function.update_self] at hv
      simp only [signer] at hv
      have hw := (agree s).accept g log
      simp only [winning, keys] at hw
      rw [hw ⟨len,hfresh,hv⟩, mul_one]
    · exact zero_le
  | act op next ih =>
    rw [QuantumBytes.Program.eval, play, QuantumGame.Program.evalAt]
    exact Finset.sum_le_sum fun i _ => ih i _ _ _ _ hl
  | @batch k F l next ih =>
    rw [QuantumBytes.Program.eval, play]
    split
    · rw [Serial.eval, Serial.onSlots_all]
      exact ih _ _ _ _ hl
    · exact zero_le
  | sign i m next ih =>
    rw [QuantumBytes.Program.eval, play]
    split
    · by_cases he : i = j
      · subst i
        rw [ite_eq_left rfl, QuantumGame.Program.evalAt, ask, observeAt_runBlock_sign,
          observeAt_runBlock_pure]
        dsimp only
        have hr : (services j seeds p T s j).sign m =
            (signAt T (keygenAt T s).2 (Spec.decMessage m)).map Spec.encSignature := by
          rw [services, Function.update_self]
          simpa only [keys, signer] using (agree s).reply m
        rw [hr]
        apply ih
        simp only [Function.update_self, hl, encodeLog, List.map_append, List.map_cons,
          List.map_nil, Spec.encMessage_decMessage]
      · rw [ite_eq_right he, QuantumGame.Program.evalAt, observe_calls]
        dsimp only
        have hr : (services j seeds p T s i).sign m =
            (signAt T (keygenAt T (seeds i)).2 (Spec.decMessage m)).map Spec.encSignature := by
          rw [services, Function.update_of_ne he]
          simpa only [keys, signer] using (agree (seeds i)).reply m
        rw [cacheAt, ite_eq_right he, ok, hr, List.append_nil]
        apply ih
        rw [Function.update_of_ne (Ne.symm he), hl]
    · exact zero_le

theorem leWith (p : Spec.Profile) (T : AnalysisDom B → ShakeOutput)
    (ok : svc.Correct T) (agree : ∀ t, Agreement T p t read) (s : MasterSeed)
    (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E)) (b : Budget) :
    let S := services j seeds p T s
    (a.main (fun i => (S i).pk)).eval p S (queryPerm (narrowRead T)) (· = j) b
      (fun _ => []) a.initial ≤
    ((reduceWith svc shape wide j seeds read a b).main (keygenAt T s).1).evalAt T (narrowRead T)
      (keygenAt T s).1 (keygenAt T s).2 wins [] a.initial := by
  dsimp only [reduceWith]
  rw [QuantumGame.Program.evalAt, observe_calls]
  dsimp only
  have he : (fun i => (services j seeds p T s i).pk) =
      fun i => Spec.encPublicKey (keygenAt T (Function.update seeds j s i)).1 :=
    funext fun _ => (agree _).pk
  rw [prepare_eq, he]
  exact play_le svc shape wide j seeds read p T ok agree s _ _ _ _ _ rfl

noncomputable def work (n : ℕ) (b : Budget) : ℕ :=
  (n-1) * keyCost + (b.total + b.requests * replyCost)

noncomputable abbrev reduce (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E))
    (b : Budget) := reduceWith full shape wide j seeds read a b

theorem reduce_within (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E)) (b : Budget)
    (pk : PublicKey) :
    ((reduce shape wide j seeds read a b).main pk).Within (work n b) b.requests :=
  by simpa only [reduce, work, workWith, full] using withinWith full shape wide j seeds read a b pk

theorem reduce_le (p : Spec.Profile) (T : AnalysisDom B → ShakeOutput)
    (agree : ∀ t, Agreement T p t read) (s : MasterSeed)
    (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E)) (b : Budget) :
    let S := services j seeds p T s
    (a.main (fun i => (S i).pk)).eval p S (queryPerm (narrowRead T)) (· = j) b
      (fun _ => []) a.initial ≤
    ((reduce shape wide j seeds read a b).main (keygenAt T s).1).evalAt T (narrowRead T)
      (keygenAt T s).1 (keygenAt T s).2 wins [] a.initial :=
  leWith full shape wide j seeds read p T (reply_eq T) agree s a b

open QuantumProof.Eager

omit [Params] in
theorem mean_update {X : Type} [Fintype X]
    (f : (Fin n → MasterSeed) × X → ℝ≥0∞) :
    mean f = mean (fun t : Fin n → MasterSeed => mean fun d : MasterSeed × X =>
      f (Function.update t j d.1, d.2)) := by
  let e : MasterSeed ≃ MasterSeed × Unit :=
    ⟨fun x => (x, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩
  rw [mean_prod, ← mean_resample j e, mean_comm]
  refine congrArg mean (funext fun t => ?_)
  rw [mean_prod (fun d : MasterSeed × X => f (Function.update t j d.1, d.2))]
  rfl

omit [Params] in
theorem mean_mono {X : Type} [Fintype X] {f g : X → ℝ≥0∞}
    (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_right (h i) _

include shape wide read in
theorem target_of_reduce (p : Spec.Profile)
    (agree : ∀ (T : AnalysisDom B → ShakeOutput) t, Agreement T p t read)
    (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E))
    (b : Budget) (u : ℝ≥0∞)
    (h : ∀ t, QuantumGame.advantage (reduce shape wide j t read a b) ≤ u) :
    experiment p (hashWorld p) a b (· = j) ≤ u := by
  unfold experiment
  change mean _ ≤ u
  rw [mean_update j]
  refine le_trans ?_ (mean_const (α := Fin n → MasterSeed) u).le
  refine mean_mono fun t => ?_
  have hu := h t
  rw [QuantumGame.advantage, experiment_eq_fixedExperiment shape] at hu
  refine le_trans ?_ hu
  unfold fixedExperiment
  apply mean_mono
  intro d
  have hc := reduce_le shape wide j t read p d.2 (agree d.2) d.1 a b
  have hs : services j t p d.2 d.1 =
      fun i => signer p (hashes d.2) (Spec.encSeed (Function.update t j d.1 i)) := rfl
  have hi : (reduce shape wide j t read a b).initial = a.initial := rfl
  simpa only [hashWorld, hs, hi] using hc

include shape wide read in
theorem target_le (p : Spec.Profile)
    (agree : ∀ (T : AnalysisDom B → ShakeOutput) t, Agreement T p t read)
    (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E))
    (b : Budget) (u : ℝ≥0∞)
    (h : ∀ x : QuantumGame.Adversary B E, (∀ pk, (x.main pk).Within (work n b) b.requests) →
      QuantumGame.advantage x ≤ u) :
    experiment p (hashWorld p) a b (· = j) ≤ u := by
  exact target_of_reduce shape wide j read p agree a b u fun t =>
    h _ (reduce_within shape wide j t read a b)

include shape wide read in
theorem hashMass_le (p : Spec.Profile)
    (agree : ∀ (T : AnalysisDom B → ShakeOutput) t, Agreement T p t read)
    (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E))
    (b : Budget) (u : ℝ≥0∞)
    (h : ∀ x : QuantumGame.Adversary B E, (∀ pk, (x.main pk).Within (work n b) b.requests) →
      QuantumGame.advantage x ≤ u) :
    hashMass p a b ≤ n * u := by
  unfold hashMass
  rw [← experiment_partition]
  refine (Finset.sum_le_sum fun i _ => target_le shape wide i read p agree a b u h).trans ?_
  simp

end leanSphincs.QuantumBytes.Many
