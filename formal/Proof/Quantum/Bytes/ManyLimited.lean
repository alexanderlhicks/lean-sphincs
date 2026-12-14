/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.Limited
public import Proof.Quantum.Bytes.ManyAlignment
public import Proof.Quantum.Bytes.PermutationCost

/-! # Comparison with bounded non-target signers

Remove the exceptional shared tables before summing over the choice of
target. Every simulated non-target request agrees on the remaining tables.
The single-key comparison can then include the exceptional tables again
by nonnegativity. Its adversary is never told whether the table was good.
-/

@[expose] public section
open Quantum
open scoped ENNReal
namespace leanSphincs.QuantumBytes.Many
open ByteQrom QuantumGame QuantumProof QuantumProof.Eager CounterTail
open Cslib.Probability.PMF (uniformOfFintype)

variable {n B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
attribute [local instance] automatedUsersKey

/-- The target's slot has no secret key. The play compiler routes requests
to that key through the challenge signing interface. -/
def fast : Service where
  run _ key m := match key with
    | none => pure none
    | some sk => limited sk m
  limit := limitedCost
  fits shape _ key m := by
    cases key with
    | none => exact OracleComp.allQueriesSatisfy_pure _ _
    | some sk => exact limited_fits shape sk m
  bound _ key m := by
    cases key with
    | none => trivial
    | some sk => exact limited_bound sk m

theorem fast_correct {T : AnalysisDom B → ShakeOutput} (hg : T ∉ bad B) :
    fast.Correct T := fun s m => limited_eq T hg (keygenAt T s).2 m

abbrev Sample (n B : ℕ) := (Fin n → MasterSeed) × (AnalysisDom B → ShakeOutput)

variable (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E)) (b : Budget)

noncomputable def branch (sel : Fin n → Prop) (d : Sample n B) : ℝ≥0∞ :=
  let w := hashWorld .automated d
  (a.main fun i => (w.1 i).pk).eval .automated w.1 w.2 sel b (fun _ => []) a.initial

open Classical in
noncomputable def restricted (j : Fin n) (d : Sample n B) : ℝ≥0∞ :=
  if d.2 ∈ bad B then 0 else branch a b (· = j) d

open Classical in
theorem tail (n B : ℕ) :
    mean (fun d : Sample n B => if d.2 ∈ bad B then 1 else 0) ≤ (2 : ℝ≥0∞)⁻¹ ^ 176 := by
  rw [mean_prod]
  refine le_trans ?_ (mean_const (α := Fin n → MasterSeed) _).le
  refine mean_mono fun _ => ?_
  refine le_trans ?_ (bad_le B)
  rw [show bad B = {T | T ∈ bad B} from rfl, toOuterMeasure_uniformOfFintype,
    Fintype.card_subtype]
  simp only [mean, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact le_rfl

theorem discard :
    hashMass .automated a b ≤ (∑ j, mean (restricted a b j)) + (2 : ℝ≥0∞)⁻¹ ^ 176 := by
  classical
  change mean (branch a b (fun _ => True)) ≤ _
  refine le_trans ?_ (add_le_add le_rfl (tail n B))
  unfold mean
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← Finset.mul_sum, ← mul_add]
  refine mul_le_mul_right ?_ _
  dsimp only
  by_cases h : d.2 ∈ bad B
  · rw [ite_eq_left h]
    exact (Program.eval_le_trace _ _ _ _ _ _ _ _).trans
      ((ENNReal.ofReal_le_one.mpr a.initial.trace_re_le_one).trans le_add_self)
  · simp only [restricted, ite_eq_right h, branch, Program.partition, add_zero, le_refl]

variable (wide : 688 ≤ B) (j : Fin n) (read : Candidate → SignedMessage)

theorem limited_target
    (agree : ∀ (T : AnalysisDom B → ShakeOutput) t, Agreement T .automated t read)
    (u : ℝ≥0∞)
    (h : ∀ t, QuantumGame.advantage (reduceWith fast KeyShape.automated wide j t read a b) ≤ u) :
    mean (restricted a b j) ≤ u := by
  classical
  rw [mean_update j]
  refine le_trans ?_ (mean_const (α := Fin n → MasterSeed) u).le
  refine mean_mono fun t => ?_
  have hu := h t
  rw [QuantumGame.advantage, experiment_eq_fixedExperiment KeyShape.automated] at hu
  refine le_trans ?_ hu
  unfold fixedExperiment
  apply mean_mono
  intro d
  by_cases hg : d.2 ∈ bad B
  · exact (show restricted a b j (Function.update t j d.1, d.2) = 0 from
      ite_eq_left hg).le.trans zero_le
  have hc := leWith fast KeyShape.automated wide j t read .automated d.2
    (fast_correct hg) (agree d.2) d.1 a b
  have hs : services j t .automated d.2 d.1 =
      fun i => signer .automated (hashes d.2) (Spec.encSeed (Function.update t j d.1 i)) := rfl
  have hi : (reduceWith fast KeyShape.automated wide j t read a b).initial = a.initial := rfl
  simpa only [restricted, ite_eq_right hg, branch, hashWorld, hs, hi] using hc

end leanSphincs.QuantumBytes.Many
