/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.Experiment

/-!
# Specialization to batched hash queries

A single user gives the byte game on every seed and every table. Erasing
the user label leaves the quantum workspace, cost counters and logs intact.
-/

@[expose] public section
open Quantum
open scoped ENNReal
namespace leanSphincs.QuantumBytes
open ByteQrom QuantumGame QuantumProof

variable [Params] {I E : Type} {B : ℕ} [Fintype E] [DecidableEq E]

def hashWorld (p : Spec.Profile)
    (d : (I → MasterSeed) × (AnalysisDom B → ShakeOutput)) :
    (I → Signer) × Equiv.Perm (Wire B) :=
  (fun i => signer p (hashes d.2) (Spec.encSeed (d.1 i)), queryPerm (narrowRead d.2))

noncomputable def hashMass [Fintype I] [DecidableEq I] (p : Spec.Profile)
    (a : Adversary I (Wire B) (Workspace B E)) (b : Budget) : ℝ≥0∞ :=
  experiment p (hashWorld p) a b (fun _ => True)

def Program.erase : Program Unit (Wire B) (Workspace B E) → Strategy B E
  | .finish _ g => .finish g
  | .sign _ m next => .sign m fun z => (next z).erase
  | .batch l next => .batch l next.erase
  | .act op next => .act op fun i => (next i).erase

theorem Program.erase_eval (p : Spec.Profile) (T : AnalysisDom B → ShakeOutput)
    (s : MasterSeed) (c : Program Unit (Wire B) (Workspace B E))
    (b : Budget) (log : Log) (ρ : SubState (Workspace B E)) :
    c.eval p (fun _ => signer p (hashes T) (Spec.encSeed s)) (queryPerm (narrowRead T))
      (fun _ => True) b (fun _ => log) ρ = c.erase.eval p T s b log ρ := by
  induction c generalizing b log ρ with
  | finish i g =>
    simp only [eval, erase, Strategy.eval, winning, signer, keys, forall_const, true_and]
    congr 1
  | sign i m next ih =>
    simp only [eval, erase, Strategy.eval]
    split
    · have hu (l : Log) : Function.update (fun _ : Unit => log) i l = fun _ => l := by
        funext j
        simp [Subsingleton.elim j i]
      rw [hu]
      simp only [signer, keys] at ih ⊢
      exact ih _ _ _ _
    · rfl
  | @batch k F l next ih =>
    simp only [eval, erase, Strategy.eval]
    split
    · exact ih (b.spend k) log ((SubInstrument.relabel (batchPerm l (narrowRead T))).post ρ ())
    · rfl
  | act op next ih =>
    simp only [eval, erase, Strategy.eval]
    exact Finset.sum_congr rfl fun i _ => ih i _ _ _

def Adversary.erase (a : Adversary Unit (Wire B) (Workspace B E)) : Attacker B E :=
  ⟨a.initial, fun pk => (a.main (fun _ => pk)).erase⟩

theorem hashMass_singleton (p : Spec.Profile)
    (a : Adversary Unit (Wire B) (Workspace B E)) (b : Budget) :
    hashMass p a b = mass p a.erase b := by
  let e : ((Unit → MasterSeed) × (AnalysisDom B → ShakeOutput)) ≃
      MasterSeed × (AnalysisDom B → ShakeOutput) :=
    (Equiv.funUnique Unit MasterSeed).prodCongr (Equiv.refl _)
  unfold hashMass experiment mass
  refine Fintype.sum_equiv e _ _ fun d => ?_
  rw [Fintype.card_congr e]
  exact congrArg (_ * ·) (Program.erase_eval p d.2 (d.1 ())
    (a.main (fun _ => (keys d.2 p (d.1 ())).1)) b [] a.initial)

end leanSphincs.QuantumBytes
