/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.Game

/-!
# Parallel byte experiments with a shared oracle and indexed signers

Each branch pays an aggregate signing budget and a separate lifetime for each key.
The candidate names a key, and freshness refers to exactly that key's log. The
selection predicate only restricts the terminal event. It is invisible to the strategy.
-/

@[expose] public section
open Quantum
open scoped ENNReal
namespace leanSphincs.QuantumBytes
open ByteQrom QuantumGame QuantumProof

structure Signer where
  pk : Spec.Bytes
  sign : Request → Reply
  verify : Candidate → Bool

def signer (p : Spec.Profile) (H : Spec.Hashes Id) (seed : Spec.Bytes) : Signer :=
  let keys := Id.run (Spec.Gen.keygen H seed p.b)
  { pk := keys.1
    sign := fun m => Id.run (Spec.Gen.sign H keys.2 m.toList)
    verify := fun g => Id.run (Spec.Gen.verify H keys.1 g.1.toList g.2) }

inductive Program (I W A : Type) [Fintype A] : Type 1 where
  | finish (user : I) (g : Candidate)
  | sign (user : I) (m : Request) (next : Reply → Program I W A)
  | batch {k : ℕ} {F : QReg} (l : A ≃ (Fin k → W) × F) (next : Program I W A)
  | act {n : ℕ} (op : SubInstrument A A (Fin n)) (next : Fin n → Program I W A)

structure Adversary (I W A : Type) [Fintype A] where
  initial : SubState A
  main : (I → Spec.Bytes) → Program I W A

variable {I W A F : Type} {k : ℕ}

def parallel (l : A ≃ (Fin k → W) × F) (gate : Equiv.Perm W) : Equiv.Perm A :=
  l.trans (((Equiv.piCongrRight fun _ : Fin k => gate).prodCongr
    (Equiv.refl F)).trans l.symm)

/-- The batch is exactly the composition of the single-slot gates on the same table. -/
theorem parallel_eq [Fintype W] [DecidableEq W]
    (l : A ≃ (Fin k → W) × F) (gate : Equiv.Perm W) :
    l.trans (((SubInstrument.sequenceEquiv (fun i => piSlotEquiv i gate)
      (List.finRange k)).prodCongr (Equiv.refl F)).trans l.symm) = parallel l gate := by
  unfold parallel
  rw [SubInstrument.sequenceEquiv_piSlot_finRange (QReg.of W)]

variable [Fintype A] [DecidableEq A] [DecidableEq I]

noncomputable def Program.eval (p : Spec.Profile) (S : I → Signer)
    (gate : Equiv.Perm W) (select : I → Prop) :
    Program I W A → Budget → (I → Log) → SubState A → ℝ≥0∞
  | .finish i g, _, logs, ρ => by
      classical
      exact if select i ∧ (∀ j, (logs j).length ≤ p.limit) ∧
        (g.1.toList, some g.2) ∉ logs i ∧ (S i).verify g = true then
          ENNReal.ofReal ρ.matrix.trace.re else 0
  | .sign i m next, b, logs, ρ =>
      if 0 < b.requests then
        let z := (S i).sign m
        (next z).eval p S gate select b.request
          (Function.update logs i (logs i ++ [(m.toList, z)])) ρ
      else 0
  | @Program.batch _ _ _ _ k F l next, b, logs, ρ =>
      if b.permits k then
        next.eval p S gate select (b.spend k) logs
          ((SubInstrument.relabel (parallel l gate)).post ρ ())
      else 0
  | .act op next, b, logs, ρ =>
      ∑ i, (next i).eval p S gate select b logs (op.post ρ i)

/-- Decompose success by the final chosen key, with no guess before the first query. -/
theorem Program.partition [Fintype I] (p : Spec.Profile) (S : I → Signer)
    (gate : Equiv.Perm W) (c : Program I W A) (b : Budget) (logs : I → Log) (ρ : SubState A) :
    ∑ i, c.eval p S gate (· = i) b logs ρ =
      c.eval p S gate (fun _ => True) b logs ρ := by
  classical
  induction c generalizing b logs ρ with
  | finish i g =>
    rw [Finset.sum_eq_single i]
    · simp [eval]
    · intro j _ h
      simp [eval, Ne.symm h]
    · simp
  | sign i m next ih =>
    by_cases h : 0 < b.requests
    · simp only [eval, ite_eq_left h]
      exact ih _ _ _ _
    · simp [eval, h]
  | @batch k F l next ih =>
    by_cases h : b.permits k
    · simp only [eval, ite_eq_left h]
      exact ih _ _ _
    · simp [eval, h]
  | act op next ih =>
    simp only [eval]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => ih i _ _ _

/-- Each sample supplies one shared gate and the complete family of honest signers. -/
noncomputable def experiment {Ω : Type} [Fintype Ω] (p : Spec.Profile)
    (world : Ω → (I → Signer) × Equiv.Perm W) (a : Adversary I W A)
    (b : Budget) (select : I → Prop) : ℝ≥0∞ :=
  ∑ d : Ω, (Fintype.card Ω : ℝ≥0∞)⁻¹ *
    (a.main (fun i => ((world d).1 i).pk)).eval p (world d).1 (world d).2 select b
      (fun _ => []) a.initial

theorem experiment_partition {Ω : Type} [Fintype Ω] [Fintype I] (p : Spec.Profile)
    (world : Ω → (I → Signer) × Equiv.Perm W) (a : Adversary I W A) (b : Budget) :
    ∑ i, experiment p world a b (· = i) = experiment p world a b (fun _ => True) := by
  unfold experiment
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, Program.partition]

end leanSphincs.QuantumBytes
