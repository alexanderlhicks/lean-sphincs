/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.Batch
public import Proof.Quantum.Bytes.Honest

/-!
# Byte-level strong unforgeability with batched quantum hash queries

An adversary can use finite local instruments, request a classical signature or make
a parallel round of coherent XOR queries. A round can mix both hash tags, repeated
inputs and entangled lanes. The game enforces its budgets on the realized branch.
A failed signing request consumes one request and its response remains in the log.
The candidate signature is an unrestricted byte string.
-/

@[expose] public section
open Quantum
open scoped ENNReal
namespace leanSphincs.ByteQrom
open QuantumGame QuantumProof

structure Budget where
  /-- Total number of queried points, counting repetitions. -/
  points : ℕ
  /-- Sequential oracle rounds, excluding local operations and classical signing. -/
  rounds : ℕ
  /-- Maximum simultaneous calls in a round. -/
  width : ℕ
  /-- Classical signing requests, also subject to the profile lifetime. -/
  requests : ℕ

def Budget.permits (b : Budget) (k : ℕ) : Prop :=
  k ≤ b.points ∧ 0 < b.rounds ∧ k ≤ b.width

instance (b : Budget) (k : ℕ) : Decidable (b.permits k) := by
  unfold Budget.permits
  infer_instance

def Budget.spend (b : Budget) (k : ℕ) : Budget :=
  { b with points := b.points - k, rounds := b.rounds - 1 }

def Budget.request (b : Budget) : Budget := { b with requests := b.requests - 1 }

/-- An upper bound on the number of lanes used on any branch. -/
def Budget.total (b : Budget) : ℕ := min b.points (b.rounds * b.width)

theorem Budget.total_spend {b : Budget} {k : ℕ} (h : b.permits k) :
    k + (b.spend k).total ≤ b.total := by
  obtain ⟨hp,hr,hw⟩ := h
  have he : (b.rounds - 1) * b.width + b.width = b.rounds * b.width := by
    rw [← Nat.succ_mul, show (b.rounds - 1).succ = b.rounds by omega]
  unfold total spend
  dsimp only
  omega

variable [Params]

inductive Strategy (B : ℕ) (E : Type) [Fintype E] : Type 1 where
  | finish (g : Candidate)
  | sign (m : Request) (next : Reply → Strategy B E)
  | batch {k : ℕ} {F : QReg} (l : Layout B E F k) (next : Strategy B E)
  | act {n : ℕ} (op : SubInstrument (Workspace B E) (Workspace B E) (Fin n))
      (next : Fin n → Strategy B E)

structure Attacker (B : ℕ) (E : Type) [Fintype E] where
  initial : SubState (Workspace B E)
  main : Spec.Bytes → Strategy B E

variable {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- Success mass on a seed and a single uniformly sampled table. The first overrun loses.
The verifier uses exactly the same functions as the signer and every batch. -/
noncomputable def Strategy.eval (p : Spec.Profile) (T : AnalysisDom B → ShakeOutput)
    (seed : MasterSeed) :
    Strategy B E → Budget → Log → SubState (Workspace B E) → ℝ≥0∞
  | .finish g, _, log, ρ => by
      classical
      exact if winning T p (keys T p seed).1 log g then ENNReal.ofReal ρ.matrix.trace.re else 0
  | .sign m next, b, log, ρ =>
      if 0 < b.requests then
        let z := Id.run (Spec.Gen.sign (hashes T) (keys T p seed).2 m.toList)
        (next z).eval p T seed b.request (log ++ [(m.toList, z)]) ρ
      else 0
  | @Strategy.batch _ _ _ _ k F l next, b, log, ρ =>
      if b.permits k then
        next.eval p T seed (b.spend k) log
          ((SubInstrument.relabel (batchPerm l (narrowRead T))).post ρ ())
      else 0
  | .act op next, b, log, ρ =>
      ∑ i, (next i).eval p T seed b log (op.post ρ i)

/-- Uniform seed and independent uniform answers on the tagged domain. On a Keccak
cell only the low 256 bits are used, and SHAKE reads are prefixes of one answer. -/
noncomputable def mass (p : Spec.Profile) (a : Attacker B E) (b : Budget) : ℝ≥0∞ :=
  ∑ d : MasterSeed × (AnalysisDom B → ShakeOutput),
    (Fintype.card (MasterSeed × (AnalysisDom B → ShakeOutput)) : ℝ≥0∞)⁻¹ *
      (a.main (keys d.2 p d.1).1).eval p d.2 d.1 b [] a.initial

/-- The profile determines both the byte algorithms and their typed parameters. -/
noncomputable def advantage (p : Spec.Profile) {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : @Attacker p.params B E _) (b : Budget) : ℝ≥0∞ :=
  @mass p.params B E _ _ p a b

end leanSphincs.ByteQrom
