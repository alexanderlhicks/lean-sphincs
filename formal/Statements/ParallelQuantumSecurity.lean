/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.Alignment
public import Proof.Quantum.Bytes.ParallelExamples

/-!
# Depth-sensitive byte security in the two-hash QROM

The game counts direct oracle rounds and the total number of lanes independently.
The signing limit is enforced for every choice of the external request budget.
The serial and parallel estimates apply to exactly the same experiment.
-/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.ByteQrom
open QuantumBound
variable {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

section
attribute [local instance] standardUsersKey

variable (a : Attacker B E)

/-- Work and depth bound for arbitrary standard byte strategies. -/
theorem standard_parallel_le (b : Budget) :
    advantage .standard a b ≤ parallelBound standard b :=
  Parallel.standard_of_fixed a b (Parallel.fixed (decode .standard) a)

/-- The sharper of the serial and parallel estimates at each budget. -/
theorem standard_combined_le (b : Budget) (k : ℕ) :
    advantage .standard a b ≤ min (parallelBound standard b)
      (ENNReal.ofReal (bound standard k (max 1 b.total))) :=
  le_min (standard_parallel_le a b) (standard_le a b k)

/-- Up to 2^80 points in 2^40 rounds with at most 2^40 lanes per round. -/
theorem standard_work80_depth40 (s : ℕ) :
    advantage .standard a ⟨2^80, 2^40, 2^40, s⟩ < ENNReal.ofReal (2414 / 1000000) :=
  (standard_parallel_le a _).trans_lt (standard_parallel_40 s)

/-- Up to 2^80 points in 2^59 rounds with at most 2^21 lanes per round. -/
theorem standard_work80_depth59 (s : ℕ) :
    advantage .standard a ⟨2^80, 2^59, 2^21, s⟩ < ENNReal.ofReal (379 / 1000) :=
  (standard_parallel_le a _).trans_lt (standard_parallel_59 s)

end

section
attribute [local instance] automatedUsersKey

variable (a : Attacker B E)

/-- Work and depth bound for arbitrary automated byte strategies. -/
theorem automated_parallel_le (b : Budget) :
    advantage .automated a b ≤ parallelBound automated b :=
  Parallel.automated_of_fixed a b (Parallel.fixed (decode .automated) a)

/-- The sharper of the serial and parallel estimates at each budget. -/
theorem automated_combined_le (b : Budget) (k : ℕ) :
    advantage .automated a b ≤ min (parallelBound automated b)
      (ENNReal.ofReal (bound automated k (max 1 b.total))) :=
  le_min (automated_parallel_le a b) (automated_le a b k)

/-- Up to 2^80 points in 2^40 rounds with at most 2^40 lanes per round. -/
theorem automated_work80_depth40 (s : ℕ) :
    advantage .automated a ⟨2^80, 2^40, 2^40, s⟩ < ENNReal.ofReal (287 / 1000000) :=
  (automated_parallel_le a _).trans_lt (automated_parallel_40 s)

/-- Up to 2^80 points in 2^59 rounds with at most 2^21 lanes per round. -/
theorem automated_work80_depth59 (s : ℕ) :
    advantage .automated a ⟨2^80, 2^59, 2^21, s⟩ < ENNReal.ofReal (377 / 1000) :=
  (automated_parallel_le a _).trans_lt (automated_parallel_59 s)

end

end leanSphincs.ByteQrom
