/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The QROM forgery bound of leanSPHINCS

`bound P k q` is the advantage bound of the quantum strong-unforgeability theorems for a key
profile `P`, `2^k` comparison blocks and `q` direct hash calls:
`(√(τ + (1-τ)·curved + √(2·s·q·L/D) + overflow) + 2q/2^128)²`, where `curved` is the success bound
of a block hybrid whose ranks each have squared chord at most `c/D` against a reference that never
wins. The two key profiles carry certified constants.
-/

@[expose] public section

namespace leanSphincs.QuantumBound

/-- `D = 2^144`: 18-byte labels, digests and randomizers. -/
abbrev digestSpace : ℕ := 2 ^ 144

/-- Hash calls of one verification: `1 + 16·11 + 1 + 3·(1 + 200 + 1) + 28`. -/
abbrev verifyCalls : ℕ := 812

/-- One doubling of a planar angle in the coordinate `a = 1 - cos θ`. -/
def angleStep (a : ℚ) : ℚ := 2 * a * (2 - a)

/-- The success bound of `Q` ranks split into `2^k` blocks of at most `⌈Q/2^k⌉` ranks, each rank of
squared chord at most `c/D` against a reference that never wins; `1` once an angle passes `π/2`. -/
def curved (k Q : ℕ) (c : ℚ) : ℚ :=
  let h : ℕ := (Q + 2 ^ k - 1) / 2 ^ k
  let a : ℕ → ℚ := fun i => angleStep^[i] ((h : ℚ) ^ 2 * c / (2 * digestSpace))
  if (List.range (k + 1)).all (fun i => decide (0 ≤ a i ∧ a i ≤ 1)) then a k * (2 - a k) else 1

/-- The certified constants of one key profile. -/
structure Profile where
  /-- Signing slots: `signatureLimit`. -/
  slots : ℕ
  /-- Width of the exchanged randomizer interval. -/
  width : ℕ
  /-- Upper bound on `slots · Pr[no kept index among width fresh digests]`. -/
  overflow : ℚ
  /-- Upper bound on `Pr[some kept instance has load at least 8]`. -/
  tau : ℚ
  /-- Upper bound on the good-tape per-rank coefficient `(6 + 2e/(1-τ))/(1-p₀)²`. -/
  coeff : ℚ

/-- Standard users: `2^20` kept instances, interval `8192`, `(3/8)^32 ≥ (255/256)^8192`. -/
def standard : Profile := ⟨340000, 8192, 340000 * (3 / 8) ^ 32, 23953 / 10000000, 75183 / 12500⟩

/-- Automated users: every index is kept, so one cell is exchanged and nothing overflows. -/
def automated : Profile := ⟨32610000, 1, 0, 709 / 2500000, 601969 / 100000⟩

/-- `(√(τ + (1-τ)·curved + √(2·s·q·L/D) + overflow) + 2q/2^128)²`. Irreducible: elaborating a
statement about an unfolded `bound` exhausts the default recursion depth; use `bound_eq`. -/
@[irreducible] noncomputable def bound (P : Profile) (k q : ℕ) : ℝ :=
  (Real.sqrt ((P.tau : ℝ) + (1 - P.tau) * curved k (q + verifyCalls) P.coeff
      + Real.sqrt (2 * P.slots * q * P.width / digestSpace) + P.overflow)
    + 2 * q / 2 ^ 128) ^ 2

/-- The defining equation of the irreducible `bound`. -/
theorem bound_eq (P : Profile) (k q : ℕ) : bound P k q =
    (Real.sqrt ((P.tau : ℝ) + (1 - P.tau) * curved k (q + verifyCalls) P.coeff
      + Real.sqrt (2 * P.slots * q * P.width / digestSpace) + P.overflow)
    + 2 * q / 2 ^ 128) ^ 2 := by
  unfold bound; rfl

end leanSphincs.QuantumBound
