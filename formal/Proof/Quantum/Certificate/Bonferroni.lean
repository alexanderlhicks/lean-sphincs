/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Bonferroni sandwiches of the indicator `1[j ≤ l]`

For `j ≥ 1` the indicator of `j ≤ l` has the exact binomial expansion
`1[j ≤ l] = ∑_{t ≥ 0} (-1)^t C(j-1+t, t) C(l, j+t)`. Its truncation after `r` terms,
`sandwich j r l`, is an upper bound on the indicator when `r` is odd and a lower bound when `r` is
even (`bonferroni_upper`, `bonferroni_lower`).

The proof shows that the signed remainder `(-1)^r (1[j ≤ l] - sandwich j r l)` is a nonnegative
integer combination: it vanishes at `l = 0`, equals `C(l-1, r)` for `j = 1`, and for `j ≥ 2`
satisfies the Pascal-type recursion `R(j, r+1, l+1) = R(j, r+1, l) + R(j-1, r+1, l) + R(j, r, l)`.

Because the sandwiches are polynomials in the binomials `C(l, a)`, their averages over a uniform
ledger are exact combinations of factorial moments (`Proof/Quantum/Certificate/Moments.lean`).
-/

@[expose] public section

namespace leanSphincs.QuantumProof.Certificate

open Finset

/-- The Bonferroni truncation of `1[j ≤ l]` after `r` terms:
`∑_{t < r} (-1)^t C(j-1+t, t) C(l, j+t)`. -/
def sandwich (j r l : ℕ) : ℚ :=
  ∑ t ∈ range r, (-1 : ℚ) ^ t * ((j - 1 + t).choose t : ℚ) * (l.choose (j + t) : ℚ)

/-! ## The shifted sums and their recursion -/

/-- The sandwich of `1[k + 1 ≤ l]`, indexed by `k = j - 1`. -/
private def shifted (k r l : ℕ) : ℚ :=
  ∑ t ∈ range r, (-1 : ℚ) ^ t * ((k + t).choose t : ℚ) * (l.choose (k + 1 + t) : ℚ)

/-- The sandwich of `1[k + 1 ≤ l]` is the shifted sum at `k`. -/
private theorem sandwich_succ_eq_shifted (k r l : ℕ) : sandwich (k + 1) r l = shifted k r l := by
  simp only [sandwich, shifted, Nat.add_sub_cancel]

/-- One more term of the shifted sum. -/
private theorem shifted_succ (k r l : ℕ) :
    shifted k (r + 1) l =
      shifted k r l + (-1 : ℚ) ^ r * ((k + r).choose r : ℚ) * (l.choose (k + 1 + r) : ℚ) := by
  simp only [shifted, sum_range_succ]

/-- At load `0` every shifted sum vanishes. -/
private theorem shifted_zero_right (k r : ℕ) : shifted k r 0 = 0 := by
  refine sum_eq_zero fun t _ => ?_
  rw [Nat.choose_eq_zero_of_lt (n := 0) (by omega)]
  simp

/-- Pascal recursion of the shifted sums in the load `l`. -/
private theorem shifted_rec (k l : ℕ) : ∀ r,
    shifted (k + 1) (r + 1) (l + 1) =
      shifted (k + 1) (r + 1) l + shifted k (r + 1) l - shifted (k + 1) r l
  | 0 => by
      simp only [shifted, zero_add, sum_range_one, sum_range_zero, pow_zero, Nat.choose_zero_right,
        add_zero, sub_zero]
      rw [Nat.choose_succ_succ']
      push_cast
      ring
  | r + 1 => by
      rw [shifted_succ (k + 1) (r + 1), shifted_rec k l r, shifted_succ (k + 1) (r + 1) l,
        shifted_succ k (r + 1) l, shifted_succ (k + 1) r l]
      have hl : (l + 1).choose (k + 1 + 1 + (r + 1)) =
          l.choose (k + 1 + (r + 1)) + l.choose (k + 1 + 1 + (r + 1)) := by
        rw [show k + 1 + 1 + (r + 1) = (k + 1 + (r + 1)) + 1 by omega, Nat.choose_succ_succ']
      have hc : (k + 1 + (r + 1)).choose (r + 1) =
          (k + 1 + r).choose r + (k + (r + 1)).choose (r + 1) := by
        rw [show k + 1 + (r + 1) = (k + 1 + r) + 1 by omega, Nat.choose_succ_succ',
          show k + 1 + r = k + (r + 1) by omega]
      rw [hl, hc, show k + 1 + 1 + r = k + 1 + (r + 1) by omega]
      push_cast
      ring

/-! ## The signed remainder -/

/-- The signed truncation error `(-1)^r (1[k + 1 ≤ l] - shifted k r l)`. -/
private def remainder (k r l : ℕ) : ℚ :=
  (-1 : ℚ) ^ r * ((if k + 1 ≤ l then 1 else 0) - shifted k r l)

/-- The square of a sign is one. -/
private theorem neg_one_pow_sq (r : ℕ) : ((-1 : ℚ) ^ r) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  simp

/-- At `k = 0` the signed remainder at load `l + 1` is `C(l, r)`. -/
private theorem remainder_zero_succ (l : ℕ) : ∀ r, remainder 0 r (l + 1) = (l.choose r : ℚ)
  | 0 => by simp [remainder, shifted]
  | r + 1 => by
      have ih := remainder_zero_succ l r
      have hc : ((l + 1).choose (0 + 1 + r) : ℚ) = l.choose r + l.choose (r + 1) := by
        rw [show 0 + 1 + r = r + 1 by omega, Nat.choose_succ_succ']
        push_cast
        ring
      rw [remainder] at ih
      rw [remainder, shifted_succ, hc, show ((0 + r).choose r : ℚ) = 1 by simp]
      linear_combination (-1 : ℚ) * ih + ((l.choose r : ℚ) + (l.choose (r + 1) : ℚ)) *
        neg_one_pow_sq r

/-- Pascal recursion of the signed remainder in the load. -/
private theorem remainder_rec (k l r : ℕ) :
    remainder (k + 1) (r + 1) (l + 1) =
      remainder (k + 1) (r + 1) l + remainder k (r + 1) l + remainder (k + 1) r l := by
  simp only [remainder, shifted_rec k l r, pow_succ]
  split_ifs <;> first | omega | ring

/-- The signed remainder is nonnegative: odd truncations overshoot and even ones undershoot.
-/
private theorem remainder_nonneg : ∀ l k r, 0 ≤ remainder k r l
  | 0, k, r => by simp [remainder, shifted_zero_right]
  | l + 1, 0, r => by
      rw [remainder_zero_succ]
      positivity
  | l + 1, k + 1, 0 => by
      simp only [remainder, pow_zero, one_mul, shifted, sum_range_zero, sub_zero]
      split_ifs <;> norm_num
  | l + 1, k + 1, r + 1 => by
      rw [remainder_rec]
      have := remainder_nonneg l (k + 1) (r + 1)
      have := remainder_nonneg l k (r + 1)
      have := remainder_nonneg l (k + 1) r
      linarith

/-! ## The sandwiches -/

/-- For odd `r` the Bonferroni truncation is an upper bound on `1[j ≤ l]` (`j ≥ 1`). -/
theorem bonferroni_upper (j r l : ℕ) (hj : 1 ≤ j) (hr : Odd r) :
    (if j ≤ l then 1 else 0 : ℚ) ≤ sandwich j r l := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h := remainder_nonneg l k r
  rw [remainder, hr.neg_one_pow] at h
  rw [sandwich_succ_eq_shifted]
  linarith

/-- For even `r` the Bonferroni truncation is a lower bound on `1[j ≤ l]` (`j ≥ 1`). -/
theorem bonferroni_lower (j r l : ℕ) (hj : 1 ≤ j) (hr : Even r) :
    sandwich j r l ≤ (if j ≤ l then 1 else 0 : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h := remainder_nonneg l k r
  rw [remainder, hr.neg_one_pow] at h
  rw [sandwich_succ_eq_shifted]
  linarith

/-- An odd truncation is nonnegative, since it dominates an indicator. -/
theorem sandwich_nonneg (j r l : ℕ) (hj : 1 ≤ j) (hr : Odd r) : 0 ≤ sandwich j r l :=
  le_trans (by split_ifs <;> norm_num) (bonferroni_upper j r l hj hr)

end leanSphincs.QuantumProof.Certificate
