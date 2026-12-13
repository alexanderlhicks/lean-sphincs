/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Positive parts: the split inequality and the second-moment bound

Two elementary facts that turn the FORS coverage excess into moments.

* `split_posPart`: `(z + b n)₊ ≤ z₊ + n (z + b)₊ + b C(n, 2)` for `b ≥ 0`. With `z = Y - 3` and `n`
  the number of bins at the top admissible load, it separates the clipped coverage `Y` from the
  bins whose load reaches the top.
* `two_mul_sum_posPart_le`, `posPart_le`: the average positive part of `Z` is at most
  `(μ + √(μ² + σ²)) / 2` when the average of `Z` is at most `μ` and its variance at most `σ²`. The
  bound follows from `2 Z₊ = Z + |Z|` and Cauchy–Schwarz, and it increases in `μ`, so an upper bound
  on the mean suffices. The rational form takes any `r ≥ 0` with `μ² + σ² ≤ r²` in place of the
  square root, so that the certificate stays in exact rational arithmetic.
-/

@[expose] public section

namespace leanSphincs.QuantumProof.Certificate

open Finset

/-! ## The split inequality -/

/-- Splitting a positive part across `n` increments of size `b ≥ 0`:
`(z + b n)₊ ≤ z₊ + n (z + b)₊ + b C(n, 2)`. -/
theorem split_posPart (z b : ℚ) (n : ℕ) (hb : 0 ≤ b) :
    max 0 (z + b * n) ≤ max 0 z + n * max 0 (z + b) + b * n.choose 2 := by
  have hz : 0 ≤ max 0 z := le_max_left _ _
  have hzb₀ : 0 ≤ max 0 (z + b) := le_max_left _ _
  have hzb : z + b ≤ max 0 (z + b) := le_max_right _ _
  rcases n with _ | n
  · simp
  · rw [Nat.choose_succ_succ', Nat.choose_one_right]
    have hn : (0 : ℚ) ≤ n := n.cast_nonneg
    have hc : (0 : ℚ) ≤ (n.choose 2 : ℚ) := (n.choose 2).cast_nonneg
    push_cast
    refine max_le (by positivity) ?_
    nlinarith [mul_nonneg hb hc, mul_nonneg hn hzb₀]

/-! ## Positive parts from the first two moments -/

section Field

variable {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The cleared second-moment bound on a positive part. If `∑ Z ≤ N μ` and
`N ∑ Z² - (∑ Z)² ≤ N² v` over a finite set of size `N`, then `2 ∑ Z₊ ≤ N (μ + r)` for every
`r ≥ 0` with `μ² + v ≤ r²`. -/
theorem two_mul_sum_posPart_le (s : Finset ι) (Z : ι → K) (μ v r : K)
    (hμ : ∑ i ∈ s, Z i ≤ #s * μ)
    (hv : #s * ∑ i ∈ s, Z i ^ 2 - (∑ i ∈ s, Z i) ^ 2 ≤ (#s : K) ^ 2 * v)
    (hr : 0 ≤ r) (hrv : μ ^ 2 + v ≤ r ^ 2) :
    2 * ∑ i ∈ s, max 0 (Z i) ≤ #s * (μ + r) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hN : (0 : K) < #s := by exact_mod_cast hs.card_pos
  have hsplit : 2 * ∑ i ∈ s, max 0 (Z i) = ∑ i ∈ s, Z i + ∑ i ∈ s, |Z i| := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total 0 (Z i) with h | h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  have hcs : (∑ i ∈ s, |Z i|) ^ 2 ≤ #s * ∑ i ∈ s, Z i ^ 2 := by
    simpa only [sq_abs] using sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => |Z i|)
  have hA : 0 ≤ ∑ i ∈ s, |Z i| := sum_nonneg fun i _ => abs_nonneg _
  have hv₀ : 0 ≤ v := by
    have := sq_sum_le_card_mul_sum_sq (s := s) (f := Z)
    exact (mul_nonneg_iff_of_pos_left (pow_pos hN 2)).mp (by linarith)
  have hμr : -r ≤ μ := (abs_le_of_sq_le_sq' (by nlinarith) hr).1
  set S := ∑ i ∈ s, Z i
  set A := ∑ i ∈ s, |Z i|
  set N : K := (#s : K)
  have hT : 0 ≤ N * μ - S := by linarith
  have hX : 0 ≤ N * μ - S + N * r := by positivity
  have hsq : A ^ 2 ≤ (N * μ - S + N * r) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hN.le hT) (show 0 ≤ r + μ by linarith)]
  have hAle : A ≤ N * μ - S + N * r := by
    nlinarith [sq_nonneg (A - (N * μ - S + N * r)), sq_nonneg (A + (N * μ - S + N * r))]
  rw [hsplit]
  linarith

end Field

/-- The average positive part of `Z` over a nonempty finite set is at most
`(μ + √(μ² + σ²)) / 2`, where `μ` bounds the average of `Z` from above and `σ²` bounds its
variance. -/
theorem posPart_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Z : ι → ℝ) (μ σ2 : ℝ)
    (hμ : (∑ i ∈ s, Z i) / #s ≤ μ)
    (hσ : (∑ i ∈ s, Z i ^ 2) / #s - ((∑ i ∈ s, Z i) / #s) ^ 2 ≤ σ2) :
    (∑ i ∈ s, max 0 (Z i)) / #s ≤ (μ + √(μ ^ 2 + σ2)) / 2 := by
  have hN : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have hid : (∑ i ∈ s, Z i ^ 2) / #s - ((∑ i ∈ s, Z i) / #s) ^ 2 =
      (#s * ∑ i ∈ s, Z i ^ 2 - (∑ i ∈ s, Z i) ^ 2) / (#s : ℝ) ^ 2 := by
    field_simp
  have hvar : 0 ≤ (∑ i ∈ s, Z i ^ 2) / #s - ((∑ i ∈ s, Z i) / #s) ^ 2 := by
    rw [hid]
    exact div_nonneg (sub_nonneg.2 sq_sum_le_card_mul_sum_sq) (by positivity)
  have hσ₀ : 0 ≤ μ ^ 2 + σ2 := by nlinarith [sq_nonneg μ]
  have key := two_mul_sum_posPart_le s Z μ σ2 √(μ ^ 2 + σ2)
    (by rw [div_le_iff₀ hN] at hμ; linarith)
    (by
      rw [hid, div_le_iff₀ (by positivity)] at hσ
      linarith)
    (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hσ₀])
  rw [div_le_iff₀ hN]
  linarith

end leanSphincs.QuantumProof.Certificate
