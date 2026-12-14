/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Certificate.Moments
public import Proof.Quantum.Tape
public import Mathlib.Combinatorics.Enumerative.Stirling

/-! # Coverage and exact sixteenth moments on unrestricted ledgers -/

@[expose] public section
namespace leanSphincs.QuantumProof
open Finset Certificate

theorem density_all [Params] {s w : ℕ} (shape : KeyShape) (t : Tape s w) :
    coverage t / 2^144 ≤ (s : ℚ) / 2^38 := by
  let a : FTree := ⟨0, by rw [shape.forsTrees_eq]; decide⟩
  have hf (i : Kept) : (∏ tr : FTree, ((openedLeaves t i tr).card : ℚ)) ≤
      loads (landIdx t) i * (1024 : ℚ)^15 := by
    rw [← mul_prod_erase _ _ (mem_univ a)]
    refine mul_le_mul (by exact_mod_cast card_openedLeaves_le t i a) ?_
      (by positivity) (by positivity)
    refine le_trans (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      (fun tr _ => show ((openedLeaves t i tr).card : ℚ) ≤ 1024 by
        have h := card_le_univ (openedLeaves t i tr)
        rw [Fintype.card_fin, shape.forsHeight_eq] at h
        exact_mod_cast (show (openedLeaves t i tr).card ≤ 1024 from h))) ?_
    rw [prod_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin,
      shape.forsTrees_eq]
  have hs : ∑ i, loads (landIdx t) i = s := by
    simp only [loads_eq_sum]
    rw [sum_comm]
    simp
  have h := sum_le_sum (s := univ) (fun i _ => hf i)
  rw [← sum_mul, ← Nat.cast_sum, hs] at h
  unfold coverage
  linarith

namespace Certificate
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def powerMean (n m : ℕ) : ℚ :=
  m * ∑ j ∈ range 17, ((Nat.stirlingSecond 16 j * j.factorial : ℕ) : ℚ) / 2^44 * mom1 n m j

theorem sum_cover :
    ∑ f : α → β, cover f = (Fintype.card β : ℚ) ^ Fintype.card α *
      powerMean (Fintype.card α) (Fintype.card β) := by
  have hw (l : ℕ) : (l : ℚ)^16 / 2^44 =
      ∑ j ∈ range 17, ((Nat.stirlingSecond 16 j * j.factorial : ℕ) : ℚ) / 2^44 *
        (l.choose j : ℚ) := by
    rw [← Nat.cast_pow, Nat.pow_eq_sum_stirlingSecond_mul_descFactorial, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc, Nat.cast_mul, div_mul_eq_mul_div]
  simp only [cover, hw]
  rw [sum_comm]
  have h (i : β) :
      ∑ f : α → β, ∑ j ∈ range 17, ((Nat.stirlingSecond 16 j * j.factorial : ℕ) : ℚ) / 2^44 *
        ((loads f i).choose j : ℚ) =
      (Fintype.card β : ℚ) ^ Fintype.card α *
        ∑ j ∈ range 17, ((Nat.stirlingSecond 16 j * j.factorial : ℕ) : ℚ) / 2^44 *
          mom1 (Fintype.card α) (Fintype.card β) j := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, sum_choose_loads, mul_left_comm]
  rw [sum_congr rfl (fun i _ => h i), sum_const, card_univ, nsmul_eq_mul, powerMean, mul_left_comm]

/-- Mean of the affine majorant of the maximum, with threshold t. -/
def excessMean (n m : ℕ) (t r : ℚ) : ℚ :=
  (clipMeanUp n m 7 - t + r) / 2 + powerMean n m - clipMeanLo n m 7

def allFactor (n : ℕ) : ℚ := (1 - n / (2 : ℚ)^38)^2

def allCost (a t : ℚ) (f : α → β) : ℚ :=
  a * max t (cover f) / allFactor (Fintype.card α)

theorem all_mean {n m : ℕ} (hn : Fintype.card α = n) (hm : Fintype.card β = m)
    (a t r c : ℚ) (ha : 0 ≤ a) (hp : 0 < allFactor n)
    (hl : 0 ≤ clipMeanLo n m 7) (hr : 0 ≤ r)
    (hv : (clipMeanUp n m 7 - t)^2 + clipVarUp n m 7 ≤ r^2)
    (hc : a * (t + excessMean n m t r) ≤ c * allFactor n) :
    ∑ f : α → β, allCost a t f ≤ (Fintype.card (α → β) : ℚ) * c := by
  subst n m
  let N := (Fintype.card β : ℚ) ^ Fintype.card α
  have hN : 0 ≤ N := by unfold N; positivity
  have h (f : α → β) : max t (cover f) ≤
      t + max 0 (clipLoad 7 f - t) + cover f - clipLoad 7 f := by
    have hy : clipLoad 7 f ≤ cover f :=
      sum_le_sum fun i _ => div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast min_le_left (loads f i) 7) 16)
          (by positivity)
    exact max_le (by linarith [le_max_left (0 : ℚ) (clipLoad 7 f - t)])
      (by linarith [le_max_right (0 : ℚ) (clipLoad 7 f - t)])
  have hsum := sum_le_sum (s := univ) (fun f _ => h f)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_fun, Nat.cast_pow, sum_cover] at hsum
  have hh : ∑ f : α → β, max t (cover f) ≤
      N * (t + excessMean (Fintype.card α) (Fintype.card β) t r) := by
    unfold excessMean N
    linarith only [hsum, le_sum_clipLoad (α := α) (β := β) 7,
      two_mul_sum_posPart_clipLoad_sub_le (α := α) (β := β) 7 t r hl hr hv]
  unfold allCost
  rw [← sum_div, ← mul_sum, div_le_iff₀ hp, Fintype.card_fun, Nat.cast_pow,
    mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh ha).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc hN


theorem standard_serial_mean :
    ∑ f : Fin 340000 → Fin (2^20), allCost 2 3 f ≤
      (Fintype.card (Fin 340000 → Fin (2^20)) : ℚ) * (6135785405 / 10^9) :=
  all_mean (Fintype.card_fin _) (Fintype.card_fin _) _ _ (245010435551719 / 10^14) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem standard_parallel_mean :
    ∑ f : Fin 340000 → Fin (2^20), allCost 4 2 f ≤
      (Fintype.card (Fin 340000 → Fin (2^20)) : ℚ) * (8340127982 / 10^9) :=
  all_mean (Fintype.card_fin _) (Fintype.card_fin _) _ _ (148438780424937 / 10^14) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem automated_serial_mean :
    ∑ f : Fin 32610000 → Fin (2^28), allCost 2 3 f ≤
      (Fintype.card (Fin 32610000 → Fin (2^28)) : ℚ) * (6039929382 / 10^9) :=
  all_mean (Fintype.card_fin _) (Fintype.card_fin _) _ _ (166259445646678 / 10^14) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem automated_parallel_mean :
    ∑ f : Fin 32610000 → Fin (2^28), allCost 4 2 f ≤
      (Fintype.card (Fin 32610000 → Fin (2^28)) : ℚ) * (8165926907 / 10^9) :=
  all_mean (Fintype.card_fin _) (Fintype.card_fin _) _ _ (70609282751575 / 10^14) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Certificate
end leanSphincs.QuantumProof
