/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Certificate.Moments

/-!
# The FORS load certificate and the two key profiles

A uniform ledger `f : α → β` sends `n` signing slots to `m` kept FORS instances. On the good event
`A = {every load ≤ 7}` the coverage `X = cover f = ∑_i w(L_i)`, `w(j) = j^16 / 2^44`, controls the
per-rank cost of the digest row: the structural comparison needs
`E[1_A max(6, 2X)] ≤ Pr[A] · c (1 - p₀)²`. This file certifies that inequality for both key
profiles, together with `Pr[Aᶜ] ≤ τ`, using only exact factorial moments, Bonferroni sandwiches,
exact conditioning, the split inequality and the second-moment bound on positive parts.

**Bad event.** A union bound and the three-term upper sandwich of `1[8 ≤ L_i]` give
`Pr[Aᶜ] ≤ m · E[sandwich 8 3 L] = tauCert n m` (`card_bad_le`).

**Excess.** On `A`, `X = Y + b N₇` with `Y = ∑_i w(min(L_i, 6))`, `b = w(7) - w(6)` and `N₇` the
number of instances with load `7`. The split inequality gives

`(X - 3)₊ ≤ (Y - 3)₊ + ∑_i 1[L_i = 7] (Y₋ᵢ + w(7) - 3)₊ + b C(N₇, 2)`

(`posPart_cover_sub_le`). The first term is bounded by its first two moments; the second by exact
conditioning (given `L_i = 7` the other loads are a uniform ledger of `n - 7` slots over `m - 1`
instances) and `Pr[L_i = 7] ≤ E[sandwich 7 3 L]`; the third by paired sandwiches. The result is
`E[1_A (X - 3)₊] ≤ excessCert n m r₁ r₂` for any rational `r₁, r₂` bounding the two square roots
(`sum_good_posPart_le`).

**Profiles.** `max(6, 2X) = 6 + 2 (X - 3)₊`, so `E[1_A max(6, 2X)] ≤ 6 Pr[A] + 2e` and
`Pr[A] ≥ 1 - τ` give the per-good-ledger constant `6 + 2e / (1 - τ) ≤ c (1 - p₀)²`. The four
profile theorems carry the published constants (standard: `τ = 23953/10⁷`, `c = 75183/12500`;
automated: `τ = 709/2500000`, `c = 601969/100000`). The kernel evaluates the rational certificates
(`decide +kernel`); the square-root witnesses are the upward roundings to `2^-64` of
`√(μ² + σ²)`. The certified values reproduce `design/final/headline.py`
(`standard_certificate_values`, `automated_certificate_values`).
-/

@[expose] public section

namespace leanSphincs.QuantumProof.Certificate

open Finset

/-! ## The certified constants -/

/-- The certified bound `m · E[sandwich 8 3 L]` on the probability that some load is at least
`8`. -/
def tauCert (n m : ℕ) : ℚ := m * sand1 n m 8 3

/-- The certified bound on `E[1_A (X - 3)₊]`. The three summands bound the clipped term
`(Y - 3)₊`, the conditioned top-load term `m · Pr[L = 7] · (Y' + w(7) - 3)₊` and the pair term
`b · E[C(N₇, 2)]`. The rationals `r₁ r₂` stand for the two square roots
`√(μ² + σ²)` of the positive-part bounds. -/
def excessCert (n m : ℕ) (r₁ r₂ : ℚ) : ℚ :=
  (clipMeanUp n m 6 - 3 + r₁) / 2 +
    m * sand1 n m 7 3 * ((clipMeanUp (n - 7) (m - 1) 6 - (3 - weight 7) + r₂) / 2) +
    (weight 7 - weight 6) * (m * (m - 1) / 2 * sand2 n m 7 7 7 7)

/-- The certified coefficient `(6 + 2e / (1 - τ)) / (1 - p₀)²` with `p₀ = m · 7^16 / 2^188`. -/
def coeffCert (n m : ℕ) (r₁ r₂ : ℚ) : ℚ :=
  (6 + 2 * excessCert n m r₁ r₂ / (1 - tauCert n m)) / (1 - m * 7 ^ 16 / 2 ^ 188) ^ 2

/-! ## The bad event -/

section Generic

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

local notation "N" => (Fintype.card β : ℚ) ^ Fintype.card α

/-- The number of ledgers with some load above `7` is at most `m^n · tauCert n m`. -/
theorem card_bad_le :
    (#{f : α → β | ¬ Good f} : ℚ) ≤ N * tauCert (Fintype.card α) (Fintype.card β) := by
  have hpt : ∀ f : α → β, (if ¬ Good f then (1 : ℚ) else 0) ≤ ∑ i, sandwich 8 3 (loads f i) := by
    intro f
    have hs : ∀ i, (0 : ℚ) ≤ sandwich 8 3 (loads f i) :=
      fun i => sandwich_nonneg 8 3 _ (by norm_num) (by decide)
    by_cases h : Good f
    · rw [ite_eq_right (not_not.2 h)]
      exact sum_nonneg fun i _ => hs i
    · rw [ite_eq_left h]
      obtain ⟨i, hi⟩ := not_forall.1 (show ¬ ∀ i, loads f i ≤ 7 from h)
      have hb := bonferroni_upper 8 3 (loads f i) (by norm_num) (by decide)
      rw [ite_eq_left (by omega : 8 ≤ loads f i)] at hb
      exact hb.trans (single_le_sum (fun j _ => hs j) (mem_univ i))
  calc (#{f : α → β | ¬ Good f} : ℚ) = ∑ f : α → β, if ¬ Good f then (1 : ℚ) else 0 :=
        natCast_card_filter _ _
    _ ≤ ∑ f : α → β, ∑ i, sandwich 8 3 (loads f i) := sum_le_sum fun f _ => hpt f
    _ = N * tauCert (Fintype.card α) (Fintype.card β) := by
        rw [sum_comm, sum_congr rfl fun i _ => sum_sandwich i 8 3, sum_const, card_univ,
          nsmul_eq_mul, tauCert]
        ring

/-! ## The pointwise split on the good event -/

/-- The clipped coverage `∑_{j ≠ i} w(min(L_j, 6))` of the instances other than `i`. -/
def clipRest (f : α → β) (i : β) : ℚ := ∑ j : {j // j ≠ i}, weight (min (loads f j.1) 6)

omit [DecidableEq α] in
/-- On the good event the coverage excess splits into the clipped excess, the conditioned top-load
terms and the pair term. -/
theorem posPart_cover_sub_le (f : α → β) (hf : Good f) :
    max 0 (cover f - 3) ≤ max 0 (clipLoad 6 f - 3) +
      ∑ i, (if loads f i = 7 then max 0 (clipRest f i - (3 - weight 7)) else 0) +
      (weight 7 - weight 6) / 2 *
        ∑ i, ∑ k ∈ univ.erase i, sandwich 7 7 (loads f i) * sandwich 7 7 (loads f k) := by
  set b := weight 7 - weight 6 with hb_def
  have hb : 0 ≤ b := sub_nonneg.2 (weight_le_succ 6)
  set e : β → ℚ := fun i => if loads f i = 7 then 1 else 0
  set n₇ : ℕ := #{i | loads f i = 7}
  have hn₇ : (n₇ : ℚ) = ∑ i, e i := natCast_card_filter _ _
  have hcover : cover f = clipLoad 6 f + b * n₇ := by
    rw [hn₇, mul_sum, clipLoad, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hf i
    show weight (loads f i) = _
    by_cases h7 : loads f i = 7
    · simp only [e, h7, ite_true, mul_one, hb_def]
      norm_num
    · simp only [e, h7, ite_false, mul_zero, add_zero]
      rw [min_eq_left (by omega)]
  have hsplit := split_posPart (clipLoad 6 f - 3) b n₇ hb
  have hmid : (n₇ : ℚ) * max 0 (clipLoad 6 f - 3 + b) =
      ∑ i, (if loads f i = 7 then max 0 (clipRest f i - (3 - weight 7)) else 0) := by
    rw [hn₇, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases h7 : loads f i = 7
    · simp only [e, h7, ite_true, one_mul]
      rw [clipLoad, Fintype.sum_eq_add_sum_subtype_ne _ i, h7, clipRest, hb_def,
        show min 7 6 = 6 from rfl]
      congr 1
      ring
    · simp only [e, h7, ite_false, zero_mul]
  have he₀ : ∀ i, 0 ≤ e i := fun i => by simp only [e]; split_ifs <;> norm_num
  have hes : ∀ i, e i ≤ sandwich 7 7 (loads f i) := fun i => by
    have := bonferroni_upper 7 7 (loads f i) (by norm_num) (by decide)
    simp only [e]
    split_ifs with h7
    · rwa [ite_eq_left (by omega)] at this
    · exact sandwich_nonneg 7 7 _ (by norm_num) (by decide)
  have hpairs : (n₇.choose 2 : ℚ) ≤
      1 / 2 * ∑ i, ∑ k ∈ univ.erase i, sandwich 7 7 (loads f i) * sandwich 7 7 (loads f k) := by
    have hsq : (n₇ : ℚ) * n₇ = n₇ + ∑ i, ∑ k ∈ univ.erase i, e i * e k := by
      rw [hn₇, sum_mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← add_sum_erase univ (fun k => e i * e k) (mem_univ i)]
      simp only [e]
      split_ifs <;> norm_num
    have hle : ∑ i, ∑ k ∈ univ.erase i, e i * e k ≤
        ∑ i, ∑ k ∈ univ.erase i, sandwich 7 7 (loads f i) * sandwich 7 7 (loads f k) :=
      sum_le_sum fun i _ => sum_le_sum fun k _ =>
        mul_le_mul (hes i) (hes k) (he₀ k) ((he₀ i).trans (hes i))
    rw [Nat.cast_choose_two]
    linarith
  have hcov : cover f - 3 = clipLoad 6 f - 3 + b * n₇ := by rw [hcover]; ring
  rw [hcov]
  calc max 0 (clipLoad 6 f - 3 + b * n₇)
      ≤ max 0 (clipLoad 6 f - 3) + n₇ * max 0 (clipLoad 6 f - 3 + b) + b * n₇.choose 2 := hsplit
    _ ≤ _ := by
        rw [hmid]
        have := mul_le_mul_of_nonneg_left hpairs hb
        linarith

omit [DecidableEq α] in
/-- There are `m - 1` instances other than `i`. -/
theorem card_ne (i : β) : Fintype.card {j // j ≠ i} = Fintype.card β - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-! ## The excess on the good event -/

/-- The conditioned top-load term: summing `1[L_i = 7] (Y₋ᵢ + w(7) - 3)₊` over all ledgers gives at
most `m^n · E[sandwich 7 3 L] · (μ₂ + r₂) / 2`, where `μ₂` bounds the mean of the clipped coverage
of a uniform ledger of `n - 7` slots over `m - 1` instances, shifted by `w(7) - 3`. -/
theorem sum_topLoad_le (i : β) (r₂ : ℚ)
    (hlo₂ : 0 ≤ clipMeanLo (Fintype.card α - 7) (Fintype.card β - 1) 6) (hr₂ : 0 ≤ r₂)
    (hrv₂ : (clipMeanUp (Fintype.card α - 7) (Fintype.card β - 1) 6 - (3 - weight 7)) ^ 2 +
      clipVarUp (Fintype.card α - 7) (Fintype.card β - 1) 6 ≤ r₂ ^ 2) :
    ∑ f : α → β, (if loads f i = 7 then max 0 (clipRest f i - (3 - weight 7)) else 0) ≤
      N * sand1 (Fintype.card α) (Fintype.card β) 7 3 *
        ((clipMeanUp (Fintype.card α - 7) (Fintype.card β - 1) 6 - (3 - weight 7) + r₂) / 2) := by
  set κ := 3 - weight 7
  set x := (clipMeanUp (Fintype.card α - 7) (Fintype.card β - 1) 6 - κ + r₂) / 2 with hx_def
  have hx : 0 ≤ x := by
    rw [hx_def]
    linarith [clipMeanUp_sub_add_nonneg hlo₂ hr₂ hrv₂]
  have hcond : ∑ f : α → β with loads f i = 7, max 0 (clipRest f i - κ) =
      (Fintype.card α).choose 7 •
        ∑ g : Fin (Fintype.card α - 7) → {j // j ≠ i}, max 0 (clipLoad 6 g - κ) :=
    sum_filter_loads_eq i 7 fun l => max 0 (∑ j, weight (min (l j) 6) - κ)
  have hcount : ∑ f : α → β with loads f i = 7, (1 : ℚ) =
      ((Fintype.card α).choose 7 : ℚ) * ((Fintype.card β - 1 : ℕ) : ℚ) ^ (Fintype.card α - 7) := by
    refine (sum_filter_loads_eq i 7 fun _ => (1 : ℚ)).trans ?_
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, card_ne, nsmul_eq_mul,
      nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hclip := two_mul_sum_posPart_clipLoad_sub_le (α := Fin (Fintype.card α - 7))
    (β := {j // j ≠ i}) 6 κ r₂ (by rwa [Fintype.card_fin, card_ne]) hr₂
    (by rwa [Fintype.card_fin, card_ne])
  rw [Fintype.card_fin, card_ne] at hclip
  have hfilter : ∑ f : α → β with loads f i = 7, (1 : ℚ) ≤
      N * sand1 (Fintype.card α) (Fintype.card β) 7 3 := by
    rw [sum_filter, ← sum_sandwich i 7 3]
    refine sum_le_sum fun f _ => ?_
    have := bonferroni_upper 7 3 (loads f i) (by norm_num) (by decide)
    split_ifs with h7
    · rwa [ite_eq_left (by omega)] at this
    · exact sandwich_nonneg 7 3 _ (by norm_num) (by decide)
  rw [← sum_filter, hcond, nsmul_eq_mul]
  have hN' : (0 : ℚ) ≤ ((Fintype.card β - 1 : ℕ) : ℚ) ^ (Fintype.card α - 7) := by positivity
  have hC : (0 : ℚ) ≤ ((Fintype.card α).choose 7 : ℚ) := by positivity
  calc ((Fintype.card α).choose 7 : ℚ) *
        ∑ g : Fin (Fintype.card α - 7) → {j // j ≠ i}, max 0 (clipLoad 6 g - κ)
      ≤ ((Fintype.card α).choose 7 : ℚ) *
          (((Fintype.card β - 1 : ℕ) : ℚ) ^ (Fintype.card α - 7) * x) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [hx_def]
        linarith
    _ = (∑ f : α → β with loads f i = 7, (1 : ℚ)) * x := by rw [hcount]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfilter hx

/-- Summing `d` times the ordered pair sum `∑_{i ≠ k} sandwich 7 7 L_i · sandwich 7 7 L_k` over all
ledgers gives `m^n · d · m (m - 1) · sand2 n m 7 7 7 7`. -/
private theorem sum_pairs_eq (d : ℚ) :
    ∑ f : α → β, d * ∑ i, ∑ k ∈ univ.erase i,
        sandwich 7 7 (loads f i) * sandwich 7 7 (loads f k) =
      N * (d * (Fintype.card β * (Fintype.card β - 1) *
        sand2 (Fintype.card α) (Fintype.card β) 7 7 7 7)) := by
  have h : ∀ i : β, ∑ f : α → β, ∑ k ∈ univ.erase i,
      sandwich 7 7 (loads f i) * sandwich 7 7 (loads f k) =
        ((Fintype.card β : ℚ) - 1) * (N * sand2 (Fintype.card α) (Fintype.card β) 7 7 7 7) := by
    intro i
    rw [sum_comm, sum_congr rfl fun k hk => sum_sandwich_mul (Ne.symm (ne_of_mem_erase hk)) 7 7 7 7,
      sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩), Nat.cast_one]
  rw [← mul_sum, sum_comm, sum_congr rfl fun i _ => h i, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- The certified excess: summed over the good ledgers, `(X - 3)₊` is at most
`m^n · excessCert n m r₁ r₂`, for any `r₁, r₂ ≥ 0` dominating the two square roots. -/
theorem sum_good_posPart_le {n m : ℕ} (hn : Fintype.card α = n) (hm : Fintype.card β = m)
    (r₁ r₂ : ℚ)
    (hlo₁ : 0 ≤ clipMeanLo n m 6) (hr₁ : 0 ≤ r₁)
    (hrv₁ : (clipMeanUp n m 6 - 3) ^ 2 + clipVarUp n m 6 ≤ r₁ ^ 2)
    (hlo₂ : 0 ≤ clipMeanLo (n - 7) (m - 1) 6) (hr₂ : 0 ≤ r₂)
    (hrv₂ : (clipMeanUp (n - 7) (m - 1) 6 - (3 - weight 7)) ^ 2 + clipVarUp (n - 7) (m - 1) 6 ≤
      r₂ ^ 2) :
    ∑ f : α → β with Good f, max 0 (cover f - 3) ≤ (m : ℚ) ^ n * excessCert n m r₁ r₂ := by
  subst hn hm
  set b := weight 7 - weight 6
  set T : (α → β) → ℚ := fun f => max 0 (clipLoad 6 f - 3) +
      ∑ i, (if loads f i = 7 then max 0 (clipRest f i - (3 - weight 7)) else 0) +
      b / 2 * ∑ i, ∑ k ∈ univ.erase i, sandwich 7 7 (loads f i) * sandwich 7 7 (loads f k)
    with hT
  have hT₀ : ∀ f, 0 ≤ T f := fun f => by
    have h₁ : 0 ≤ max 0 (clipLoad 6 f - 3) := le_max_left _ _
    have h₂ : 0 ≤ ∑ i, (if loads f i = 7 then max 0 (clipRest f i - (3 - weight 7)) else 0) :=
      sum_nonneg fun i _ => by split_ifs <;> simp
    have h₃ : 0 ≤ b / 2 * ∑ i, ∑ k ∈ univ.erase i,
        sandwich 7 7 (loads f i) * sandwich 7 7 (loads f k) :=
      mul_nonneg (div_nonneg (sub_nonneg.2 (weight_le_succ 6)) (by norm_num))
        (sum_nonneg fun i _ => sum_nonneg fun k _ =>
          mul_nonneg (sandwich_nonneg 7 7 _ (by norm_num) (by decide))
            (sandwich_nonneg 7 7 _ (by norm_num) (by decide)))
    simp only [hT]
    linarith
  have h₁ := two_mul_sum_posPart_clipLoad_sub_le (α := α) (β := β) 6 3 r₁ hlo₁ hr₁ hrv₁
  have h₂ : ∑ f : α → β, ∑ i,
      (if loads f i = 7 then max 0 (clipRest f i - (3 - weight 7)) else 0) ≤
      Fintype.card β * (N * sand1 (Fintype.card α) (Fintype.card β) 7 3 *
        ((clipMeanUp (Fintype.card α - 7) (Fintype.card β - 1) 6 - (3 - weight 7) + r₂) / 2)) := by
    rw [sum_comm]
    calc _ ≤ ∑ i : β, N * sand1 (Fintype.card α) (Fintype.card β) 7 3 *
          ((clipMeanUp (Fintype.card α - 7) (Fintype.card β - 1) 6 - (3 - weight 7) + r₂) / 2) :=
          sum_le_sum fun i _ => sum_topLoad_le i r₂ hlo₂ hr₂ hrv₂
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have h₃ := sum_pairs_eq (α := α) (β := β) (b / 2)
  calc ∑ f : α → β with Good f, max 0 (cover f - 3)
      ≤ ∑ f : α → β with Good f, T f :=
        sum_le_sum fun f hf => posPart_cover_sub_le f (mem_filter.1 hf).2
    _ ≤ ∑ f : α → β, T f := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun f _ _ => hT₀ f
    _ = ∑ f : α → β, max 0 (clipLoad 6 f - 3) +
          ∑ f : α → β, ∑ i,
            (if loads f i = 7 then max 0 (clipRest f i - (3 - weight 7)) else 0) +
          ∑ f : α → β, b / 2 * ∑ i, ∑ k ∈ univ.erase i,
            sandwich 7 7 (loads f i) * sandwich 7 7 (loads f k) := by
        simp only [hT, sum_add_distrib]
    _ ≤ _ := by
        rw [h₃, excessCert]
        linarith

/-! ## From the excess to the per-ledger constant -/

/-- The profile inequality for a general ledger space: if `6 ≤ K` and
`2 e ≤ (1 - τ)(K - 6)` for the certified `τ = tauCert n m` and `e = excessCert n m r₁ r₂`, then
`∑_{f ∈ A} max(6, 2X) ≤ |A| · K`. -/
theorem sum_good_le {n m : ℕ} (hn : Fintype.card α = n) (hm : Fintype.card β = m) (r₁ r₂ K : ℚ)
    (hlo₁ : 0 ≤ clipMeanLo n m 6) (hr₁ : 0 ≤ r₁)
    (hrv₁ : (clipMeanUp n m 6 - 3) ^ 2 + clipVarUp n m 6 ≤ r₁ ^ 2)
    (hlo₂ : 0 ≤ clipMeanLo (n - 7) (m - 1) 6) (hr₂ : 0 ≤ r₂)
    (hrv₂ : (clipMeanUp (n - 7) (m - 1) 6 - (3 - weight 7)) ^ 2 + clipVarUp (n - 7) (m - 1) 6 ≤
      r₂ ^ 2)
    (hK₆ : 6 ≤ K)
    (hK : 2 * excessCert n m r₁ r₂ ≤ (1 - tauCert n m) * (K - 6)) :
    ∑ f : α → β, (if Good f then max 6 (2 * cover f) else 0) ≤ (#{f : α → β | Good f} : ℚ) * K := by
  have he := sum_good_posPart_le hn hm r₁ r₂ hlo₁ hr₁ hrv₁ hlo₂ hr₂ hrv₂
  have hbad := card_bad_le (α := α) (β := β)
  rw [hn, hm] at hbad
  have hpart : (#{f : α → β | Good f} : ℚ) + #{f : α → β | ¬ Good f} = (m : ℚ) ^ n := by
    rw [← Nat.cast_add, card_filter_add_card_filter_not, card_univ, Fintype.card_fun, hn, hm]
    push_cast
    rfl
  have hmax : ∀ x : ℚ, max 6 (2 * x) = 6 + 2 * max 0 (x - 3) := fun x => by
    rcases le_total x 3 with h | h
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  rw [← sum_filter]
  simp_rw [hmax]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have hN : (0 : ℚ) ≤ (m : ℚ) ^ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hbad (sub_nonneg.2 hK₆), mul_le_mul_of_nonneg_left hK hN]

end Generic

/-! ## The two key profiles -/

/-- Upward rounding to `2^-64` of `√(μ₁² + σ₁²)` for the standard profile
(`n = 340000`, `m = 2^20`). -/
def standardRoot₁ : ℚ := 46279939380392453282 / 2 ^ 64

/-- Upward rounding to `2^-64` of `√(μ₂² + σ₂²)` for the standard profile, conditioned on one top
load (`n = 339993`, `m = 2^20 - 1`). -/
def standardRoot₂ : ℚ := 11816403897788092371 / 2 ^ 64

/-- Upward rounding to `2^-64` of `√(μ₁² + σ₁²)` for the automated profile
(`n = 32610000`, `m = 2^28`). -/
def automatedRoot₁ : ℚ := 30892562658760107022 / 2 ^ 64

/-- Upward rounding to `2^-64` of `√(μ₂² + σ₂²)` for the automated profile, conditioned on one top
load (`n = 32609993`, `m = 2^28 - 1`). -/
def automatedRoot₂ : ℚ := 5281753775315607961 / 2 ^ 64

/-- The certified standard constants, as printed by `design/final/headline.py`:
`τ = 2.3952661e-3`, `e = 7.299165e-3`, `c = 6.014633380`, each to its last printed digit. -/
theorem standard_certificate_values :
    23952660 / 10 ^ 10 ≤ tauCert 340000 (2 ^ 20) ∧ tauCert 340000 (2 ^ 20) ≤ 23952661 / 10 ^ 10 ∧
      7299164 / 10 ^ 9 ≤ excessCert 340000 (2 ^ 20) standardRoot₁ standardRoot₂ ∧
      excessCert 340000 (2 ^ 20) standardRoot₁ standardRoot₂ ≤ 7299165 / 10 ^ 9 ∧
      6014633380 / 10 ^ 9 ≤ coeffCert 340000 (2 ^ 20) standardRoot₁ standardRoot₂ ∧
      coeffCert 340000 (2 ^ 20) standardRoot₁ standardRoot₂ ≤ 6014633381 / 10 ^ 9 := by
  decide +kernel

/-- The certified automated constants, as printed by `design/final/headline.py`:
`τ = 2.8355917e-4`, `e = 9.841442e-3`, `c = 6.019688467`, each to its last printed digit. -/
theorem automated_certificate_values :
    28355917 / 10 ^ 11 ≤ tauCert 32610000 (2 ^ 28) ∧
      tauCert 32610000 (2 ^ 28) ≤ 28355918 / 10 ^ 11 ∧
      9841442 / 10 ^ 9 ≤ excessCert 32610000 (2 ^ 28) automatedRoot₁ automatedRoot₂ ∧
      excessCert 32610000 (2 ^ 28) automatedRoot₁ automatedRoot₂ ≤ 9841443 / 10 ^ 9 ∧
      6019688467 / 10 ^ 9 ≤ coeffCert 32610000 (2 ^ 28) automatedRoot₁ automatedRoot₂ ∧
      coeffCert 32610000 (2 ^ 28) automatedRoot₁ automatedRoot₂ ≤ 6019688468 / 10 ^ 9 := by
  decide +kernel

/-- Standard key (`s = 340000` slots, `B = 2^20` kept instances): the ledgers with a load above `7`
are at most a fraction `τ = 23953/10⁷` of all ledgers. -/
theorem standard_bad : ((Finset.univ.filter fun f : Fin 340000 → Fin (2 ^ 20) => ¬ Good f).card : ℚ)
    ≤ 23953 / 10000000 * (2 ^ 20 : ℚ) ^ 340000 := by
  have h := card_bad_le (α := Fin 340000) (β := Fin (2 ^ 20))
  rw [Fintype.card_fin, Fintype.card_fin] at h
  have ht : tauCert 340000 (2 ^ 20) ≤ 23953 / 10000000 := by decide +kernel
  calc _ ≤ _ := h
    _ ≤ ((2 ^ 20 : ℕ) : ℚ) ^ 340000 * (23953 / 10000000) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by rw [mul_comm, Nat.cast_pow, Nat.cast_ofNat]

/-- Standard key: over the good ledgers, `max(6, 2X)` averages at most
`c (1 - p₀)²` with `c = 75183/12500` and `p₀ = 2^20 · 7^16 / 2^188`. -/
theorem standard_good : ∑ f : Fin 340000 → Fin (2 ^ 20), (if Good f then max 6 (2 * cover f) else 0)
    ≤ ((Finset.univ.filter fun f : Fin 340000 → Fin (2 ^ 20) => Good f).card : ℚ) *
      (75183 / 12500 * (1 - 2 ^ 20 * 7 ^ 16 / 2 ^ 188) ^ 2) :=
  sum_good_le (α := Fin 340000) (β := Fin (2 ^ 20)) (Fintype.card_fin _) (Fintype.card_fin _)
    standardRoot₁ standardRoot₂ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Automated key (`s = 32610000` slots, `B = 2^28` instances): the ledgers with a load above `7`
are at most a fraction `τ = 709/2500000` of all ledgers. -/
theorem automated_bad :
    ((Finset.univ.filter fun f : Fin 32610000 → Fin (2 ^ 28) => ¬ Good f).card : ℚ)
      ≤ 709 / 2500000 * (2 ^ 28 : ℚ) ^ 32610000 := by
  have h := card_bad_le (α := Fin 32610000) (β := Fin (2 ^ 28))
  rw [Fintype.card_fin, Fintype.card_fin] at h
  have ht : tauCert 32610000 (2 ^ 28) ≤ 709 / 2500000 := by decide +kernel
  calc _ ≤ _ := h
    _ ≤ ((2 ^ 28 : ℕ) : ℚ) ^ 32610000 * (709 / 2500000) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by rw [mul_comm, Nat.cast_pow, Nat.cast_ofNat]

/-- Automated key: over the good ledgers, `max(6, 2X)` averages at most
`c (1 - p₀)²` with `c = 601969/100000` and `p₀ = 2^28 · 7^16 / 2^188`. -/
theorem automated_good :
    ∑ f : Fin 32610000 → Fin (2 ^ 28), (if Good f then max 6 (2 * cover f) else 0)
      ≤ ((Finset.univ.filter fun f : Fin 32610000 → Fin (2 ^ 28) => Good f).card : ℚ) *
        (601969 / 100000 * (1 - 2 ^ 28 * 7 ^ 16 / 2 ^ 188) ^ 2) :=
  sum_good_le (α := Fin 32610000) (β := Fin (2 ^ 28)) (Fintype.card_fin _) (Fintype.card_fin _)
    automatedRoot₁ automatedRoot₂ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end leanSphincs.QuantumProof.Certificate
