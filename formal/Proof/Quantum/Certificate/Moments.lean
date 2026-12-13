/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Certificate.Bonferroni
public import Proof.Quantum.Certificate.Loads
public import Proof.Quantum.Certificate.Split
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Factorial moments of multinomial loads and the clipped coverage

For a uniform ledger `f : α → β` (`n = |α|` slots, `m = |β|` instances) the joint factorial
moments of the loads are exact:

`∑_f ∏_i C(L_i, a_i) = (n)_A m^(n - A) / ∏_i a_i!`,  `A = ∑_i a_i`

(`sum_prod_choose_loads`; `factorialMoment` is the same identity for `Fin s → Fin B`). It is proved
by adding one slot at a time: the new slot raises one load by one, and Pascal's rule splits the
product.

Every quantity of the certificate is a polynomial in binomials of one or two loads, so its sum over
ledgers is an exact rational combination of the normalized moments `mom1`, `mom2` (single and
paired factorial moments) and of their Bonferroni combinations `sand1`, `sand2`.

The clipped coverage `Y = ∑_i w(min(L_i, d))`, `w(j) = j^16 / 2^44`, is a nonnegative combination
of indicators `1[j ≤ L_i]`. The Bonferroni sandwiches give an upper and a lower bound on its mean
(`clipMeanUp`, `clipMeanLo`) and an upper bound on its second moment (`clipSecondUp`); together they
bound the average positive part of `Y - κ` (`two_mul_sum_posPart_clipLoad_sub_le`).
-/

@[expose] public section

namespace leanSphincs.QuantumProof.Certificate

open Finset

/-! ## The factorial-moment identity -/

section FactorialMoment

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The exponent vector `a` with one unit removed at `b`. -/
private abbrev lower (a : β → ℕ) (b : β) : β → ℕ := Function.update a b (a b - 1)

omit [Fintype β] in
/-- Lowering `a` at `b` decrements the entry at `b`. -/
private theorem lower_self (a : β → ℕ) (b : β) : lower a b b = a b - 1 :=
  Function.update_self ..

omit [Fintype β] in
/-- Lowering `a` at `b` keeps the entries away from `b`. -/
private theorem lower_of_ne (a : β → ℕ) {b i : β} (h : i ≠ b) : lower a b i = a i :=
  Function.update_of_ne h ..

/-- Pascal's rule for a product of binomials when one load increases by one. -/
private theorem prod_choose_add_indicator (l a : β → ℕ) (b : β) :
    ∏ i, (l i + if b = i then 1 else 0).choose (a i) =
      ∏ i, (l i).choose (a i) + if a b = 0 then 0 else ∏ i, (l i).choose (lower a b i) := by
  rw [Fintype.prod_eq_mul_prod_compl b, Fintype.prod_eq_mul_prod_compl b (fun i => (l i).choose _),
    Fintype.prod_eq_mul_prod_compl b (fun i => (l i).choose (lower a b i))]
  have hrest : ∏ i ∈ {b}ᶜ, (l i + if b = i then 1 else 0).choose (a i) =
      ∏ i ∈ {b}ᶜ, (l i).choose (a i) :=
    prod_congr rfl fun i hi => by
      rw [ite_eq_right (Ne.symm (by simpa using hi)), add_zero]
  have hlow : ∏ i ∈ {b}ᶜ, (l i).choose (lower a b i) = ∏ i ∈ {b}ᶜ, (l i).choose (a i) :=
    prod_congr rfl fun i hi => by
      rw [lower_of_ne a (by simpa using hi)]
  rw [hrest, hlow, lower_self, ite_eq_left rfl]
  rcases h : a b with _ | c
  · simp
  · rw [Nat.choose_succ_succ', ite_eq_right (Nat.succ_ne_zero c), Nat.add_sub_cancel]
    ring

/-- Lowering a nonzero entry decrements the total by one. -/
private theorem sum_lower (a : β → ℕ) (b : β) (h : a b ≠ 0) :
    ∑ i, lower a b i = ∑ i, a i - 1 := by
  rw [Fintype.sum_eq_add_sum_compl b, Fintype.sum_eq_add_sum_compl b a, lower_self]
  have : ∑ i ∈ {b}ᶜ, lower a b i = ∑ i ∈ {b}ᶜ, a i :=
    sum_congr rfl fun i hi => lower_of_ne a (by simpa using hi)
  omega

/-- Lowering a nonzero entry `a b` divides the product of factorials by `a b`. -/
private theorem prod_factorial_lower (a : β → ℕ) (b : β) (h : a b ≠ 0) :
    ∏ i, (a i).factorial = a b * ∏ i, (lower a b i).factorial := by
  rw [Fintype.prod_eq_mul_prod_compl b,
    Fintype.prod_eq_mul_prod_compl b (fun i => (lower a b i).factorial), lower_self, ← mul_assoc,
    Nat.mul_factorial_pred h]
  congr 1
  exact prod_congr rfl fun i hi => by rw [lower_of_ne a (by simpa using hi)]

/-- The descending-factorial step of the moment recursion. -/
private theorem descFactorial_step (n A m : ℕ) :
    m * (n.descFactorial A * m ^ (n - A)) + A * (n.descFactorial (A - 1) * m ^ (n - (A - 1))) =
      (n + 1).descFactorial A * m ^ (n + 1 - A) := by
  rcases A with _ | k
  · simp [pow_succ, mul_comm]
  · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.add_sub_cancel,
      Nat.add_sub_add_right]
    rcases lt_or_ge k n with hk | hk
    · obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
      rw [show k + 1 + d - (k + 1) = d by omega, show k + 1 + d - k = d + 1 by omega, pow_succ]
      ring
    · rw [Nat.sub_eq_zero_of_le hk, Nat.sub_eq_zero_of_le (by omega : n ≤ k + 1)]
      rcases hk.lt_or_eq with hk | rfl
      · rw [Nat.descFactorial_eq_zero_iff_lt.2 hk]
        ring
      · ring

/-- The factorial moments of the loads of all ledgers `Fin n → β`, cleared of denominators. -/
private theorem sum_prod_choose_loads_fin (n : ℕ) : ∀ a : β → ℕ,
    ∑ f : Fin n → β, (∏ i, (loads f i).choose (a i)) * ∏ i, (a i).factorial =
      n.descFactorial (∑ i, a i) * Fintype.card β ^ (n - ∑ i, a i) := by
  induction n with
  | zero =>
      intro a
      rw [Fintype.sum_unique]
      have hl : ∀ i, loads (default : Fin 0 → β) i = 0 := fun i => by simp [loads]
      simp only [hl, Nat.zero_sub, pow_zero, mul_one]
      by_cases ha : ∀ i, a i = 0
      · simp [ha]
      · obtain ⟨i, hi⟩ := not_forall.1 ha
        rw [Finset.prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)),
          zero_mul, (Nat.descFactorial_eq_zero_iff_lt).2]
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
          (single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i))
  | succ n ih =>
      intro a
      rw [sum_loads_equiv (finSuccEquiv n).symm
          (fun l => (∏ i, (l i).choose (a i)) * ∏ i, (a i).factorial),
        sum_option_arrow]
      have hterm : ∀ b : β,
          ∑ g : Fin n → β, (∏ i, (loads (fun o : Option (Fin n) => o.elim b g) i).choose (a i)) *
              ∏ i, (a i).factorial =
            ∑ g : Fin n → β, (∏ i, (loads g i).choose (a i)) * ∏ i, (a i).factorial +
              a b * (n.descFactorial (∑ i, a i - 1) * Fintype.card β ^ (n - (∑ i, a i - 1))) := by
        intro b
        simp_rw [loads_optionElim, prod_choose_add_indicator, add_mul, sum_add_distrib]
        congr 1
        by_cases hb : a b = 0
        · simp [hb]
        · simp_rw [ite_eq_right hb, prod_factorial_lower a b hb, ← sum_lower a b hb,
            ← ih (lower a b), mul_sum]
          exact sum_congr rfl fun g _ => by ring
      rw [sum_congr rfl fun b _ => hterm b, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
        ih a, ← sum_mul, descFactorial_step]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The joint factorial moments of the loads, cleared of denominators:
`∑_f ∏_i C(L_i, a_i) · ∏_i a_i! = (n)_A m^(n - A)`. -/
theorem sum_prod_choose_loads_mul (a : β → ℕ) :
    ∑ f : α → β, (∏ i, (loads f i).choose (a i)) * ∏ i, (a i).factorial =
      (Fintype.card α).descFactorial (∑ i, a i) * Fintype.card β ^ (Fintype.card α - ∑ i, a i) := by
  rw [sum_loads_equiv (Fintype.equivFin α).symm
    (fun l => (∏ i, (l i).choose (a i)) * ∏ i, (a i).factorial)]
  exact sum_prod_choose_loads_fin _ a

/-- The joint factorial moments of the loads of a uniform ledger:
`∑_f ∏_i C(L_i, a_i) = (n)_A m^(n - A) / ∏_i a_i!`. -/
theorem sum_prod_choose_loads (a : β → ℕ) :
    ∑ f : α → β, ∏ i, ((loads f i).choose (a i) : ℚ) =
      ((Fintype.card α).descFactorial (∑ i, a i) : ℚ) *
        (Fintype.card β : ℚ) ^ (Fintype.card α - ∑ i, a i) / ∏ i, ((a i).factorial : ℚ) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (sum_prod_choose_loads_mul (α := α) a)
  push_cast at h
  rw [eq_div_iff (prod_ne_zero_iff.2 fun i _ => by positivity), sum_mul]
  exact h

end FactorialMoment

/-- The factorial-moment identity for ledgers `Fin s → Fin B`:
`∑_f ∏_i C(L_i, α_i) = (s)_A B^(s - A) / ∏_i α_i!`, `A = ∑_i α_i`. -/
theorem factorialMoment (s B : ℕ) (α : Fin B → ℕ) :
    ∑ f : Fin s → Fin B, ∏ i, ((loads f i).choose (α i) : ℚ) =
      (s.descFactorial (∑ i, α i) : ℚ) * (B : ℚ) ^ (s - ∑ i, α i) / ∏ i, ((α i).factorial : ℚ) := by
  simpa using sum_prod_choose_loads (α := Fin s) α

/-! ## Single and paired moments -/

/-- The normalized factorial moment `E C(L, a) = (n)_a / (a! m^a)` of one load of a uniform ledger
of `n` slots over `m` instances. -/
def mom1 (n m a : ℕ) : ℚ := n.descFactorial a / (a.factorial * (m : ℚ) ^ a)

/-- The normalized joint factorial moment `E C(L, a) C(L', b) = (n)_(a+b) / (a! b! m^(a+b))` of the
loads of two distinct instances. -/
def mom2 (n m a b : ℕ) : ℚ :=
  n.descFactorial (a + b) / (a.factorial * b.factorial * (m : ℚ) ^ (a + b))

/-- The Bonferroni coefficient `(-1)^t C(j-1+t, t)`. -/
def bcoeff (j t : ℕ) : ℚ := (-1) ^ t * ((j - 1 + t).choose t : ℚ)

/-- The normalized mean `E sandwich j r L` of a Bonferroni truncation of one load. -/
def sand1 (n m j r : ℕ) : ℚ := ∑ t ∈ range r, bcoeff j t * mom1 n m (j + t)

/-- The normalized mean `E [sandwich j r L · sandwich j' r' L']` for two distinct instances. -/
def sand2 (n m j r j' r' : ℕ) : ℚ :=
  ∑ t ∈ range r, ∑ t' ∈ range r', bcoeff j t * bcoeff j' t' * mom2 n m (j + t) (j' + t')

/-- The sandwich in the signed coefficients `bcoeff`. -/
theorem sandwich_eq (j r l : ℕ) :
    sandwich j r l = ∑ t ∈ range r, bcoeff j t * (l.choose (j + t) : ℚ) := rfl

/-- Normalizing a falling-factorial count by `m^n` and `F`. -/
private theorem descFactorial_mul_pow_div (n m A : ℕ) (F : ℚ) (hm : m ≠ 0) (hF : F ≠ 0) :
    (n.descFactorial A : ℚ) * (m : ℚ) ^ (n - A) / F =
      (m : ℚ) ^ n * (n.descFactorial A / (F * (m : ℚ) ^ A)) := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  rcases le_or_gt A n with h | h
  · rw [← pow_sub_mul_pow (m : ℚ) h]
    field_simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]
    simp

section Moments

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- A product over an exponent vector supported at `i` is its factor at `i`. -/
private theorem prod_ite_single {M : Type*} [CommMonoid M] (g : β → ℕ → M)
    (hg : ∀ k, g k 0 = 1) (i : β) (a : ℕ) :
    ∏ k, g k (if k = i then a else 0) = g i a :=
  (Fintype.prod_eq_single i fun k hk => by rw [ite_eq_right hk, hg]).trans (by simp)

/-- A product over an exponent vector supported at `i ≠ j` is the product of its two factors.
-/
private theorem prod_ite_pair {M : Type*} [CommMonoid M] (g : β → ℕ → M)
    (hg : ∀ k, g k 0 = 1) {i j : β} (hij : i ≠ j) (a b : ℕ) :
    ∏ k, g k (if k = i then a else if k = j then b else 0) = g i a * g j b := by
  rw [Fintype.prod_eq_mul i j hij fun k hk => by rw [ite_eq_right hk.1, ite_eq_right hk.2, hg]]
  simp [Ne.symm hij]

/-- The single-load factorial moment: `∑_f C(L_i, a) = m^n · mom1 n m a`. -/
theorem sum_choose_loads (i : β) (a : ℕ) :
    ∑ f : α → β, ((loads f i).choose a : ℚ) =
      (Fintype.card β : ℚ) ^ Fintype.card α * mom1 (Fintype.card α) (Fintype.card β) a := by
  have h := sum_prod_choose_loads (α := α) fun k => if k = i then a else 0
  rw [Fintype.sum_ite_eq'] at h
  have hprod : ∀ f : α → β, ∏ x, ((loads f x).choose (if x = i then a else 0) : ℚ) =
      (loads f i).choose a :=
    fun f => prod_ite_single (fun x c => ((loads f x).choose c : ℚ)) (fun _ => by simp) i a
  simp only [hprod, prod_ite_single (fun _ c => (c.factorial : ℚ)) (fun _ => by simp)] at h
  rw [h, descFactorial_mul_pow_div _ _ _ _ (have : Nonempty β := ⟨i⟩; Fintype.card_ne_zero)
    (by positivity), mom1]

/-- The paired factorial moment: `∑_f C(L_i, a) C(L_k, b) = m^n · mom2 n m a b` for `i ≠ k`. -/
theorem sum_choose_loads_mul {i k : β} (hik : i ≠ k) (a b : ℕ) :
    ∑ f : α → β, ((loads f i).choose a : ℚ) * ((loads f k).choose b : ℚ) =
      (Fintype.card β : ℚ) ^ Fintype.card α * mom2 (Fintype.card α) (Fintype.card β) a b := by
  have h := sum_prod_choose_loads (α := α) fun x => if x = i then a else if x = k then b else 0
  have hsum : ∑ x : β, (if x = i then a else if x = k then b else 0) = a + b := by
    rw [Fintype.sum_eq_add i k hik fun x hx => by rw [ite_eq_right hx.1, ite_eq_right hx.2]]
    simp [Ne.symm hik]
  rw [hsum] at h
  have hprod : ∀ f : α → β,
      ∏ x, ((loads f x).choose (if x = i then a else if x = k then b else 0) : ℚ) =
        (loads f i).choose a * (loads f k).choose b :=
    fun f => prod_ite_pair (fun x c => ((loads f x).choose c : ℚ)) (fun _ => by simp) hik a b
  simp only [hprod, prod_ite_pair (fun _ c => (c.factorial : ℚ)) (fun _ => by simp) hik] at h
  rw [h, descFactorial_mul_pow_div _ _ _ _ (have : Nonempty β := ⟨i⟩; Fintype.card_ne_zero)
    (by positivity), mom2]

/-- The mean of a Bonferroni truncation of one load: `∑_f sandwich j r L_i = m^n · sand1`. -/
theorem sum_sandwich (i : β) (j r : ℕ) :
    ∑ f : α → β, sandwich j r (loads f i) =
      (Fintype.card β : ℚ) ^ Fintype.card α * sand1 (Fintype.card α) (Fintype.card β) j r := by
  simp_rw [sandwich_eq, sand1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, sum_choose_loads]
  ring

/-- The mixed mean of Bonferroni truncations of two distinct loads:
`∑_f sandwich j r L_i · sandwich j' r' L_k = m^n · sand2`. -/
theorem sum_sandwich_mul {i k : β} (hik : i ≠ k) (j r j' r' : ℕ) :
    ∑ f : α → β, sandwich j r (loads f i) * sandwich j' r' (loads f k) =
      (Fintype.card β : ℚ) ^ Fintype.card α *
        sand2 (Fintype.card α) (Fintype.card β) j r j' r' := by
  simp_rw [sandwich_eq, sand2, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t' _ => ?_
  have : ∀ f : α → β, bcoeff j t * ((loads f i).choose (j + t) : ℚ) *
      (bcoeff j' t' * ((loads f k).choose (j' + t') : ℚ)) =
      bcoeff j t * bcoeff j' t' *
        (((loads f i).choose (j + t) : ℚ) * ((loads f k).choose (j' + t') : ℚ)) :=
    fun f => by ring
  simp_rw [this]
  rw [← mul_sum, sum_choose_loads_mul hik]
  ring

end Moments


/-! ## The clipped coverage -/

/-- The coverage weight `w(j) = j^16 / 2^44` of an instance with load `j`. -/
def weight (j : ℕ) : ℚ := (j : ℚ) ^ 16 / 2 ^ 44

/-- The coverage weight is nonnegative. -/
theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  unfold weight
  positivity

/-- The coverage weight is monotone in the load. -/
theorem weight_le_succ (j : ℕ) : weight j ≤ weight (j + 1) := by
  unfold weight
  gcongr
  linarith

/-- The square of the coverage weight is monotone in the load. -/
theorem weight_sq_le_succ (j : ℕ) : weight j ^ 2 ≤ weight (j + 1) ^ 2 :=
  pow_le_pow_left₀ (weight_nonneg j) (weight_le_succ j) 2

/-- A function vanishing at `0`, evaluated at `min(l, d)`, telescopes into indicators of
`j + 1 ≤ l`. -/
theorem eval_min_eq_sum (φ : ℕ → ℚ) (h0 : φ 0 = 0) (l : ℕ) : ∀ d,
    φ (min l d) = ∑ j ∈ range d, (φ (j + 1) - φ j) * (if j + 1 ≤ l then 1 else 0)
  | 0 => by simp [h0]
  | d + 1 => by
      rw [sum_range_succ, ← eval_min_eq_sum φ h0 l d]
      by_cases h : d + 1 ≤ l
      · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega)]
        ring
      · rw [ite_eq_right h, min_eq_left (by omega), min_eq_left (by omega)]
        ring

/-- The clipped weight is at most its upper Bonferroni expansion. -/
theorem weight_min_le (l d : ℕ) :
    weight (min l d) ≤ ∑ j ∈ range d, (weight (j + 1) - weight j) * sandwich (j + 1) 7 l := by
  rw [eval_min_eq_sum weight (by simp [weight]) l d]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (bonferroni_upper (j + 1) 7 l (by omega) (by decide)) (sub_nonneg.2 (weight_le_succ j))

/-- The clipped weight is at least its lower Bonferroni expansion. -/
theorem le_weight_min (l d : ℕ) :
    ∑ j ∈ range d, (weight (j + 1) - weight j) * sandwich (j + 1) 8 l ≤ weight (min l d) := by
  rw [eval_min_eq_sum weight (by simp [weight]) l d]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (bonferroni_lower (j + 1) 8 l (by omega) (by decide)) (sub_nonneg.2 (weight_le_succ j))

/-- The squared clipped weight is at most its upper Bonferroni expansion. -/
theorem weight_min_sq_le (l d : ℕ) :
    weight (min l d) ^ 2 ≤
      ∑ j ∈ range d, (weight (j + 1) ^ 2 - weight j ^ 2) * sandwich (j + 1) 7 l := by
  rw [eval_min_eq_sum (fun j => weight j ^ 2) (by simp [weight]) l d]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (bonferroni_upper (j + 1) 7 l (by omega) (by decide)) (sub_nonneg.2 (weight_sq_le_succ j))

/-- The product of two clipped weights is at most the product of their upper expansions. -/
theorem weight_min_mul_le (l l' d : ℕ) :
    weight (min l d) * weight (min l' d) ≤
      ∑ a ∈ range d, ∑ b ∈ range d, (weight (a + 1) - weight a) * (weight (b + 1) - weight b) *
        (sandwich (a + 1) 7 l * sandwich (b + 1) 7 l') := by
  rw [eval_min_eq_sum weight (by simp [weight]) l d, eval_min_eq_sum weight (by simp [weight]) l' d,
    sum_mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  have ha := bonferroni_upper (a + 1) 7 l (by omega) (by decide)
  have hb := bonferroni_upper (b + 1) 7 l' (by omega) (by decide)
  have ha₀ : (0 : ℚ) ≤ if a + 1 ≤ l then 1 else 0 := by split_ifs <;> norm_num
  have hb₀ : (0 : ℚ) ≤ if b + 1 ≤ l' then 1 else 0 := by split_ifs <;> norm_num
  have hda := sub_nonneg.2 (weight_le_succ a)
  have hdb := sub_nonneg.2 (weight_le_succ b)
  calc (weight (a + 1) - weight a) * (if a + 1 ≤ l then 1 else 0) *
        ((weight (b + 1) - weight b) * (if b + 1 ≤ l' then 1 else 0))
      = (weight (a + 1) - weight a) * (weight (b + 1) - weight b) *
          ((if a + 1 ≤ l then 1 else 0) * (if b + 1 ≤ l' then 1 else 0)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul ha hb hb₀ (ha₀.trans ha)) (mul_nonneg hda hdb)

/-- The upper bound `m ∑_{j<d} (w(j+1) - w(j)) E[sandwich (j+1) 7 L]` on the mean clipped
coverage. -/
def clipMeanUp (n m d : ℕ) : ℚ :=
  m * ∑ j ∈ range d, (weight (j + 1) - weight j) * sand1 n m (j + 1) 7

/-- The lower bound `m ∑_{j<d} (w(j+1) - w(j)) E[sandwich (j+1) 8 L]` on the mean clipped
coverage. -/
def clipMeanLo (n m d : ℕ) : ℚ :=
  m * ∑ j ∈ range d, (weight (j + 1) - weight j) * sand1 n m (j + 1) 8

/-- The upper bound on the second moment of the clipped coverage: the diagonal terms
`m ∑_j (w(j+1)² - w(j)²) E[sandwich (j+1) 7 L]` plus the `m (m - 1)` ordered pairs of distinct
instances. -/
def clipSecondUp (n m d : ℕ) : ℚ :=
  m * ∑ j ∈ range d, (weight (j + 1) ^ 2 - weight j ^ 2) * sand1 n m (j + 1) 7 +
    m * (m - 1) * ∑ a ∈ range d, ∑ b ∈ range d,
      (weight (a + 1) - weight a) * (weight (b + 1) - weight b) * sand2 n m (a + 1) 7 (b + 1) 7

/-- The upper bound `clipSecondUp - clipMeanLo²` on the variance of the clipped coverage. -/
def clipVarUp (n m d : ℕ) : ℚ := clipSecondUp n m d - clipMeanLo n m d ^ 2

section Clip

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The clipped coverage `Y = ∑_i w(min(L_i, d))` of a ledger. -/
def clipLoad (d : ℕ) (f : α → β) : ℚ := ∑ i, weight (min (loads f i) d)

local notation "N" => (Fintype.card β : ℚ) ^ Fintype.card α

/-- Summing a combination of sandwiches of one load over all ledgers. -/
private theorem sum_sandwich_comb (i : β) (d r : ℕ) (c : ℕ → ℚ) :
    ∑ f : α → β, ∑ j ∈ range d, c j * sandwich (j + 1) r (loads f i) =
      N * ∑ j ∈ range d, c j * sand1 (Fintype.card α) (Fintype.card β) (j + 1) r := by
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun j _ => by rw [← mul_sum, sum_sandwich]; ring

/-- Summing a combination of products of sandwiches of two distinct loads over all ledgers. -/
private theorem sum_sandwich_mul_comb {i k : β} (hik : i ≠ k) (d : ℕ) (c : ℕ → ℕ → ℚ) :
    ∑ f : α → β, ∑ a ∈ range d, ∑ b ∈ range d,
        c a b * (sandwich (a + 1) 7 (loads f i) * sandwich (b + 1) 7 (loads f k)) =
      N * ∑ a ∈ range d, ∑ b ∈ range d,
        c a b * sand2 (Fintype.card α) (Fintype.card β) (a + 1) 7 (b + 1) 7 := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun b _ => by rw [← mul_sum, sum_sandwich_mul hik]; ring

/-- The mean clipped coverage is at most `clipMeanUp`. -/
theorem sum_clipLoad_le (d : ℕ) :
    ∑ f : α → β, clipLoad d f ≤ N * clipMeanUp (Fintype.card α) (Fintype.card β) d := by
  calc ∑ f : α → β, clipLoad d f
      ≤ ∑ f : α → β, ∑ i, ∑ j ∈ range d,
          (weight (j + 1) - weight j) * sandwich (j + 1) 7 (loads f i) :=
        sum_le_sum fun f _ => sum_le_sum fun i _ => weight_min_le _ d
    _ = N * clipMeanUp (Fintype.card α) (Fintype.card β) d := by
        rw [sum_comm, sum_congr rfl fun i _ => sum_sandwich_comb i d 7 _, sum_const, card_univ,
          nsmul_eq_mul, clipMeanUp]
        ring

/-- The mean clipped coverage is at least `clipMeanLo`. -/
theorem le_sum_clipLoad (d : ℕ) :
    N * clipMeanLo (Fintype.card α) (Fintype.card β) d ≤ ∑ f : α → β, clipLoad d f := by
  calc N * clipMeanLo (Fintype.card α) (Fintype.card β) d
      = ∑ f : α → β, ∑ i, ∑ j ∈ range d,
          (weight (j + 1) - weight j) * sandwich (j + 1) 8 (loads f i) := by
        rw [sum_comm, sum_congr rfl fun i _ => sum_sandwich_comb i d 8 _, sum_const, card_univ,
          nsmul_eq_mul, clipMeanLo]
        ring
    _ ≤ ∑ f : α → β, clipLoad d f :=
        sum_le_sum fun f _ => sum_le_sum fun i _ => le_weight_min _ d

/-- The second moment of the clipped coverage is at most `clipSecondUp`. -/
theorem sum_clipLoad_sq_le (d : ℕ) :
    ∑ f : α → β, clipLoad d f ^ 2 ≤ N * clipSecondUp (Fintype.card α) (Fintype.card β) d := by
  have hsplit : ∀ f : α → β, clipLoad d f ^ 2 =
      ∑ i, (weight (min (loads f i) d) ^ 2 +
        ∑ k ∈ univ.erase i, weight (min (loads f i) d) * weight (min (loads f k) d)) := by
    intro f
    rw [clipLoad, sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sq]
    exact (add_sum_erase univ (fun k => weight (min (loads f i) d) * weight (min (loads f k) d))
      (mem_univ i)).symm
  simp_rw [hsplit]
  calc ∑ f : α → β, ∑ i, (weight (min (loads f i) d) ^ 2 +
          ∑ k ∈ univ.erase i, weight (min (loads f i) d) * weight (min (loads f k) d))
      ≤ ∑ f : α → β, ∑ i, (∑ j ∈ range d,
            (weight (j + 1) ^ 2 - weight j ^ 2) * sandwich (j + 1) 7 (loads f i) +
          ∑ k ∈ univ.erase i, ∑ a ∈ range d, ∑ b ∈ range d,
            (weight (a + 1) - weight a) * (weight (b + 1) - weight b) *
              (sandwich (a + 1) 7 (loads f i) * sandwich (b + 1) 7 (loads f k))) :=
        sum_le_sum fun f _ => sum_le_sum fun i _ => add_le_add (weight_min_sq_le _ d)
          (sum_le_sum fun k _ => weight_min_mul_le _ _ d)
    _ = ∑ i : β, (∑ f : α → β, ∑ j ∈ range d,
            (weight (j + 1) ^ 2 - weight j ^ 2) * sandwich (j + 1) 7 (loads f i) +
          ∑ k ∈ univ.erase i, ∑ f : α → β, ∑ a ∈ range d, ∑ b ∈ range d,
            (weight (a + 1) - weight a) * (weight (b + 1) - weight b) *
              (sandwich (a + 1) 7 (loads f i) * sandwich (b + 1) 7 (loads f k))) := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_add_distrib]
        exact congrArg _ sum_comm
    _ = N * clipSecondUp (Fintype.card α) (Fintype.card β) d := by
        rw [sum_congr rfl fun i _ => by
          rw [sum_sandwich_comb i d 7 (fun j => weight (j + 1) ^ 2 - weight j ^ 2),
            sum_congr rfl fun k hk => sum_sandwich_mul_comb (Ne.symm (ne_of_mem_erase hk)) d
              (fun a b => (weight (a + 1) - weight a) * (weight (b + 1) - weight b)),
            sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
            Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩), Nat.cast_one]]
        rw [sum_const, card_univ, nsmul_eq_mul, clipSecondUp]
        ring

/-- The average positive part of `Y - κ` for the clipped coverage `Y`, bounded through its first
two moments: `2 ∑_f (Y - κ)₊ ≤ m^n (μ + r)` with `μ = clipMeanUp - κ`, for every `r ≥ 0` with
`μ² + clipVarUp ≤ r²`, provided the lower mean bound is nonnegative. -/
theorem two_mul_sum_posPart_clipLoad_sub_le (d : ℕ) (κ r : ℚ)
    (hlo : 0 ≤ clipMeanLo (Fintype.card α) (Fintype.card β) d) (hr : 0 ≤ r)
    (hrv : (clipMeanUp (Fintype.card α) (Fintype.card β) d - κ) ^ 2 +
      clipVarUp (Fintype.card α) (Fintype.card β) d ≤ r ^ 2) :
    2 * ∑ f : α → β, max 0 (clipLoad d f - κ) ≤
      N * (clipMeanUp (Fintype.card α) (Fintype.card β) d - κ + r) := by
  have hcard : ((univ : Finset (α → β)).card : ℚ) = N := by
    rw [card_univ, Fintype.card_fun]
    push_cast
    rfl
  have hup := sum_clipLoad_le (α := α) (β := β) d
  have hlow := le_sum_clipLoad (α := α) (β := β) d
  have hsq := sum_clipLoad_sq_le (α := α) (β := β) d
  have hN : 0 ≤ N := by positivity
  have h := two_mul_sum_posPart_le univ (fun f : α → β => clipLoad d f - κ)
    (clipMeanUp (Fintype.card α) (Fintype.card β) d - κ)
    (clipVarUp (Fintype.card α) (Fintype.card β) d) r ?_ ?_ hr hrv
  · rwa [hcard] at h
  · rw [hcard, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← card_univ, hcard]
    nlinarith
  · rw [hcard]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
      card_univ, nsmul_eq_mul]
    rw [← card_univ (α := α → β), hcard]
    set S := ∑ f : α → β, clipLoad d f
    have hS : N * clipMeanLo (Fintype.card α) (Fintype.card β) d ≤ S := hlow
    have hS2 : (N * clipMeanLo (Fintype.card α) (Fintype.card β) d) ^ 2 ≤ S ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hN hlo) hS 2
    unfold clipVarUp
    nlinarith [mul_le_mul_of_nonneg_left hsq hN]

/-- The certified variance bound is nonnegative whenever the lower mean bound is: over the uniform
ledgers `Fin n → Fin m`, `(m^n · clipMeanLo)² ≤ (∑ Y)² ≤ m^n ∑ Y² ≤ (m^n)² · clipSecondUp`. -/
theorem clipVarUp_nonneg {n m d : ℕ} (hlo : 0 ≤ clipMeanLo n m d) : 0 ≤ clipVarUp n m d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [clipVarUp, clipSecondUp, clipMeanLo]
  have hsq := sum_clipLoad_sq_le (α := Fin n) (β := Fin m) d
  have hlow := le_sum_clipLoad (α := Fin n) (β := Fin m) d
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n → Fin m)))
    (f := clipLoad d)
  rw [card_univ, Fintype.card_fun] at hcs
  simp only [Fintype.card_fin, Nat.cast_pow] at hsq hlow hcs
  have hN : (0 : ℚ) < (m : ℚ) ^ n := by positivity
  have h₁ : ((m : ℚ) ^ n * clipMeanLo n m d) ^ 2 ≤ (∑ f : Fin n → Fin m, clipLoad d f) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hN.le hlo) hlow 2
  have h₂ : ((m : ℚ) ^ n) ^ 2 * clipMeanLo n m d ^ 2 ≤
      ((m : ℚ) ^ n) ^ 2 * clipSecondUp n m d := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hN.le]
  rw [clipVarUp, sub_nonneg]
  exact le_of_mul_le_mul_left h₂ (by positivity)

/-- The positive-part witness of `two_mul_sum_posPart_clipLoad_sub_le` is nonnegative: from
`μ² + clipVarUp ≤ r²` with `r ≥ 0` and a nonnegative lower mean bound, `-r ≤ μ` for
`μ = clipMeanUp - κ`. -/
theorem clipMeanUp_sub_add_nonneg {n m d : ℕ} {κ r : ℚ} (hlo : 0 ≤ clipMeanLo n m d)
    (hr : 0 ≤ r) (hrv : (clipMeanUp n m d - κ) ^ 2 + clipVarUp n m d ≤ r ^ 2) :
    0 ≤ clipMeanUp n m d - κ + r := by
  have hv := clipVarUp_nonneg hlo
  have hμ := (abs_le_of_sq_le_sq' (a := clipMeanUp n m d - κ) (by linarith) hr).1
  linarith

end Clip

end leanSphincs.QuantumProof.Certificate
