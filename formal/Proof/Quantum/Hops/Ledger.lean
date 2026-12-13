/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Certificate.Profiles
public import Proof.Quantum.Curved
public import Proof.Quantum.Plant.Factor

/-!
# Averaging the structural estimate over signing tapes

A ledger with a load above seven costs one. On all other ledgers,
Jensen's inequality applies to the clamped success curve conditional on
the load bound. The two certificate inequalities use exactly this
conditional denominator.
-/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.QuantumProof.Ledger
open Certificate QuantumBound
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

variable {X : Type} [Fintype X] [Nonempty X]

theorem mean_le (f : X → ℚ) (hf : ∀ x, 0 ≤ f x) (r : ℚ)
    (h : ∑ x, f x ≤ Fintype.card X * r) :
    Matching.mean (uniformOfFintype X) (fun x => ENNReal.ofReal (f x)) ≤ ENNReal.ofReal r := by
  have hn : 0 < (Fintype.card X : ℚ) := by positivity
  have hr := (div_le_iff₀ hn).mpr (h.trans_eq (mul_comm _ _))
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (show ((∑ x, f x : ℚ) : ℝ) / Fintype.card X ≤
    (r : ℝ) by exact_mod_cast hr))
  unfold Matching.mean
  rw [tsum_fintype, ENNReal.ofReal_div_of_pos (by positivity), Rat.cast_sum,
    ENNReal.ofReal_sum_of_nonneg (fun x _ => by exact_mod_cast hf x), ENNReal.ofReal_natCast,
    div_eq_mul_inv, mul_comm, Finset.mul_sum]
  simp only [uniformOfFintype_apply, le_refl]

def envelope (k Q : ℕ) (g : X → Prop) [DecidablePred g] (c : X → ℚ) (x : X) : ℚ :=
  if g x then curved k Q (c x) else 1

theorem average (k Q : ℕ) (g : X → Prop) [DecidablePred g]
    (c : X → ℚ) (hc : ∀ x, 0 ≤ c x) (τ C : ℚ) (ht : τ < 1)
    (bad : ((Finset.univ.filter fun x => ¬g x).card : ℚ) ≤ τ * Fintype.card X)
    (good : ∑ x, (if g x then c x else 0) ≤ (Finset.univ.filter g).card * C) :
    Matching.mean (uniformOfFintype X) (fun x => ENNReal.ofReal (envelope k Q g c x)) ≤
      ENNReal.ofReal ((τ + (1 - τ) * curved k Q C : ℚ) : ℝ) := by
  let a : ℚ := (Finset.univ.filter g).card
  let b : ℚ := (Finset.univ.filter fun x => ¬ g x).card
  let n : ℚ := Fintype.card X
  have hab : a + b = n := by
    unfold a b n
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hn : 0 < n := by unfold n; positivity
  change b ≤ τ * n at bad
  have ha : 0 < a := by linarith [mul_lt_mul_of_pos_right ht hn]
  let w (x : X) : ℚ := if g x then 1 else 0
  have hw : ∑ x, w x = a := by simp [w, a]
  have he : ∑ x, w x * c x ≤ a * C := by simpa [w,ite_mul] using good
  have hz : ∀ x, 0 ≤ w x := by intro x; unfold w; split <;> norm_num
  have hj := curved_jensen k Q w hz (hw.symm ▸ ha) c hc
  rw [hw] at hj
  have hmean := curved_mono k Q
    (div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hz x) (hc x)) ha.le)
    ((div_le_iff₀ ha).mpr (he.trans_eq (mul_comm _ _)))
  apply mean_le
  · intro x
    unfold envelope
    split
    · exact curved_nonneg _ _ _
    · norm_num
  have hsum : ∑ x, envelope k Q g c x = b + ∑ x, w x * curved k Q (c x) := by
    have hb : b = ∑ x, if ¬g x then (1 : ℚ) else 0 := by
      rw [← Finset.sum_filter]; simp [b]
    rw [hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by by_cases h : g x <;> simp [envelope,w,h]
  rw [hsum]
  refine (add_le_add_right (hj.trans (mul_le_mul_of_nonneg_left hmean ha.le)) b).trans ?_
  change _ ≤ n * _
  nlinarith only [congrArg (· * curved k Q C) hab,
    mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr (curved_le_one k Q C))]

abbrev Log (n r : ℕ) := Fin n → Fin (2 ^ r)

def factor (r : ℕ) : ℚ := (1 - 2 ^ r * 7 ^ 16 / 2 ^ 188) ^ 2

def cost {n r : ℕ} (f : Log n r) := max 6 (2 * cover f) / factor r

structure Certified (n r : ℕ) (P : Profile) : Prop where
  tau : P.tau < 1
  pos : 0 < factor r
  bad : ((Finset.univ.filter fun f : Log n r => ¬ Good f).card : ℚ) ≤ P.tau * (2 ^ r : ℚ) ^ n
  good : ∑ f : Log n r, (if Good f then max 6 (2 * cover f) else 0) ≤
    ((Finset.univ.filter fun f : Log n r => Good f).card : ℚ) * (P.coeff * factor r)

theorem standard_cert : Certified 340000 20 standard :=
  ⟨by decide +kernel, by decide +kernel, standard_bad, standard_good⟩

theorem automated_cert : Certified 32610000 28 automated :=
  ⟨by decide +kernel, by decide +kernel, automated_bad, automated_good⟩

theorem certified_average {n r : ℕ} {P : Profile} (h : Certified n r P) (k Q : ℕ) :
    Matching.mean (uniformOfFintype (Log n r)) (fun f =>
      ENNReal.ofReal (envelope k Q Good cost f)) ≤
      ENNReal.ofReal ((P.tau + (1 - P.tau) * curved k Q P.coeff : ℚ) : ℝ) := by
  refine average _ _ _ _ (fun _ => div_nonneg (le_max_of_le_left (by norm_num)) h.pos.le)
    _ _ h.tau ?_ ?_
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat]
    exact h.bad
  · have hg := h.good
    rw [← Finset.sum_filter] at hg ⊢
    rw [← Finset.sum_div, div_le_iff₀ h.pos, mul_assoc]
    exact hg

end leanSphincs.QuantumProof.Ledger
