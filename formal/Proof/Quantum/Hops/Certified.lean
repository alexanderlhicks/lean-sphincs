/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Assembly

/-!
# Concrete profile bounds for the public game

The rank comparison permits any number of block doublings. At twelve
doublings the two profiles admit individual half-success budgets. At the
common refined budget we certify explicit rational success probabilities.
All rounding occurs in the upper brackets of the two square roots.
-/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.QuantumProof
open QuantumGame QuantumBound

abbrev standardCap : ℕ := 1510010794081934257364
abbrev automatedCap : ℕ := 1511416048067782716628

theorem bound_standardCap : bound standard 12 standardCap < 1 / 2 :=
  bound_lt_half_of_halfCertificate (s := 614157509195603593 / 10 ^ 24)
    (r := 707106781186547515300 / 10 ^ 21) (by decide +kernel)

theorem bound_automatedCap : bound automated 12 automatedCap < 1 / 2 :=
  bound_lt_half_of_halfCertificate (s := 66484854710714940 / 10 ^ 24)
    (r := 707106781186547515300 / 10 ^ 21) (by decide +kernel)

theorem numeric {P : Profile} {q k : ℕ} {s r u : ℚ}
    (hc : 0 ≤ s ∧ 2 * P.slots * q * P.width / digestSpace ≤ s ^ 2 ∧ 0 ≤ r ∧
      P.tau + (1 - P.tau) * curved k (q + verifyCalls) P.coeff + s + P.overflow ≤ r ^ 2 ∧
      (r + 2 * q / 2 ^ 128) ^ 2 < u) :
    bound P k q < (u : ℝ) := by
  obtain ⟨hs,hscan,hr,hinner,hu⟩ := hc
  refine (bound_le_of_sqrt_le P k q hs hscan hr hinner).trans_lt ?_
  have h := (Rat.cast_lt (K := ℝ)).mpr hu
  rwa [Rat.cast_pow] at h

variable {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

section
variable [Params] {a : Adversary B E} {P : Profile} {q k : ℕ}

theorem below_half (ha : advantage a ≤ ENNReal.ofReal (bound P k q))
    (hb : bound P k q < 1 / 2) : advantage a < 1 / 2 := by
  have h := ha.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hb)
  rwa [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at h

theorem below_millionths {n : ℕ} (hn : 0 < n)
    (ha : advantage a ≤ ENNReal.ofReal (bound P k q))
    (hb : bound P k q < (((n : ℚ) / 1000000 : ℚ) : ℝ)) :
    advantage a < (n : ℝ≥0∞) / 1000000 := by
  push_cast at hb
  have h := ha.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hb)
  rwa [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat] at h

end

section
attribute [local instance] standardUsersKey

/-- The full bound for each positive query budget and each block schedule. -/
theorem standard_advantage_le (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : 0 < q) (k : ℕ) :
    advantage a ≤ ENNReal.ofReal (bound standard k q) :=
  (security_chain (a := a) (P := standard) KeyShape.standard Ledger.standard_cert rfl cap
    hq (by decide) (by decide) (by rw [digestBits_eq]; decide)
    (by decide) (Overflow.standard_le a)).advantage_le (Or.inl rfl)

theorem standard_success (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ refinedCap) :
    advantage a < 499371 / 1000000 := by
  have h := standard_advantage_le a (fun pk => (cap pk).mono hq) (by decide) 12
  have hb := below_millionths (n := 499371) (by decide) h
    (numeric (s := 614 / 10 ^ 9) (r := 70666166 / 10 ^ 8) (by decide +kernel))
  norm_num at hb ⊢
  exact hb

end

section
attribute [local instance] automatedUsersKey

/-- The full bound for each positive query budget and each block schedule. -/
theorem automated_advantage_le (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : 0 < q) (k : ℕ) :
    advantage a ≤ ENNReal.ofReal (bound automated k q) :=
  (security_chain (a := a) (P := automated) KeyShape.automated Ledger.automated_cert rfl cap
    hq (by decide) (by decide) (by rw [digestBits_eq]; decide)
    (by decide) (Overflow.automated_le a)).advantage_le (Or.inr rfl)

theorem automated_success (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ refinedCap) :
    advantage a < 498640 / 1000000 := by
  have h := automated_advantage_le a (fun pk => (cap pk).mono hq) (by decide) 12
  have hb := below_millionths (n := 498640) (by decide) h
    (numeric (s := 67 / 10 ^ 9) (r := 70614391 / 10 ^ 8) (by decide +kernel))
  norm_num at hb ⊢
  exact hb

end

end leanSphincs.QuantumProof
