/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bound
public import Proof.Quantum.Game

/-!
# Numerics of the QROM forgery bound

The two key profiles keep the forgery bound of `Proof/Quantum/Bound.lean` below one half at
`k = 5` comparison-block doublings and `⌊1.278·2⁷⁰⌋ = 1508796091276851645775` direct hash calls
(`bound_standard_lt_half`, `bound_automated_lt_half`). The lower rungs `⌊1.26·2⁷⁰⌋`,
`⌊1.27·2⁷⁰⌋` and `⌊1.275·2⁷⁰⌋` hold as well (`bound_lt_half_at`).

The two square roots of `bound` are bracketed by rationals: a `HalfCertificate` names a rational
upper bound for each and states, in exact rational arithmetic, that the brackets are valid and
that the bracketed bound is below one half (`bound_lt_half_of_halfCertificate`). The certificates
are checked by kernel evaluation: `curved` is evaluated exactly, so the five angle doublings
carry no rounding at all. One pair of brackets, `√(scan) ≤ 10⁻⁶` and `√(inner) ≤ 0.7067`, serves
every profile and every rung.

The file also records the facts about the game that the assembly combines with the hop chain:
the overflow constant of the standard profile dominates `340000·(255/256)^8192`
(`overflow_standard`), query budgets are monotone (`QuantumGame.Program.Within.mono`), and the
advantage is a probability (`QuantumGame.advantage_le_one`).
-/

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumBound

/-! ## Rational certificates -/

/-- A rational certificate that `bound P k q < 1/2`. The rational `s` bounds the scan root
`√(2·slots·q·width/D)` from above, `r` bounds the outer root from above once the scan root is
replaced by `s`, and the bracketed bound `(r + 2q/2^128)²` is below one half. Every clause is a
statement about rationals, decidable by evaluation. -/
abbrev HalfCertificate (P : Profile) (k q : ℕ) (s r : ℚ) : Prop :=
  0 ≤ s ∧ 2 * P.slots * q * P.width / digestSpace ≤ s ^ 2 ∧ 0 ≤ r ∧
    P.tau + (1 - P.tau) * curved k (q + verifyCalls) P.coeff + s + P.overflow ≤ r ^ 2 ∧
    (r + 2 * q / 2 ^ 128) ^ 2 < 1 / 2

/-- Rational brackets of the two square roots bound `bound` by the bracketed square. -/
theorem bound_le_of_sqrt_le (P : Profile) (k q : ℕ) {s r : ℚ} (hs : 0 ≤ s)
    (hscan : 2 * P.slots * q * P.width / digestSpace ≤ s ^ 2) (hr : 0 ≤ r)
    (hinner : P.tau + (1 - P.tau) * curved k (q + verifyCalls) P.coeff + s + P.overflow ≤ r ^ 2) :
    bound P k q ≤ ((r + 2 * q / 2 ^ 128 : ℚ) : ℝ) ^ 2 := by
  have hscan' : Real.sqrt (2 * P.slots * q * P.width / digestSpace) ≤ s := by
    rw [Real.sqrt_le_left (by exact_mod_cast hs)]
    have h := (Rat.cast_le (K := ℝ)).2 hscan
    push_cast at h ⊢
    exact h
  have hinner' : Real.sqrt ((P.tau : ℝ) + (1 - P.tau) * curved k (q + verifyCalls) P.coeff
      + Real.sqrt (2 * P.slots * q * P.width / digestSpace) + P.overflow) ≤ r := by
    rw [Real.sqrt_le_left (by exact_mod_cast hr)]
    calc (P.tau : ℝ) + (1 - P.tau) * curved k (q + verifyCalls) P.coeff
          + Real.sqrt (2 * P.slots * q * P.width / digestSpace) + P.overflow
        ≤ (P.tau : ℝ) + (1 - P.tau) * curved k (q + verifyCalls) P.coeff + s + P.overflow := by
          gcongr
      _ ≤ (r : ℝ) ^ 2 := by
          have h := (Rat.cast_le (K := ℝ)).2 hinner
          push_cast at h
          exact h
  rw [bound_eq]
  push_cast at hinner' ⊢
  gcongr

/-- A rational certificate proves the bound below one half. -/
theorem bound_lt_half_of_halfCertificate {P : Profile} {k q : ℕ} {s r : ℚ}
    (h : HalfCertificate P k q s r) : bound P k q < 1 / 2 := by
  obtain ⟨hs, hscan, hr, hinner, hhalf⟩ := h
  refine (bound_le_of_sqrt_le P k q hs hscan hr hinner).trans_lt ?_
  have h := (Rat.cast_lt (K := ℝ)).2 hhalf
  push_cast at h ⊢
  exact h

/-! ## The two profiles below one half -/

/-- The standard profile keeps the bound below one half at `⌊1.278·2⁷⁰⌋` direct hash calls and
`2^5` comparison blocks: `bound ≤ (0.7067 + 2q/2^128)² < 1/2`; the bound itself is `0.4993902…`. -/
theorem bound_standard_lt_half : bound standard 5 1508796091276851645775 < 1 / 2 :=
  bound_lt_half_of_halfCertificate (s := 1 / 10 ^ 6) (r := 7067 / 10 ^ 4) (by decide +kernel)

/-- The automated profile keeps the bound below one half at `⌊1.278·2⁷⁰⌋` direct hash calls and
`2^5` comparison blocks: `bound ≤ (0.7067 + 2q/2^128)² < 1/2`; the bound itself is `0.4986588…`. -/
theorem bound_automated_lt_half : bound automated 5 1508796091276851645775 < 1 / 2 :=
  bound_lt_half_of_halfCertificate (s := 1 / 10 ^ 6) (r := 7067 / 10 ^ 4) (by decide +kernel)

/-- The cap of `bound_standard_lt_half` and `bound_automated_lt_half` is the rung
`⌊1.278·2⁷⁰⌋` of `bound_lt_half_at`. -/
theorem cap_eq_rung_1278 : 1508796091276851645775 = 1278 * 2 ^ 70 / 1000 := by decide

/-- Both profiles stay below one half at every rung `⌊(m/1000)·2⁷⁰⌋` of the cap ladder,
`m ∈ {1260, 1270, 1275, 1278}`, with `2^5` comparison blocks. -/
theorem bound_lt_half_at (P : Profile) (hP : P = standard ∨ P = automated) (m : ℕ)
    (hm : m = 1260 ∨ m = 1270 ∨ m = 1275 ∨ m = 1278) : bound P 5 (m * 2 ^ 70 / 1000) < 1 / 2 := by
  rcases hP with rfl | rfl <;> rcases hm with rfl | rfl | rfl | rfl <;>
    exact bound_lt_half_of_halfCertificate (s := 1 / 10 ^ 6) (r := 7067 / 10 ^ 4)
      (by decide +kernel)

/-! ## Profile constants -/

/-- The overflow constant of the standard profile dominates `340000·(255/256)^8192`, the expected
number of the `340000` slots whose `8192` fresh digests all miss the kept indices (`2^20` of the
`2^28` indices, so each digest misses with probability `255/256`). The comparison reduces to
`(255/256)^256 < 3/8`. -/
theorem overflow_standard : (340000 : ℝ) * (255 / 256) ^ 8192 ≤ (standard.overflow : ℝ) := by
  have h : (255 / 256 : ℚ) ^ 8192 ≤ (3 / 8) ^ 32 := by
    rw [show 8192 = 256 * 32 by rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 32
  have h' := (Rat.cast_le (K := ℝ)).2
    (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℚ) ≤ 340000))
  push_cast at h'
  simpa [standard] using h'

/-- The bad-tape constant of either profile is a probability. -/
theorem tau_mem_Icc {P : Profile} (hP : P = standard ∨ P = automated) :
    P.tau ∈ Set.Icc 0 1 := by
  rcases hP with rfl | rfl <;> norm_num [standard, automated]

/-- The overflow constant of either profile is nonnegative. -/
theorem overflow_nonneg {P : Profile} (hP : P = standard ∨ P = automated) : 0 ≤ P.overflow := by
  rcases hP with rfl | rfl <;> norm_num [standard, automated]

/-- The per-rank coefficient of either profile is nonnegative. -/
theorem coeff_nonneg {P : Profile} (hP : P = standard ∨ P = automated) : 0 ≤ P.coeff := by
  rcases hP with rfl | rfl <;> norm_num [standard, automated]

/-! ## Assembly arithmetic -/

/-- The secret-disconnection step and the final square: if `√p ≤ √d + t` and `d ≤ x`, then
`p ≤ (√x + t)²`. With `x` the inner sum of `bound` and `t = 2q/2^128`, this turns the hop chain
into `bound`. -/
theorem le_ofReal_sq_sqrt_add {p d : ℝ≥0∞} {x t : ℝ} (ht : 0 ≤ t)
    (hp : p ^ (2⁻¹ : ℝ) ≤ d ^ (2⁻¹ : ℝ) + ENNReal.ofReal t) (hd : d ≤ ENNReal.ofReal x) :
    p ≤ ENNReal.ofReal ((Real.sqrt x + t) ^ 2) := by
  have hsqrt : d ^ (2⁻¹ : ℝ) ≤ ENNReal.ofReal (Real.sqrt x) := by
    refine (ENNReal.rpow_le_rpow hd (by norm_num)).trans_eq ?_
    rcases le_total 0 x with hx | hx
    · rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow, one_div]
    · rw [ENNReal.ofReal_of_nonpos hx, Real.sqrt_eq_zero_of_nonpos hx, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos (by norm_num)]
  have hroot : p ^ (2⁻¹ : ℝ) ≤ ENNReal.ofReal (Real.sqrt x + t) := by
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg x) ht]
    exact hp.trans (by gcongr)
  calc p = (p ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ ≤ ENNReal.ofReal (Real.sqrt x + t) ^ 2 := by gcongr
    _ = ENNReal.ofReal ((Real.sqrt x + t) ^ 2) :=
        (ENNReal.ofReal_pow (by positivity) 2).symm

end leanSphincs.QuantumBound

namespace leanSphincs.QuantumGame

open OracleComp OracleSpec

variable {params : Params}

/-! ## Query budgets -/

/-- Raising both budgets preserves `Within`. -/
theorem Program.Within.mono_of_le {B : ℕ} {E : Type} [Fintype E] {p : Program B E}
    {q q' s s' : ℕ} (h : p.Within q s) (hq : q ≤ q') (hs : s ≤ s') : p.Within q' s' := by
  induction p generalizing q q' s s' with
  | finish => trivial
  | block calls fits next ih =>
    obtain ⟨q₀, hq₀, s₀, hs₀, hcalls, hsign, hnext⟩ := h
    exact ⟨q₀, hq₀.trans hq, s₀, hs₀.trans hs, hcalls, hsign, fun i =>
      ih i (hnext i) (Nat.sub_le_sub_right hq q₀) (Nat.sub_le_sub_right hs s₀)⟩
  | hash next ih =>
    exact ⟨h.1.trans_le hq, ih h.2 (Nat.sub_le_sub_right hq 1) hs⟩
  | act op next ih =>
    exact fun i => ih i (h i) hq hs

/-- Raising the hash-call budget preserves `Within`. -/
theorem Program.Within.mono {B : ℕ} {E : Type} [Fintype E] {p : Program B E}
    {q q' s : ℕ} (h : p.Within q s) (hq : q ≤ q') : p.Within q' s :=
  h.mono_of_le hq le_rfl

/-! ## The advantage is a probability -/

/-- A classical phase averages its continuation, so it stays below any bound on the
continuation. -/
theorem observe_le {α : Type} {c : Cache} {p : OracleComp HashWorld α}
    {f : α → Cache → ℝ≥0∞} {M : ℝ≥0∞} (hf : ∀ z d, f z d ≤ M) : observe c p f ≤ M :=
  calc observe c p f
      ≤ ∑' z, Pr{let y ← (simulateQ impl p).run c}[y = z] * M :=
        tsum_le_tsum fun z => by gcongr; exact hf z.1 z.2
    _ = (∑' z, Pr{let y ← (simulateQ impl p).run c}[y = z]) * M := ENNReal.tsum_mul_right
    _ ≤ M := mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

/-- A program evaluated with an event bounded by one is at most the trace of its substate. -/
theorem Program.eval_le_trace {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (pk : PublicKey) (sk : Seeded.SecretKey)
    {event : SignedMessage → QueryLog SigningSpec → Bool → ℝ≥0∞}
    (hevent : ∀ g log v, event g log v ≤ 1) (p : Program B E) (c : Cache)
    (log : QueryLog SigningSpec) (ρ : Quantum.SubState (Workspace B E)) :
    p.eval pk sk event c log ρ ≤ ENNReal.ofReal ρ.matrix.trace.re := by
  induction p generalizing c log ρ with
  | finish g =>
    exact observe_le fun v _ => mul_le_of_le_one_right' (hevent g log v)
  | block calls fits next ih =>
    exact observe_le fun z d => ih z.1 d (log ++ z.2) ρ
  | hash next ih =>
    refine observe_le fun H d => (ih d log _).trans (ENNReal.ofReal_le_ofReal ?_)
    exact Quantum.DSubInstrument.trace_re_branch_apply_le _ () ρ.posSemidef
  | act op next ih =>
    calc ∑ i, (next i).eval pk sk event c log (op.post ρ i)
        ≤ ∑ i, ENNReal.ofReal (op.post ρ i).matrix.trace.re :=
          Finset.sum_le_sum fun i _ => ih i c log _
      _ = ENNReal.ofReal (∑ i, (op.post ρ i).matrix.trace.re) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => (op.post ρ i).trace_re_nonneg).symm
      _ ≤ ENNReal.ofReal ρ.matrix.trace.re :=
          ENNReal.ofReal_le_ofReal (op.trace_le Finset.univ _ ρ.posSemidef)

/-- An experiment whose event is bounded by one is at most one. -/
theorem experiment_le_one {B : ℕ} {E : Type} [Fintype E] [DecidableEq E] (adv : Adversary B E)
    {event : SignedMessage → QueryLog SigningSpec → Bool → ℝ≥0∞}
    (hevent : ∀ g log v, event g log v ≤ 1) : experiment adv event ≤ 1 :=
  observe_le fun _ c => (Program.eval_le_trace _ _ hevent _ c [] adv.initial).trans
    (ENNReal.ofReal_le_one.2 adv.initial.trace_re_le_one)

/-- The winning event is an indicator. -/
theorem wins_le_one (g : SignedMessage) (log : QueryLog SigningSpec) (v : Bool) :
    wins g log v ≤ 1 := by
  unfold wins
  split <;> simp

/-- The forgery advantage is a probability. -/
theorem advantage_le_one {B : ℕ} {E : Type} [Fintype E] [DecidableEq E] (a : Adversary B E) :
    advantage a ≤ 1 :=
  experiment_le_one a wins_le_one

end leanSphincs.QuantumGame
