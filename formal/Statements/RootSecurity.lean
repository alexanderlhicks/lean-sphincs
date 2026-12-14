/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Statements.AllHistorySecurity
public import Proof.Quantum.Bytes.RequestExchange
public import Proof.Quantum.Bytes.BatchCurve

/-! # Byte security with signing exchange charged in square-root success -/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.ByteQrom
open QuantumProof QuantumBound QuantumProof.AllHistory
variable {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- The structural term x is a probability bound. Both quantum comparisons
contribute to the root of the success probability before the final square. -/
noncomputable def rootBound (P : Profile) (q : ℕ) (x : ℚ) : ℝ≥0∞ :=
  ((ENNReal.ofReal x + ENNReal.ofReal P.overflow) ^ (2⁻¹ : ℝ) +
    ENNReal.ofReal (Real.sqrt (2 * P.slots * q * P.width / 2^144)) +
    ENNReal.ofReal (2 * q / 2^128)) ^ (2 : ℕ)

/-- Only the exchange price uses this reduced count. Coverage and overflow
still use the full tape for the profile. -/
def requested (P : Profile) (b : Budget) : Profile :=
  { P with slots := min b.requests P.slots }

theorem no_exchange (P : Profile) (b : Budget) (h : b.requests = 0) (q : ℕ) (x : ℚ) :
    rootBound (requested P b) q x =
      ((ENNReal.ofReal x + ENNReal.ofReal P.overflow) ^ (2⁻¹ : ℝ) +
        ENNReal.ofReal (2 * q / 2^128)) ^ (2 : ℕ) := by
  simp [rootBound, requested, h]

theorem requested_le (P : Profile) (b : Budget) (q : ℕ) (x : ℚ) :
    rootBound (requested P b) q x ≤ rootBound P q x := by
  unfold rootBound requested
  dsimp only
  gcongr
  exact min_le_right _ _

/-- Combine a root signing comparison, a scan exhaustion bound and a structural estimate. -/
theorem finish [Params] (shape : KeyShape) {a : QuantumGame.Adversary B E}
    {P : Profile} {q s : ℕ} {x : ℚ}
    (he : P_stop a P.width ^ (2⁻¹ : ℝ) ≤ P_exch a P.width ^ (2⁻¹ : ℝ) +
      ENNReal.ofReal (Real.sqrt (2 * P.slots * q * P.width / 2 ^ 144)))
    (cap : ∀ pk, (a.main pk).Within q s)
    (overflow : P_exch a P.width ≤ P_cut a P.width + ENNReal.ofReal P.overflow)
    (cut : P_cut a P.width ≤ ENNReal.ofReal x) :
    QuantumGame.advantage a ≤ rootBound P q x := by
  have hs := sqrt_advantage_le_stop shape a cap P.width
  have hc := overflow.trans (add_le_add cut le_rfl)
  have h := hs.trans (add_le_add (he.trans (add_le_add
    (ENNReal.rpow_le_rpow hc (by norm_num)) le_rfl)) le_rfl)
  refine (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2⁻¹)).mp ?_
  simpa only [rootBound, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using h

/-- Rational upper witnesses for both square roots suffice for a strict numerical cutoff. -/
theorem encloseRoot (P : Profile) (q : ℕ) (x scan root cutoff : ℚ)
    (hx : 0 ≤ x) (ho : 0 ≤ P.overflow) (hs : 0 ≤ scan) (hr : 0 ≤ root)
    (hscan : 2 * (P.slots : ℚ) * q * P.width / 2^144 ≤ scan^2)
    (hroot : x + P.overflow ≤ root^2)
    (h : (root + scan + 2 * q / 2^128)^2 < cutoff) :
    rootBound P q x < ENNReal.ofReal (cutoff : ℝ) := by
  have hx' : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have ho' : 0 ≤ (P.overflow : ℝ) := by exact_mod_cast ho
  have hs' : 0 ≤ (scan : ℝ) := by exact_mod_cast hs
  have hr' : 0 ≤ (root : ℝ) := by exact_mod_cast hr
  have ss : Real.sqrt (2 * P.slots * q * P.width / 2^144) ≤ scan := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hs', ?_⟩
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
      using (Rat.cast_le (K := ℝ)).mpr hscan
  have rr : (x : ℝ) + P.overflow ≤ (root : ℝ)^2 := by exact_mod_cast hroot
  have hl : (ENNReal.ofReal x + ENNReal.ofReal P.overflow) ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal root := by
    rw [← ENNReal.ofReal_add hx' ho', ENNReal.ofReal_rpow_inv_two]
    exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_iff).mpr ⟨hr',rr⟩)
  have hb : rootBound P q x ≤ ENNReal.ofReal (((root : ℝ) + scan + 2 * q / 2^128)^2) := by
    rw [ENNReal.ofReal_pow (by positivity) 2, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add hr' hs']
    exact pow_le_pow_left' (add_le_add (add_le_add hl (ENNReal.ofReal_le_ofReal ss)) le_rfl) 2
  refine hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _)).mpr ?_)
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
    using (Rat.cast_lt (K := ℝ)).mpr h

section
attribute [local instance] standardUsersKey
variable (a : Attacker B E) (b : Budget)

/-- Root comparison with the unrestricted serial ledger. -/
theorem standard_root_serial (k q : ℕ) (hw : b.total ≤ q) :
    advantage .standard a b ≤ rootBound (requested standard b) q
      (curved k (q + verifyCalls) (6135785405 / 10^9)) := by
  rw [Parallel.advantage_clip]
  let b' := Parallel.capped .standard b
  refine (advantage_le .standard a b').trans ?_
  have cap : ∀ pk, ((a.compile (decode .standard) b').main pk).Within q b'.requests :=
    fun pk => ((a.main (Spec.encPublicKey pk)).within (decode .standard) b').mono hw
  exact finish KeyShape.standard
    (RequestExchange.exchange (decode .standard) a b' hw (by rw [digestBits_eq]; dsimp only [requested]; decide)
      (min_le_right _ _)) cap (Overflow.standard_le _)
    (serial_cut KeyShape.standard ⟨by decide, by decide⟩ cap k (by dsimp only [requested]; decide)
      Certificate.standard_serial_mean)

/-- Root comparison with the unrestricted parallel ledger. Zero points incur zero exchange. -/
theorem standard_root_parallel :
    advantage .standard a b ≤ rootBound (requested standard b) b.total
      (Batch.weight (b.rounds + 812) (b.total + 812) * ((8340127982 / 10^9)/2)) := by
  rw [Parallel.advantage_clip]
  let b' := Parallel.capped .standard b
  refine (advantage_le .standard a b').trans ?_
  have cap : ∀ pk, ((a.compile (decode .standard) b').main pk).Within b.total b'.requests :=
    fun pk => (a.main (Spec.encPublicKey pk)).within (decode .standard) b'
  exact finish KeyShape.standard
    (RequestExchange.exchange (decode .standard) a b' le_rfl (by rw [digestBits_eq]; dsimp only [requested]; decide)
      (min_le_right _ _)) cap (Overflow.standard_le _)
    (parallel_cut KeyShape.standard ⟨by decide, by decide⟩ (decode .standard) a b'
      (by dsimp only [requested]; decide) Certificate.standard_parallel_mean
      (fun t ω => Parallel.compare _ _ _ _ (Parallel.fixed _ a b' (min_le_right _ _) t ω)))

/-- The normalized endpoint chord improves the structural term for adaptive widths. -/
theorem standard_chord_parallel :
    advantage .standard a b ≤ rootBound (requested standard b) b.total
      (curved 0 1 (((b.rounds + 812 : ℕ) : ℚ) * ((8340127982 / 10^9) * (b.total + 812 : ℕ)))) := by
  rw [Parallel.advantage_clip]
  let b' := Parallel.capped .standard b
  refine (advantage_le .standard a b').trans ?_
  have cap : ∀ pk, ((a.compile (decode .standard) b').main pk).Within b.total b'.requests :=
    fun pk => (a.main (Spec.encPublicKey pk)).within (decode .standard) b'
  exact finish KeyShape.standard
    (RequestExchange.exchange (decode .standard) a b' le_rfl (by rw [digestBits_eq]; dsimp only [requested]; decide)
      (min_le_right _ _)) cap (Overflow.standard_le _)
    (parallel_curved_cut KeyShape.standard ⟨by decide, by decide⟩ (decode .standard) a b'
      (by dsimp only [requested]; decide) Certificate.standard_parallel_mean
      (fun t ω => Parallel.compare _ _ _ _ (Parallel.fixed _ a b' (min_le_right _ _) t ω)))

/-- Full signing lifetime at 2^80 points in 2^59 adaptive rounds. -/
theorem standard_chord_work80_depth59 (s : ℕ) :
    advantage .standard a ⟨2^80, 2^59, 2^21, s⟩ < ENNReal.ofReal (243664295 / 10^9) := by
  refine (standard_chord_parallel a _).trans_lt ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot standard (2^80)
    (curved 0 1 (((2^59 + 812 : ℕ) : ℚ) * ((8340127982 / 10^9) * (2^80 + 812 : ℕ))))
    (173775908198 / 10^16) (4936062586238238 / 10^16) (243664295 / 10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  change rootBound standard (min (2^80) (2^59 * 2^21))
    (curved 0 1 (((2^59 + 812 : ℕ) : ℚ) * ((8340127982 / 10^9) *
      (min (2^80) (2^59 * 2^21) + 812 : ℕ)))) < _
  rw [show min (2^80 : ℕ) (2^59 * 2^21) = 2^80 by decide]
  push_cast
  exact hc

/-- Full signing lifetime at 2^80 points in 2^60 adaptive rounds. -/
theorem standard_chord_work80_depth60 (s : ℕ) :
    advantage .standard a ⟨2^80, 2^60, 2^20, s⟩ < ENNReal.ofReal (453353933 / 10^9) := by
  refine (standard_chord_parallel a _).trans_lt ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot standard (2^80)
    (curved 0 1 (((2^60 + 812 : ℕ) : ℚ) * ((8340127982 / 10^9) * (2^80 + 812 : ℕ))))
    (173775908198 / 10^16) (6732982485342324 / 10^16) (453353933 / 10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  change rootBound standard (min (2^80) (2^60 * 2^20))
    (curved 0 1 (((2^60 + 812 : ℕ) : ℚ) * ((8340127982 / 10^9) *
      (min (2^80) (2^60 * 2^20) + 812 : ℕ)))) < _
  rw [show min (2^80 : ℕ) (2^60 * 2^20) = 2^80 by decide]
  push_cast
  exact hc

theorem standard_root_64 (h : b.total ≤ 2^64) :
    advantage .standard a b < ENNReal.ofReal (93631000 / 10^12) := by
  refine (standard_root_serial a b 12 _ h).trans_lt ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot standard (2^64) (curved 12 (2^64 + verifyCalls) (6135785405 / 10^9))
    (678812142 / 10^16) (96762433548609 / 10^16) (93631000 / 10^12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  exact hc

theorem standard_root_work80_depth40 (s : ℕ) :
    advantage .standard a ⟨2^80, 2^40, 2^40, s⟩ < ENNReal.ofReal (530065 / 10^12) := by
  refine (standard_root_parallel a _).trans_lt ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot standard (2^80)
    (Batch.weight (2^40 + 812) (2^80 + 812) * ((8340127982 / 10^9)/2))
    (173775908198 / 10^16) (7106774395703 / 10^16) (530065 / 10^12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  have he : (Budget.mk (2^80) (2^40) (2^40) s).total = 2^80 := by unfold Budget.total; norm_num
  rw [he]
  exact hc

end

section
attribute [local instance] automatedUsersKey
variable (a : Attacker B E) (b : Budget)

/-- Root comparison with the unrestricted serial ledger. -/
theorem automated_root_serial (k q : ℕ) (hw : b.total ≤ q) :
    advantage .automated a b ≤ rootBound (requested automated b) q
      (curved k (q + verifyCalls) (6039929382 / 10^9)) := by
  rw [Parallel.advantage_clip]
  let b' := Parallel.capped .automated b
  refine (advantage_le .automated a b').trans ?_
  have cap : ∀ pk, ((a.compile (decode .automated) b').main pk).Within q b'.requests :=
    fun pk => ((a.main (Spec.encPublicKey pk)).within (decode .automated) b').mono hw
  exact finish KeyShape.automated
    (RequestExchange.exchange (decode .automated) a b' hw (by rw [digestBits_eq]; dsimp only [requested]; decide)
      (min_le_right _ _)) cap (Overflow.automated_le _)
    (serial_cut KeyShape.automated ⟨by decide, by decide⟩ cap k (by dsimp only [requested]; decide)
      Certificate.automated_serial_mean)

/-- Root comparison with the unrestricted parallel ledger. Zero points incur zero exchange. -/
theorem automated_root_parallel :
    advantage .automated a b ≤ rootBound (requested automated b) b.total
      (Batch.weight (b.rounds + 812) (b.total + 812) * ((8165926907 / 10^9)/2)) := by
  rw [Parallel.advantage_clip]
  let b' := Parallel.capped .automated b
  refine (advantage_le .automated a b').trans ?_
  have cap : ∀ pk, ((a.compile (decode .automated) b').main pk).Within b.total b'.requests :=
    fun pk => (a.main (Spec.encPublicKey pk)).within (decode .automated) b'
  exact finish KeyShape.automated
    (RequestExchange.exchange (decode .automated) a b' le_rfl (by rw [digestBits_eq]; dsimp only [requested]; decide)
      (min_le_right _ _)) cap (Overflow.automated_le _)
    (parallel_cut KeyShape.automated ⟨by decide, by decide⟩ (decode .automated) a b'
      (by dsimp only [requested]; decide) Certificate.automated_parallel_mean
      (fun t ω => Parallel.compare _ _ _ _ (Parallel.fixed _ a b' (min_le_right _ _) t ω)))

/-- The normalized endpoint chord improves the structural term for adaptive widths. -/
theorem automated_chord_parallel :
    advantage .automated a b ≤ rootBound (requested automated b) b.total
      (curved 0 1 (((b.rounds + 812 : ℕ) : ℚ) * ((8165926907 / 10^9) * (b.total + 812 : ℕ)))) := by
  rw [Parallel.advantage_clip]
  let b' := Parallel.capped .automated b
  refine (advantage_le .automated a b').trans ?_
  have cap : ∀ pk, ((a.compile (decode .automated) b').main pk).Within b.total b'.requests :=
    fun pk => (a.main (Spec.encPublicKey pk)).within (decode .automated) b'
  exact finish KeyShape.automated
    (RequestExchange.exchange (decode .automated) a b' le_rfl (by rw [digestBits_eq]; dsimp only [requested]; decide)
      (min_le_right _ _)) cap (Overflow.automated_le _)
    (parallel_curved_cut KeyShape.automated ⟨by decide, by decide⟩ (decode .automated) a b'
      (by dsimp only [requested]; decide) Certificate.automated_parallel_mean
      (fun t ω => Parallel.compare _ _ _ _ (Parallel.fixed _ a b' (min_le_right _ _) t ω)))

/-- Full signing lifetime at 2^80 points in 2^59 adaptive rounds. -/
theorem automated_chord_work80_depth59 (s : ℕ) :
    advantage .automated a ⟨2^80, 2^59, 2^21, s⟩ < ENNReal.ofReal (238907181 / 10^9) := by
  refine (automated_chord_parallel a _).trans_lt ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot automated (2^80)
    (curved 0 1 (((2^59 + 812 : ℕ) : ℚ) * ((8165926907 / 10^9) * (2^80 + 812 : ℕ))))
    (18803146770 / 10^16) (4887794413101323 / 10^16) (238907181 / 10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  change rootBound automated (min (2^80) (2^59 * 2^21))
    (curved 0 1 (((2^59 + 812 : ℕ) : ℚ) * ((8165926907 / 10^9) *
      (min (2^80) (2^59 * 2^21) + 812 : ℕ)))) < _
  rw [show min (2^80 : ℕ) (2^59 * 2^21) = 2^80 by decide]
  push_cast
  exact hc

/-- Full signing lifetime at 2^80 points in 2^60 adaptive rounds. -/
theorem automated_chord_work80_depth60 (s : ℕ) :
    advantage .automated a ⟨2^80, 2^60, 2^20, s⟩ < ENNReal.ofReal (445253447 / 10^9) := by
  refine (automated_chord_parallel a _).trans_lt ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot automated (2^80)
    (curved 0 1 (((2^60 + 812 : ℕ) : ℚ) * ((8165926907 / 10^9) * (2^80 + 812 : ℕ))))
    (18803146770 / 10^16) (6672712621582613 / 10^16) (445253447 / 10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  change rootBound automated (min (2^80) (2^60 * 2^20))
    (curved 0 1 (((2^60 + 812 : ℕ) : ℚ) * ((8165926907 / 10^9) *
      (min (2^80) (2^60 * 2^20) + 812 : ℕ)))) < _
  rw [show min (2^80 : ℕ) (2^60 * 2^20) = 2^80 by decide]
  push_cast
  exact hc

theorem automated_root_64 (h : b.total ≤ 2^64) :
    advantage .automated a b < ENNReal.ofReal (92159319 / 10^12) := by
  refine (automated_root_serial a b 12 _ h).trans_lt ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot automated (2^64) (curved 12 (2^64 + verifyCalls) (6039929382 / 10^9))
    (73449793 / 10^16) (95999571430591 / 10^16) (92159319 / 10^12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  exact hc

theorem automated_root_work80_depth40 (s : ℕ) :
    advantage .automated a ⟨2^80, 2^40, 2^40, s⟩ < ENNReal.ofReal (489355 / 10^12) := by
  refine (automated_root_parallel a _).trans_lt ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot automated (2^80)
    (Batch.weight (2^40 + 812) (2^80 + 812) * ((8165926907 / 10^9)/2))
    (18803146770 / 10^16) (6976583497050 / 10^16) (489355 / 10^12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  have he : (Budget.mk (2^80) (2^40) (2^40) s).total = 2^80 := by unfold Budget.total; norm_num
  rw [he]
  exact hc

end


section
attribute [local instance] standardUsersKey

/-- All six estimates for the same resource-limited byte game. -/
theorem standard_minimum (a : Attacker B E) (b : Budget) (k : ℕ) :
    advantage .standard a b ≤ min
      (min (parallelBound standard b) (ENNReal.ofReal (bound standard k (max 1 b.total))))
      (min
        (min (parallelBound (allParallel standard (8340127982 / 10^9)) b)
          (ENNReal.ofReal (bound (allSerial standard (6135785405 / 10^9)) k (max 1 b.total))))
        (min (rootBound (requested standard b) b.total
          (Batch.weight (b.rounds + 812) (b.total + 812) * ((8340127982 / 10^9)/2)))
          (rootBound (requested standard b) b.total (curved k (b.total + verifyCalls) (6135785405 / 10^9))))) := by
  rw [← min_assoc]
  exact le_min (standard_best a b k) (le_min (standard_root_parallel a b)
    (standard_root_serial a b k _ le_rfl))

end

section
attribute [local instance] automatedUsersKey

/-- All six estimates for the same resource-limited byte game. -/
theorem automated_minimum (a : Attacker B E) (b : Budget) (k : ℕ) :
    advantage .automated a b ≤ min
      (min (parallelBound automated b) (ENNReal.ofReal (bound automated k (max 1 b.total))))
      (min
        (min (parallelBound (allParallel automated (8165926907 / 10^9)) b)
          (ENNReal.ofReal (bound (allSerial automated (6039929382 / 10^9)) k (max 1 b.total))))
        (min (rootBound (requested automated b) b.total
          (Batch.weight (b.rounds + 812) (b.total + 812) * ((8165926907 / 10^9)/2)))
          (rootBound (requested automated b) b.total (curved k (b.total + verifyCalls) (6039929382 / 10^9))))) := by
  rw [← min_assoc]
  exact le_min (automated_best a b k) (le_min (automated_root_parallel a b)
    (automated_root_serial a b k _ le_rfl))

end

/-! ## Choosing the comparison interval for the standard key -/

section
attribute [local instance] standardUsersKey
variable (a : Attacker B E) (b : Budget)

/-- Each block contains 256 fresh digests. A longer interval reduces the probability
of exhausting the scan and raises the root cost of exchanging it. -/
def scanProfile (n : ℕ) : Profile :=
  { standard with width := 256 * n, overflow := 340000 * (36716 / 100000) ^ n }

theorem scan_overflow (x : QuantumGame.Adversary B E) (n : ℕ) (hn : n ≤ 2^24) :
    P_exch x (scanProfile n).width ≤ P_cut x (scanProfile n).width +
      ENNReal.ofReal (scanProfile n).overflow := by
  have hw : (scanProfile n).width ≤ 2 ^ digestBits := by
    rw [digestBits_eq]
    change 256 * n ≤ 2^144
    omega
  refine (Overflow.exch_le_cut x KeyShape.standard.totalHeight_eq hw).trans ?_
  refine add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _
  change (340000 : ℕ) * (1 - (2 : ℝ) ^ 20 / 2 ^ 28) ^ (256 * n) ≤ _
  have h : (255 / 256 : ℚ)^256 ≤ 36716 / 100000 := by decide +kernel
  rw [show (1 - (2 : ℝ)^20 / 2^28) = 255 / 256 by norm_num, pow_mul]
  have h' := (Rat.cast_le (K := ℝ)).2
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h n)
      (by norm_num : (0 : ℚ) ≤ 340000))
  push_cast at h'
  simp only [scanProfile]
  push_cast
  exact h'

private theorem scan_width (n : ℕ) (hn : n ≤ 2^24) :
    (requested (scanProfile n) b).width ≤ digestAttemptLimit := by
  change 256 * n ≤ 2^32
  omega

theorem standard_scan_serial (k q n : ℕ) (hw : b.total ≤ q) (hn : n ≤ 2^24) :
    advantage .standard a b ≤ rootBound (requested (scanProfile n) b) q
      (curved k (q + verifyCalls) (6135785405 / 10^9)) := by
  rw [Parallel.advantage_clip]
  let b' := Parallel.capped .standard b
  refine (advantage_le .standard a b').trans ?_
  have cap : ∀ pk, ((a.compile (decode .standard) b').main pk).Within q b'.requests :=
    fun pk => ((a.main (Spec.encPublicKey pk)).within (decode .standard) b').mono hw
  exact finish KeyShape.standard
    (RequestExchange.exchange (decode .standard) a b' hw
      ((scan_width b n hn).trans (by rw [digestBits_eq]; decide)) (min_le_right _ _))
    cap (scan_overflow _ n hn)
    (serial_cut KeyShape.standard ⟨by decide, by decide⟩ cap k (scan_width b n hn)
      Certificate.standard_serial_mean)

theorem standard_scan_parallel (n : ℕ) (hn : n ≤ 2^24) :
    advantage .standard a b ≤ rootBound (requested (scanProfile n) b) b.total
      (curved 0 1 (((b.rounds + 812 : ℕ) : ℚ) * ((8340127982 / 10^9) * (b.total + 812 : ℕ)))) := by
  rw [Parallel.advantage_clip]
  let b' := Parallel.capped .standard b
  refine (advantage_le .standard a b').trans ?_
  have cap : ∀ pk, ((a.compile (decode .standard) b').main pk).Within b.total b'.requests :=
    fun pk => ((a.main (Spec.encPublicKey pk)).within (decode .standard) b')
  exact finish KeyShape.standard
    (RequestExchange.exchange (decode .standard) a b' le_rfl
      ((scan_width b n hn).trans (by rw [digestBits_eq]; decide)) (min_le_right _ _))
    cap (scan_overflow _ n hn)
    (parallel_curved_cut KeyShape.standard ⟨by decide, by decide⟩ (decode .standard) a b'
      (scan_width b n hn) Certificate.standard_parallel_mean
      (fun t ω => Parallel.compare _ _ _ _ (Parallel.fixed _ a b' (min_le_right _ _) t ω)))

theorem standard_scan_zero (h : b.total ≤ 0) :
    advantage .standard a b < ENNReal.ofReal (1815 / 10^40) := by
  refine (standard_scan_serial a b 0 _ 128 h (by decide)).trans_lt
    ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot (scanProfile 128) (0)
    (curved 0 (0 + verifyCalls) (6135785405 / 10^9))
    (0 / 10^36) (425923323332892433 / 10^36) (1815 / 10^40)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  exact hc

theorem standard_scan_32 (h : b.total ≤ 2^32) :
    advantage .standard a b < ENNReal.ofReal (14481 / 10^27) := by
  refine (standard_scan_serial a b 0 _ 71 h (by decide)).trans_lt
    ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot (scanProfile 71) (2^32)
    (curved 0 (2^32 + verifyCalls) (6135785405 / 10^9))
    (1542850537642711236719366 / 10^36) (2262449315948182339776590 / 10^36) (14481 / 10^27)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  exact hc

theorem standard_scan_64 (h : b.total ≤ 2^64) :
    advantage .standard a b < ENNReal.ofReal (93623173 / 10^12) := by
  refine (standard_scan_serial a b 12 _ 37 h (by decide)).trans_lt
    ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot (scanProfile 37) (2^64)
    (curved 12 (2^64 + verifyCalls) (6135785405 / 10^9))
    (72992035443804066675067347636 / 10^36) (9675833834393391498826647129095755 / 10^36) (93623173 / 10^12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  exact hc

theorem standard_scan_work80_depth40 (s : ℕ) :
    advantage .standard a ⟨2^80, 2^40, 2^40, s⟩ < ENNReal.ofReal (523249 / 10^12) := by
  refine (standard_scan_parallel a _ 34 (by decide)).trans_lt
    ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot (scanProfile 34) (2^80)
    (curved 0 1 (((2^40 + 812 : ℕ) : ℚ) * ((8340127982 / 10^9) * (2^80 + 812 : ℕ))))
    (17912410617129963509461811417018 / 10^36) (705447029232058048419520047492063 / 10^36) (523249 / 10^12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  change rootBound (scanProfile 34) (min (2^80) (2^40 * 2^40))
    (curved 0 1 (((2^40 + 812 : ℕ) : ℚ) * ((8340127982 / 10^9) *
      (min (2^80) (2^40 * 2^40) + 812 : ℕ)))) < _
  rw [show min (2^80 : ℕ) (2^40 * 2^40) = 2^80 by decide]
  push_cast
  exact hc

theorem standard_scan_work80_depth59 (s : ℕ) :
    advantage .standard a ⟨2^80, 2^59, 2^21, s⟩ < ENNReal.ofReal (243663401 / 10^9) := by
  refine (standard_scan_parallel a _ 28 (by decide)).trans_lt
    ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot (scanProfile 28) (2^80)
    (curved 0 1 (((2^59 + 812 : ℕ) : ℚ) * ((8340127982 / 10^9) * (2^80 + 812 : ℕ))))
    (16255247763746551292392841707726 / 10^36) (493606476002175077744199985082064729 / 10^36) (243663401 / 10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  change rootBound (scanProfile 28) (min (2^80) (2^59 * 2^21))
    (curved 0 1 (((2^59 + 812 : ℕ) : ℚ) * ((8340127982 / 10^9) *
      (min (2^80) (2^59 * 2^21) + 812 : ℕ)))) < _
  rw [show min (2^80 : ℕ) (2^59 * 2^21) = 2^80 by decide]
  push_cast
  exact hc

theorem standard_scan_work80_depth60 (s : ℕ) :
    advantage .standard a ⟨2^80, 2^60, 2^20, s⟩ < ENNReal.ofReal (453352625 / 10^9) := by
  refine (standard_scan_parallel a _ 27 (by decide)).trans_lt
    ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot (scanProfile 27) (2^80)
    (curved 0 1 (((2^60 + 812 : ℕ) : ℚ) * ((8340127982 / 10^9) * (2^80 + 812 : ℕ))))
    (15962336425206474955378621395009 / 10^36) (673298692756950881660704803349653465 / 10^36) (453352625 / 10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  change rootBound (scanProfile 27) (min (2^80) (2^60 * 2^20))
    (curved 0 1 (((2^60 + 812 : ℕ) : ℚ) * ((8340127982 / 10^9) *
      (min (2^80) (2^60 * 2^20) + 812 : ℕ)))) < _
  rw [show min (2^80 : ℕ) (2^60 * 2^20) = 2^80 by decide]
  push_cast
  exact hc

end

section
attribute [local instance] automatedUsersKey
variable (a : Attacker B E) (b : Budget)

theorem automated_root_zero (h : b.total ≤ 0) :
    advantage .automated a b < ENNReal.ofReal (1786 / 10^40) := by
  refine (automated_root_serial a b 0 _ h).trans_lt
    ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot automated (0)
    (curved 0 (0 + verifyCalls) (6039929382 / 10^9))
    (0 / 10^36) (422583243235118089 / 10^36) (1786 / 10^40)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  exact hc

theorem automated_root_32 (h : b.total ≤ 2^32) :
    advantage .automated a b < ENNReal.ofReal (5510 / 10^27) := by
  refine (automated_root_serial a b 0 _ h).trans_lt
    ((requested_le _ _ _ _).trans_lt ?_)
  have hc := encloseRoot automated (2^32)
    (curved 0 (2^32 + verifyCalls) (6039929382 / 10^9))
    (112075488387486191822273 / 10^36) (2235198956490195735496362 / 10^36) (5510 / 10^27)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  exact hc

end

end leanSphincs.ByteQrom
