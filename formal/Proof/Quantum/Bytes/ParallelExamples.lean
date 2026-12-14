/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.ParallelTransfer

/-! # Work–depth certificates for an aggregate of 2^80 direct queries -/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.ByteQrom
open QuantumBound QuantumProof

theorem parallel_enclose (P : Profile) (b : Budget) (scan root cutoff : ℚ)
    (hx : 0 ≤ P.tau + Batch.weight (b.rounds + 812) (b.total + 812) * P.coeff)
    (ho : 0 ≤ P.overflow) (hs : 0 ≤ scan) (hr : 0 ≤ root)
    (hscan : 2 * (P.slots : ℚ) * (max 1 b.total : ℕ) * P.width / 2^144 ≤ scan^2)
    (hroot : P.tau + Batch.weight (b.rounds + 812) (b.total + 812) * P.coeff +
      P.overflow + scan ≤ root^2)
    (h : (root + 2 * (max 1 b.total : ℕ) / 2^128)^2 < cutoff) :
    parallelBound P b < ENNReal.ofReal (cutoff : ℝ) := by
  let q := max 1 b.total
  let x := P.tau + Batch.weight (b.rounds + 812) (b.total + 812) * P.coeff
  have hx' : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have ho' : 0 ≤ (P.overflow : ℝ) := by exact_mod_cast ho
  have hs' : 0 ≤ (scan : ℝ) := by exact_mod_cast hs
  have hr' : 0 ≤ (root : ℝ) := by exact_mod_cast hr
  have ss : Real.sqrt (2 * P.slots * q * P.width / 2^144) ≤ scan := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hs', ?_⟩
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, q]
      using (Rat.cast_le (K := ℝ)).mpr hscan
  have rr : (x : ℝ) + P.overflow + (scan : ℝ) ≤ (root : ℝ)^2 := by exact_mod_cast hroot
  have inner : ENNReal.ofReal (x : ℝ) + ENNReal.ofReal (P.overflow : ℝ) +
      ENNReal.ofReal (Real.sqrt (2 * P.slots * q * P.width / 2^144)) ≤
      ENNReal.ofReal ((root : ℝ)^2) := by
    rw [← ENNReal.ofReal_add hx' ho', ← ENNReal.ofReal_add (by linarith) (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have pw := ENNReal.rpow_le_rpow inner (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr'] at pw
  have hd : 0 ≤ 2 * (q : ℝ) / 2^128 := by positivity
  have hb : parallelBound P b ≤ ENNReal.ofReal (((root : ℝ) + 2 * q / 2^128)^2) := by
    rw [ENNReal.ofReal_pow (by positivity) 2, ENNReal.ofReal_add hr' hd]
    rw [one_div] at pw
    exact pow_le_pow_left' (add_le_add pw le_rfl) 2
  have hf : ((root : ℝ) + 2 * q / 2^128)^2 < (cutoff : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_natCast, q] using (Rat.cast_lt (K := ℝ)).mpr h
  exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _)).mpr hf)

/-- At depth 2^40, the standard parallel envelope is below 0.002414. -/
theorem standard_parallel_40 (s : ℕ) :
    parallelBound standard ⟨2^80, 2^40, 2^40, s⟩ < ENNReal.ofReal (2414 / 1000000) := by
  simpa only [parallelBound, Budget.total, Rat.cast_div, Rat.cast_ofNat] using
    parallel_enclose standard ⟨2^80, 2^40, 2^40, 0⟩ (17378 / 10^9) (49130 / 10^6) (2414 / 1000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- At depth 2^40, the automated parallel envelope is below 0.000287. -/
theorem automated_parallel_40 (s : ℕ) :
    parallelBound automated ⟨2^80, 2^40, 2^40, s⟩ < ENNReal.ofReal (287 / 1000000) := by
  simpa only [parallelBound, Budget.total, Rat.cast_div, Rat.cast_ofNat] using
    parallel_enclose automated ⟨2^80, 2^40, 2^40, 0⟩ (1881 / 10^9) (16919 / 10^6) (287 / 1000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- At depth 2^59, the standard parallel envelope is below 0.379. -/
theorem standard_parallel_59 (s : ℕ) :
    parallelBound standard ⟨2^80, 2^59, 2^21, s⟩ < ENNReal.ofReal (379 / 1000) := by
  simpa only [parallelBound, Budget.total, Rat.cast_div, Rat.cast_ofNat] using
    parallel_enclose standard ⟨2^80, 2^59, 2^21, 0⟩ (17378 / 10^9) (6151 / 10000) (379 / 1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- At depth 2^59, the automated parallel envelope is below 0.377. -/
theorem automated_parallel_59 (s : ℕ) :
    parallelBound automated ⟨2^80, 2^59, 2^21, s⟩ < ENNReal.ofReal (377 / 1000) := by
  simpa only [parallelBound, Budget.total, Rat.cast_div, Rat.cast_ofNat] using
    parallel_enclose automated ⟨2^80, 2^59, 2^21, 0⟩ (1881 / 10^9) (6137 / 10000) (377 / 1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end leanSphincs.ByteQrom
