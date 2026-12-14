/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.AllHistory
public import Statements.ParallelQuantumSecurity

/-!
# Byte security without an exceptional FORS allowance

Every history contributes its own price. The parallel formula uses half the
batch coefficient because Batch.weight already contains a factor of two.
-/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.ByteQrom
open QuantumProof QuantumBound QuantumProof.AllHistory
variable {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

def allSerial (P : Profile) (c : ℚ) : Profile := { P with tau := 0, coeff := c }

def allParallel (P : Profile) (c : ℚ) : Profile := allSerial P (c/2)

private theorem serial_finish {p x : ℝ≥0∞} {P : Profile} {q k : ℕ} {c : ℚ}
    (ho : 0 ≤ P.overflow)
    (hs : p ^ (2⁻¹ : ℝ) ≤
      (x + ENNReal.ofReal P.overflow +
        ENNReal.ofReal (Real.sqrt (2 * P.slots * q * P.width / 2 ^ 144))) ^ (2⁻¹ : ℝ) +
        ENNReal.ofReal (2 * q / 2 ^ 128))
    (hd : x ≤ ENNReal.ofReal (curved k (q + verifyCalls) c)) :
    p ≤ ENNReal.ofReal (bound (allSerial P c) k q) := by
  rw [bound_eq]
  refine le_ofReal_sq_sqrt_add (by positivity) hs ?_
  have hn : 0 ≤ (curved k (q + verifyCalls) c : ℝ) := by exact_mod_cast curved_nonneg k (q + verifyCalls) c
  have hv : 0 ≤ (P.overflow : ℝ) := by exact_mod_cast ho
  simp only [allSerial, Rat.cast_zero, sub_zero, one_mul, zero_add, digestSpace,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [add_right_comm _ (Real.sqrt _) (P.overflow : ℝ), ENNReal.ofReal_add (add_nonneg hn hv) (Real.sqrt_nonneg _),
    ENNReal.ofReal_add hn hv]
  exact add_le_add (add_le_add hd le_rfl) le_rfl

private theorem parallel_finish {p x : ℝ≥0∞} {P : Profile} {b : Budget} {c : ℚ}
    (hs : p ^ (2⁻¹ : ℝ) ≤
      (x + ENNReal.ofReal P.overflow +
        ENNReal.ofReal (Real.sqrt (2 * P.slots * (max 1 b.total : ℕ) * P.width / 2 ^ 144))) ^ (2⁻¹ : ℝ) +
        ENNReal.ofReal (2 * (max 1 b.total : ℕ) / 2 ^ 128))
    (hd : x ≤ ENNReal.ofReal ((Batch.weight (b.rounds + 812) (b.total + 812) * (c/2) : ℚ) : ℝ)) :
    p ≤ parallelBound (allParallel P c) b := by
  have h := hs.trans (add_le_add (ENNReal.rpow_le_rpow (add_le_add (add_le_add hd le_rfl) le_rfl)
    (by norm_num)) le_rfl)
  refine (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2⁻¹)).mp ?_
  simpa only [parallelBound, allParallel, allSerial, zero_add, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one] using h

section
attribute [local instance] standardUsersKey

variable (a : Attacker B E) (b : Budget)

/-- All-history serial estimate at any positive upper bound on the actual work. -/
theorem standard_all_serial (k q : ℕ) (hq : 0 < q) (hw : b.total ≤ q) :
    advantage .standard a b ≤ ENNReal.ofReal (bound (allSerial standard (6135785405 / 10^9)) k q) := by
  refine (advantage_le .standard a b).trans ?_
  have cap : ∀ pk, ((a.compile (decode .standard) b).main pk).Within q b.requests :=
    fun pk => ((a.main (Spec.encPublicKey pk)).within (decode .standard) b).mono hw
  refine serial_finish (by decide +kernel) (standard_sqrt_advantage_le_cut _ cap hq) ?_
  exact serial_cut KeyShape.standard ⟨by decide, by decide⟩ cap k (by decide)
    Certificate.standard_serial_mean

/-- All-history estimate with independent point, round, width and request caps. -/
theorem standard_all_parallel :
    advantage .standard a b ≤ parallelBound (allParallel standard (8340127982 / 10^9)) b := by
  rw [Parallel.advantage_clip]
  let b' := Parallel.capped .standard b
  refine (advantage_le .standard a b').trans ?_
  have hs := standard_sqrt_advantage_le_cut (a.compile (decode .standard) b')
    (q := max 1 b.total) (s := b'.requests)
    (fun pk => ((a.main (Spec.encPublicKey pk)).within _ b').mono (le_max_right 1 b.total))
    (by omega)
  refine parallel_finish hs ?_
  exact parallel_cut KeyShape.standard ⟨by decide, by decide⟩ (decode .standard) a b'
    (by decide) Certificate.standard_parallel_mean
    (fun t ω => Parallel.compare _ _ _ _ (Parallel.fixed _ a b' (min_le_right _ _) t ω))

/-- Both serial and both parallel certificates on one and the same experiment. -/
theorem standard_best (k : ℕ) :
    advantage .standard a b ≤ min
      (min (parallelBound standard b) (ENNReal.ofReal (bound standard k (max 1 b.total))))
      (min (parallelBound (allParallel standard (8340127982 / 10^9)) b)
        (ENNReal.ofReal (bound (allSerial standard (6135785405 / 10^9)) k (max 1 b.total)))) :=
  le_min (standard_combined_le a b k) (le_min (standard_all_parallel a b)
    (standard_all_serial a b k _ (by omega) (le_max_right _ _)))

theorem standard_all_64 (h : b.total ≤ 2^64) :
    advantage .standard a b < ENNReal.ofReal (93698 / 10^9) := by
  have hc : bound (allSerial standard (6135785405 / 10^9)) 12 (2^64) <
      (((93698 / 10^9) : ℚ) : ℝ) :=
    numeric (s := 6788122 / 10^14) (r := 967975034196 / 10^14) (by decide +kernel)
  push_cast at hc
  exact (standard_all_serial a b 12 _ (by decide) h).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hc)

theorem standard_all_work80_depth40 (s : ℕ) :
    advantage .standard a ⟨2^80, 2^40, 2^40, s⟩ < ENNReal.ofReal (17883 / 10^9) := by
  refine (standard_all_parallel a _).trans_lt ?_
  have hc :=
    parallel_enclose (allParallel standard (8340127982 / 10^9)) ⟨2^80, 2^40, 2^40, 0⟩
      (1737759082 / 10^14) (422878862597 / 10^14) (17883 / 10^9)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  exact hc

theorem standard_all_work80_depth59 (s : ℕ) :
    advantage .standard a ⟨2^80, 2^59, 2^21, s⟩ < ENNReal.ofReal (260646385 / 10^9) := by
  refine (standard_all_parallel a _).trans_lt ?_
  have hc :=
    parallel_enclose (allParallel standard (8340127982 / 10^9)) ⟨2^80, 2^59, 2^21, 0⟩
      (1737759082 / 10^14) (51053539052683 / 10^14) (260646385 / 10^9)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  exact hc

end

section
attribute [local instance] automatedUsersKey

variable (a : Attacker B E) (b : Budget)

/-- All-history serial estimate at any positive upper bound on the actual work. -/
theorem automated_all_serial (k q : ℕ) (hq : 0 < q) (hw : b.total ≤ q) :
    advantage .automated a b ≤ ENNReal.ofReal (bound (allSerial automated (6039929382 / 10^9)) k q) := by
  refine (advantage_le .automated a b).trans ?_
  have cap : ∀ pk, ((a.compile (decode .automated) b).main pk).Within q b.requests :=
    fun pk => ((a.main (Spec.encPublicKey pk)).within (decode .automated) b).mono hw
  refine serial_finish (by decide +kernel) (automated_sqrt_advantage_le_cut _ cap hq) ?_
  exact serial_cut KeyShape.automated ⟨by decide, by decide⟩ cap k (by decide)
    Certificate.automated_serial_mean

/-- All-history estimate with independent point, round, width and request caps. -/
theorem automated_all_parallel :
    advantage .automated a b ≤ parallelBound (allParallel automated (8165926907 / 10^9)) b := by
  rw [Parallel.advantage_clip]
  let b' := Parallel.capped .automated b
  refine (advantage_le .automated a b').trans ?_
  have hs := automated_sqrt_advantage_le_cut (a.compile (decode .automated) b')
    (q := max 1 b.total) (s := b'.requests)
    (fun pk => ((a.main (Spec.encPublicKey pk)).within _ b').mono (le_max_right 1 b.total))
    (by omega)
  refine parallel_finish hs ?_
  exact parallel_cut KeyShape.automated ⟨by decide, by decide⟩ (decode .automated) a b'
    (by decide) Certificate.automated_parallel_mean
    (fun t ω => Parallel.compare _ _ _ _ (Parallel.fixed _ a b' (min_le_right _ _) t ω))

/-- Both serial and both parallel certificates on one and the same experiment. -/
theorem automated_best (k : ℕ) :
    advantage .automated a b ≤ min
      (min (parallelBound automated b) (ENNReal.ofReal (bound automated k (max 1 b.total))))
      (min (parallelBound (allParallel automated (8165926907 / 10^9)) b)
        (ENNReal.ofReal (bound (allSerial automated (6039929382 / 10^9)) k (max 1 b.total)))) :=
  le_min (automated_combined_le a b k) (le_min (automated_all_parallel a b)
    (automated_all_serial a b k _ (by omega) (le_max_right _ _)))

theorem automated_all_64 (h : b.total ≤ 2^64) :
    advantage .automated a b < ENNReal.ofReal (92167 / 10^9) := by
  have hc : bound (allSerial automated (6039929382 / 10^9)) 12 (2^64) <
      (((92167 / 10^9) : ℚ) : ℝ) :=
    numeric (s := 734498 / 10^14) (r := 960033968819 / 10^14) (by decide +kernel)
  push_cast at hc
  exact (automated_all_serial a b 12 _ (by decide) h).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hc)

theorem automated_all_work80_depth40 (s : ℕ) :
    advantage .automated a ⟨2^80, 2^40, 2^40, s⟩ < ENNReal.ofReal (2368 / 10^9) := by
  refine (automated_all_parallel a _).trans_lt ?_
  have hc :=
    parallel_enclose (allParallel automated (8165926907 / 10^9)) ⟨2^80, 2^40, 2^40, 0⟩
      (188031468 / 10^14) (153851937035 / 10^14) (2368 / 10^9)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  exact hc

theorem automated_all_work80_depth59 (s : ℕ) :
    advantage .automated a ⟨2^80, 2^59, 2^21, s⟩ < ENNReal.ofReal (255187097 / 10^9) := by
  refine (automated_all_parallel a _).trans_lt ?_
  have hc :=
    parallel_enclose (allParallel automated (8165926907 / 10^9)) ⟨2^80, 2^59, 2^21, 0⟩
      (188031468 / 10^14) (50516046575166 / 10^14) (255187097 / 10^9)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hc
  exact hc

end

end leanSphincs.ByteQrom
