/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.Pruned
public import Statements.RootSecurity

/-! # Standard multi-user security with two bounded auxiliary searches

The non-target simulator retains the secret keys it derives. Its randomizer
and WOTS+C searches use simultaneous bounds on the shared hash table.
The target comparison uses an independent choice of scan length.
-/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.QuantumBytes
open ByteQrom QuantumProof QuantumBound QuantumProof.AllHistory

variable {n B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
attribute [local instance] standardUsersKey

/-- Derive each non-target key once, then pay only for bounded signatures. -/
def standardOverhead (n requests : ℕ) : ℕ :=
  (n-1) * 565258 + requests * 2625348

theorem Many.standard_resources (b : Budget) {s w d : ℕ}
    (hs : b.requests ≤ s) (hw : b.total ≤ w) (hd : b.rounds ≤ d) :
    Many.workWith Many.pruned n b ≤ w + standardOverhead n s ∧
    Many.depthWith Many.pruned n b ≤ d + standardOverhead n s := by
  have ha := Nat.mul_le_mul_left (n-1) (show Aux.keyCost ≤ 565258 from
    Aux.keyCost_le.trans (by decide +kernel))
  have hr := Nat.mul_le_mul hs (show Many.pruned.limit ≤ 2625348 by decide +kernel)
  unfold Many.workWith Many.depthWith standardOverhead
  omega

theorem standard_limited_serial (a : Adversary (Fin n) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (k blocks : ℕ) (hb : blocks ≤ 2^24) (q : ℕ)
    (hq : Many.workWith Many.pruned n b ≤ q) :
    hashMass .standard a b ≤ n * rootBound (scanProfile blocks) q
      (curved k (q + verifyCalls) (6135785405 / 10^9)) + (2 : ℝ≥0∞)⁻¹ ^ 175 := by
  refine (Many.Comparison.discard .standard (ScanTail.exceptional B) a b (ScanTail.exceptional_le B)).trans (add_le_add ?_ le_rfl)
  refine (Finset.sum_le_sum fun j _ => Many.Comparison.limited_target
    .standard (ScanTail.exceptional B) a b wide j (decode .standard) Many.pruned
    KeyShape.standard (fun _ => Many.pruned_correct) (agreement .standard)
    (rootBound (scanProfile blocks) q (curved k (q + verifyCalls) (6135785405 / 10^9))) ?_).trans (by simp)
  intro seeds
  have hw : (scanProfile blocks).width ≤ digestAttemptLimit := by
    change 256 * blocks ≤ 2^32
    omega
  let x := Many.reduceWith Many.pruned KeyShape.standard wide j seeds (decode .standard) a b
  have cap : ∀ pk, (x.main pk).Within q b.requests := fun pk =>
    (Many.withinWith Many.pruned KeyShape.standard wide j seeds (decode .standard) a b pk).mono hq
  exact ByteQrom.finish KeyShape.standard
    (Swaps.root_stop_le_exch x (hw.trans (by rw [digestBits_eq]; decide)) cap) cap
    (scan_overflow x blocks hb)
    (serial_cut KeyShape.standard ⟨by decide, by decide⟩ cap k hw
      Certificate.standard_serial_mean)

theorem standard_limited_parallel (a : Adversary (Fin n) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (blocks : ℕ) (hb : blocks ≤ 2^24) (q d : ℕ)
    (hq : Many.workWith Many.pruned n b ≤ q) (hd : Many.depthWith Many.pruned n b ≤ d) :
    hashMass .standard a b ≤ n * rootBound (scanProfile blocks) q
      (Batch.weight (d + 812) (q + 812) * ((8340127982 / 10^9)/2)) + (2 : ℝ≥0∞)⁻¹ ^ 175 := by
  refine (Many.Comparison.discard .standard (ScanTail.exceptional B) a b (ScanTail.exceptional_le B)).trans (add_le_add ?_ le_rfl)
  refine (Finset.sum_le_sum fun j _ => Many.Comparison.limited_target
    .standard (ScanTail.exceptional B) a b wide j (decode .standard) Many.pruned
    KeyShape.standard (fun _ => Many.pruned_correct) (agreement .standard)
    (rootBound (scanProfile blocks) q (Batch.weight (d + 812) (q + 812) * ((8340127982 / 10^9)/2))) ?_).trans (by simp)
  intro seeds
  have hw : (scanProfile blocks).width ≤ digestAttemptLimit := by
    change 256 * blocks ≤ 2^32
    omega
  let x := Many.reduceWith Many.pruned KeyShape.standard wide j seeds (decode .standard) a b
  have cap : ∀ pk, (x.main pk).Within q b.requests := fun pk =>
    (Many.withinWith Many.pruned KeyShape.standard wide j seeds (decode .standard) a b pk).mono hq
  refine ByteQrom.finish KeyShape.standard
    (Swaps.root_stop_le_exch x (hw.trans (by rw [digestBits_eq]; decide)) cap)
    cap (scan_overflow x blocks hb) ?_
  refine (Many.cutWith Many.pruned KeyShape.standard wide j seeds (decode .standard) a b
    ⟨by decide, by decide⟩ hw Certificate.standard_parallel_mean).trans ?_
  unfold Batch.weight
  gcongr

private theorem include_tail {x : ℝ≥0∞} {z y : ℝ} (hz : 0 ≤ z)
    (hx : x ≤ ENNReal.ofReal z) (h : 64 * z + (2 : ℝ)⁻¹ ^ 175 < y) :
    (↑(64 : ℕ) : ℝ≥0∞) * x + (2 : ℝ≥0∞)⁻¹ ^ 175 < ENNReal.ofReal y := by
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_right hx _) le_rfl) ?_
  have ht : ENNReal.ofReal (64 * z + (2 : ℝ)⁻¹ ^ 175) < ENNReal.ofReal y :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr h
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)] at ht
  norm_num only [ENNReal.ofReal_ofNat, Nat.cast_ofNat] at ht ⊢
  exact ht

theorem standard_cached_64_work64 (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^64)
    (hs : b.requests ≤ 21760000) :
    hashMass .standard a b < ENNReal.ofReal (5991921 / 10^9) := by
  have hh : standardOverhead 64 21760000 = 57127608091254 := by decide +kernel
  have hr := Many.standard_resources (n := 64) b hs hw (le_refl b.rounds)
  rw [hh] at hr
  refine (standard_limited_serial a b wide 12 37 (by decide) 18446801201317642870 hr.1).trans_lt ?_
  have ht := encloseRoot (scanProfile 37) 18446801201317642870
    (curved 12 (18446801201317642870 + verifyCalls) (6135785405 / 10^9))
    (72992148468009030865211230968 / 10^36) (9675863798479788323955245930414078 / 10^36)
    (9362375278 / 10^14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine include_tail ?_ ht.le ?_ <;> norm_num

theorem standard_cached_64_work72 (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^72) (hd : b.rounds ≤ 2^40)
    (hs : b.requests ≤ 21760000) :
    hashMass .standard a b < ENNReal.ofReal (6631 / 10^9) := by
  have hh : standardOverhead 64 21760000 = 57127608091254 := by decide +kernel
  have hr := Many.standard_resources (n := 64) b hs hw hd
  rw [hh] at hr
  refine (standard_limited_parallel a b wide 38 (by decide) 4722366539997253304950 58227119719030 hr.1 hr.2).trans_lt ?_
  have ht := encloseRoot (scanProfile 38) 4722366539997253304950
    (Batch.weight (58227119719030 + 812) (4722366539997253304950 + 812) * ((8340127982 / 10^9)/2))
    (1183549417555919860355370204091 / 10^36) (320693450818462352022902486495908 / 10^36)
    (10360481 / 10^14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine include_tail ?_ ht.le ?_ <;> norm_num

theorem standard_cached_64_work80_full (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^80) (hd : b.rounds ≤ 2^40)
    (hs : b.requests ≤ 21760000) :
    hashMass .standard a b < ENNReal.ofReal (1696531 / 10^9) := by
  have hh : standardOverhead 64 21760000 = 57127608091254 := by decide +kernel
  have hr := Many.standard_resources (n := 64) b hs hw hd
  rw [hh] at hr
  refine (standard_limited_parallel a b wide 32 (by decide) 1208925819671756782797430 58227119719030 hr.1 hr.2).trans_lt ?_
  have ht := encloseRoot (scanProfile 32) 1208925819671756782797430
    (Batch.weight (58227119719030 + 812) (1208925819671756782797430 + 812) * ((8340127982 / 10^9)/2))
    (17377590820142837908931724994231 / 10^36) (5131242121207342648440614078750902 / 10^36)
    (2650828494 / 10^14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine include_tail ?_ ht.le ?_ <;> norm_num

theorem standard_cached_64_work80 (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^80) (hd : b.rounds ≤ 2^40)
    (hs : b.requests ≤ 4096) :
    hashMass .standard a b < ENNReal.ofReal (33809 / 10^9) := by
  have hh : standardOverhead 64 4096 = 10789036662 := by decide +kernel
  have hr := Many.standard_resources (n := 64) b hs hw hd
  rw [hh] at hr
  refine (standard_limited_parallel a b wide 34 (by decide) 1208925819614639963742838 1110300664438 hr.1 hr.2).trans_lt ?_
  have ht := encloseRoot (scanProfile 34) 1208925819614639963742838
    (Batch.weight (1110300664438 + 812) (1208925819614639963742838 + 812) * ((8340127982 / 10^9)/2))
    (17912410617130043438954472355378 / 10^36) (708895975393748818166674048910583 / 10^36)
    (52825043 / 10^14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine include_tail ?_ ht.le ?_ <;> norm_num

end leanSphincs.QuantumBytes
