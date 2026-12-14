/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.ManyLimited
public import Statements.RootSecurity

/-!
# Automated multi-user security with bounded auxiliary searches

The exceptional probability covers the entire shared table. Charging it once
allows a simulation with at most 768,000 WOTS+C trials at each layer.
The challenge signer, game, oracle interfaces and signing limits are unchanged.
-/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.QuantumBytes
open ByteQrom QuantumProof QuantumBound QuantumProof.AllHistory

variable {n B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
attribute [local instance] automatedUsersKey

/-- Work and rounds for auxiliary keys. Each request conservatively pays for
a fresh derivation from the same seed followed by a bounded signature. -/
def automatedOverhead (n requests : ℕ) : ℕ :=
  (n-1) * 144703488 + requests * (144703488 + 2446149)

theorem Many.limited_resources (b : Budget) {s w d : ℕ}
    (hs : b.requests ≤ s) (hw : b.total ≤ w) (hd : b.rounds ≤ d) :
    Many.workWith Many.fast n b ≤ w + automatedOverhead n s ∧
    Many.depthWith Many.fast n b ≤ d + automatedOverhead n s := by
  have ha := Nat.mul_le_mul_left (n-1) (show Aux.keyCost ≤ 144703488 from
    Aux.keyCost_le.trans (by decide +kernel))
  have hr := Nat.mul_le_mul hs (show Many.fast.limit ≤ 144703488 + 2446149 by decide +kernel)
  unfold Many.workWith Many.depthWith automatedOverhead
  omega

theorem automated_limited_serial (a : Adversary (Fin n) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (k q : ℕ)
    (hq : Many.workWith Many.fast n b ≤ q) :
    hashMass .automated a b ≤ n * rootBound automated q
      (curved k (q + verifyCalls) (6039929382 / 10^9)) + (2 : ℝ≥0∞)⁻¹ ^ 176 := by
  refine (Many.discard a b).trans (add_le_add ?_ le_rfl)
  refine (Finset.sum_le_sum fun j _ => Many.limited_target a b wide j
    (decode .automated) (agreement .automated)
    (rootBound automated q (curved k (q + verifyCalls) (6039929382 / 10^9))) ?_).trans (by simp)
  intro seeds
  let x := Many.reduceWith Many.fast KeyShape.automated wide j seeds (decode .automated) a b
  have cap : ∀ pk, (x.main pk).Within q b.requests := fun pk =>
    (Many.withinWith Many.fast KeyShape.automated wide j seeds (decode .automated) a b pk).mono hq
  exact ByteQrom.finish KeyShape.automated
    (Swaps.root_stop_le_exch x (by rw [digestBits_eq]; decide) cap) cap
    (Overflow.automated_le x)
    (serial_cut KeyShape.automated ⟨by decide, by decide⟩ cap k (by decide)
      Certificate.automated_serial_mean)

theorem automated_limited_parallel (a : Adversary (Fin n) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (q d : ℕ)
    (hq : Many.workWith Many.fast n b ≤ q) (hd : Many.depthWith Many.fast n b ≤ d) :
    hashMass .automated a b ≤ n * rootBound automated q
      (Batch.weight (d + 812) (q + 812) * ((8165926907 / 10^9)/2)) + (2 : ℝ≥0∞)⁻¹ ^ 176 := by
  refine (Many.discard a b).trans (add_le_add ?_ le_rfl)
  refine (Finset.sum_le_sum fun j _ => Many.limited_target a b wide j
    (decode .automated) (agreement .automated)
    (rootBound automated q (Batch.weight (d + 812) (q + 812) * ((8165926907 / 10^9)/2))) ?_).trans (by simp)
  intro seeds
  let x := Many.reduceWith Many.fast KeyShape.automated wide j seeds (decode .automated) a b
  have cap : ∀ pk, (x.main pk).Within q b.requests := fun pk =>
    (Many.withinWith Many.fast KeyShape.automated wide j seeds (decode .automated) a b pk).mono hq
  refine ByteQrom.finish KeyShape.automated
    (Swaps.root_stop_le_exch x (by rw [digestBits_eq]; decide) cap)
    cap (Overflow.automated_le x) ?_
  refine (Many.cutWith Many.fast KeyShape.automated wide j seeds (decode .automated) a b
    ⟨by decide, by decide⟩ (by decide) Certificate.automated_parallel_mean).trans ?_
  unfold Batch.weight
  gcongr

private theorem include_tail {x : ℝ≥0∞} {z y : ℝ} (hz : 0 ≤ z)
    (hx : x ≤ ENNReal.ofReal z) (h : 64 * z + (2 : ℝ)⁻¹ ^ 176 < y) :
    (↑(64 : ℕ) : ℝ≥0∞) * x + (2 : ℝ≥0∞)⁻¹ ^ 176 < ENNReal.ofReal y := by
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_right hx _) le_rfl) ?_
  have ht : ENNReal.ofReal (64 * z + (2 : ℝ)⁻¹ ^ 176) < ENNReal.ofReal y :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr h
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)] at ht
  norm_num only [ENNReal.ofReal_ofNat, Nat.cast_ofNat] at ht ⊢
  exact ht

theorem automated_limited_64_work64 (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^64)
    (hs : b.requests ≤ 2087040000) :
    hashMass .automated a b < ENNReal.ofReal (6096215 / 10^9) := by
  have hh : automatedOverhead 64 2087040000 = 307107187520799744 := by decide +kernel
  have hr := Many.limited_resources (n := 64) b hs hw (le_refl b.rounds)
  rw [hh] at hr
  refine (automated_limited_serial a b wide 12 18753851261230351360 hr.1).trans_lt ?_
  have ht := encloseRoot automated 18753851261230351360
    (curved 12 (18753851261230351360 + verifyCalls) (6039929382 / 10^9))
    (7405867590863744892061771327 / 10^36) (9759775210718501626481167270318511 / 10^36)
    (9525335673 / 10^14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine include_tail ?_ ht.le ?_ <;> norm_num

theorem automated_limited_64_work66 (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^66) (hd : b.rounds ≤ 2^40)
    (hs : b.requests ≤ 2087040000) :
    hashMass .automated a b < ENNReal.ofReal (533269 / 10^9) := by
  have hh : automatedOverhead 64 2087040000 = 307107187520799744 := by decide +kernel
  have hr := Many.limited_resources (n := 64) b hs hw hd
  rw [hh] at hr
  refine (automated_limited_parallel a b wide 74094083482359006208 307108287032427520 hr.1 hr.2).trans_lt ?_
  have ht := encloseRoot automated 74094083482359006208
    (Batch.weight (307108287032427520 + 812) (74094083482359006208 + 812) * ((8165926907 / 10^9)/2))
    (14720497050899176874926720018 / 10^36) (2886560000880422123734224741961706 / 10^36)
    (833231363 / 10^14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine include_tail ?_ ht.le ?_ <;> norm_num

theorem automated_limited_64_work72 (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^72) (hd : b.rounds ≤ 2^40)
    (hs : b.requests ≤ 2087040000) :
    hashMass .automated a b < ENNReal.ofReal (33989908 / 10^9) := by
  have hh : automatedOverhead 64 2087040000 = 307107187520799744 := by decide +kernel
  have hr := Many.limited_resources (n := 64) b hs hw hd
  rw [hh] at hr
  refine (automated_limited_parallel a b wide 4722673590057166013440 307108287032427520 hr.1 hr.2).trans_lt ?_
  have ht := encloseRoot automated 4722673590057166013440
    (Batch.weight (307108287032427520 + 812) (4722673590057166013440 + 812) * ((8165926907 / 10^9)/2))
    (117523488546775467697553001998 / 10^36) (23045322452771976918917456968474453 / 10^36)
    (53109230370 / 10^14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine include_tail ?_ ht.le ?_ <;> norm_num

theorem automated_limited_64_work80 (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^80) (hd : b.rounds ≤ 2^40)
    (hs : b.requests ≤ 4096) :
    hashMass .automated a b < ENNReal.ofReal (48695 / 10^9) := by
  have hh : automatedOverhead 64 4096 = 611841232896 := by decide +kernel
  have hr := Many.limited_resources (n := 64) b hs hw hd
  rw [hh] at hr
  refine (automated_limited_parallel a b wide 1208925819615241015939072 1711352860672 hr.1 hr.2).trans_lt ?_
  have ht := encloseRoot automated 1208925819615241015939072
    (Batch.weight (1711352860672 + 812) (1208925819615241015939072 + 812) * ((8165926907 / 10^9)/2))
    (1880314676982823353862672949835 / 10^36) (870387540561449906827415044857172 / 10^36)
    (76085122 / 10^14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine include_tail ?_ ht.le ?_ <;> norm_num

end leanSphincs.QuantumBytes
