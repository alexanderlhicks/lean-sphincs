/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.BatchRuntime

/-!
# A parallel structural bound averaged over the disclosure ledger

The parallel price is at most twice the certified serial coefficient on the
same tape. This allows a linear depth-times-points estimate with the original
load threshold and certificates.
-/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.QuantumProof.Batch
open Hybrid Certificate Ledger Routed QuantumBound
open Cslib.Probability.PMF (uniformOfFintype)
variable [Params] {L : ℕ} (v : Visible signatureLimit L)

theorem overlap_scaled (shape : KeyShape) :
    overlapFactor ceiling * (1 - ceiling)^2 ≤ 4 := by
  have hb : 0 ≤ ceiling := by unfold ceiling; positivity
  have hu := sub_pos.mpr (ceiling_lt shape)
  have hsq := Real.sq_sqrt hu.le
  have hr := Real.sqrt_nonneg (1 - ceiling)
  have he : (1 - ceiling)^2 ≤ 1 - ceiling := by nlinarith
  unfold overlapFactor
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith only [he, hsq, hb, hr, sq_nonneg (1 - Real.sqrt (1 - ceiling))]

theorem rate_le (shape : KeyShape) :
    rate v sevenLimit ≤ ENNReal.ofReal (2 * (cost (ledger v.tape) : ℝ) / 2^144) := by
  have hk : 0 ≤ (kappa v.tape : ℝ) := by exact_mod_cast kappa_nonneg v.tape
  have hh : (kappa v.tape : ℝ) ≤ cost (ledger v.tape) := by exact_mod_cast kappa_le shape v.tape
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity : (0 : ℝ) ≤ 2^144)))
  refine max_le (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (show (kappa v.tape : ℝ) ≤ 2 * (kappa v.tape : ℝ) by linarith) (by positivity)))
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
  unfold kappa Ledger.factor
  have he : (sevenLimit : ℝ) = ceiling := by unfold sevenLimit ceiling; push_cast; rfl
  rw [he]
  simp only [Rat.cast_div, Rat.cast_max, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_one]
  rw [← mul_div_assoc]
  have hc : 0 ≤ (coverage v.tape : ℝ) := by unfold coverage; positivity
  have hf : 0 < (1 - ceiling)^2 := pow_pos (sub_pos.mpr (ceiling_lt shape)) _
  have hb : (1 - ceiling)^2 ≤ 1 := by
    have hz : 0 ≤ ceiling := by unfold ceiling; positivity
    exact pow_le_one₀ (sub_pos.mpr (ceiling_lt shape)).le (by linarith)
  change _ ≤ 2 * max 6 (2 * (coverage v.tape : ℝ)) / (1 - ceiling)^2
  apply max_le
  · rw [le_div_iff₀ hf]
    have hm := le_max_left (6 : ℝ) (2 * (coverage v.tape : ℝ))
    nlinarith only [hb, hm, overlap_scaled shape]
  · rw [le_div_iff₀ hf]
    have hm := le_max_right (6 : ℝ) (2 * (coverage v.tape : ℝ))
    nlinarith only [hm, mul_le_mul_of_nonneg_right (overlap_scaled shape) hc]


def weight (d Q : ℕ) : ℚ := (d : ℚ) * (2 / 2^144 * Q)

def envelope {n r : ℕ} (d Q : ℕ) (f : Log n r) : ℚ :=
  if Good f then weight d Q * cost f else 1

omit [Params] in
theorem average {n r : ℕ} {P : Profile} (cert : Certified n r P) (d Q : ℕ) :
    Matching.mean (uniformOfFintype (Log n r)) (fun f => ENNReal.ofReal (envelope d Q f)) ≤
      ENNReal.ofReal ((P.tau + weight d Q * P.coeff : ℚ) : ℝ) := by
  let X := Log n r
  let good := Finset.univ.filter (fun f : X => Good f)
  let bad := Finset.univ.filter (fun f : X => ¬Good f)
  have hw : 0 ≤ weight d Q := by unfold weight; positivity
  have hb : (bad.card : ℚ) ≤ P.tau * Fintype.card X := by
    rw [show Fintype.card X = (2 ^ r)^n by simp [X, Log], Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact cert.bad
  have cg : ∑ f ∈ good, cost f ≤ (good.card : ℚ) * P.coeff := by
    have hg := cert.good
    rw [← Finset.sum_filter] at hg
    unfold cost
    rw [← Finset.sum_div, div_le_iff₀ cert.pos, mul_assoc]
    exact hg
  have hc (f : X) : 0 ≤ cost f :=
    div_nonneg (le_max_of_le_left (by norm_num)) cert.pos.le
  have hn : 0 ≤ P.coeff := by
    have hlt : (bad.card : ℚ) < Fintype.card X :=
      hb.trans_lt (mul_lt_of_lt_one_left (by positivity) cert.tau)
    have hne : 0 < (good.card : ℚ) := by
      have hs : (good.card : ℚ) + bad.card = Fintype.card X := by
        unfold good bad
        rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ]
      linarith
    exact nonneg_of_mul_nonneg_right ((Finset.sum_nonneg fun f _ => hc f).trans cg) hne
  apply mean_le
  · intro f
    unfold envelope
    split
    · exact mul_nonneg hw (hc f)
    · norm_num
  have he : ∑ f : X, envelope d Q f = bad.card + weight d Q * ∑ f ∈ good, cost f := by
    have e : (bad.card : ℚ) = ∑ f : X, if ¬Good f then (1 : ℚ) else 0 := by
      rw [← Finset.sum_filter]; simp [bad]
    unfold good
    rw [e, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : Good f <;> simp [envelope,h]
  rw [he, mul_add, mul_comm _ P.tau, mul_left_comm _ (weight d Q)]
  exact add_le_add hb (mul_le_mul_of_nonneg_left (cg.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ good) hn)) hw)

open Quantum QuantumRuntime
variable {B : ℕ} {Z : QReg → Type}
  (x : QuantumComp LocalSig.instruments (spec B) Z (QReg.of Unit))
  (accept : History × (Σ A, Z A) → Bool)

theorem event_le_one : event x accept (real B v) ≤ 1 := by
  rw [event, QuantumComp.historyEventMass_eq_branchWeight, DSubInstrument.branchWeight_eq_tsum]
  let R := runWithRuntimeHistory (spec := spec B) LocalSig.Interp.instruments
    (fun _ _ h => h) advance (init B L) (real B v) x start
  have hh := R.isCPTNIFamily.tsum_ofReal_trace_re_le (joint B L).posSemidef
  unfold R at hh
  rw [runWithRuntimeHistory_eq] at hh
  refine le_trans (tsum_le_tsum ?_) (hh.trans (ENNReal.ofReal_le_one.mpr
    (joint B L).trace_re_le_one))
  intro b
  dsimp only
  split <;> first | exact le_rfl | exact bot_le

theorem pointwise (shape : KeyShape) {d Q : ℕ}
    (hd : x.IsQueryChargeBound (fun i => (select i).toNat) d)
    (hq : x.IsQueryChargeBound width Q)
    (hf : Good (ledger v.tape) → ∀ f : Table B L, (∀ c, f c ∈ allowed v c) →
      sourceMass v x accept (SubState.basis f) = 0) :
    event x accept (real B v) ≤ ENNReal.ofReal (envelope d Q (ledger v.tape)) := by
  unfold envelope
  split
  · rename_i hg
    refine (event_le_of_fixed v x accept shape (seven v shape hg) hd hq (hf hg)).trans ?_
    refine (mul_le_mul_right (mul_le_mul_left (rate_le v shape) _) _).trans_eq ?_
    have hc : 0 ≤ (cost (ledger v.tape) : ℝ) := by
      exact_mod_cast (kappa_nonneg _).trans (kappa_le shape v.tape)
    rw [← ENNReal.ofReal_natCast Q, ← ENNReal.ofReal_natCast d,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold weight
    push_cast
    ring
  · rw [Rat.cast_one, ENNReal.ofReal_one]
    exact event_le_one v x accept

/-- Averaged structural cost of a family of compiled programs. All of the
history-dependent and per-rank premises are discharged before averaging. -/
theorem structural {P : Profile} (shape : KeyShape)
    (cert : Certified signatureLimit subtreeHeight P) {d Q : ℕ}
    (program : Visible signatureLimit P.width →
      QuantumComp LocalSig.instruments (spec B) Z (QReg.of Unit))
    (hd : ∀ u, (program u).IsQueryChargeBound (fun i => (select i).toNat) d)
    (hq : ∀ u, (program u).IsQueryChargeBound width Q)
    (hf : ∀ t : Tape signatureLimit P.width, Good (ledger t) → ∀ ω,
      let u := visibleOf t ω
      ∀ f : Table B P.width, (∀ c, f c ∈ allowed u c) →
        sourceMass u (program u) accept (SubState.basis f) = 0) :
    Matching.mean (tapeLaw signatureLimit P.width) (fun t =>
      Matching.mean (visibleGiven t) (fun u => event (program u) accept (real B u))) ≤
      ENNReal.ofReal ((P.tau + weight d Q * P.coeff : ℚ) : ℝ) := by
  have ha := average cert d Q
  rw [← keptEquiv_landIdx_law signatureLimit P.width, Matching.mean_map] at ha
  refine le_trans (tsum_le_tsum fun t => mul_le_mul_right ?_ _) ha
  dsimp only
  rw [visibleGiven, Matching.mean_map, Matching.mean]
  refine (tsum_le_tsum fun ω => mul_le_mul_right
    (pointwise (visibleOf t ω) _ accept shape (hd _) (hq _) (fun hg => hf t hg ω)) _).trans ?_
  simp only [visibleOf]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end leanSphincs.QuantumProof.Batch
