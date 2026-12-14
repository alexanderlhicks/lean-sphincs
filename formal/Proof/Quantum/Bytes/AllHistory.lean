/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Certificate.FullMoment
public import Proof.Quantum.Bytes.Endpoint

/-! # Serial and parallel comparison on every disclosure history -/

@[expose] public section
open Quantum
open scoped ENNReal
namespace leanSphincs.QuantumProof.AllHistory
open QuantumGame Certificate Ledger QuantumBound Routed Hybrid
open Cslib.Probability.PMF (uniformOfFintype)

variable [Params] {B L : ℕ} {E : Type} [Fintype E] [DecidableEq E]

def limit : ℚ := signatureLimit / (2 : ℚ)^38

structure Lifetime : Prop where
  pos : 0 < signatureLimit
  small : signatureLimit < 2^38

variable (v : Visible signatureLimit L)

theorem density (shape : KeyShape) (life : Lifetime) : DensityBound v limit := by
  have h := Rat.cast_le (K := ℝ) |>.mpr (density_all shape v.tape)
  push_cast at h
  have hp : (1 : ℝ) ≤ signatureLimit := by exact_mod_cast life.pos
  have hl : (signatureLimit : ℝ) < 2^38 := by exact_mod_cast life.small
  constructor <;> unfold limit <;> push_cast <;> linarith

theorem serial_le (shape : KeyShape) :
    serialCost v limit ≤ allCost 2 3 (ledger v.tape) := by
  unfold serialCost allCost allFactor limit
  rw [Fintype.card_fin]
  refine div_le_div_of_nonneg_right (max_le ?_ ?_) (sq_nonneg _)
  · linarith [le_max_left (3 : ℚ) (cover (ledger v.tape))]
  · exact mul_le_mul_of_nonneg_left ((coverage_le_cover shape.forsTrees_eq v.tape).trans
      (le_max_right _ _)) (by norm_num)

theorem rate_le (shape : KeyShape) (life : Lifetime) :
    Batch.rate v limit ≤ ENNReal.ofReal ((allCost 4 2 (ledger v.tape) : ℝ) / 2^144) := by
  refine max_le (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
  · exact_mod_cast (serial_le v shape).trans (show allCost 2 3 (ledger v.tape) ≤
        allCost 4 2 (ledger v.tape) by
      unfold allCost
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have h := le_max_left (2 : ℚ) (cover (ledger v.tape))
      have g := le_max_right (2 : ℚ) (cover (ledger v.tape))
      rcases le_total 3 (cover (ledger v.tape)) with l|l
      · rw [max_eq_right l]; linarith
      · rw [max_eq_left l]; linarith)
  have hd := density v shape life
  have hb : (0 : ℝ) ≤ limit := (by norm_num : (0 : ℝ) ≤ 1 / 2^144).trans hd.label
  have hu := sub_pos.mpr hd.lt
  have hf : 0 < (1 - (limit : ℝ))^2 := by positivity
  have hs : (1 - (limit : ℝ))^2 ≤ 1 - limit := by nlinarith
  have ho : overlapFactor limit * (1 - (limit : ℝ))^2 ≤ 4 := by
    have hsq := Real.sq_sqrt hu.le
    have hr := Real.sqrt_nonneg (1 - (limit : ℝ))
    unfold overlapFactor
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [hs, hsq, hb, hr, sq_nonneg (1 - Real.sqrt (1 - (limit : ℝ)))]
  have he : (allFactor (Fintype.card (Fin signatureLimit)) : ℝ) = (1 - (limit : ℝ))^2 := by
    rw [Fintype.card_fin]; unfold allFactor limit; push_cast; rfl
  unfold allCost
  rw [Rat.cast_div, he, le_div_iff₀ hf, Rat.cast_mul, Rat.cast_max, Rat.cast_ofNat, Rat.cast_ofNat]
  rw [max_mul_of_nonneg _ _ hf.le]
  apply max_le
  · nlinarith only [hs,hb,ho,le_max_left (2 : ℝ) (cover (ledger v.tape) : ℝ)]
  · have hc : 0 ≤ (coverage v.tape : ℝ) := by unfold coverage; positivity
    have hh : (coverage v.tape : ℝ) ≤ cover (ledger v.tape) := by
      exact_mod_cast coverage_le_cover shape.forsTrees_eq v.tape
    nlinarith only [hh, le_max_right (2 : ℝ) (cover (ledger v.tape) : ℝ),
      mul_le_mul_of_nonneg_right ho hc]

abbrev Logs := Log signatureLimit subtreeHeight

def Certified (a t c : ℚ) : Prop :=
  ∑ f : Logs, allCost a t f ≤ (Fintype.card Logs : ℚ) * c

theorem serial_visible (shape : KeyShape) (life : Lifetime)
    {a : Adversary B E} {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (k : ℕ) (wf : v.WellFormed) :
    (plantRuntime B v).eventMass Outcome.win a ≤
      ENNReal.ofReal (curved k (q + verifyCalls) (allCost 2 3 (ledger v.tape))) := by
  cases isEmpty_or_nonempty E with
  | inl h => rw [Hybrid.empty]; exact zero_le
  | inr h =>
    have hd := density v shape life
    have ha : Available B v := available v shape hd
    have hw := Routed.rank v ha (Routed.charge v shape hd) a
    have hr := Routed.reject v a ha (Routed.fixed shape v
      (Terminal.replay _ shape wf) a)
    have hn : 0 ≤ serialCost v limit :=
      div_nonneg (le_max_of_le_left (by norm_num)) (sq_nonneg _)
    rw [actual]
    refine (Hybrid.bound (init B L) (Routed.reference B v) (planted B v) _
      (joint B L).posSemidef (normalized B L) _ (Routed.common B v) (compile_lossless a _)
      (q + verifyCalls) k (budget shape cap _) _ hn hw hr).trans ?_
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (curved_mono k (q + verifyCalls)
      hn (serial_le v shape)))

theorem mean_cut (shape : KeyShape) (a : Adversary B E) (hw : L ≤ digestAttemptLimit)
    (f : Logs → ℚ) (C : ℚ)
    (hm : Matching.mean (uniformOfFintype Logs) (fun x => ENNReal.ofReal (f x)) ≤ ENNReal.ofReal C)
    (hp : ∀ t : Tape signatureLimit L, ∀ ω,
      (plantRuntime B (visibleOf t ω)).eventMass Outcome.win a ≤ ENNReal.ofReal (f (ledger t))) :
    P_cut a L ≤ ENNReal.ofReal C := by
  rw [Matching.cut_eq_plant _ hw (PlantLaw.uniformCoords (PlantLaw.graphLaw shape B L))]
  rw [← keptEquiv_landIdx_law signatureLimit L, Matching.mean_map] at hm
  refine le_trans (tsum_le_tsum fun t => mul_le_mul_right ?_ _) hm
  dsimp only
  change Matching.mean (visibleGiven t) _ ≤ _
  rw [visibleGiven, Matching.mean_map, Matching.mean]
  refine le_trans (tsum_le_tsum fun ω => mul_le_mul_right (hp t ω) _) ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem serial_cut (shape : KeyShape) (life : Lifetime) {a : Adversary B E}
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) (k : ℕ)
    (hw : L ≤ digestAttemptLimit) {c : ℚ} (hc : Certified 2 3 c) :
    P_cut a L ≤ ENNReal.ofReal (curved k (q + verifyCalls) c) := by
  refine mean_cut shape a hw (fun x => curved k (q + verifyCalls) (allCost 2 3 x)) _
    ?_ (fun t ω => serial_visible _ shape life cap k (visibleOf_wellFormed t ω))
  have hn (x : Logs) : 0 ≤ allCost 2 3 x := div_nonneg
    (mul_nonneg (by norm_num) (le_max_of_le_left (by norm_num))) (sq_nonneg _)
  have h := Ledger.average k (q + verifyCalls) (fun _ : Logs => True) _ hn 0 c
    (by norm_num) (by simp) (by simpa [Certified] using hc)
  simpa [Ledger.envelope] using h

open ByteQrom

theorem parallel_cut (shape : KeyShape) (life : Lifetime) (read : Candidate → SignedMessage)
    (a : Attacker B E) (b : Budget) (hw : L ≤ digestAttemptLimit) {c : ℚ}
    (hc : Certified 4 2 c) (agree : PlantedAgreement L read a b) :
    P_cut (a.compile read b) L ≤ ENNReal.ofReal
      ((Batch.weight (b.rounds + 812) (b.total + 812) * (c/2) : ℚ) : ℝ) := by
  let d := b.rounds + 812
  let Q := b.total + 812
  let w := (d : ℚ) * ((1 : ℚ) / 2^144 * Q)
  have hw0 : 0 ≤ w := by unfold w; positivity
  have he : Batch.weight d Q * (c / 2) = w * c := by unfold w Batch.weight; ring
  rw [he]
  refine mean_cut shape _ hw (fun x => w * allCost 4 2 x) _ ?_ ?_
  · apply Ledger.mean_le
    · exact fun x => mul_nonneg hw0 (div_nonneg
        (mul_nonneg (by norm_num) (le_max_of_le_left (by norm_num))) (sq_nonneg _))
    rw [← Finset.mul_sum, mul_left_comm (Fintype.card Logs : ℚ)]
    exact mul_le_mul_of_nonneg_left hc hw0
  intro t ω
  let u := visibleOf t ω
  let x := toLeafComp (a.roundRun read u.publicKey b)
  have h := Batch.event_le_of_fixed u x (fun z => Outcome.win z.2.2.2 z.1.1)
    shape (density u shape life) (a.roundRun_budget shape read _ b .rounds)
    (a.roundRun_budget shape read _ b .points)
    (RoundReplay.fixed shape u (visibleOf_wellFormed t ω) read a b)
  refine (agree t ω).trans (h.trans ?_)
  refine (mul_le_mul_right (mul_le_mul_left (rate_le u shape life) _) _).trans_eq ?_
  change (d : ℝ≥0∞) * (_ * (Q : ℝ≥0∞)) = _
  have hpos : 0 ≤ (allCost 4 2 (ledger u.tape) : ℝ) := by
    exact_mod_cast (show 0 ≤ allCost 4 2 (ledger u.tape) from div_nonneg
      (mul_nonneg (by norm_num) (le_max_of_le_left (by norm_num))) (sq_nonneg _))
  rw [← ENNReal.ofReal_natCast Q, ← ENNReal.ofReal_natCast d,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change _ = ((w * allCost 4 2 (ledger u.tape) : ℚ) : ℝ)
  unfold w
  push_cast
  ring

end leanSphincs.QuantumProof.AllHistory
