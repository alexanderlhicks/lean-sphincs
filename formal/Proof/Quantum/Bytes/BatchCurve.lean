/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.AllHistory
public import Proof.Quantum.Bytes.Alignment

/-!
# Curvature for a complete parallel execution

The rank sum controls a chord between normalized endpoint distributions.
One endpoint rejects. This gives a clamped quadratic improvement in success
without dividing the execution into blocks or assuming a regular width schedule.
-/

@[expose] public section
open Quantum QuantumRuntime Matrix
open scoped ENNReal Kronecker ComplexOrder
open _root_.AllowedTable
namespace leanSphincs.QuantumProof
open QuantumGame Hybrid Routed Ledger Certificate QuantumBound
noncomputable section
variable [Params] {B L : ℕ}
namespace Batch
local instance (B L : ℕ) : DecidableEq (Table B L) := Fintype.decidablePiFintype

theorem event_sum {Z : QReg → Type}
    (x : QuantumComp LocalSig.instruments (spec B) Z (QReg.of Unit))
    (accept : History × (Σ A, Z A) → Bool) (s : Steps B (Reg B L)) :
    event x accept s =
      ∑' b, if accept b then ENNReal.ofReal (((runWithRuntimeHistory (spec := spec B)
        LocalSig.Interp.instruments (fun _ _ h => h) advance (init B L) s x start).branch b
        (joint B L).matrix).trace.re) else 0 := by
  rw [event, QuantumComp.historyEventMass_eq_branchWeight, DSubInstrument.branchWeight_eq_tsum,
    runWithRuntimeHistory_eq]

omit [Params] in
theorem success_of_chord {p : ℝ≥0∞} (hp : p ≤ 1) {c : ℚ} (hc : 0 ≤ c)
    (hd : ENNReal.ofReal ((Real.sqrt (1 - (0 : ℝ)) - Real.sqrt (1 - p.toReal)) ^ 2 +
      (Real.sqrt 0 - Real.sqrt p.toReal) ^ 2) ≤ ENNReal.ofReal ((c : ℝ) / 2 ^ 144)) :
    p ≤ ENNReal.ofReal (curved 0 1 c) := by
  let P (i : ℕ) := if i = 0 then p.toReal else 0
  have hb (i : ℕ) : 0 ≤ P i ∧ P i ≤ 1 := by
    unfold P
    split
    · exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (by norm_num)
        (by rw [ENNReal.ofReal_one]; exact hp)⟩
    · norm_num
  have h := curvature_le 0 1 c hc P hb (by
    intro i hi
    have : i = 0 := by norm_num at hi; omega
    subst i
    have h := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ (c : ℝ) / 2 ^ 144 by positivity)).mp hd
    rw [← neg_sub (Real.sqrt (1 - p.toReal)), neg_sq, ← neg_sub (Real.sqrt p.toReal), neg_sq] at h
    norm_num [P] at h ⊢
    exact h) (by simp [P])
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp)).symm.le.trans
    (ENNReal.ofReal_le_ofReal h)

/-- Charge all selected ranks once, with work and rounds bounded on every branch. -/
theorem event_curved (v : Visible signatureLimit L) {Z : QReg → Type}
    (x : QuantumComp LocalSig.instruments (spec B) Z (QReg.of Unit))
    (accept : History × (Σ A, Z A) → Bool) (shape : KeyShape) {u : ℚ}
    (hg : DensityBound v u) (hx : x.Lossless LocalSig.Interp.instruments)
    {d Q : ℕ} (hd : x.IsQueryChargeBound (fun i => (select i).toNat) d)
    (hq : x.IsQueryChargeBound width Q) (reject : event x accept (ref B v) = 0)
    {c : ℚ} (hc : 0 ≤ c) (hcost : rate v u ≤ ENNReal.ofReal ((c : ℝ) / 2^144)) :
    event x accept (real B v) ≤ ENNReal.ofReal (curved 0 1 (d * (c * Q))) := by
  have hl : ∀ h i, (ref B v h i).Lossless := by
    intro h i
    cases i with
    | inl j => exact (reference B v).lossless h j
    | inr k => exact SubInstrument.lossless_ofIsometry _ (isometry B v h k)
  have hr : ∀ h i, (real B v h i).Lossless := by
    intro h i
    cases i with
    | inl j => exact (planted B v).lossless h j
    | inr k =>
      exact SubInstrument.lossless_ofIsometry _ (conjTranspose_tableOracle_mul_self (readReal B v h k))
  have gap := blockChord_ofReal_le (spec := spec B) LocalSig.Interp.instruments
    select (fun _ _ h => h) advance (init B L) (ref_branch B v) (real_branch B v) (same B v)
    hl hr x hx start (joint B L).posSemidef (normalized B L) accept
  dsimp only at gap
  rw [← event_sum, ← event_sum, reject, ENNReal.toReal_zero] at gap
  refine success_of_chord (event_le_one v x accept) (by positivity) (gap.trans ?_)
  let σ := initial (allowed v) (available (B := B) v shape hg)
  let ρ := (SubState.basis ()).prod σ
  have he : (liftTable B v).amplifyLeft Unit ρ.matrix = (joint B L).matrix := by
    change (liftTable B v).amplifyLeft Unit ((SubState.basis ()).matrix ⊗ₖ σ.matrix) = _
    rw [MatrixMap.amplifyLeft_kronecker]
    exact congrArg (fun M => (SubState.basis ()).matrix ⊗ₖ M)
      (initial_eq (G := HiddenTable) (allowed v) (available (B := B) v shape hg))
  have sum := rankKrausWeight_root_sum_le_of_rounds_points (spec := spec B)
    LocalSig.Interp.instruments (fun _ _ h => h) advance σ (small B v) select
    (init B L) (ref B v) (liftTable B v) (sim B v)
    (fun h i r => refOp B v h i r - realOp B v h i r) (rate v u) width
    (price B v shape hg) hd hq start ρ.posSemidef
  erw [he] at sum
  refine (pow_le_pow_left' sum 2).trans ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, inv_mul_cancel₀
    (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hs : ENNReal.ofReal ρ.matrix.trace.re ≤ 1 := ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one
  refine (mul_le_mul_right (mul_le_mul hcost (mul_le_of_le_one_right' hs) bot_le bot_le) _).trans_eq ?_
  push_cast
  rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_natCast Q,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end Batch

namespace AllHistory
open ByteQrom
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Average the clamped endpoint bound over every tape, after point and round
charges have been proved on the adaptive history. -/
theorem parallel_curved_cut (shape : KeyShape) (life : Lifetime) (read : Candidate → SignedMessage)
    (a : Attacker B E) (b : Budget) (hw : L ≤ digestAttemptLimit) {c : ℚ}
    (hc : Certified 4 2 c) (agree : PlantedAgreement L read a b) :
    P_cut (a.compile read b) L ≤ ENNReal.ofReal
      (curved 0 1 (((b.rounds + 812 : ℕ) : ℚ) * (c * (b.total + 812 : ℕ)))) := by
  let d := b.rounds + 812
  let Q := b.total + 812
  let C (x : Logs) := (d : ℚ) * (allCost 4 2 x * Q)
  have hn (x : Logs) : 0 ≤ allCost 4 2 x :=
    div_nonneg (mul_nonneg (by norm_num) (le_max_of_le_left (by norm_num))) (sq_nonneg _)
  have hp (x : Logs) : 0 ≤ C x := mul_nonneg (by positivity) (mul_nonneg (hn _) (by positivity))
  refine mean_cut shape _ hw (fun x => curved 0 1 (C x)) _ ?_ ?_
  · have hmean : ∑ x : Logs, C x ≤ (Fintype.card Logs : ℚ) * (d * (c * Q)) := by
      unfold C
      rw [← Finset.mul_sum, ← Finset.sum_mul, mul_left_comm (Fintype.card Logs : ℚ), ← mul_assoc _ c]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    have h := Ledger.average 0 1 (fun _ : Logs => True) _ hp 0 (d * (c * Q))
      (by norm_num) (by simp) (by simpa using hmean)
    simpa [Ledger.envelope, d, Q] using h
  intro t ω
  cases isEmpty_or_nonempty E with
  | inl h => rw [Hybrid.empty]; exact zero_le
  | inr h =>
    let u := visibleOf t ω
    let x := toLeafComp (a.roundRun read u.publicKey b)
    let report := fun z : History × (Σ A, QuantumComp₂.Leaf (RoundWorkspace B E) Outcome A) =>
      Outcome.win z.2.2.2 z.1.1
    have hr := Batch.ref_zero u x report (available u shape (density u shape life))
      (RoundReplay.fixed shape u (visibleOf_wellFormed t ω) read a b)
    exact (agree t ω).trans (Batch.event_curved u x report shape (density u shape life)
      (a.roundRun_lossless read _ b) (a.roundRun_budget shape read _ b .rounds)
      (a.roundRun_budget shape read _ b .points) hr (hn _) (rate_le u shape life))

end AllHistory

end
end leanSphincs.QuantumProof
