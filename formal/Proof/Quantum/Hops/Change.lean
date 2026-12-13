/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.HistoryMass

/-!
# One-sided change of event mass under an isometry

For a positive input and an isometry U the event loss is at most
a times the input trace plus the squared chord divided by 4a. This
weighted form adds directly over adaptive branches and allows a
trace-decreasing continuation.
-/

@[expose] public section
open Quantum Matrix
open scoped ENNReal ComplexOrder
namespace leanSphincs.QuantumProof.Change
variable {X : Type} [Fintype X] [DecidableEq X] {ι : Type*} {Y : ι → Type*}
  [∀ i, Fintype (Y i)]

noncomputable def test (a : ℝ) (U : Matrix X X ℂ) : Matrix X X ℂ :=
  ((1+a : ℝ) : ℂ) • (1 : Matrix X X ℂ) - ((1-a : ℝ) : ℂ) • U

theorem difference (a : ℝ) (U M : Matrix X X ℂ) :
    MatrixMap.conj (test a U) M - MatrixMap.conj (test (-a) U) M =
      ((4*a : ℝ) : ℂ) • (M - MatrixMap.conj U M) := by
  simp only [test, MatrixMap.conj_apply, conjTranspose_sub, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_add, map_add, map_sub, map_one, map_neg, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  module

theorem trace_test (a : ℝ) {U : Matrix X X ℂ} (hu : Uᴴ * U = 1)
    {M : Matrix X X ℂ} (hm : M.PosSemidef) :
    (MatrixMap.conj (test a U) M).trace.re ≤
      4*a^2*M.trace.re + (MatrixMap.conj (1-U) M).trace.re := by
  have he : (MatrixMap.conj (test a U) M).trace +
      ((a^2 : ℝ) : ℂ) * (MatrixMap.conj (1-U) M).trace =
      ((4*a^2 : ℝ) : ℂ) * M.trace + (MatrixMap.conj (1-U) M).trace := by
    have ht : (U * M * Uᴴ).trace = M.trace := by
      rw [trace_mul_cycle, hu, Matrix.one_mul]
    simp only [test, MatrixMap.conj_apply, conjTranspose_sub, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, ht]
    push_cast
    ring
  have h := congrArg Complex.re he
  simp only [Complex.add_re, Complex.re_ofReal_mul] at h
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg a)
    (Complex.nonneg_iff.mp ((MatrixMap.isCP_conj (1-U)).posSemidef hm).trace_nonneg).1)) h.le

theorem branch_le (p : DSubInstrument X ι Y) (a : ℝ) (ha : 0 ≤ a)
    (U : Matrix X X ℂ) {M : Matrix X X ℂ} (hm : M.PosSemidef) (r : ι) :
    ENNReal.ofReal (4*a) * ENNReal.ofReal (p.branch r M).trace.re ≤
      ENNReal.ofReal (4*a) * ENNReal.ofReal (p.branch r (MatrixMap.conj U M)).trace.re +
        ENNReal.ofReal (p.branch r (MatrixMap.conj (test a U) M)).trace.re := by
  have he := congrArg (fun N => (p.branch r N).trace.re) (difference a U M)
  simp only [map_sub, map_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul] at he
  have h := p.trace_re_branch_apply_nonneg r ((MatrixMap.isCP_conj (test (-a) U)).posSemidef hm)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith

theorem event_le (p : DSubInstrument X ι Y) (a : ℝ) (ha : 0 ≤ a)
    {U : Matrix X X ℂ} (hu : Uᴴ * U = 1) {ρ ρ' : SubState X}
    (hρ : ρ'.matrix = MatrixMap.conj U ρ.matrix)
    (g : ι → ℝ≥0∞) (hg : ∀ i, g i ≤ 1) :
    ENNReal.ofReal (4*a) * outcomeMass p ρ g ≤
      ENNReal.ofReal (4*a) * outcomeMass p ρ' g +
        (ENNReal.ofReal (4*a^2) * ENNReal.ofReal ρ.matrix.trace.re +
          ENNReal.ofReal (MatrixMap.conj (1-U) ρ.matrix).trace.re) := by
  have ht := p.isCPTNIFamily.tsum_ofReal_trace_re_le
    ((MatrixMap.isCP_conj (test a U)).posSemidef ρ.posSemidef)
  have hb := (ENNReal.ofReal_le_ofReal (trace_test a hu ρ.posSemidef)).trans
    ENNReal.ofReal_add_le
  rw [ENNReal.ofReal_mul (by positivity)] at hb
  refine le_trans ?_ (add_le_add le_rfl (ht.trans hb))
  rw [outcomeMass, outcomeMass, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← tsum_add, hρ]
  refine tsum_le_tsum fun r => ?_
  rw [← mul_assoc, ← mul_assoc]
  refine (mul_le_mul_left (branch_le p a ha U ρ.posSemidef r) (g r)).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right' (hg r))

end leanSphincs.QuantumProof.Change
