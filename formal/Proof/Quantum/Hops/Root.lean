/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.HistoryMass
public import QuantumFoundations.MatrixMap.Comparison
public import VCVio.Quantum.Foundations.Hybrid

/-! # Square-root comparison across a classical outcome and a quantum continuation -/

@[expose] public section
open Quantum Matrix
open scoped ENNReal
namespace leanSphincs.QuantumProof.Change

theorem root_event {X : Type} [Fintype X] [DecidableEq X] {ι : Type*} {Y : ι → Type*}
    [∀ i, Fintype (Y i)] (p : DSubInstrument X ι Y)
    {U : Matrix X X ℂ} {ρ ρ' : SubState X}
    (hρ : ρ'.matrix = MatrixMap.conj U ρ.matrix)
    (g : ι → ℝ≥0∞) (hg : ∀ i, g i ≤ 1) :
    outcomeMass p ρ g ^ (2⁻¹ : ℝ) ≤ outcomeMass p ρ' g ^ (2⁻¹ : ℝ) +
      ENNReal.ofReal (MatrixMap.conj (1-U) ρ.matrix).trace.re ^ (2⁻¹ : ℝ) := by
  let D := MatrixMap.conj (1-U) ρ.matrix
  have ht := p.isCPTNIFamily.tsum_ofReal_trace_re_le
    ((MatrixMap.isCP_conj (1-U)).posSemidef ρ.posSemidef)
  unfold outcomeMass
  rw [hρ]
  refine (rpow_inv_two_tsum_le_of_le_add
    (b := fun i => ENNReal.ofReal (p.branch i D).trace.re)
    (a := fun i => ENNReal.ofReal (p.branch i (MatrixMap.conj U ρ.matrix)).trace.re * g i)
    ?_).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ht (by norm_num)))
  intro i
  have h := (p.isCP_branch i).finish_triangle (p.isCPTNIFamily.isTNI i)
    ρ.posSemidef U (1-U)
  rw [add_sub_cancel, MatrixMap.conj_one, LinearMap.id_apply] at h
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine (mul_le_mul_left h _).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right'
    (ENNReal.rpow_le_one (hg i) (by norm_num)))

theorem join (n x y : ℝ≥0∞) :
    (n*x) ^ (2⁻¹ : ℝ) + y ^ (2⁻¹ : ℝ) ≤ ((n+1)*(y+x)) ^ (2⁻¹ : ℝ) := by
  have h := ENNReal.inner_le_Lp_mul_Lq Finset.univ
    (fun i : Fin 2 => (![n,1] i : ℝ≥0∞) ^ (2⁻¹ : ℝ))
    (fun i : Fin 2 => (![x,y] i : ℝ≥0∞) ^ (2⁻¹ : ℝ)) Real.HolderConjugate.two_two
  rw [add_comm y x, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_div,
    rpow_inv_two_rpow_two, ENNReal.one_rpow, one_mul] using h

end leanSphincs.QuantumProof.Change
