/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Generic.AllowedTable
public import Mathlib.Analysis.Matrix.Order

/-!
# Restricting the allowed-answer embedding to the cells of a batch

On cells touched by a fixed tuple of input addresses we substitute the allowed
projection for the embedding. The resulting operator commutes with reading the
tuple. Its overlap with the full embedding loses at most the sum of the individual
deficits, with repeated cells counted once. All inequalities are in matrix order.
-/

@[expose] public section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace AllowedTable.Parallel
noncomputable section
variable {Y C : Type} [Fintype Y] [DecidableEq Y]

/-- Tensor order follows from Schur products of coordinate pullbacks. -/
theorem tensor_mono [Fintype C] (M N : C → Matrix Y Y ℂ)
    (hm : ∀ c, 0 ≤ M c) (hn : ∀ c, M c ≤ N c) : piKron M ≤ piKron N := by
  classical
  let prod (T : C → Matrix Y Y ℂ) (s : Finset C) : Matrix (C → Y) (C → Y) ℂ :=
    of fun f g => ∏ c ∈ s, T c (f c) (g c)
  have step (T : C → Matrix Y Y ℂ) (c : C) (s : Finset C) (hc : c ∉ s) :
      prod T (insert c s) = (T c).submatrix (· c) (· c) ⊙ prod T s := by
    ext f g
    simp [prod, hc]
  suffices h : ∀ s, (prod M s).PosSemidef ∧ prod M s ≤ prod N s from (h Finset.univ).2
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h : prod M ∅ = vecMulVec (fun _ => (1 : ℂ)) (star fun _ => (1 : ℂ)) := by
      ext; simp [prod, vecMulVec_apply]
    exact ⟨h.symm ▸ posSemidef_vecMulVec_self_star _, by simp [prod]⟩
  | @insert c s hc ih =>
    rw [step M c s hc, step N c s hc]
    have a := (nonneg_iff_posSemidef.mp (hm c)).submatrix (fun f : C → Y => f c)
    have b := (nonneg_iff_posSemidef.mp ((hm c).trans (hn c))).submatrix (fun f : C → Y => f c)
    have d := (Matrix.le_iff.mp (hn c)).submatrix (fun f : C → Y => f c)
    refine ⟨a.hadamard ih.1, Matrix.le_iff.mpr ?_⟩
    convert (d.hadamard ih.1).add (b.hadamard (Matrix.le_iff.mp ih.2)) using 1
    ext f g
    simp only [Matrix.add_apply, Matrix.sub_apply, hadamard_apply, submatrix_apply]
    ring

def overlap (A : Finset Y) : ℝ := Real.sqrt ((A.card : ℝ) / Fintype.card Y)

theorem overlap_mem (A : Finset Y) : 0 ≤ overlap A ∧ overlap A ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_le_univ A

theorem cell_lower {A : Finset Y} (h : A.Nonempty) :
    overlap A • cellProj A ≤ (cellProj A)ᴴ * cellEmbed A := by
  let P := cellProj A
  let V := vecMulVec (cellUniform A) (cellUniform A)
  have hV : Vᴴ = V := by simp [V, conjTranspose_vecMulVec]
  have hVP : V * P = V := by
    unfold V P
    rw [vecMulVec_mul, vecMul_cellProj, cellProj_mulVec_cellUniform]
  have hPV : P * V = V := by
    unfold P V
    rw [mul_vecMulVec, cellProj_mulVec_cellUniform]
  have hVV : V * V = V := by
    unfold V
    rw [vecMulVec_mul_vecMulVec, cellUniform_dotProduct_self h, one_smul]
  have hn := posSemidef_conjTranspose_mul_self (P - V)
  rw [conjTranspose_sub, hV, show Pᴴ = P from conjTranspose_cellProj A, sub_mul, mul_sub,
    mul_sub, hVP, hPV, hVV, sub_self, sub_zero, show P * P = P from cellProj_mul_self A] at hn
  apply Matrix.le_iff.mpr
  rw [conjTranspose_cellProj, cellEmbed, mul_add, cellProj_mul_self, mul_vecMulVec,
    mulVec_sub, cellProj_mulVec_univ, cellProj_mulVec_cellUniform, cellUniform_dotProduct_univ,
    sub_vecMulVec, smul_vecMulVec, Complex.coe_smul]
  convert hn.smul (sub_nonneg.mpr (overlap_mem A).2) using 1
  unfold P V overlap
  module

variable [Fintype C] [DecidableEq C] (A : C → Finset Y) (S : Finset C)

def replace (c : C) := if c ∈ S then cellProj (A c) else cellEmbed (A c)
def localRef := piKron (replace A S)
def factor (c : C) := if c ∈ S then overlap (A c) else 1

theorem localRef_gram : (localRef A S)ᴴ * localRef A S = allowedProj A := by
  rw [localRef, conjTranspose_piKron, piKron_mul, ← piKron_cellProj]
  congr 1
  funext c
  by_cases h : c ∈ S <;> simp [replace, h, conjTranspose_cellProj, cellProj_mul_self,
    conjTranspose_cellEmbed_mul_cellEmbed]

theorem lower (ha : ∀ c, (A c).Nonempty) :
    (∏ c ∈ S, overlap (A c)) • allowedProj A ≤ (localRef A S)ᴴ * embed A := by
  have h : (∏ c ∈ S, overlap (A c)) • allowedProj A =
      piKron (fun c => factor A S c • cellProj (A c)) := by
    rw [← piKron_cellProj]
    ext f g
    simp only [Matrix.smul_apply, piKron_apply, Complex.real_smul, Finset.prod_mul_distrib,
      ← Complex.ofReal_prod, factor, Finset.prod_ite_mem, Finset.univ_inter]
  rw [h, localRef, embed, conjTranspose_piKron, piKron_mul]
  apply tensor_mono
  · intro c
    apply PosSemidef.nonneg
    have hp := posSemidef_conjTranspose_mul_self (cellEmbed (A c))
    rw [conjTranspose_cellEmbed_mul_cellEmbed] at hp
    apply hp.smul
    unfold factor
    split
    · exact (overlap_mem _).1
    · exact zero_le_one
  · intro c
    by_cases hc : c ∈ S
    · simpa only [factor, replace, hc, ite_true] using cell_lower (ha c)
    · simp [factor, replace, hc, conjTranspose_cellEmbed_mul_cellEmbed]

def deficit := ∑ c ∈ S, (1 - overlap (A c))

theorem loss_le : 1 - ∏ c ∈ S, overlap (A c) ≤ deficit A S := by
  unfold deficit
  induction S using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    have hp : (∏ i ∈ s, overlap (A i)) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (overlap_mem _).1) fun i _ => (overlap_mem _).2
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    nlinarith only [ih, mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (overlap_mem (A c)).2)]

theorem deficit_nonneg : 0 ≤ deficit A S :=
  Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (overlap_mem _).2

theorem gram_le (ha : ∀ c, (A c).Nonempty) :
    (embed A - localRef A S)ᴴ * (embed A - localRef A S) ≤
      (2 * deficit A S) • allowedProj A := by
  let P := allowedProj A
  let r := ∏ c ∈ S, overlap (A c)
  have hp := posSemidef_conjTranspose_mul_self (embed A)
  rw [conjTranspose_embed_mul_embed] at hp
  have h := lower A S ha
  have h' : r • P ≤ (embed A)ᴴ * localRef A S := by
    have ht := (Matrix.le_iff.mp h).isHermitian.eq
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_smul, star_trivial, conjTranspose_allowedProj] at ht
    exact Matrix.le_iff.mpr (ht.symm ▸ Matrix.le_iff.mp h)
  rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub, conjTranspose_embed_mul_embed, localRef_gram]
  calc
    _ ≤ (P - r • P) - (r • P - P) := sub_le_sub (sub_le_sub le_rfl h') (sub_le_sub h le_rfl)
    _ = (2 * (1 - r)) • P := by module
    _ ≤ _ := smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left (loss_le A S) (by norm_num)) hp.nonneg

section
variable {n : Type} [Fintype n] [DecidableEq n]

theorem commutator_gram (U J K : Matrix n n ℂ) (hu : Uᴴ * U = 1)
    (hk : U * K = K * U) {a : ℝ} (h : (J - K)ᴴ * (J - K) ≤ a • (1 : Matrix n n ℂ)) :
    (U * J - J * U)ᴴ * (U * J - J * U) ≤ (4 * a) • (1 : Matrix n n ℂ) := by
  let X := J - K
  let M := U * X
  let N := X * U
  have hM : Mᴴ * M ≤ a • (1 : Matrix n n ℂ) := by
    rw [show M = U * X from rfl, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul]
    exact h
  have hN : Nᴴ * N ≤ a • (1 : Matrix n n ℂ) := by
    apply Matrix.le_iff.mpr
    have hh := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same U
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu] at hh
    simpa only [N, X, conjTranspose_mul, Matrix.mul_assoc] using hh
  have he : U * J - J * U = M - N := by
    unfold M N X
    rw [Matrix.mul_sub, Matrix.sub_mul, hk]
    abel
  rw [he]
  calc
    _ ≤ (Mᴴ * M + Nᴴ * N) + (Mᴴ * M + Nᴴ * N) := by
      apply Matrix.le_iff.mpr
      convert posSemidef_conjTranspose_mul_self (M + N) using 1
      simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
        Matrix.mul_add, Matrix.mul_sub]
      abel
    _ ≤ _ := (add_le_add (add_le_add hM hN) (add_le_add hM hN)).trans_eq (by module)

end

open scoped Kronecker

theorem gram_tensor {W : Type} [Fintype W] [DecidableEq W] (ha : ∀ c, (A c).Nonempty) :
    let J := (1 : Matrix W W ℂ) ⊗ₖ embed A
    let K := (1 : Matrix W W ℂ) ⊗ₖ localRef A S
    (J - K)ᴴ * (J - K) ≤ (2 * deficit A S) • (1 : Matrix (W × (C → Y)) _ ℂ) := by
  have hp := posSemidef_conjTranspose_mul_self (1 - allowedProj A)
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_allowedProj, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, allowedProj_mul_self, sub_self, sub_zero] at hp
  have hn : 0 ≤ 2 * deficit A S := mul_nonneg (by norm_num) (deficit_nonneg _ _)
  have h := (gram_le A S ha).trans (smul_le_smul_of_nonneg_left (Matrix.le_iff.mpr hp) hn)
  let I : Matrix W W ℂ := 1
  have sub (M N : Matrix (C → Y) (C → Y) ℂ) :
      I ⊗ₖ (M - N) = I ⊗ₖ M - I ⊗ₖ N := by
    ext ⟨i,j⟩ ⟨k,l⟩; simp only [kronecker_apply, Matrix.sub_apply, mul_sub]
  have ht := (show I.PosSemidef from PosSemidef.one).kronecker (Matrix.le_iff.mp h)
  rw [sub, kronecker_smul, show I = 1 from rfl, one_kronecker_one] at ht
  dsimp only
  rw [← sub, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  exact Matrix.le_iff.mpr ht

end
end AllowedTable.Parallel
