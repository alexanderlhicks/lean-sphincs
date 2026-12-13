/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Generic.BatchOverlap

/-!
# Coherent batch queries to the allowed table

The whole tuple of addresses is the input register. The response may be any
additive function of the cells in its footprint. The squared commutator cost
is bounded by eight times the sum of the overlap deficits in that footprint.
Input blocks are used only in the proof. The oracle does not measure the tuple.
-/

@[expose] public section
open Matrix Quantum
open scoped MatrixOrder Kronecker ComplexOrder
namespace AllowedTable.Parallel
noncomputable section

theorem norm_sq_le_of_gram {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    {a : ℝ} (h : Mᴴ * M ≤ a • (1 : Matrix n n ℂ)) (v : EuclideanSpace ℂ n) :
    ‖M •ᵥ v‖ ^ 2 ≤ ‖v‖ ^ 2 * a := by
  have hp := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp h)).2 v.ofLp
  have he : (a • (1 : Matrix n n ℂ)) •ᵥ v = (a : ℂ) • v := by
    rw [← Complex.coe_smul, map_smul, LinearMap.smul_apply, one_applyVec]
  rw [star_dotProduct_mulVec_eq_inner, sub_applyVec, he, inner_sub_right,
    inner_smul_right, ← inner_applyVec_applyVec] at hp
  rw [mul_comm]
  simpa only [Complex.sub_re, Complex.zero_re, Complex.re_ofReal_mul, sub_nonneg, re_inner_self] using hp.1

variable {X W Y C : Type} [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]
  [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [AddCommGroup W]
  (A : C → Finset Y) (S : X → Finset C) (read : (C → Y) → X → W)

def LocalRead : Prop :=
  ∀ x f g, (∀ c ∈ S x, f c = g c) → read f x = read g x

theorem localRef_agree {T : Finset C} {f g : C → Y}
    (h : localRef A T f g ≠ 0) : ∀ c ∈ T, f c = g c := by
  intro c hc
  by_contra hn
  apply h
  rw [localRef, piKron_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ c) (by
    simp [replace, hc, cellProj, hn])

def batchDiff :=
  let J := (1 : Matrix (X × W) (X × W) ℂ) ⊗ₖ embed A
  tableOracle read * J - J * tableOracle read

theorem batch_sq_le (ha : ∀ c, (A c).Nonempty) (hr : LocalRead S read)
    (v : EuclideanSpace ℂ ((X × W) × (C → Y))) :
    ‖batchDiff A read •ᵥ v‖ ^ 2 ≤ ∑ x, inputMass v x * (8 * deficit A (S x)) := by
  let J := (1 : Matrix (X × W) (X × W) ℂ) ⊗ₖ embed A
  have hd : InputDiagonal J := inputDiagonal_one_kronecker _
  have hu := inputDiagonal_tableOracle read
  have hb : InputDiagonal (batchDiff A read) := (hu.mul hd).sub (hd.mul hu)
  rw [norm_sq_eq_sum_inputMass]
  refine Finset.sum_le_sum fun x _ => ?_
  let U := tableOracle (fun f (_ : X) => read f x)
  let K := (1 : Matrix (X × W) (X × W) ℂ) ⊗ₖ localRef A (S x)
  have hk : U * K = K * U := by
    refine tableOracle_mul_one_kronecker_comm _ _ fun f g h => ?_
    funext _
    exact hr x f g (localRef_agree A h)
  have he : batchDiff A read •ᵥ restrictInput v x =
      (U * J - J * U) •ᵥ restrictInput v x := by
    change (tableOracle read * J - J * tableOracle read) •ᵥ _ = _
    rw [sub_applyVec, sub_applyVec, mul_applyVec, mul_applyVec, mul_applyVec, mul_applyVec,
      hd.applyVec_restrictInput,
      tableOracle_applyVec_restrictInput (read' := fun f (_ : X) => read f x) (fun _ => rfl),
      tableOracle_applyVec_restrictInput (read' := fun f (_ : X) => read f x) (fun _ => rfl)]
  have h := commutator_gram U J K (conjTranspose_tableOracle_mul_self _) hk
    (gram_tensor A (S x) ha)
  rw [← norm_sq_restrictInput, ← hb.applyVec_restrictInput, he, ← norm_sq_restrictInput,
    show (8 : ℝ) = 4 * 2 by norm_num, mul_assoc 4]
  exact norm_sq_le_of_gram h _

theorem batch_trace_le (ha : ∀ c, (A c).Nonempty) (hr : LocalRead S read)
    {ρ : Matrix ((X × W) × (C → Y)) ((X × W) × (C → Y)) ℂ} (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (batchDiff A read) ρ).trace.re ≤
      ∑ x, inputTrace ρ x * (8 * deficit A (S x)) :=
  re_trace_conj_le_sum_inputTrace _ _ (batch_sq_le A S read ha hr) hρ

/-- Every input accesses at most the specified number of distinct cells.
The forbidden fraction is bounded only on cells the oracle can read. -/
theorem width_sq_le [Nonempty Y] (ha : ∀ c, (A c).Nonempty) (hr : LocalRead S read)
    {k : ℕ} (hw : ∀ x, (S x).card ≤ k) {p : ℝ} (hp : 0 ≤ p)
    (hforb : ∀ x c, c ∈ S x → ((A c)ᶜ.card : ℝ) ≤ p * Fintype.card Y)
    (v : EuclideanSpace ℂ ((X × W) × (C → Y))) :
    ‖batchDiff A read •ᵥ v‖ ^ 2 ≤ ‖v‖ ^ 2 * (8 * k * (1 - Real.sqrt (1 - p))) := by
  have hN : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  refine (batch_sq_le A S read ha hr v).trans ?_
  rw [norm_sq_eq_sum_inputMass, Finset.sum_mul, mul_assoc 8]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (inputMass_nonneg v x)
  calc
    deficit A (S x) ≤ ∑ _c ∈ S x, (1 - Real.sqrt (1 - p)) := by
      refine Finset.sum_le_sum fun c hc => sub_le_sub le_rfl (Real.sqrt_le_sqrt ?_)
      have h := hforb x c hc
      rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)] at h
      rw [le_div_iff₀ hN]
      linarith
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw x)
        (sub_nonneg.mpr (Real.sqrt_le_one.mpr (by linarith)))

variable {k : ℕ} (route : X → Fin k → C ⊕ Y)

def footprint (x : X) : Finset C :=
  Finset.univ.filter fun c => ∃ i, route x i = .inl c

theorem footprint_card (x : X) : (footprint route x).card ≤ k := by
  have h : (footprint route x).image (Sum.inl : C → C ⊕ Y) ⊆ Finset.univ.image (route x) := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hcard := (Finset.card_le_card h).trans Finset.card_image_le
  rwa [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Fintype.card_fin] at hcard

def answers (f : C → Y) (x : X) (i : Fin k) := Sum.elim f id (route x i)

theorem answers_local : LocalRead (footprint route) (answers route) := by
  intro x f g hg
  funext i
  unfold answers
  cases he : route x i with
  | inl c => exact hg c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, he⟩)
  | inr _ => rfl

/-- A coherent tuple of routed calls, allowing constants and repeated cells. -/
theorem routed_sq_le [AddCommGroup Y] (ha : ∀ c, (A c).Nonempty)
    {p : ℝ} (hp : 0 ≤ p)
    (hforb : ∀ x i c, route x i = .inl c → ((A c)ᶜ.card : ℝ) ≤ p * Fintype.card Y)
    (v : EuclideanSpace ℂ ((X × (Fin k → Y)) × (C → Y))) :
    ‖batchDiff A (answers route) •ᵥ v‖ ^ 2 ≤
      ‖v‖ ^ 2 * (8 * k * (1 - Real.sqrt (1 - p))) := by
  refine width_sq_le A _ _ ha (answers_local route) (footprint_card route) hp ?_ v
  intro x c hc
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hc).2
  exact hforb x i c hi

end
end AllowedTable.Parallel
