/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Generic.Override
public import Proof.Quantum.Generic.Intertwine

/-!
# A routed reference query with a spectator register

The source oracle reads a routed table. The target oracle acts on its
embedding and leaves the added register unchanged. The simulation is an
identity of channels including arbitrary spectator memory.
-/

@[expose] public section
open Quantum Matrix
open scoped Kronecker ENNReal ComplexOrder
namespace AllowedTable

variable {G R T : Type} [Fintype G] [DecidableEq G]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]

omit [Fintype G] [Fintype R] [Fintype T] [DecidableEq R] [DecidableEq T] in
noncomputable def beside (G : Type) [DecidableEq G] (M : Matrix (R × T) (R × T) ℂ) :
    Matrix (R × (T × G)) (R × (T × G)) ℂ :=
  (M ⊗ₖ (1 : Matrix G G ℂ)).submatrix (Equiv.prodAssoc R T G).symm (Equiv.prodAssoc R T G).symm

theorem beside_isometry {M : Matrix (R × T) (R × T) ℂ} (hM : Mᴴ * M = 1) :
    (beside G M)ᴴ * beside G M = 1 := by
  rw [beside, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
    ← mul_kronecker_mul, hM, conjTranspose_one, one_mul, one_kronecker_one,
    submatrix_one_equiv]

omit [DecidableEq R] [DecidableEq T] in
theorem beside_conj (M : Matrix (R × T) (R × T) ℂ) (σ : Matrix G G ℂ)
    (ρ : Matrix (R × T) (R × T) ℂ) :
    MatrixMap.conj (beside G M) ((MatrixMap.tensorRight T σ).amplifyLeft R ρ) =
      (MatrixMap.tensorRight T σ).amplifyLeft R (MatrixMap.conj M ρ) := by
  rw [MatrixMap.amplifyLeft_tensorRight_apply, MatrixMap.amplifyLeft_tensorRight_apply,
    MatrixMap.conj_apply, beside, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul,
    conjTranspose_one, mul_one, MatrixMap.conj_apply]

omit [DecidableEq R] [DecidableEq T] in
theorem conj_product (M N ρ : Matrix (R × T) (R × T) ℂ) :
    MatrixMap.conj M (MatrixMap.conj N ρ) = MatrixMap.conj (M * N) ρ := by
  simp only [MatrixMap.conj_apply, conjTranspose_mul, Matrix.mul_assoc]

variable {X Y C : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype C] [DecidableEq C] [AddCommGroup Y]
    (route : X → C ⊕ Y) (A : C → Finset Y)

noncomputable def encoded (A : C → Finset Y) (σ : Matrix G G ℂ) :
    MatrixMap (C → Y) ((C → Y) × G) :=
  MatrixMap.tensorRight (C → Y) σ ∘ₗ MatrixMap.conj (embed A * allowedProj A)

theorem commute :
    refQuery route A * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (embed A * allowedProj A)) =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (embed A * allowedProj A)) * routedQuery route := by
  rw [← one_kronecker_mul_one_kronecker, ← Matrix.mul_assoc, refQuery_embed,
    Matrix.mul_assoc, routedQuery_mul_allowedProj, ← Matrix.mul_assoc]

theorem simulate (σ : Matrix G G ℂ) :
    MatrixMap.conj (beside G (refQuery route A)) ∘ₗ (encoded A σ).amplifyLeft (X × Y) =
      (encoded A σ).amplifyLeft (X × Y) ∘ₗ MatrixMap.conj (routedQuery route) := by
  rw [encoded, MatrixMap.amplifyLeft_comp, MatrixMap.amplifyLeft_conj]
  refine LinearMap.ext fun ρ => ?_
  simp only [LinearMap.comp_apply, beside_conj, conj_product, commute]

variable [Nonempty G] (hit : G → X → Bool) (ans : G → X → Y)

/-- Input-specific bounds for the forbidden share and the chance that
the hidden register overrides the route. -/
structure Prices (route : X → C ⊕ Y) (A : C → Finset Y) (hit : G → X → Bool)
    (κ : ℝ) where
  p : X → ℝ
  δ : X → ℝ
  nonneg : ∀ x, 0 ≤ p x
  small : ∀ x, p x < 1
  forbidden : ∀ x c, route x = .inl c → (((A c)ᶜ.card : ℕ) : ℝ) ≤ p x * Fintype.card Y
  incidence : ∀ x, ((Finset.univ.filter fun g => hit g x = true).card : ℝ) / Fintype.card G ≤ δ x
  cost : ∀ x, 4 * δ x + 2 * p x / (1 - p x) ^ 2 ≤ κ

theorem price {κ : ℝ} (h : Prices route A hit κ)
    {ρ : Matrix ((X × Y) × (C → Y)) ((X × Y) × (C → Y)) ℂ} (hρ : ρ.PosSemidef) :
    ENNReal.ofReal (MatrixMap.conj
        (beside G (refQuery route A) -
          tableOracle (fun z : (C → Y) × G => overrideRead route hit ans z.2 z.1))
        ((encoded A (Quantum.uniformState G).matrix).amplifyLeft (X × Y) ρ)).trace.re ≤
      ENNReal.ofReal κ * ENNReal.ofReal ρ.trace.re := by
  have he := ofReal_re_trace_conj_override_amplifyLeft_le route A hit ans h.p h.δ
    h.nonneg h.small h.forbidden h.incidence κ h.cost hρ
  rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply, submatrix_overrideQuery_prodAssoc] at he
  have hn {I : Type} [Fintype I] (M N : Matrix I I ℂ) :
      MatrixMap.conj (M - N) = MatrixMap.conj (N - M) := by
    refine LinearMap.ext fun S => ?_
    rw [← neg_sub N M, MatrixMap.conj_apply, MatrixMap.conj_apply, conjTranspose_neg,
      neg_mul, neg_mul, mul_neg, neg_neg]
  rw [hn]
  exact he

end AllowedTable
