/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Generic.BatchOverride
public import Proof.Quantum.Hops.Lift
public import Proof.Quantum.Generic.SliceOccupancy

/-! # Simulation of a batched table read on the embedded reference state -/

@[expose] public section

open Quantum Matrix
open scoped ComplexOrder Kronecker
namespace AllowedTable.Parallel
noncomputable section

variable {X W C Y G : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
  [AddCommGroup W] [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  [Fintype G] [DecidableEq G] (A : C → Finset Y) (read : (C → Y) → X → W)

abbrev registerEmbed := (1 : Matrix (X × W) (X × W) ℂ) ⊗ₖ embed A
abbrev registerProj := (1 : Matrix (X × W) (X × W) ℂ) ⊗ₖ allowedProj A

/-- A reversible table query on the embedded allowed tables, extended by identity on
the orthogonal complement. The answer register may hold an entire tuple of XOR outputs. -/
def referenceQuery :=
  registerEmbed (X := X) (W := W) A * tableOracle read * (registerEmbed A)ᴴ + (1 - registerEmbed A * (registerEmbed A)ᴴ)

private theorem projection_comm :
    tableOracle read * registerProj A = registerProj A * tableOracle read := by
  refine tableOracle_mul_one_kronecker_comm _ _ fun t t' hh => ?_
  by_contra hn
  exact hh (by simp [allowedProj, show t ≠ t' from fun e => hn (e ▸ rfl)])

theorem referenceQuery_unitary : (referenceQuery A read)ᴴ * referenceQuery A read = 1 :=
  conjTranspose_ref_mul_ref _ _ (registerProj A)
    (by rw [registerEmbed, registerProj, conjTranspose_one_kronecker, one_kronecker_mul_one_kronecker,
            conjTranspose_embed_mul_embed])
    (by rw [registerEmbed, registerProj, one_kronecker_mul_one_kronecker, embed_mul_allowedProj])
    (conjTranspose_tableOracle_mul_self _) (projection_comm A read)

theorem referenceQuery_mul_embed :
    referenceQuery A read * registerEmbed A = registerEmbed A * tableOracle read := by
  have hJ : (registerEmbed (X := X) (W := W) A)ᴴ * registerEmbed A = registerProj A := by
    rw [registerEmbed, registerProj, conjTranspose_one_kronecker, one_kronecker_mul_one_kronecker, conjTranspose_embed_mul_embed]
  have hP : registerEmbed (X := X) (W := W) A * registerProj A = registerEmbed A := by
    rw [registerEmbed, registerProj, one_kronecker_mul_one_kronecker, embed_mul_allowedProj]
  have hh := ref_mul_mul (registerEmbed A) (tableOracle read) (registerProj A) hJ hP
    (by rw [registerProj, one_kronecker_mul_one_kronecker, allowedProj_mul_self])
  change referenceQuery A read * registerEmbed A * registerProj A = _ at hh
  rwa [Matrix.mul_assoc, hP, Matrix.mul_assoc, projection_comm, ← Matrix.mul_assoc, hP] at hh

/-- A reference call preserves the simulation, including the hidden register. -/
theorem referenceQuery_simulate (σ : Matrix G G ℂ) :
    MatrixMap.conj (beside G (referenceQuery A read)) ∘ₗ (encoded A σ).amplifyLeft (X × W) =
      (encoded A σ).amplifyLeft (X × W) ∘ₗ MatrixMap.conj (tableOracle read) := by
  rw [encoded, MatrixMap.amplifyLeft_comp, MatrixMap.amplifyLeft_conj, embed_mul_allowedProj]
  refine LinearMap.ext fun ρ => ?_
  simp only [LinearMap.comp_apply, beside_conj, conj_product, referenceQuery_mul_embed]

private theorem tensorColumn_mul_register {n : Type} [Fintype n] [DecidableEq n]
    (u : G → ℂ) (M : Matrix n n ℂ) :
    tensorColumn u * M = (M ⊗ₖ (1 : Matrix G G ℂ)) * tensorColumn u := by
  ext ⟨i,g⟩ j
  simp [Matrix.mul_apply, tensorColumn, ← Finset.univ_product_univ, Finset.sum_product,
    Matrix.one_apply, mul_ite, mul_comm]

/-- The Kraus cost of the embedded reference query against a planted query is exactly
the squared difference measured on the source state with a uniform hidden register. -/
theorem referenceQuery_trace_eq [Nonempty G] (actual : G → (C → Y) → X → W)
    (ρ : Matrix ((X × W) × (C → Y)) ((X × W) × (C → Y)) ℂ) :
    (MatrixMap.conj
      (tableOracle (fun z : (C → Y) × G => actual z.2 z.1) - beside G (referenceQuery A read))
      ((encoded A (Quantum.uniformState G).matrix).amplifyLeft (X × W) ρ)).trace =
    (MatrixMap.conj (blockDiagonal (difference A read actual) *
      tensorColumn (AllowedTable.uniformState G).ofLp) ρ).trace := by
  let e := (Equiv.prodAssoc (X × W) (C → Y) G).symm
  let R := referenceQuery A read
  let T := fun g => tableOracle (actual g)
  have ht : tableOracle (fun z : (C → Y) × G => actual z.2 z.1) =
      (blockDiagonal T).submatrix e e := by
    ext ⟨⟨x,w⟩,f,g⟩ ⟨⟨x',w'⟩,f',g'⟩
    by_cases hg : g = g'
    · subst hg
      simp [e, T, tableOracle_apply]
    · simp [e, T, tableOracle_apply, blockDiagonal_apply_ne _ _ _ hg, hg]
  have hb : (blockDiagonal T - R ⊗ₖ (1 : Matrix G G ℂ)) *
      (registerEmbed A ⊗ₖ (1 : Matrix G G ℂ)) = blockDiagonal (difference A read actual) := by
    rw [kronecker_one_eq_blockDiagonal, kronecker_one_eq_blockDiagonal, ← blockDiagonal_sub,
      ← blockDiagonal_mul]
    congr 1
    funext g
    simp only [Pi.sub_apply, sub_mul, R, referenceQuery_mul_embed, difference, T, registerEmbed]
  have diff : tableOracle (fun z : (C → Y) × G => actual z.2 z.1) - beside G R =
      (blockDiagonal T - R ⊗ₖ (1 : Matrix G G ℂ)).submatrix e e := by rw [ht]; rfl
  rw [diff, encoded, embed_mul_allowedProj, MatrixMap.amplifyLeft_comp,
    LinearMap.comp_apply, MatrixMap.amplifyLeft_tensorRight_apply, MatrixMap.amplifyLeft_conj,
    ← SliceOccupancy.submatrix_conj, SliceOccupancy.trace_submatrix_equiv,
    matrix_uniformState_eq_vecMulVec, ← conj_tensorColumn,
    ← LinearMap.comp_apply, ← MatrixMap.conj_mul, ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
    Matrix.mul_assoc, tensorColumn_mul_register, ← Matrix.mul_assoc, hb]


end
end AllowedTable.Parallel
