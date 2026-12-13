/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import QuantumFoundations.Oracle.Unitary
public import VCVio.Quantum.VC.Compressed

/-!
# Widening an oracle answer through a `|+⟩` ancilla

Let `h : X → Lo × Hi` be a function into a product of finite additive groups, queried on the
register `X × (Lo × Hi)` by the oracle unitary `|x, (l, t)⟩ ↦ |x, (l, t) + h x⟩`. Next to the
query register sits an ancilla `Hi` prepared in the uniform superposition
`|+⟩ = |Hi|^{-1/2} ∑ t, |t⟩` (`Quantum.plusState`). It is VCVio's uniform superposition: the column
is `Quantum.uniformColumnOn` (`Quantum.plusState_eq_uniformColumnOn`) and the pure state is
`Quantum.uniformState` (`Quantum.SubState.plus_eq_uniformState`).

Exchange the high answer component with the ancilla, query `h`, and exchange back
(`Quantum.swapHi`). The high part of `h x` is then added into the ancilla instead of the answer
register. Since `|+⟩` is invariant under every translation, the ancilla absorbs it and stays
unentangled: on inputs whose ancilla is `|+⟩`, the conjugated wide query equals the narrow query
of `fun x ↦ ((h x).1, 0)`, which adds only the low part of `h x`, beside an untouched `|+⟩`
(`Quantum.xor_plus_invariant`).

The exchange may be controlled by a predicate `c : X → Bool` on the query input
(`Quantum.controlledSwapHi`): inputs with `c x = false` see the full wide answer, and inputs with
`c x = true` see the zero-extended low part (`Quantum.narrowOracle`,
`Quantum.controlledSwapHi_xor_plus_invariant`). A tag-controlled exchange makes one wide table
serve both a narrow function and a full-width one on a common answer register.

The statements are operator identities of isometries `X × (Lo × Hi) → (X × (Lo × Hi)) × Hi`
that embed with the ancilla in `|+⟩`; the density-matrix forms
(`Quantum.conj_controlledSwapHi_xor_kronecker_plus`, `Quantum.conj_swapHi_xor_kronecker_plus`)
conjugate `ρ ⊗ |+⟩⟨+|`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker

namespace Quantum

/-! ## The uniform superposition -/

section plusState

variable (H : Type*) [Fintype H]

/-- The uniform superposition `|+⟩ = |H|^{-1/2} ∑ t, |t⟩` of a finite type, as a column. -/
noncomputable def plusState : Matrix H Unit ℂ :=
  Matrix.of fun _ _ ↦ ((Real.sqrt (Fintype.card H) : ℝ) : ℂ)⁻¹

/-- Every amplitude of `|+⟩` is `|H|^{-1/2}`. -/
@[simp]
theorem plusState_apply (t : H) (u : Unit) :
    plusState H t u = ((Real.sqrt (Fintype.card H) : ℝ) : ℂ)⁻¹ :=
  rfl

/-- `|+⟩⟨+|` has every entry equal to `1 / |H|`. -/
theorem plusState_mul_conjTranspose_apply (t t' : H) :
    (plusState H * (plusState H)ᴴ) t t' = ((Fintype.card H : ℝ) : ℂ)⁻¹ := by
  rw [Matrix.mul_apply, Fintype.sum_unique]
  simp only [plusState_apply, conjTranspose_apply, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul]
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- On a nonempty type, `|+⟩` is a unit vector. -/
theorem conjTranspose_plusState_mul_self [Nonempty H] :
    (plusState H)ᴴ * plusState H = 1 := by
  ext u u'
  have hc : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.mul_apply, conjTranspose_apply, plusState_apply, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Matrix.one_apply, Subsingleton.elim u u', ↓reduceIte]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hc,
    Complex.ofReal_one]

/-- The pure state `|+⟩⟨+|` of a finite type. Its trace is one when the type is nonempty
(`SubState.trace_plus`) and zero otherwise. -/
noncomputable def SubState.plus : SubState H where
  matrix := plusState H * (plusState H)ᴴ
  posSemidef := posSemidef_self_mul_conjTranspose _
  trace_re_le_one := by
    rcases isEmpty_or_nonempty H with hH | hH
    · simp [Matrix.trace]
    · rw [Matrix.trace_mul_comm, conjTranspose_plusState_mul_self]
      simp

/-- The matrix of the `|+⟩` substate is `|+⟩⟨+|`. -/
@[simp]
theorem SubState.matrix_plus : (SubState.plus H).matrix = plusState H * (plusState H)ᴴ :=
  rfl

/-- On a nonempty type, `|+⟩⟨+|` has trace one. -/
theorem SubState.trace_plus [Nonempty H] : (SubState.plus H).matrix.trace = 1 := by
  rw [matrix_plus, Matrix.trace_mul_comm, conjTranspose_plusState_mul_self]
  simp

/-- `|+⟩` is VCVio's uniform column `Quantum.uniformColumnOn`. -/
theorem plusState_eq_uniformColumnOn : plusState H = uniformColumnOn H := by
  ext t u
  simp [uniformColumnOn, cellAmp]

/-- On a nonempty type, the pure state `|+⟩⟨+|` is VCVio's uniform superposition
`Quantum.uniformState`. -/
theorem SubState.plus_eq_uniformState [Nonempty H] : SubState.plus H = uniformState H := by
  ext1
  rw [matrix_plus, matrix_uniformState, plusState_eq_uniformColumnOn, MatrixMap.conj_apply]
  ext t t'
  simp [Matrix.mul_apply]

end plusState

/-! ## Permutations next to a `|+⟩` ancilla -/

section embed

variable {M H : Type*} [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]

/-- A basis permutation of `M × H` applied after embedding with the ancilla `|+⟩` depends only
on where its inverse sends each basis vector in the `M` component: the ancilla value is
forgotten by the constant vector `|+⟩`. -/
theorem basisMatrix_mul_one_kronecker_plusState {e e' : Equiv.Perm (M × H)}
    (h : ∀ m, (e.symm m).1 = (e'.symm m).1) :
    basisMatrix e * ((1 : Matrix M M ℂ) ⊗ₖ plusState H) =
      basisMatrix e' * ((1 : Matrix M M ℂ) ⊗ₖ plusState H) := by
  ext m n
  rw [basisMatrix_equiv_mul_apply, basisMatrix_equiv_mul_apply, kroneckerMap_apply,
    kroneckerMap_apply, h, plusState_apply, plusState_apply]

end embed

/-! ## The high-part exchange -/

section swap

variable {X Lo Hi : Type*}

/-- On inputs with `c x = true`, exchange the high answer component with the ancilla:
`((x, (l, t)), t') ↦ ((x, (l, t')), t)`. Other basis vectors are fixed. -/
def controlledSwapHiEquiv (c : X → Bool) : Equiv.Perm ((X × (Lo × Hi)) × Hi) :=
  Function.Involutive.toPerm
    (fun m ↦ if c m.1.1 then ((m.1.1, (m.1.2.1, m.2)), m.1.2.2) else m) fun m ↦ by
      by_cases hc : c m.1.1 <;> simp [hc]

/-- The controlled exchange swaps the high answer component with the ancilla exactly when
`c x` holds. -/
@[simp]
theorem controlledSwapHiEquiv_apply (c : X → Bool) (m : (X × (Lo × Hi)) × Hi) :
    controlledSwapHiEquiv c m = if c m.1.1 then ((m.1.1, (m.1.2.1, m.2)), m.1.2.2) else m :=
  rfl

/-- The controlled exchange is an involution. -/
@[simp]
theorem controlledSwapHiEquiv_symm (c : X → Bool) :
    (controlledSwapHiEquiv (Lo := Lo) (Hi := Hi) c).symm = controlledSwapHiEquiv c :=
  rfl

variable [DecidableEq X] [DecidableEq Lo] [DecidableEq Hi]

/-- The permutation matrix of `controlledSwapHiEquiv c`: the exchange of the high answer
component with the ancilla on inputs with `c x = true`. -/
noncomputable def controlledSwapHi (c : X → Bool) :
    Matrix ((X × (Lo × Hi)) × Hi) ((X × (Lo × Hi)) × Hi) ℂ :=
  basisMatrix (controlledSwapHiEquiv c)

/-- The unconditional exchange of the high answer component with the ancilla,
`|(x, (l, t)), t'⟩ ↦ |(x, (l, t')), t⟩`. -/
noncomputable def swapHi : Matrix ((X × (Lo × Hi)) × Hi) ((X × (Lo × Hi)) × Hi) ℂ :=
  controlledSwapHi fun _ ↦ true

/-- The exchange is its own adjoint. -/
theorem conjTranspose_controlledSwapHi (c : X → Bool) :
    (controlledSwapHi (Lo := Lo) (Hi := Hi) c)ᴴ = controlledSwapHi c := by
  rw [controlledSwapHi, conjTranspose_basisMatrix_equiv, controlledSwapHiEquiv_symm]

end swap

/-! ## The wide query with a `|+⟩` ancilla -/

section wide

variable {X Lo Hi : Type*} [Fintype X] [DecidableEq X] [Fintype Lo] [DecidableEq Lo]
  [AddCommGroup Lo] [Fintype Hi] [DecidableEq Hi] [AddCommGroup Hi]

/-- The answers seen through a controlled exchange: inputs with `c x = true` keep only the low
part of `h x`, zero-extended, and other inputs keep the full answer. -/
def narrowOracle (c : X → Bool) (h : X → Lo × Hi) : X → Lo × Hi :=
  fun x ↦ if c x then ((h x).1, 0) else h x

/-- **Controlled wide query.** On an ancilla in `|+⟩`, conjugating the wide query of `h` by the
exchange controlled by `c` is the query of `narrowOracle c h`, which adds only the low part of
`h x` on inputs with `c x = true`, and leaves the ancilla in `|+⟩`. -/
theorem controlledSwapHi_xor_plus_invariant (c : X → Bool) (h : X → Lo × Hi) :
    (controlledSwapHi c)ᴴ * (oracleUnitary h ⊗ₖ (1 : Matrix Hi Hi ℂ)) * controlledSwapHi c *
        ((1 : Matrix (X × (Lo × Hi)) (X × (Lo × Hi)) ℂ) ⊗ₖ plusState Hi) =
      (oracleUnitary (narrowOracle c h) ⊗ₖ (1 : Matrix Hi Hi ℂ)) *
        ((1 : Matrix (X × (Lo × Hi)) (X × (Lo × Hi)) ℂ) ⊗ₖ plusState Hi) := by
  let O := (oracleEquiv h).prodCongr (Equiv.refl Hi)
  let O' := (oracleEquiv (narrowOracle c h)).prodCongr (Equiv.refl Hi)
  let s := controlledSwapHiEquiv (Lo := Lo) (Hi := Hi) c
  have hO : ∀ g : X → Lo × Hi,
      oracleUnitary g ⊗ₖ (1 : Matrix Hi Hi ℂ) =
        basisMatrix ((oracleEquiv g).prodCongr (Equiv.refl Hi)) := fun g ↦ by
    rw [oracleUnitary, basisMatrix_kronecker_one]
    rfl
  have hL : (controlledSwapHi c)ᴴ * (oracleUnitary h ⊗ₖ (1 : Matrix Hi Hi ℂ)) *
      controlledSwapHi c = basisMatrix (s.trans (O.trans s)) := by
    rw [conjTranspose_controlledSwapHi, hO, controlledSwapHi, Equiv.coe_trans, Equiv.coe_trans,
      basisMatrix_comp, basisMatrix_comp]
  rw [hL, hO]
  refine basisMatrix_mul_one_kronecker_plusState fun m ↦ ?_
  obtain ⟨⟨x, l, t⟩, t'⟩ := m
  by_cases hc : c x <;> simp [s, O, narrowOracle, hc]

/-- **Wide query.** On an ancilla in `|+⟩`, conjugating the wide query of `h` by the exchange of
the high answer component with the ancilla is the query of `fun x ↦ ((h x).1, 0)`, which adds only
the low part of `h x`, and leaves the ancilla in `|+⟩`. -/
theorem xor_plus_invariant (h : X → Lo × Hi) :
    swapHiᴴ * (oracleUnitary h ⊗ₖ (1 : Matrix Hi Hi ℂ)) * swapHi *
        ((1 : Matrix (X × (Lo × Hi)) (X × (Lo × Hi)) ℂ) ⊗ₖ plusState Hi) =
      (oracleUnitary (fun x ↦ ((h x).1, (0 : Hi))) ⊗ₖ (1 : Matrix Hi Hi ℂ)) *
        ((1 : Matrix (X × (Lo × Hi)) (X × (Lo × Hi)) ℂ) ⊗ₖ plusState Hi) :=
  controlledSwapHi_xor_plus_invariant (fun _ ↦ true) h

/-- **Controlled wide query on states.** On `ρ ⊗ |+⟩⟨+|`, the conjugated wide query acts as the
query of `narrowOracle c h` on `ρ` and leaves `|+⟩⟨+|` untouched. -/
theorem conj_controlledSwapHi_xor_kronecker_plus (c : X → Bool) (h : X → Lo × Hi)
    (ρ : Matrix (X × (Lo × Hi)) (X × (Lo × Hi)) ℂ) :
    MatrixMap.conj
        ((controlledSwapHi c)ᴴ * (oracleUnitary h ⊗ₖ (1 : Matrix Hi Hi ℂ)) * controlledSwapHi c)
        (ρ ⊗ₖ (SubState.plus Hi).matrix) =
      MatrixMap.conj (oracleUnitary (narrowOracle c h)) ρ ⊗ₖ (SubState.plus Hi).matrix := by
  set V := (1 : Matrix (X × (Lo × Hi)) (X × (Lo × Hi)) ℂ) ⊗ₖ plusState Hi
  set W := (controlledSwapHi c)ᴴ * (oracleUnitary h ⊗ₖ (1 : Matrix Hi Hi ℂ)) * controlledSwapHi c
  set N := oracleUnitary (narrowOracle c h)
  have hV : ∀ σ : Matrix (X × (Lo × Hi)) (X × (Lo × Hi)) ℂ,
      σ ⊗ₖ (SubState.plus Hi).matrix = V * (σ ⊗ₖ (1 : Matrix Unit Unit ℂ)) * Vᴴ := fun σ ↦ by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, SubState.matrix_plus]
  have hN : (N ⊗ₖ (1 : Matrix Hi Hi ℂ)) * V = V * (N ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hWV : W * V = V * (N ⊗ₖ (1 : Matrix Unit Unit ℂ)) :=
    (controlledSwapHi_xor_plus_invariant c h).trans hN
  clear_value V W N
  calc MatrixMap.conj W (ρ ⊗ₖ (SubState.plus Hi).matrix)
      = (W * V) * (ρ ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (W * V)ᴴ := by
        rw [MatrixMap.conj_apply, hV, conjTranspose_mul W V]
        simp only [Matrix.mul_assoc]
    _ = V * ((N * ρ * Nᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * Vᴴ := by
        rw [hWV, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (ρ ⊗ₖ _), ← mul_kronecker_mul, ← Matrix.mul_assoc (N ⊗ₖ _),
          ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    _ = MatrixMap.conj N ρ ⊗ₖ (SubState.plus Hi).matrix := by
        rw [MatrixMap.conj_apply, hV]

/-- **Wide query on states.** On `ρ ⊗ |+⟩⟨+|`, the conjugated wide query acts as the query of
`fun x ↦ ((h x).1, 0)` on `ρ` and leaves `|+⟩⟨+|` untouched. -/
theorem conj_swapHi_xor_kronecker_plus (h : X → Lo × Hi)
    (ρ : Matrix (X × (Lo × Hi)) (X × (Lo × Hi)) ℂ) :
    MatrixMap.conj (swapHiᴴ * (oracleUnitary h ⊗ₖ (1 : Matrix Hi Hi ℂ)) * swapHi)
        (ρ ⊗ₖ (SubState.plus Hi).matrix) =
      MatrixMap.conj (oracleUnitary (fun x ↦ ((h x).1, (0 : Hi)))) ρ ⊗ₖ
        (SubState.plus Hi).matrix :=
  conj_controlledSwapHi_xor_kronecker_plus (fun _ ↦ true) h ρ

end wide

end Quantum
