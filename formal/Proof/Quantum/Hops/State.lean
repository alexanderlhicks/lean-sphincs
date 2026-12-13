/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Trace

/-!
# The initial allowed table

The uniform superposition of allowed tables maps to the full uniform
private register. Its diagonals vanish on forbidden tables. These facts
give the initial states for both the rank and the terminal comparisons.
-/

@[expose] public section
open Quantum Matrix
open scoped ComplexOrder ENNReal Kronecker
namespace AllowedTable
variable {T G : Type} [Fintype T] [Fintype G] [Nonempty T] [Nonempty G]

theorem product_uniform :
    (Quantum.uniformState T).matrix ⊗ₖ (Quantum.uniformState G).matrix =
      (Quantum.uniformState (T × G)).matrix := by
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [matrix_uniformState_eq_vecMulVec, kroneckerMap_apply, vecMulVec_apply,
    Pi.star_apply, uniformState, WithLp.ofLp_toLp, Fintype.card_prod, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, Complex.ofReal_mul, star_mul]
  ring

variable {Y C : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype C] [DecidableEq C]
    (A : C → Finset Y)

noncomputable def density : Matrix (C → Y) (C → Y) ℂ :=
  vecMulVec (uniformOn A) (star (uniformOn A))

omit [Fintype Y] [Nonempty Y] [DecidableEq C] in
theorem density_zero (f : C → Y) (hf : ¬ ∀ c, f c ∈ A c) (g : C → Y) :
    density A f g = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hf
  have h : uniformOn A f = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [cellUniform,cellAmp_of_notMem hi]
  simp [density, vecMulVec_apply, h]

omit [Nonempty Y] in
theorem projected : allowedProj A * density A = density A := by
  ext f g
  rw [allowedProj, diagonal_mul]
  split
  · exact one_mul _
  · rename_i h
    rw [zero_mul, density_zero _ f h]

theorem density_embed (hA : ∀ c, (A c).Nonempty) :
    MatrixMap.conj (embed A) (density A) = (Quantum.uniformState (C → Y)).matrix := by
  rw [MatrixMap.conj_apply, density, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, embed_uniform A hA,
    matrix_uniformState_eq_vecMulVec]
  rfl

noncomputable def initial (hA : ∀ c, (A c).Nonempty) : SubState (C → Y) where
  matrix := density A
  posSemidef := posSemidef_vecMulVec_self_star _
  trace_re_le_one := by
    have he := (Quantum.uniformState (C → Y)).trace_re_le_one
    rw [← density_embed A hA, MatrixMap.conj_apply, trace_mul_cycle, conjTranspose_embed_mul_embed,
      projected] at he
    exact he

theorem initial_eq (hA : ∀ c, (A c).Nonempty) :
    encoded A (Quantum.uniformState G).matrix (initial A hA).matrix =
      (Quantum.uniformState ((C → Y) × G)).matrix := by
  rw [encoded, embed_mul_allowedProj, LinearMap.comp_apply, initial]
  exact (congrArg (fun M => M ⊗ₖ (Quantum.uniformState G).matrix)
    (density_embed A hA)).trans product_uniform

end AllowedTable

namespace leanSphincs.QuantumProof.Routed
open QuantumGame Hybrid _root_.AllowedTable
variable [Params] {B L : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (v : Visible signatureLimit L)

def Available (B : ℕ) (v : Visible signatureLimit L) : Prop :=
  ∀ c : Cell B L, (allowed v c).Nonempty

theorem rank {κ : ℝ} (ha : Available B v) (hc : Charge B v κ) (a : Adversary B E) (n : ℕ) :
    weight (init B L) (reference B v).step (diff (reference B v) (planted B v))
      (compile a v.publicKey) start (joint B L).matrix n ≤ ENNReal.ofReal κ :=
  rank_bound v hc (initial (allowed v) ha) (initial_eq (G := HiddenTable) (allowed v) ha) a n

end leanSphincs.QuantumProof.Routed
