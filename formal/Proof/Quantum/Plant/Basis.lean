/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Support

/-!
# Running compiled calls with a basis register

A deterministic classical update of a private register can accompany a
coherent permutation of the port. This calculation keeps the arbitrary
spectator register and permits subnormalized input states.
-/

@[expose] public section
open OracleComp OracleSpec Quantum
open scoped ENNReal Kronecker
namespace leanSphincs.QuantumProof.BasisRun
open QuantumGame
variable {A W C D : QReg} {X Y K α : Type} [Fintype X] [Fintype Y] [Fintype K]
  [DecidableEq X] [DecidableEq Y] [DecidableEq K]

theorem frame (p : SubInstrument A W α) (ρ : SubState A) (d : K) (i : α) :
    (p.frame K).post (ρ.prod (SubState.basis d)) i = (p.post ρ i).prod (SubState.basis d) := by
  apply SubState.ext
  rw [DSubInstrument.matrix_post, DSubInstrument.branch_frame_apply, SubState.matrix_prod,
    MatrixMap.amplify_kronecker, SubState.matrix_prod, DSubInstrument.matrix_post]

def Acts (p : SubInstrument (X × K) (Y × K) α)
    (d d' : K) (e : X ≃ Y) (r : α) : Prop :=
  ∀ (i : α) (M : Matrix X X ℂ),
    p.branch i (M ⊗ₖ (SubState.basis d).matrix) =
      ((SubInstrument.relabel e).bind fun _ => SubInstrument.pure r).branch i M ⊗ₖ
        (SubState.basis d').matrix

theorem swap_measure (e : Equiv.Perm K) (g : K → α) (d : K) :
    Acts (((SubInstrument.relabel e).bind fun _ => fiberMeasure g).reindex
      (Equiv.uniqueProd K Unit).symm (Equiv.uniqueProd K Unit).symm)
      d (e d) (Equiv.refl Unit) (g (e d)) := by
  classical
  intro i M
  ext ⟨⟨⟩,a⟩ ⟨⟨⟩,b⟩
  simp only [SubInstrument.branch_reindex_apply, DSubInstrument.branch_bind_unit,
    LinearMap.comp_apply, branch_fiberMeasure, SubInstrument.relabel_branch_apply,
    MatrixMap.conj_apply, Matrix.submatrix_apply]
  by_cases hi : i = g (e d)
  · subst i
    rw [SubInstrument.branch_pure_self]
    simp [fiberProj, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, SubState.matrix_basis,
      Matrix.single_apply, Equiv.eq_symm_apply]
    split_ifs <;> simp_all [eq_comm]
  · rw [SubInstrument.branch_pure_of_ne hi]
    simp [fiberProj, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, SubState.matrix_basis,
      Matrix.single_apply, Equiv.eq_symm_apply]
    rintro _ rfl rfl ha
    exact absurd ha.symm hi

theorem constant (d : K) (r : α) :
    Acts ((SubInstrument.pure r : SubInstrument K K α).reindex
      (Equiv.uniqueProd K Unit).symm (Equiv.uniqueProd K Unit).symm)
      d d (Equiv.refl Unit) r := by
  intro i M
  rw [SubInstrument.branch_reindex_apply, SubInstrument.relabel_refl, SubInstrument.pure_bind]
  by_cases hi : i = r
  · subst i
    rw [SubInstrument.branch_pure_self, SubInstrument.branch_pure_self]
    rfl
  rw [SubInstrument.branch_pure_of_ne hi, SubInstrument.branch_pure_of_ne hi]
  simp

theorem xor [Params] (F : K → X → ShakeOutput) (d : K) :
    Acts (SubInstrument.relabel (xorPerm F)) d d (cellXor (F d)) () := by
  rintro ⟨⟩ M
  rw [DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self, LinearMap.id_comp,
    SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply]
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases hi : d = i <;> by_cases hj : d = j
  · subst i j
    rfl
  all_goals
    simp [Matrix.submatrix_apply, SubState.matrix_basis, Matrix.single_apply,
      xorPerm, Function.Involutive.toPerm, hi, hj]
  all_goals split <;> first | rfl | (subst_vars; contradiction)

variable {spec : QuantumOracleSpec}

theorem query (R : QuantumRuntime spec) (p : spec.Port) (E : QReg)
    (ℓ : A ≃ spec.In p × E) (d d' : R.D) (e : spec.In p ≃ spec.Out p) (r : spec.Result p)
    (ha : Acts (R.step p) d d' e r) (ρ : SubState A) (b : spec.Result p) :
    (R.queryStep p E ℓ).post (ρ.prod (SubState.basis d)) b =
      ((((SubInstrument.relabel (ℓ.trans (e.prodCongr (Equiv.refl E)))).bind
        fun _ => SubInstrument.pure r).post ρ b).prod (SubState.basis d')) := by
  apply SubState.ext
  ext ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,c⟩
  let M := ρ.matrix.submatrix (fun t => ℓ.symm (t,x)) (fun t => ℓ.symm (t,y))
  rw [DSubInstrument.matrix_post, QuantumRuntime.queryStep_branch_apply,
    SubInstrument.relabel_branch_apply, Matrix.submatrix_apply,
    DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply, SubInstrument.relabel_branch_apply,
    SubState.matrix_prod, SubState.matrix_prod, DSubInstrument.matrix_post]
  change (R.step p).branch b (M ⊗ₖ (SubState.basis d).matrix) (i,a) (j,c) = _
  rw [ha, Matrix.kronecker_apply, Matrix.kronecker_apply, DSubInstrument.branch_bind_unit,
    DSubInstrument.branch_bind_unit, LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hb : b = r
  · subst b
    rw [SubInstrument.branch_pure_self, SubInstrument.branch_pure_self, LinearMap.id_apply,
      LinearMap.id_apply, SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply]
    rfl
  rw [SubInstrument.branch_pure_of_ne hb, SubInstrument.branch_pure_of_ne hb]
  simp

theorem free_step (e : X ≃ Y) (r : α) (d : K) :
    Acts ((SubInstrument.relabel (e.prodCongr (Equiv.refl K))).bind
      fun _ => SubInstrument.pure r) d d e r := by
  intro i M
  rw [DSubInstrument.branch_bind_unit, DSubInstrument.branch_bind_unit,
    LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hi : i = r
  · subst i
    rw [SubInstrument.branch_pure_self, SubInstrument.branch_pure_self,
      LinearMap.id_apply, LinearMap.id_apply, SubInstrument.relabel_branch_apply,
      SubInstrument.relabel_branch_apply]
    rfl
  rw [SubInstrument.branch_pure_of_ne hi, SubInstrument.branch_pure_of_ne hi]
  simp

variable {H : Type} (qh : ∀ i, spec.Result i → H → H) (σ : SubState D)
  (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))

theorem call (p : spec.Port) (W : QReg) (a : spec.In p) {γ : Type}
    (read : spec.Out p → spec.Result p → γ) (k : γ → QComp spec W C α) (h : H)
    (ρ : SubState W) (d d' : D) (f : H → α → ℝ≥0∞) (e : spec.In p ≃ spec.Out p)
    (r₀ : spec.Result p) (hs : Acts (s h p) d d' e r₀) :
    leafMass qh σ s ((QComp.callBasis p W a read).bind k) h (ρ.prod (SubState.basis d)) f =
      leafMass qh σ s (k (read (e a) r₀)) (qh p r₀ h) (ρ.prod (SubState.basis d')) f := by
  classical
  let R : QuantumRuntime spec := QuantumRuntime.mk D σ (s h)
  let R' : QuantumRuntime spec := QuantumRuntime.mk D σ (Function.update (s h) p
    ((SubInstrument.relabel (e.prodCongr (Equiv.refl D))).bind fun _ => SubInstrument.pure r₀))
  have he : R'.step p =
      ((SubInstrument.relabel (e.prodCongr (Equiv.refl D))).bind fun _ => SubInstrument.pure r₀) :=
    Function.update_self ..
  have ha : Acts (R'.step p) d' d' e r₀ := by
    rw [he]
    exact free_step _ _ _
  let prep := QComp.callBasisPrep (spec := spec) p W a
  have hp (i : spec.Result p) :
      (R.queryStep (A := QReg.of (spec.In p × W)) p W (Equiv.refl _)).post
        ((prep.frame D).post (ρ.prod (SubState.basis d)) ()) i =
      (R'.queryStep (A := QReg.of (spec.In p × W)) p W (Equiv.refl _)).post
        ((prep.frame D).post (ρ.prod (SubState.basis d')) ()) i := by
    have hp' (t : D) := frame (A := W) (W := QReg.of (spec.In p × W)) prep ρ t ()
    rw [hp' d, hp' d']
    exact (query R p W (A := QReg.of (spec.In p × W)) (Equiv.refl _) d d' e r₀ hs _ i).trans
      (query R' p W (A := QReg.of (spec.In p × W)) (Equiv.refl _) d' d' e r₀ ha _ i).symm
  have hq := R'.queryStep_eq_relabel_bind_pure (A := QReg.of (spec.In p × W)) p W
    (Equiv.refl _) _ r₀ he
  have hrun := QComp.run₂_callBasis_of_relabel R' p W a e r₀ he read
  rw [QComp.run₂_callBasis, hq, SubInstrument.bind_assoc] at hrun
  simp only [SubInstrument.pure_bind] at hrun
  rw [QComp.callBasis, QuantumComp₂.bind_assoc, leafMass_act_bind,
    tsum_eq_single PUnit.unit fun u hu => absurd (Subsingleton.elim u _) hu]
  rw [QuantumComp₂.query_bind, QuantumComp₂.queryBind_bind, leafMass_queryBind,
    tsum_eq_single r₀ fun r hr => ?_]
  · erw [hp, leafMass_act_bind]
    rw [tsum_eq_single (read (e a) r₀) fun c hc => ?_]
    · refine leafMass_congr _ _ _ _ _ ?_ _
      have hb := congrArg (fun P : SubInstrument _ _ γ =>
        P.branch (read (e a) r₀) (ρ.prod (SubState.basis d')).matrix) hrun
      simp only [DSubInstrument.branch_bind_unit, SubInstrument.bind_pure, LinearMap.comp_apply,
        SubInstrument.branch_pure_self, LinearMap.id_apply] at hb
      rw [DSubInstrument.matrix_post, DSubInstrument.matrix_post, DSubInstrument.matrix_post, hq,
        DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self, LinearMap.id_comp]
      exact hb
    · refine leafMass_of_matrix_eq_zero _ _ _ _ _ ?_ _
      have hb := congrArg (fun P : SubInstrument _ _ γ =>
        P.branch c (ρ.prod (SubState.basis d')).matrix) hrun
      simp only [DSubInstrument.branch_bind_unit, SubInstrument.bind_pure, LinearMap.comp_apply,
        SubInstrument.branch_pure_of_ne hc, LinearMap.zero_apply] at hb
      rw [DSubInstrument.matrix_post, DSubInstrument.matrix_post, DSubInstrument.matrix_post, hq,
        DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self, LinearMap.id_comp]
      exact hb
  · erw [hp]
    refine leafMass_of_matrix_eq_zero _ _ _ _ _ ?_ _
    rw [DSubInstrument.matrix_post, hq, DSubInstrument.branch_bind_unit,
      SubInstrument.branch_pure_of_ne hr, LinearMap.zero_comp, LinearMap.zero_apply]

end leanSphincs.QuantumProof.BasisRun
