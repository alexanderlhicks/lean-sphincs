/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Amortize
public import Proof.Quantum.Hops.Stop
public import Proof.Quantum.Hops.Change

/-!
# The uniform bank before the exchanges

The bank is a spectator in the stopped game. On a signing call the
exchanged operation is exactly the stopped operation preceded by the
controlled permutation on the private register.
-/

@[expose] public section
open OracleComp OracleSpec Quantum Matrix
open scoped ENNReal Kronecker ComplexOrder
namespace leanSphincs.QuantumProof.Swaps
open QuantumGame ScanLayout
noncomputable section
variable {A W : QReg}
section Stopped
variable [Params] {B L : ℕ}

def bank (B L : ℕ) : GameRuntime B :=
  { exchangeRuntime B L with
    sign := fun pk h m => fiberMeasure fun d : ExchangeReg B L => d.1.stopReply L pk h m }

theorem bank_step (pk : PublicKey) (d : ExchangeReg B L) (h : SlotHistory)
    (i : GamePort) (r : (gameSpec B).Result i) :
    (Stop.step ⟨d.1,pk,L⟩ true h i).branch r ∘ₗ (readAt (ExchangeReg B L) d).amplifyLeft _ =
      (readAt (ExchangeReg B L) d).amplifyLeft _ ∘ₗ ((bank B L).step pk h i).branch r := by
  cases i with
  | direct =>
    exact readAt_intertwines_xorPerm (fun z : ExchangeReg B L => fun x : Port B =>
      z.1.2.2 (windowCell x)) d r
  | ver => exact readAt_intertwines_xorPerm (fun z : ExchangeReg B L => z.1.view) d r
  | sign m =>
    have he := readAt_intertwines_fiberMeasure
      (fun z : ExchangeReg B L => z.1.stopReply L pk h m) Function.injective_id d r
    simp only [SubInstrument.map_eq_bind_pure, id_eq, SubInstrument.bind_pure] at he
    exact he

omit [Params] in
theorem spectator {D K : Type} [Fintype D] [Fintype K] [Nonempty D] [Nonempty K]
    (f : D → ℝ≥0∞) :
    (∑ d : D × K, (Fintype.card (D × K) : ℝ≥0∞)⁻¹ * f d.1) =
      ∑ d, (Fintype.card D : ℝ≥0∞)⁻¹ * f d := by
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc, mul_left_comm (Fintype.card K : ℝ≥0∞),
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]

theorem bank_eq {E : Type} [Fintype E] [DecidableEq E] (a : Adversary B E) :
    (bank B L).eventMass Outcome.winOrOverflow a = P_stop a L := by
  unfold P_stop GameRuntime.eventMass
  apply tsum_congr
  intro pk
  have h₀ := QuantumRuntime.eventMass_eq_sum_fixed
    (I := LocalSig.Interp.instruments) (localHistory := fun _ _ h => h)
    (queryHistory := recordReply) (fun b => Outcome.winOrOverflow b.2.2.2 b.1)
    ((bank B L).step pk) (fun d : ExchangeReg B L => Stop.step ⟨d.1,pk,L⟩ true)
    (bank_step pk) ((bank B L).init pk)
    (compile a pk) ⟨[]⟩ (SubState.basis ()).posSemidef
  have h₁ := QuantumRuntime.eventMass_eq_sum_fixed
    (I := LocalSig.Interp.instruments) (localHistory := fun _ _ h => h)
    (queryHistory := recordReply) (fun b => Outcome.winOrOverflow b.2.2.2 b.1)
    ((stopRuntime B L).step pk) (fun d => Stop.step ⟨d,pk,L⟩ true)
    (fun d => Stop.stop_step ⟨d,pk,L⟩) ((stopRuntime B L).init pk)
    (compile a pk) ⟨[]⟩ (SubState.basis ()).posSemidef
  refine h₀.trans (Eq.trans ?_ h₁.symm)
  change (∑ z : ExchangeReg B L, ENNReal.ofReal
      ((keygenFiber (fun d : ExchangeReg B L => d.1.keys.1) pk).matrix z z).re *
        Stop.fixed ⟨z.1,pk,L⟩ true a) =
    ∑ d : SeededReg B, ENNReal.ofReal
      ((keygenFiber (fun z : SeededReg B => z.keys.1) pk).matrix d d).re *
        Stop.fixed ⟨d,pk,L⟩ true a
  simp only [keygenFiber_matrix_apply_self]
  have simp_diag (n : ℕ) (hn : n ≠ 0) (u : Prop) [Decidable u] (z : ℝ≥0∞) :
      ENNReal.ofReal (if u then (n : ℂ)⁻¹ else 0).re * z =
        (n : ℝ≥0∞)⁻¹ * (if u then z else 0) := by
    split <;> simp [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  simp_rw [simp_diag _ Fintype.card_ne_zero]
  exact spectator (K := Bank L) (fun d : SeededReg B =>
    if d.keys.1 = pk then Stop.fixed ⟨d,pk,L⟩ true a else 0)

end Stopped
section Rotate
variable {D : Type} [Fintype D] [DecidableEq D]

def rotate (e : Equiv.Perm D) (ρ : SubState (A × D)) :=
  (SubInstrument.relabel ((Equiv.refl A).prodCongr e)).post ρ ()

theorem rotate_matrix (e : Equiv.Perm D) (ρ : SubState (A × D)) :
    (rotate (A := A) e ρ).matrix =
      MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ basisMatrix e) ρ.matrix := by
  rw [rotate, DSubInstrument.matrix_post, SubInstrument.branch_relabel, one_kronecker_basisMatrix]
  rfl

theorem rotate_unitary (A : QReg) (e : Equiv.Perm D) :
    ((1 : Matrix A A ℂ) ⊗ₖ basisMatrix e)ᴴ * (1 ⊗ₖ basisMatrix e) = 1 := by
  rw [one_kronecker_basisMatrix]
  exact conjTranspose_basisMatrix_mul_self ((Equiv.refl A).prodCongr e).injective

omit [DecidableEq D] in
theorem frames {J O : Type} {α : Type*} [Fintype J] [Fintype O]
    (p q : SubInstrument (J × D) (O × D) α) (u : α) (e : Equiv.Perm D)
    (he : ∀ N, p.branch u N =
      q.branch u (N.submatrix (Prod.map id e.symm) (Prod.map id e.symm)))
    (E : QReg) (f : A ≃ J × E) (M : Matrix (A × D) (A × D) ℂ) :
    (p.frame E).branch u (M.submatrix (QuantumRuntime.queryEquivIn f D).symm
      (QuantumRuntime.queryEquivIn f D).symm) =
      (q.frame E).branch u ((M.submatrix (Prod.map id e.symm) (Prod.map id e.symm)).submatrix
        (QuantumRuntime.queryEquivIn f D).symm (QuantumRuntime.queryEquivIn f D).symm) := by
  ext a b
  rw [DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply,
    MatrixMap.amplify_apply, MatrixMap.amplify_apply, he]
  rfl

theorem raw {α : Type} (e : Equiv.Perm D) (a : D → α) (u : α)
    (M : Matrix (Unit × D) (Unit × D) ℂ) :
    (((SubInstrument.relabel e).bind fun _ => fiberMeasure a).reindex
      (Equiv.uniqueProd D Unit).symm (Equiv.uniqueProd D Unit).symm).branch u M =
    ((fiberMeasure a).reindex (Equiv.uniqueProd D Unit).symm
      (Equiv.uniqueProd D Unit).symm).branch u
        (M.submatrix (Prod.map id e.symm) (Prod.map id e.symm)) := by
  rw [SubInstrument.branch_reindex_apply, SubInstrument.branch_reindex_apply,
    DSubInstrument.branch_bind_unit, LinearMap.comp_apply, SubInstrument.relabel_branch_apply]
  rfl
end Rotate

theorem bridge {spec : QuantumOracleSpec} {D : QReg} (σ : SubState D)
    (s t : ∀ i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (i : spec.Port) (u : spec.Result i) (π : Equiv.Perm D)
    (he : ∀ N, (s i).branch u N =
      (t i).branch u (N.submatrix (Prod.map id π.symm) (Prod.map id π.symm)))
    (E : QReg) (f : A ≃ spec.In i × E) (ρ : SubState (A × D)) :
    ((QuantumRuntime.mk D σ s).queryStep i E f).post ρ u =
      ((QuantumRuntime.mk D σ t).queryStep i E f).post (rotate (A := A) π ρ) u := by
  apply SubState.ext
  rw [DSubInstrument.matrix_post, DSubInstrument.matrix_post, QuantumRuntime.queryStep_branch_apply,
    QuantumRuntime.queryStep_branch_apply, rotate, DSubInstrument.matrix_post,
    SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply,
    SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply,
    SubInstrument.relabel_branch_apply]
  exact congrArg (fun N : Matrix ((spec.Out i × D) × E) ((spec.Out i × D) × E) ℂ =>
    N.submatrix (QuantumRuntime.queryEquivOut (spec.Out i) D E).symm
      (QuantumRuntime.queryEquivOut (spec.Out i) D E).symm)
    (frames (A := A) (s i) (t i) u π he E f ρ.matrix)

variable [Params] {B L : ℕ}

def unchanged (B L : ℕ) (pk : PublicKey) (h : SlotHistory) : QuantumRuntime (gameSpec B) :=
  ⟨(bank B L).D, (bank B L).init pk, (bank B L).step pk h⟩

theorem sign_post (pk : PublicKey) (h : SlotHistory) (m : Message) (u : SignReply)
    (E : QReg) (f : A ≃ (gameSpec B).In (.sign m) × E) (ρ : SubState (A × ExchangeReg B L)) :
    ((runtime B L pk h).queryStep (.sign m) E f).post ρ u =
      ((unchanged B L pk h).queryStep (.sign m) E f).post (rotate (A := A) (exchangeAt pk h m) ρ) u := by
  exact bridge (spec := gameSpec B) (D := QReg.of (ExchangeReg B L)) (A := A)
    ((exchangeRuntime B L).init pk) ((exchangeRuntime B L).step pk h) ((bank B L).step pk h)
    (.sign m) u (exchangeAt pk h m)
    (raw (exchangeAt pk h m) (fun z : ExchangeReg B L => z.1.stopReply L pk h m) u)
    E f ρ

end
end leanSphincs.QuantumProof.Swaps
