/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Curve
public import Proof.Quantum.Hops.Blocks

/-!
# The counted planted execution

The real endpoint is the actual planted oracle. Recording the number of
charged queries alongside the log preserves every history-dependent score.
The register starts in the pure uniform state and the compiler accounts
for missing probability by a losing outcome.
-/

@[expose] public section
open Quantum QuantumRuntime
open scoped ENNReal Kronecker
namespace leanSphincs.QuantumProof.Hybrid
open QuantumGame Classical
variable [Params] {B L : ℕ} {D A W : QReg}

theorem forget (σ : SubState D)
    (s : ∀ (_ : SlotHistory) i, SubInstrument ((gameSpec B).In i × D)
      ((gameSpec B).Out i × D) ((gameSpec B).Result i))
    (x : QComp (gameSpec B) A W Outcome) (h : History)
    (ρ : SubState (A × D)) (f : SlotHistory → Outcome → ℝ≥0∞) :
    leafMass (spec := gameSpec B) tick σ (fun z => s z.1) x h ρ (fun z => f z.1) =
      leafMass recordReply σ s x h.1 ρ f := by
  induction x using QuantumComp₂.inductionOn generalizing h with
  | pure => rw [leafMass_pure, leafMass_pure]
  | primBind A W o k ih =>
    rw [leafMass, leafMass, instrRun_eq, instrRun_eq]
    have he : toLeafComp (QuantumComp₂.primBind o k) =
        QuantumComp.primBind o (fun b => toLeafComp (k b)) := rfl
    rw [he, QuantumComp.runWithHistory_primBind, QuantumComp.runWithHistory_primBind,
      outcomeMass_bind, outcomeMass_bind]
    refine tsum_congr fun b => ?_
    specialize ih b h (((LocalSig.Interp.instruments o).frame D).post ρ b)
    rwa [leafMass, leafMass, instrRun_eq, instrRun_eq] at ih
  | queryBind A W i E e k ih =>
    rw [leafMass_queryBind, leafMass_queryBind]
    exact tsum_congr fun r => ih r (tick i r h) _

abbrev Reg (B L : ℕ) := QReg.of (PlantReg signatureLimit L B)
variable (B) (v : Visible signatureLimit L)

noncomputable def plantOp : Op B (Reg B L)
  | h, .direct, _ => basisMatrix (xorPerm ((plantRuntime B v).direct v.publicKey h.1))
  | h, .ver, _ => basisMatrix (xorPerm ((plantRuntime B v).ver v.publicKey h.1))
  | h, .sign m, r => if r = plantReply v h.1 m then 1 else 0

noncomputable def planted : Oracle B (Reg B L) where
  step h := (plantRuntime B v).step v.publicKey h.1
  op := plantOp B v
  branch h i r := by
    cases i with
    | direct | ver => exact SubInstrument.branch_relabel _ _
    | sign m =>
      change SignReply at r
      let T := PlantReg signatureLimit L B
      change ((SubInstrument.pure (plantReply v h.1 m) : SubInstrument T T SignReply).reindex
        (Equiv.uniqueProd T Unit).symm (Equiv.uniqueProd T Unit).symm).branch r =
        MatrixMap.conj (if r = plantReply v h.1 m then (1 : Matrix (Unit × T) (Unit × T) ℂ) else 0)
      refine LinearMap.ext fun M => ?_
      rw [SubInstrument.branch_reindex_apply]
      by_cases hr : r = plantReply v h.1 m
      · subst r
        simp only [SubInstrument.branch_pure_self, ↓reduceIte, MatrixMap.conj_one, LinearMap.id_apply]
        rfl
      · simp [hr, MatrixMap.conj_zero]
  lossless h i := by
    cases i with
    | direct | ver => exact SubInstrument.lossless_relabel _
    | sign m =>
      exact SubInstrument.Lossless.reindex (DSubInstrument.lossless_ret
        (fun _ : SignReply => PlantReg signatureLimit L B) (plantReply v h.1 m)) _ _

variable {B} {E : Type} [Fintype E] [DecidableEq E]
abbrev leaf (B : ℕ) (E : Type) [Fintype E] [DecidableEq E] :=
  QuantumComp₂.Leaf (QReg.of (Workspace B (E × WideAncilla))) Outcome

def win (b : History × (Σ u, leaf B E u)) := Outcome.win b.2.2.2 b.1.1

noncomputable def init (B L : ℕ) : SubState (Reg B L) :=
  uniformState (PlantReg signatureLimit L B)

noncomputable def joint (B L : ℕ) := (SubState.basis ()).prod (init B L)

theorem normalized (B L : ℕ) : (joint B L).matrix.trace = 1 := by
  change ((SubState.basis ()).matrix ⊗ₖ (uniformState (PlantReg signatureLimit L B)).matrix).trace = _
  rw [Matrix.trace_kronecker, SubState.trace_basis, one_mul, Matrix.trace]
  simp only [Matrix.diag_apply, matrix_uniformState_apply_self, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

variable (a : Adversary B E)

theorem actual :
    (plantRuntime B v).eventMass Outcome.win a =
      event (init B L) (planted B v) (compile a v.publicKey) (joint B L).matrix (win (E := E) (B := B)) := by
  rw [GameRuntime.eventMass, tsum_eq_single v.publicKey]
  · have hi : (plantRuntime B v).init v.publicKey = init B L := ite_eq_left rfl
    simp only [GameRuntime.run, hi]
    have he := forget (init B L) ((plantRuntime B v).step v.publicKey)
      (compile a v.publicKey) start (joint B L) (Stop.score false)
    refine Eq.trans ?_ (he.symm.trans ?_)
    · refine tsum_congr fun b => ?_
      simp only [Stop.score, Bool.false_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero]
      rfl
    · refine tsum_congr fun b => ?_
      simp only [Stop.score, Bool.false_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero]
      rfl
  · intro pk hp
    have hi : (plantRuntime B v).init pk = nullState _ := ite_eq_right hp
    simp [GameRuntime.run, hi, nullState]

end leanSphincs.QuantumProof.Hybrid
