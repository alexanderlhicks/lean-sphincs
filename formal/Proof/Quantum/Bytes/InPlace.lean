/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.PermutationExperiment

/-!
# From an XOR permutation query to two in-place calls

Compute each directed image in place, XOR it into its original accumulator,
then invert using the opposite direction. All lanes share the same table.
The construction uses the original workspace and is independent of the table.
-/

@[expose] public section
open Quantum
open scoped ENNReal
namespace leanSphincs.QuantumBytes
open Model ByteQrom QuantumProof

abbrev DirectedState := Bool × KeccakState

def flip : Equiv.Perm DirectedState where
  toFun x := (!x.1, x.2)
  invFun x := (!x.1, x.2)
  left_inv _ := Prod.ext (Bool.not_not _) rfl
  right_inv _ := Prod.ext (Bool.not_not _) rfl

def inPlace (σ : Equiv.Perm KeccakState) : Equiv.Perm DirectedState :=
  Equiv.prodCongrRight fun d => if d then σ.symm else σ

theorem directed_inverse (σ : Equiv.Perm KeccakState) (x : DirectedState) :
    flip.symm (inPlace σ (flip (inPlace σ x))) = x := by
  rcases x with ⟨d, x⟩
  cases d <;> simp [inPlace, flip]

def copyImage : Equiv.Perm Lane where
  toFun x := (x.1, accumulate x.2 x.1.2)
  invFun x := (x.1, accumulate x.2 x.1.2)
  left_inv _ := Prod.ext rfl (accumulate_twice _ _)
  right_inv _ := Prod.ext rfl (accumulate_twice _ _)

variable {I A : Type} {F : QReg} {k : ℕ}

def ports (l : A ≃ (Fin k → Lane) × F) (e : Equiv.Perm DirectedState) :
    A ≃ (Fin k → DirectedState) × ((Fin k → KeccakState) × F) where
  toFun x := (fun i => e ((l x).1 i).1, fun i => ((l x).1 i).2, (l x).2)
  invFun y := l.symm (fun i => (e.symm (y.1 i), y.2.1 i), y.2.2)
  left_inv x := by simp
  right_inv y := by simp

theorem gate_composition (σ : Equiv.Perm KeccakState) (l : A ≃ (Fin k → Lane) × F) :
    ((parallel (ports l (Equiv.refl _)) (inPlace σ)).trans (parallel l copyImage)).trans
      (parallel (ports l flip) (inPlace σ)) = parallel l (permutationGate σ) := by
  ext x : 1
  apply l.injective
  simp only [parallel, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map, Equiv.piCongrRight, Pi.map, Equiv.refl_symm, copyImage, permutationGate,
    ports, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    have hsnd (y : DirectedState) : (inPlace σ y).2 = image σ y := by
      rcases y with ⟨d, y⟩
      cases d <;> rfl
    simp only [directed_inverse, hsnd]
    rfl
  · rfl


/-- Preserve signing and width. Each XOR round uses two rounds of in-place access. -/
def twice (b : Budget) : Budget :=
  { b with points := 2 * b.points, rounds := 2 * b.rounds }

theorem permits_twice (b : Budget) (k : ℕ) :
    ((twice b).permits k ∧ ((twice b).spend k).permits k) ↔ b.permits k := by
  simp only [Budget.permits, twice, Budget.spend]
  omega

theorem spend_twice (b : Budget) (k : ℕ) :
    ((twice b).spend k).spend k = twice (b.spend k) := by
  simp only [twice, Budget.spend, Budget.mk.injEq, and_true]
  omega

variable [Fintype A] [DecidableEq A]

noncomputable def localCopy (e : Equiv.Perm A) : SubInstrument A A (Fin 1) :=
  (SubInstrument.relabel e).map fun _ => 0

theorem localCopy_post (e : Equiv.Perm A) (ρ : SubState A) (i : Fin 1) :
    (localCopy e).post ρ i = (SubInstrument.relabel e).post ρ () := by
  apply SubState.ext
  rw [DSubInstrument.matrix_post, DSubInstrument.matrix_post, localCopy,
    SubInstrument.branch_map_apply, Subsingleton.elim i 0]
  exact tsum_eq_single ⟨(), rfl⟩ (fun u hu => (hu (Subsingleton.elim _ _)).elim) |>.trans rfl

noncomputable def Program.toInPlace : Program I Lane A → Program I DirectedState A
  | .finish i g => .finish i g
  | .sign i m next => .sign i m fun z => (next z).toInPlace
  | .act op next => .act op fun i => (next i).toInPlace
  | @Program.batch _ _ _ _ k F l next =>
    .batch (F := QReg.of ((Fin k → KeccakState) × F)) (ports l (Equiv.refl _))
      (.act (localCopy (parallel l copyImage)) fun _ =>
        .batch (F := QReg.of ((Fin k → KeccakState) × F)) (ports l flip) next.toInPlace)

variable [DecidableEq I]

theorem Program.eval_toInPlace (p : Spec.Profile) (S : I → Signer)
    (σ : Equiv.Perm KeccakState) (sel : I → Prop) (c : Program I Lane A)
    (b : Budget) (logs : I → Log) (ρ : SubState A) :
    c.toInPlace.eval p S (inPlace σ) sel (twice b) logs ρ =
      c.eval p S (permutationGate σ) sel b logs ρ := by
  induction c generalizing b logs ρ with
  | finish i g => simp only [toInPlace, eval]
  | sign i m next ih =>
    simp only [toInPlace, eval, show (twice b).requests = b.requests from rfl]
    split
    · exact ih _ b.request _ _
    · rfl
  | act op next ih =>
    simp only [toInPlace, eval]
    exact Finset.sum_congr rfl fun i _ => ih i _ _ _
  | @batch k F l next ih =>
    simp only [toInPlace, eval, Fin.sum_univ_one, localCopy_post,
      post_relabel_post_relabel, gate_composition, spend_twice, ih]
    have h := permits_twice b k
    split_ifs <;> first | rfl | tauto

noncomputable def Adversary.toInPlace (a : Adversary I Lane A) : Adversary I DirectedState A :=
  ⟨a.initial, fun pks => (a.main pks).toInPlace⟩

variable [Fintype I]

noncomputable def inPlaceAdvantage (p : Spec.Profile) (a : Adversary I DirectedState A)
    (b : Budget) : ℝ≥0∞ :=
  experiment p (fun d => ((permutationWorld p d).1, inPlace d.2)) a b (fun _ => True)

/-- Exact simulation for arbitrary adaptive programs, including overrun branches. -/
theorem permutationAdvantage_eq_inPlace (p : Spec.Profile) (a : Adversary I Lane A)
    (b : Budget) :
    permutationAdvantage p a b = inPlaceAdvantage p a.toInPlace (twice b) := by
  unfold permutationAdvantage inPlaceAdvantage experiment
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Adversary.toInPlace, permutationWorld, Program.eval_toInPlace]

end leanSphincs.QuantumBytes
