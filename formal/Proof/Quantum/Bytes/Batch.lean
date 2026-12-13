/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Wide
public import VCVio.Quantum.Foundations.Parallel

/-!
# A parallel round of tagged XOR calls

A layout identifies the adversary's workspace with a family of query registers and a
spectator. Every lane sees the same table. The serial compiler routes each lane through
the single query register and restores its layout before visiting the next one.
-/

@[expose] public section
open Quantum
open scoped ENNReal
namespace leanSphincs.ByteQrom
open QuantumGame QuantumProof
variable [Params] {B k : ℕ} {E F : Type}

abbrev Wire (B : ℕ) := Port B × ShakeOutput

abbrev Layout (B : ℕ) (E F : Type) (k : ℕ) :=
  Workspace B E ≃ (Fin k → Wire B) × F

def batchPerm (l : Layout B E F k) (H : Port B → ShakeOutput) :
    Equiv.Perm (Workspace B E) :=
  l.trans (((Equiv.piCongrRight fun _ : Fin k => queryPerm H).prodCongr
    (Equiv.refl F)).trans l.symm)

namespace Serial
variable [Fintype E] [Fintype F] (l : Layout B E F k)

def split (i : Fin k) : Workspace B E ≃ Wire B × (({j // j ≠ i} → Wire B) × F) :=
  l.trans (((Equiv.funSplitAt i (Wire B)).prodCongr (Equiv.refl F)).trans
    (Equiv.prodAssoc _ _ _))

noncomputable def rest (i : Fin k) : (({j // j ≠ i} → Wire B) × F) ≃ E := by
  have eq := Fintype.card_congr (split l i)
  change Fintype.card (Wire B × E) = _ at eq
  rw [Fintype.card_prod (Wire B) E, Fintype.card_prod (Wire B) (_ × F)] at eq
  haveI : Nonempty (Wire B) := ⟨(.keccak, ⟨0, Fin.elim0⟩), 0⟩
  exact Fintype.equivOfCardEq (Nat.eq_of_mul_eq_mul_left Fintype.card_pos eq.symm)

noncomputable def focus (i : Fin k) : Equiv.Perm (Workspace B E) :=
  (split l i).trans ((Equiv.refl _).prodCongr (rest l i))

def onSlots (H : Port B → ShakeOutput) (is : List (Fin k)) : Equiv.Perm (Workspace B E) :=
  l.trans (((SubInstrument.sequenceEquiv (fun i => piSlotEquiv i (queryPerm H)) is).prodCongr
    (Equiv.refl F)).trans l.symm)

omit [Fintype E] [Fintype F] in
theorem onSlots_all (H : Port B → ShakeOutput) :
    onSlots l H (List.finRange k) = batchPerm l H := by
  unfold onSlots batchPerm
  rw [SubInstrument.sequenceEquiv_piSlot_finRange (QReg.of (Wire B))]

theorem focus_apply (H : Port B → ShakeOutput) (i : Fin k) (x : Workspace B E) :
    (focus l i).symm ((queryPerm H).prodCongr (Equiv.refl E) (focus l i x)) =
      l.symm (piSlotEquiv i (queryPerm H) (l x).1, (l x).2) := by
  apply (focus l i).injective
  rw [Equiv.apply_symm_apply]
  simp only [focus, split, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.apply_symm_apply]
  change (queryPerm H ((l x).1 i), rest l i ((fun j => (l x).1 j.val), (l x).2)) =
    (piSlotEquiv i (queryPerm H) (l x).1 i,
      rest l i ((fun j => piSlotEquiv i (queryPerm H) (l x).1 j.val), (l x).2))
  simp only [piSlotEquiv_apply, ↓reduceIte]
  congr 3
  funext j
  simp [j.property]

variable [DecidableEq E]

noncomputable def move (e : Equiv.Perm (Workspace B E)) :
    SubInstrument (Workspace B E) (Workspace B E) (Fin 1) :=
  (SubInstrument.relabel e).map fun _ => 0

theorem move_post (e : Equiv.Perm (Workspace B E)) (ρ : SubState (Workspace B E)) (i : Fin 1) :
    (move e).post ρ i = (SubInstrument.relabel e).post ρ () := by
  apply SubState.ext
  rw [DSubInstrument.matrix_post, DSubInstrument.matrix_post, move,
    SubInstrument.branch_map_apply, Subsingleton.elim i 0]
  exact tsum_eq_single ⟨(), rfl⟩ (fun u hu => (hu (Subsingleton.elim _ _)).elim) |>.trans rfl

noncomputable def slots (p : Program B E) : List (Fin k) → Program B E
  | [] => p
  | i :: is => .act (move (focus l i)) fun _ => .hash
      (.act (move (focus l i).symm) fun _ => slots p is)

theorem within {q s : ℕ} {p : Program B E} (is : List (Fin k)) (h : is.length ≤ q)
    (hp : p.Within (q - is.length) s) : (slots l p is).Within q s := by
  induction is generalizing q with
  | nil => exact hp
  | cons i is ih =>
    simp only [List.length_cons] at h hp
    rw [slots, Program.Within]
    intro _
    rw [Program.Within]
    refine ⟨by omega, ?_⟩
    rw [Program.Within]
    intro _
    exact ih (q := q - 1) (by omega) (by rwa [show q - 1 - is.length = q - (is.length + 1) by omega])

theorem eval (T : AnalysisDom B → ShakeOutput) (H : Port B → ShakeOutput)
    (pk : PublicKey) (sk : Seeded.SecretKey) (p : Program B E) (log : SigningSpec.QueryLog)
    (ρ : SubState (Workspace B E)) (is : List (Fin k)) :
    (slots l p is).evalAt T H pk sk wins log ρ =
      p.evalAt T H pk sk wins log ((SubInstrument.relabel (onSlots l H is)).post ρ ()) := by
  induction is generalizing ρ with
  | nil =>
    have he : onSlots l H [] = Equiv.refl _ := Equiv.ext fun x => l.symm_apply_apply x
    rw [slots, he, SubInstrument.relabel_refl]
    simp
  | cons i is ih =>
    simp only [slots, Program.evalAt, Fintype.sum_unique, move_post, ih, SubInstrument.frame_relabel,
      post_relabel_post_relabel]
    congr 3
    apply Equiv.ext
    intro x
    simp only [Equiv.trans_apply, focus_apply]
    simp only [onSlots, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.apply_symm_apply,
      SubInstrument.sequenceEquiv]
    rfl
end Serial
end leanSphincs.ByteQrom
