/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.Endpoint

/-! # Alignment of the two planted compilers on a basis table -/

@[expose] public section
open Quantum OracleComp OracleSpec
open scoped ENNReal
namespace leanSphincs.ByteQrom.Parallel
open QuantumGame QuantumProof QuantumProof.Hybrid
noncomputable section
variable [Params] {B L : ℕ} {E : Type} [Fintype E] [DecidableEq E]
variable (v : Visible signatureLimit L) (z : PlantReg signatureLimit L B)

def wide (h : SlotHistory) (p : Program B E) (ρ : SubState (Workspace B E)) :=
  leafMass (spec := gameSpec B) recordReply (SubState.basis z)
    ((plantRuntime B v).step v.publicKey) (compileProgram v.publicKey p h.log.length)
    h (ρ.prod (SubState.basis z)) (Stop.score false)

theorem actWide (h : SlotHistory) {n : ℕ}
    (op : SubInstrument (Workspace B E) (Workspace B E) (Fin n))
    (k : Fin n → Program B E) (ρ : SubState (Workspace B E)) :
    wide v z h (.act op k) ρ = ∑ i, wide v z h (k i) (op.post ρ i) := by
  rw [wide, compileProgram, QuantumComp₂.bind_eq, leafMass_act_bind, tsum_fintype,
    Fintype.sum_option]
  simp only [QuantumComp₂.pure_eq, leafMass_pure, Stop.score, Outcome.win, Bool.false_eq_true,
    ↓reduceIte, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [BasisRun.frame (A := QReg.of (Workspace B E)) (W := QReg.of (Workspace B E)) (K := (plantRuntime B v).D.carrier) (op.complete (restState _)) ρ z]
  have hp : (op.complete (restState _)).post ρ (some i) = op.post ρ i := by
    apply SubState.ext
    rw [DSubInstrument.matrix_post, SubInstrument.complete_branch_some]
    rfl
  rw [hp]
  rfl

theorem hashWide (h : SlotHistory) (p : Program B E) (ρ : SubState (Workspace B E)) :
    wide v z h (.hash p) ρ = wide v z h p
      (((SubInstrument.relabel (queryPerm (wideRead (v.answer z.2 h z.1)))).frame E).post ρ ()) := by
  let : Unique ((gameSpec B).Result .direct) := inferInstanceAs (Unique Unit)
  let R := QuantumRuntime.mk (spec := gameSpec B) (plantRuntime B v).D (SubState.basis z)
    ((plantRuntime B v).step v.publicKey h)
  erw [wide, compileProgram, leafMass_queryBind, tsum_fintype, Fintype.sum_unique]
  have hx := BasisRun.xor ((plantRuntime B v).direct v.publicKey h) z
  erw [BasisRun.query (A := QReg.of (Workspace B E)) R GamePort.direct (QReg.of E)
    (Equiv.refl _) _ _ _ () hx ρ]
  erw [SubInstrument.frame_relabel, relabel_bind_pure_unit]
  rfl

def narrow (h : SlotHistory) (p : Program B E) (ρ : SubState (Workspace B E)) :=
  wide v z h p.widen (widenState ρ)

theorem actN (h : SlotHistory) {n : ℕ}
    (op : SubInstrument (Workspace B E) (Workspace B E) (Fin n))
    (k : Fin n → Program B E) (ρ : SubState (Workspace B E)) :
    narrow v z h (.act op k) ρ = ∑ i, narrow v z h (k i) (op.post ρ i) := by
  simp only [narrow, Program.widen, actWide, post_frameWide_widenState]

theorem hashN (h : SlotHistory) (p : Program B E) (ρ : SubState (Workspace B E)) :
    narrow v z h (.hash p) ρ = narrow v z h p
      (((SubInstrument.relabel (queryPerm (narrowRead (v.answer z.2 h z.1)))).frame E).post ρ ()) := by
  simp only [narrow, Program.widen, actWide, hashWide, Fintype.sum_unique]
  apply congrArg (wide v z h p.widen)
  rw [post_widenSwapOp, post_widenSwapOp, SubInstrument.frame_relabel,
    SubInstrument.frame_relabel, post_relabel_post_relabel, post_relabel_post_relabel]
  exact post_relabel_widenState (narrowPart_widenSwap_symm _) ρ

open Serial in
/-- The log stays fixed throughout all the lanes of one serialized batch. -/
theorem slots (h : SlotHistory) {k : ℕ} {F : QReg} (l : Layout B E F k)
    (p : Program B E) (ρ : SubState (Workspace B E)) (is : List (Fin k)) :
    narrow v z h (Serial.slots l p is) ρ =
      narrow v z h p ((SubInstrument.relabel
        (onSlots l (narrowRead (v.answer z.2 h z.1)) is)).post ρ ()) := by
  induction is generalizing ρ with
  | nil =>
    have he : onSlots l (narrowRead (v.answer z.2 h z.1)) [] = Equiv.refl _ :=
      Equiv.ext fun x => l.symm_apply_apply x
    rw [Serial.slots, he, SubInstrument.relabel_refl]
    simp
  | cons i is ih =>
    simp only [Serial.slots, actN, hashN, Fintype.sum_unique, move_post, ih,
      SubInstrument.frame_relabel, post_relabel_post_relabel]
    apply congrArg (narrow v z h p)
    congr 2
    apply Equiv.ext
    intro x
    simp only [Equiv.trans_apply, focus_apply]
    simp only [onSlots, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.apply_symm_apply,
      SubInstrument.sequenceEquiv]
    rfl

variable (read : Candidate → SignedMessage)

def bat (h : History) (x : Strategy B E) (b : Budget) (ρ : SubState (Workspace B E)) :=
  leafMass (spec := Batch.spec B) Batch.advance (SubState.basis z)
    (Batch.real B v) (x.roundProgram read v.publicKey b) h (ρ.prod (SubState.basis z))
    (fun h => Stop.score false h.1)

open _root_.AllowedTable in
theorem tableActs {K : Type} [Fintype K] [DecidableEq K] {j : ℕ}
    (H : K → (Fin j → Port B) → Fin j → Routed.Y) (z : K) :
    BasisRun.Acts (SubInstrument.relabel (tableOracleEquiv H)) z z (oracleEquiv (H z)) () := by
    rintro ⟨⟩ M
    rw [DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self, LinearMap.id_comp,
      SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply]
    ext ⟨a,i⟩ ⟨b,j'⟩
    by_cases hi : z = i <;> by_cases hj : z = j'
    · subst i j'
      rfl
    all_goals
      simp [Matrix.submatrix_apply, SubState.matrix_basis, Matrix.single_apply,
        tableOracleEquiv, hi, hj]
    · split <;> first | rfl | (subst_vars; rfl)
    · split <;> first | rfl | (subst_vars; rfl)

open _root_.AllowedTable in
theorem batch (h : History) {j : ℕ} {F : QReg} (l : Layout B E F j)
    (x : Strategy B E) (b : Budget) (hb : b.permits j) (ρ : SubState (Workspace B E)) :
    bat v z read h (.batch l x) b ρ =
    bat v z read (h.1,h.2+1) x (b.spend j) ((SubInstrument.relabel
      (batchPerm l (narrowRead (v.answer z.2 h.1 z.1)))).post ρ ()) := by
  let : Unique ((Batch.spec B).Result (.inr j)) := inferInstanceAs (Unique Unit)
  erw [bat, Strategy.roundProgram, ite_eq_left hb, leafMass_queryBind, tsum_fintype,
    Fintype.sum_unique]
  let R := QuantumRuntime.mk (spec := Batch.spec B) (Reg B L) (SubState.basis z)
    (Batch.real B v h)
  let H := Batch.readReal B v h j
  have ha := tableActs H z
  have hx := BasisRun.query (A := RoundWorkspace B E) R (.inr j) F l.expose _ _ _ () ha ρ ()
  erw [hx, relabel_bind_pure_unit, leafMass_act_bind, tsum_fintype, Fintype.sum_unique]
  erw [BasisRun.frame (A := QReg.of (Batch.Wires B j × F)) (W := RoundWorkspace B E)
    (SubInstrument.relabel l.expose.symm) _ z, post_relabel_post_relabel]
  have he : (l.expose.trans ((oracleEquiv (H z)).prodCongr (Equiv.refl F))).trans l.expose.symm =
      batchPerm l (narrowRead (v.answer z.2 h.1 z.1)) :=
    Equiv.ext (l.restore_batch _)
  erw [he]
  rfl

theorem sameVerify {α : Type} (x : OracleComp HashSpec α) (k : α → Outcome)
    (h : History) (ρ : SubState (Workspace B E)) :
    leafMass (spec := gameSpec B) recordReply (SubState.basis z)
      ((plantRuntime B v).step v.publicKey)
      ((x.toQuantumAt (verifyImpl B (RoundWorkspace B (E × WideAncilla)))).bind
        (fun r => QuantumComp₂.pure (k r))) h.1 ((widenState ρ).prod (SubState.basis z))
      (Stop.score false) =
    leafMass (spec := Batch.spec B) Batch.advance (SubState.basis z)
      (Batch.real B v) ((x.toQuantumAt (batchVerify B (RoundWorkspace B E))).bind
        (fun r => QuantumComp₂.pure (k r))) h (ρ.prod (SubState.basis z))
      (fun h => Stop.score false h.1) := by
  induction x using OracleComp.inductionOn generalizing h with
  | pure a =>
    simp only [OracleComp.toQuantumAt_pure, QuantumComp₂.pure_bind, leafMass_pure,
      SubState.trace_re_prod, trace_re_widenState]
    rfl
  | query_bind b mx ih =>
    erw [OracleComp.toQuantumAt_query_bind, OracleComp.toQuantumAt_query_bind,
      QuantumComp₂.bind_assoc, QuantumComp₂.bind_assoc, verifyImpl_apply, RoundReplay.batchVerify_apply]
    let addr := domCell B .keccak b
    have ha := BasisRun.xor ((plantRuntime B v).ver v.publicKey h.1) z
    have a := BasisRun.call (spec := gameSpec B) recordReply (SubState.basis z)
      ((plantRuntime B v).step v.publicKey) .ver (RoundWorkspace B (E × WideAncilla))
      ((addr,0) : AnalysisDom B × ShakeOutput)
      (fun (o : AnalysisDom B × ShakeOutput) _ => lowAnswer o.2)
      (fun r => ((mx r).toQuantumAt (verifyImpl B _)).bind (fun y => QuantumComp₂.pure (k y)))
      h.1 (widenState ρ) z z (Stop.score false) _ () ha
    have c := BasisRun.call (spec := Batch.spec B) Batch.advance (SubState.basis z)
      (Batch.real B v) (.inl .ver) (RoundWorkspace B E) ((addr,0) : AnalysisDom B × ShakeOutput)
      (fun (o : AnalysisDom B × ShakeOutput) _ => lowAnswer o.2)
      (fun r => ((mx r).toQuantumAt (batchVerify B _)).bind (fun y => QuantumComp₂.pure (k y)))
      h ρ z z (fun h => Stop.score false h.1) _ () ha
    erw [a, c]
    exact ih _ (Batch.advance (.inl .ver) () h)

theorem signing (h : History) (m : Request) (next : Reply → Strategy B E)
    (b : Budget) (hb : 0 < b.requests) (hn : h.1.log.length < signatureLimit)
    (ρ : SubState (Workspace B E))
    (ih : ∀ s : Option Signature, ∀ h' : History, h'.1.log.length = h.1.log.length + 1 →
      narrow v z h'.1 ((next (s.map Spec.encSignature)).compile read b.request) ρ =
        bat v z read h' (next (s.map Spec.encSignature)) b.request ρ) :
    narrow v z h.1 ((Strategy.sign m next).compile read b) ρ =
      bat v z read h (.sign m next) b ρ := by
  rw [narrow, wide, Strategy.compile, ite_eq_left hb, Program.widen, compileProgram,
    QuantumComp₂.bind_eq, bat, Strategy.roundProgram, ite_eq_left hb, QuantumComp₂.bind_eq]
  unfold ask
  erw [simulateQ_bind, simulateQ_spec_query, blockM_run_bind_bind, blockImpl_run_sign,
    ite_eq_left hn, QuantumComp₂.bind_assoc]
  let r := plantReply v h.1 (Spec.decMessage m)
  erw [signCall, BasisRun.call (C := RoundWorkspace B (E × WideAncilla)) (spec := gameSpec B) recordReply (SubState.basis z)
    ((plantRuntime B v).step v.publicKey) (.sign (Spec.decMessage m))
    (RoundWorkspace B (E × WideAncilla)) () (fun _ r => r) _ h.1 (widenState ρ) z z
    (Stop.score false) (Equiv.refl Unit) r (BasisRun.constant z r),
  BasisRun.call (C := RoundWorkspace B E) (spec := Batch.spec B) Batch.advance (SubState.basis z)
    (Batch.real B v) (.inl (.sign (Spec.decMessage m))) (RoundWorkspace B E)
    () (fun _ r => r) _ h ρ z z (fun h => Stop.score false h.1)
    (Equiv.refl Unit) r (BasisRun.constant z r)]
  cases r with
  | overflow =>
    simp [QuantumComp₂.pure_bind, leafMass_pure, Stop.score, Outcome.win]
  | reply s =>
    simp only [QuantumComp₂.pure_bind, simulateQ_pure, StateT.run_pure, ExceptT.run_pure,
      QuantumComp₂.pure_eq]
    let h' := Batch.advance (B := B) (.inl (.sign (Spec.decMessage m))) (.reply s) h
    have he : h'.1.log.length = h.1.log.length + 1 := by
      change (h.1.log ++ [_]).length = _
      simp
    have hi := ih s h' he
    rw [narrow, wide, he] at hi
    exact hi

theorem program (h : History) (x : Strategy B E) (b : Budget)
    (hl : h.1.log.length + b.requests ≤ signatureLimit) (ρ : SubState (Workspace B E)) :
    narrow v z h.1 (x.compile read b) ρ = bat v z read h x b ρ := by
  induction x generalizing h b ρ with
  | finish g =>
    rw [narrow, wide, Strategy.compile, Program.widen, compileProgram, bat, Strategy.roundProgram]
    simp only [QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure]
    exact sameVerify v z _ _ h ρ
  | act op next ih =>
    rw [Strategy.compile, actN, bat, Strategy.roundProgram, QuantumComp₂.bind_eq,
      leafMass_act_bind, tsum_fintype, Fintype.sum_option]
    simp only [QuantumComp₂.pure_eq, leafMass_pure, Stop.score, Outcome.win, Bool.false_eq_true,
      ↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [BasisRun.frame (A := RoundWorkspace B E) (W := RoundWorkspace B E)
      (op.complete (restState _)) ρ z]
    have hp : (op.complete (restState _)).post ρ (some i) = op.post ρ i := by
      apply SubState.ext
      rw [DSubInstrument.matrix_post, SubInstrument.complete_branch_some]
      rfl
    rw [hp]
    exact ih i h b hl _
  | sign m next ih =>
    by_cases hb : 0 < b.requests
    · refine signing v z read h m next b hb (by omega) ρ ?_
      intro s h' he
      exact ih _ h' b.request (by unfold Budget.request; dsimp; omega) ρ
    · simp [Strategy.compile, hb, serialLoss, actN, bat, Strategy.roundProgram, leafMass_pure,
        Stop.score, Outcome.win]
  | @batch j F l next ih =>
    by_cases hb : b.permits j
    · rw [batch v z read h l next b hb, Strategy.compile, ite_eq_left hb, slots, Serial.onSlots_all]
      exact ih (h.1,h.2+1) (b.spend j) hl _
    · simp [Strategy.compile, hb, serialLoss, actN, bat, Strategy.roundProgram, leafMass_pure,
        Stop.score, Outcome.win]

/-- Both compilers have the same success mass on every table within the signing lifetime. -/
theorem fixed (a : Attacker B E) : Fixed L read a := by
  intro b hb t ω z
  let u := visibleOf t ω
  rw [serial, rounds, compile, Attacker.roundRun, leafMass_act_bind, leafMass_act_bind,
    tsum_fintype, Fintype.sum_option, tsum_fintype, Fintype.sum_option]
  simp only [QuantumComp₂.pure_eq, leafMass_pure, Stop.score, Outcome.win, Bool.false_eq_true, ↓reduceIte,
    mul_zero, zero_add, Fintype.sum_unique]
  erw [BasisRun.frame (A := QReg.of Unit) (W := RoundWorkspace B (E × WideAncilla))
    _ (SubState.basis ()) z, BasisRun.frame (A := QReg.of Unit) (W := RoundWorkspace B E)
    _ (SubState.basis ()) z]
  have hp {A : Type} [Fintype A] [DecidableEq A] (σ : SubState A) :
      ((prepare σ).complete (restState _)).post (SubState.basis ()) (some ()) = σ := by
    apply SubState.ext
    rw [DSubInstrument.matrix_post, SubInstrument.complete_branch_some,
      ← DSubInstrument.matrix_post, prepare_unit]
  erw [hp, hp, min_eq_left hb]
  exact (program u z read start (a.main (Spec.encPublicKey u.publicKey)) b (by simpa using hb) a.initial).le

end
end leanSphincs.ByteQrom.Parallel
