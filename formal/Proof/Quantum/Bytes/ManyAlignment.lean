/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.ManyRounds
public import Proof.Quantum.Bytes.Alignment
public import Proof.Quantum.Bytes.AllHistory

/-! # Fixed-table agreement for parallel simulation of many users -/

@[expose] public section
open Quantum OracleComp OracleSpec
open scoped ENNReal
namespace leanSphincs.QuantumBytes.Many
open ByteQrom QuantumGame QuantumProof Aux QuantumProof.Hybrid
open ByteQrom.Parallel (narrow wide actN slots)
noncomputable section
variable [Params] {B n L : ℕ} {E : Type} [Fintype E] [DecidableEq E]
variable (v : Visible signatureLimit L) (z : PlantReg signatureLimit L B)

abbrev RC (B : ℕ) (E : Type) [Fintype E] [DecidableEq E] :=
  QComp (Batch.spec B) (RoundWorkspace B E) (RoundWorkspace B E) Outcome

def massAt (h : History) (p : RC B E) (ρ : SubState (Workspace B E)) :=
  leafMass (spec := Batch.spec B) Batch.advance (SubState.basis z)
    (Batch.real B v) p h (ρ.prod (SubState.basis z)) (fun h => Stop.score false h.1)

theorem auxiliary {α : Type} (x : OracleComp HashesSpec α)
    (fits : Fits B (calls x)) (k : α → QuantumGame.Program B E) (g : α → RC B E)
    (h : History) (ρ : SubState (Workspace B E))
    (ih : ∀ y (h' : History), h'.1 = h.1 → narrow v z h'.1 (k y) ρ = massAt v z h' (g y) ρ) :
    narrow v z h.1 (.block (calls x) fits k) ρ =
      massAt v z h ((x.toQuantumAt (basis B _)).bind g) ρ := by
  unfold narrow wide massAt
  rw [QuantumGame.Program.widen, compileProgram, QuantumComp₂.bind_eq]
  clear fits
  induction x using OracleComp.inductionOn generalizing h with
  | pure a =>
    rw [calls, simulateQ_pure, simulateQ_pure, StateT.run_pure, ExceptT.run_pure,
      QuantumComp₂.pure_eq, QuantumComp₂.pure_bind, OracleComp.toQuantumAt_pure, QuantumComp₂.pure_bind]
    exact ih a h rfl
  | query_bind i mx recu =>
    erw [calls_bind, simulateQ_bind, simulateQ_spec_query, blockM_run_bind_bind,
      OracleComp.toQuantumAt_query_bind, QuantumComp₂.bind_assoc]
    have ha := BasisRun.xor ((plantRuntime B v).direct v.publicKey h.1) z
    rcases i with b | b
    · let addr := windowPort B .keccak b
      let a := BasisRun.call (α := Outcome) (C := RoundWorkspace B (E × WideAncilla)) (spec := gameSpec B)
        recordReply (SubState.basis z) ((plantRuntime B v).step v.publicKey) .direct
        (RoundWorkspace B (E × WideAncilla)) ((addr,0) : Port B × ShakeOutput)
        (fun (o : Port B × ShakeOutput) _ => o.2)
      have c := BasisRun.call (spec := Batch.spec B) Batch.advance (SubState.basis z)
        (Batch.real B v) (.inl .direct) (RoundWorkspace B E) ((addr,0) : Port B × ShakeOutput)
        (fun (o : Port B × ShakeOutput) _ => lowAnswer o.2)
        (fun r => ((mx r).toQuantumAt (basis B _)).bind g)
        h ρ z z (fun h => Stop.score false h.1) _ () ha
      simp only [blockImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, blockM_run_lift,
        QuantumComp₂.bind_assoc, QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure, QuantumComp₂.pure_bind]
      erw [directCall, a _ h.1 (widenState ρ) z z (Stop.score false) _ () ha, c]
      exact recu _ (Batch.advance (.inl .direct) () h) ih
    · let addr := windowPort B .shake b
      let a := BasisRun.call (α := Outcome) (C := RoundWorkspace B (E × WideAncilla)) (spec := gameSpec B)
        recordReply (SubState.basis z) ((plantRuntime B v).step v.publicKey) .direct
        (RoundWorkspace B (E × WideAncilla)) ((addr,0) : Port B × ShakeOutput)
        (fun (o : Port B × ShakeOutput) _ => o.2)
      have c := BasisRun.call (spec := Batch.spec B) Batch.advance (SubState.basis z)
        (Batch.real B v) (.inl .direct) (RoundWorkspace B E) ((addr,0) : Port B × ShakeOutput)
        (fun (o : Port B × ShakeOutput) _ => o.2)
        (fun r => ((mx r).toQuantumAt (basis B _)).bind g)
        h ρ z z (fun h => Stop.score false h.1) _ () ha
      simp only [blockImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, blockM_run_lift,
        QuantumComp₂.bind_assoc, QuantumComp₂.pure_bind]
      erw [directCall, a _ h.1 (widenState ρ) z z (Stop.score false) _ () ha, c]
      exact recu _ (Batch.advance (.inl .direct) () h) ih

open _root_.AllowedTable in
theorem batchStep (h : History) {k : ℕ} {F : QReg} (l : Layout B E F k)
    (g : RC B E) (ρ : SubState (Workspace B E)) :
    leafMass (spec := Batch.spec B) Batch.advance (SubState.basis z) (Batch.real B v)
      (QuantumComp₂.queryBind (A := RoundWorkspace B E) (spec := Batch.spec B) (L := LocalSig.instruments) (.inr k) F l.expose
        fun _ => (QComp.act (B := RoundWorkspace B E) (SubInstrument.relabel l.expose.symm)).bind
          fun _ => g) h (ρ.prod (SubState.basis z)) (fun h => Stop.score false h.1) =
    massAt v z (h.1,h.2+1) g ((SubInstrument.relabel
      (batchPerm l (narrowRead (v.answer z.2 h.1 z.1)))).post ρ ()) := by
  let : Unique ((Batch.spec B).Result (.inr k)) := inferInstanceAs (Unique Unit)
  erw [leafMass_queryBind, tsum_fintype, Fintype.sum_unique]
  let R := QuantumRuntime.mk (spec := Batch.spec B) (Reg B L) (SubState.basis z)
    (Batch.real B v h)
  let H := Batch.readReal B v h k
  have ha := Parallel.tableActs H z
  have hx := BasisRun.query (A := RoundWorkspace B E) R (.inr k) F l.expose _ _ _ () ha ρ ()
  erw [hx, relabel_bind_pure_unit, leafMass_act_bind, tsum_fintype, Fintype.sum_unique]
  erw [BasisRun.frame (A := QReg.of (Batch.Wires B k × F)) (W := RoundWorkspace B E)
    (SubInstrument.relabel l.expose.symm) _ z, post_relabel_post_relabel]
  have he : (l.expose.trans ((oracleEquiv (H z)).prodCongr (Equiv.refl F))).trans l.expose.symm =
      batchPerm l (narrowRead (v.answer z.2 h.1 z.1)) :=
    Equiv.ext (l.restore_batch _)
  erw [he]
  rfl

variable (svc : Service) (shape : KeyShape) (hB : 688 ≤ B) (j : Fin n) (seeds : Fin n → MasterSeed)
    (read : Candidate → SignedMessage) (cache : CacheKeys n)

set_option maxHeartbeats 600000 in
theorem same (h : History) (x : QuantumBytes.Program (Fin n) (Wire B) (Workspace B E))
    (b : Budget) (t : ℕ) (hl : h.1.log.length + t = signatureLimit)
    (ρ : SubState (Workspace B E)) :
    narrow v z h.1 (play svc shape hB j seeds read cache x b) ρ =
      massAt v z h (rounds svc j seeds read cache v.publicKey x b t) ρ := by
  induction x generalizing h b t ρ with
  | finish i g =>
    rw [play, rounds]
    exact Parallel.program v z read h (.finish g) ⟨0,0,0,0⟩ (by dsimp; omega) ρ
  | act op next ih =>
    rw [play, actN, massAt, rounds, QuantumComp₂.bind_eq,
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
    exact ih i h b t hl _

  | @batch k F l next ih =>
    rw [play, rounds]
    split
    · rw [slots, Serial.onSlots_all]
      rw [massAt, batchStep v z h (F := F) (l := l)]
      exact ih (h.1,h.2+1) (b.spend k) t hl _
    · simp [serialLoss, actN, massAt, leafMass_pure, Stop.score, Outcome.win]
  | sign i m next ih =>
    rw [play, rounds]
    split
    · split
      · split
        · have hn : h.1.log.length < signatureLimit := by omega
          rw [narrow, wide, QuantumGame.Program.widen, compileProgram,
            QuantumComp₂.bind_eq, massAt, QuantumComp₂.bind_eq]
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
            have hi := ih (s.map Spec.encSignature) h' b.request (t-1) (by omega) ρ
            rw [narrow, wide, he] at hi
            exact hi
        · have hn : ¬ h.1.log.length < signatureLimit := by omega
          rw [narrow, wide, QuantumGame.Program.widen, compileProgram, QuantumComp₂.bind_eq, massAt]
          unfold ask
          erw [simulateQ_bind, simulateQ_spec_query, blockM_run_bind_bind, blockImpl_run_sign,
            ite_eq_right hn, QuantumComp₂.pure_bind]
          simp [leafMass_pure, Stop.score, Outcome.win]
      · refine auxiliary v z _ _ _ _ h ρ ?_
        intro y h' he
        exact ih _ h' b.request t (by rw [he]; exact hl) ρ
    · simp [serialLoss, actN, massAt, leafMass_pure, Stop.score, Outcome.win]
open QuantumRuntime
open _root_.AllowedTable
variable (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E)) (b : Budget)

def onSerial (z : PlantReg signatureLimit L B) :=
  leafMass (spec := gameSpec B) recordReply (SubState.basis z)
    ((plantRuntime B v).step v.publicKey) (QuantumProof.compile (reduceWith svc shape hB j seeds read a b) v.publicKey)
    ⟨[]⟩ ((SubState.basis ()).prod (SubState.basis z)) (Stop.score false)

def onRounds (z : PlantReg signatureLimit L B) :=
  leafMass (spec := Batch.spec B) Batch.advance (SubState.basis z)
    (Batch.real B v) (parallelRun svc j seeds read a v.publicKey b)
    start ((SubState.basis ()).prod (SubState.basis z)) (fun h => Stop.score false h.1)

/-- The two compilers can be compared separately at each classical table, even
when the adversary keeps an entangled workspace across signing requests. -/
theorem compare (h : ∀ z, onSerial v svc shape hB j seeds read a b z ≤ onRounds v svc j seeds read a b z) :
    (plantRuntime B v).eventMass Outcome.win (reduceWith svc shape hB j seeds read a b) ≤
      Batch.event (toLeafComp (parallelRun svc j seeds read a v.publicKey b))
        (fun z => Outcome.win z.2.2.2 z.1.1) (Batch.real B v) := by
  have left := eventMass_eq_sum_basis
    (I := LocalSig.Interp.instruments) (localHistory := fun _ _ h => h)
    (queryHistory := recordReply) (fun b => Outcome.win b.2.2.2 b.1)
    ((plantRuntime B v).step v.publicKey) (Matching.control v v.publicKey)
    (init B L) (QuantumProof.compile (reduceWith svc shape hB j seeds read a b) v.publicKey) ⟨[]⟩
    (SubState.basis ()).posSemidef
  have right := eventMass_eq_sum_basis (spec := Batch.spec B)
    (I := LocalSig.Interp.instruments) (localHistory := fun _ _ h => h)
    (queryHistory := Batch.advance) (fun z => Outcome.win z.2.2.2 z.1.1)
    (Batch.real B v) (Parallel.controls v B) (init B L)
    (toLeafComp (parallelRun svc j seeds read a v.publicKey b)) start (SubState.basis ()).posSemidef
  rw [GameRuntime.eventMass, tsum_eq_single v.publicKey]
  · have hi : (plantRuntime B v).init v.publicKey = init B L := ite_eq_left rfl
    simp only [GameRuntime.run, hi]
    rw [Batch.event, QuantumComp.historyEventMass_eq_branchWeight, DSubInstrument.branchWeight_eq_tsum]
    erw [← runWithRuntimeHistory_eq (spec := Batch.spec B) LocalSig.Interp.instruments
      (fun _ _ h => h) Batch.advance (init B L) (Batch.real B v)
      (toLeafComp (parallelRun svc j seeds read a v.publicKey b)) start]
    refine le_trans left.le (le_trans ?_ right.ge)
    refine Finset.sum_le_sum fun z _ => mul_le_mul_right ?_ _
    specialize h z
    unfold onSerial onRounds leafMass outcomeMass at h
    simp only [Stop.score, Bool.false_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero] at h
    exact h
  · intro pk hp
    have hi : (plantRuntime B v).init pk = nullState _ := ite_eq_right hp
    simp [GameRuntime.run, hi, nullState]

theorem agree : onSerial v svc shape hB j seeds read a b z ≤ onRounds v svc j seeds read a b z := by
  rw [onSerial, onRounds, compile, parallelRun, leafMass_act_bind, leafMass_act_bind,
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
  erw [hp, hp]

  apply le_of_eq
  refine auxiliary v z (prepare j v.publicKey seeds)
    (calls_fits hB (prepare_bound shape j _ seeds).2)
    (fun keys => play svc shape hB j seeds read (fun i => (keys i).2)
      (a.main fun i => Spec.encPublicKey (keys i).1) b)
    (fun keys => rounds svc j seeds read (fun i => (keys i).2) v.publicKey
      (a.main fun i => Spec.encPublicKey (keys i).1) b signatureLimit)
    start a.initial ?_
  intro keys h' he
  exact same v z svc shape hB j seeds read (fun i => (keys i).2) h' _ b _ (by rw [he]; simp) _

open QuantumProof.Routed
include shape in
theorem fixed (wf : v.WellFormed)
    (f : Table B L) (hf : ∀ i, f i ∈ allowed v i) :
    Batch.sourceMass v (toLeafComp (parallelRun svc j seeds read a v.publicKey b))
      (fun z => Outcome.win z.2.2.2 z.1.1) (SubState.basis f) = 0 := by
  have hp (i : Cell B L) : f i ∉ forbiddenCell v i := Finset.mem_compl.mp (hf i)
  let ctx : Context B L := ⟨v, ⟨f,hp⟩, Terminal.replay _ shape wf, shape⟩
  refine Eq.trans ?_ (run_safe svc j seeds read ctx a b start (SubState.basis ()) rfl .empty)
  refine tsum_congr fun z => ?_
  simp only [Stop.score, Bool.false_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero]
  rfl

open QuantumProof.AllHistory QuantumProof.Certificate QuantumProof.Ledger
theorem cutWith (life : Lifetime) (hw : L ≤ digestAttemptLimit) {c : ℚ}
    (hc : AllHistory.Certified 4 2 c) :
    P_cut (reduceWith svc shape hB j seeds read a b) L ≤ ENNReal.ofReal
      ((Batch.weight (depthWith svc n b + 812) (workWith svc n b + 812) * (c/2) : ℚ) : ℝ) := by
  let d := depthWith svc n b + 812
  let Q := workWith svc n b + 812
  let w := (d : ℚ) * ((1 : ℚ) / 2^144 * Q)
  have hw0 : 0 ≤ w := by unfold w; positivity
  have he : Batch.weight d Q * (c / 2) = w * c := by unfold w Batch.weight; ring
  rw [he]
  refine mean_cut shape _ hw (fun x => w * allCost 4 2 x) _ ?_ ?_
  · apply Ledger.mean_le
    · exact fun x => mul_nonneg hw0 (div_nonneg
        (mul_nonneg (by norm_num) (le_max_of_le_left (by norm_num))) (sq_nonneg _))
    rw [← Finset.mul_sum, mul_left_comm (Fintype.card Logs : ℚ)]
    exact mul_le_mul_of_nonneg_left hc hw0
  intro t ω
  let u := visibleOf t ω
  let x := toLeafComp (parallelRun svc j seeds read a u.publicKey b)
  have h := Batch.event_le_of_fixed u x (fun z => Outcome.win z.2.2.2 z.1.1)
    shape (density u shape life) (run_budget svc j seeds read shape a _ b .rounds)
    (run_budget svc j seeds read shape a _ b .points)
    (fixed u svc shape j seeds read a b (visibleOf_wellFormed t ω))
  refine (compare u svc shape hB j seeds read a b (fun z => agree u z svc shape hB j seeds read a b)).trans (h.trans ?_)
  refine (mul_le_mul_right (mul_le_mul_left (rate_le u shape life) _) _).trans_eq ?_
  change (d : ℝ≥0∞) * (_ * (Q : ℝ≥0∞)) = _
  have hpos : 0 ≤ (allCost 4 2 (ledger u.tape) : ℝ) := by
    exact_mod_cast (show 0 ≤ allCost 4 2 (ledger u.tape) from div_nonneg
      (mul_nonneg (by norm_num) (le_max_of_le_left (by norm_num))) (sq_nonneg _))
  rw [← ENNReal.ofReal_natCast Q, ← ENNReal.ofReal_natCast d,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change _ = ((w * allCost 4 2 (ledger u.tape) : ℚ) : ℝ)
  unfold w
  push_cast
  ring

theorem cut (life : Lifetime) (hw : L ≤ digestAttemptLimit) {c : ℚ}
    (hc : AllHistory.Certified 4 2 c) :
    P_cut (reduce shape hB j seeds read a b) L ≤ ENNReal.ofReal
      ((Batch.weight (depth n b + 812) (work n b + 812) * (c/2) : ℚ) : ℝ) :=
  by simpa only [reduce, work, workWith, depth, depthWith, full] using
    cutWith full shape hB j seeds read a b life hw hc

end
end leanSphincs.QuantumBytes.Many
