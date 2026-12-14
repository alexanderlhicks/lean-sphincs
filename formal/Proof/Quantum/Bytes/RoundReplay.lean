/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.RoundCompiler
public import Proof.Quantum.Terminal.Reject
public import Proof.Quantum.Hops.BatchLedger

/-! # Fixed-table rejection for the byte adversary's round program -/

@[expose] public section
open Quantum OracleComp OracleSpec
open scoped ENNReal
namespace leanSphincs.ByteQrom.RoundReplay
open QuantumGame QuantumProof QuantumProof.Hybrid QuantumProof.Routed
variable [Params] {B L : ℕ} {A W C : QReg}
variable (c : Context B L) {n : ℕ}

def Safe (n : ℕ) (x : QComp (Batch.spec B) A W Outcome) : Prop :=
  ∀ (h : History) (ρ : SubState A), h.1.log.length = n → Live c.v h.1 →
    leafMass (spec := Batch.spec B) Batch.advance (SubState.basis c.f.1) (Batch.small B c.v) x h
      (ρ.prod (SubState.basis c.f.1)) (fun z => Stop.score false z.1) = 0

theorem ret (o : Outcome) (ho : ∀ h, o.win h = false) :
    Safe c n (QuantumComp₂.pure o : QComp (Batch.spec B) W W Outcome) := by
  intro h ρ _ _
  rw [leafMass_pure]
  simp [Stop.score, ho]

theorem act {α : Type} (op : SubInstrument A W α)
    (k : α → QComp (Batch.spec B) W C Outcome) (hk : ∀ i, Safe c n (k i)) :
    Safe c n ((QComp.act op).bind k) := by
  intro h ρ hn hh
  rw [leafMass_act_bind, tsum_eq_zero_iff]
  intro i
  erw [BasisRun.frame op ρ c.f.1]
  exact hk i h _ hn hh

theorem direct {j : ℕ} (E : QReg) (e : A ≃ (Batch.spec B).In (.inr j) × E)
    (k : (Batch.spec B).Result (.inr j) →
      QComp (Batch.spec B) (QReg.of ((Batch.spec B).Out (.inr j) × E)) C Outcome)
    (hk : ∀ r, Safe c n (k r)) :
    Safe c n (QuantumComp₂.queryBind (.inr j) E e k) := by
  intro h ρ hn hh
  rw [leafMass_queryBind, tsum_eq_zero_iff]
  intro r
  let R := QuantumRuntime.mk (spec := Batch.spec B) (Free B L) (SubState.basis c.f.1)
    (Batch.small B c.v h)
  let F := Batch.readFree B c.v h j
  have ha : BasisRun.Acts (K := (Free B L).carrier) (X := Batch.Wires B j) (Y := Batch.Wires B j)
      (SubInstrument.relabel (tableOracleEquiv F)) c.f.1 c.f.1 (oracleEquiv (F c.f.1)) () := by
    rintro ⟨⟩ M
    rw [DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self, LinearMap.id_comp,
      SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply]
    ext ⟨a,i⟩ ⟨b,j'⟩
    by_cases hi : c.f.1 = i <;> by_cases hj : c.f.1 = j'
    · subst i j'
      rfl
    all_goals
      simp [Matrix.submatrix_apply, SubState.matrix_basis, Matrix.single_apply,
        tableOracleEquiv, hi, hj]
    · split <;> first | rfl | (subst_vars; rfl)
    · split <;> first | rfl | (subst_vars; rfl)
    · right
      erw [SubState.matrix_basis, Matrix.single_apply]
      exact ite_eq_right (fun e => hi e.1)
  have hx := BasisRun.query R (.inr j) E e _ _ _ () ha ρ r
  erw [hx]
  exact hk r _ _ hn hh

theorem sign (m : Message) (k : SignReply → QComp (Batch.spec B) W W Outcome)
    (hn : n < signatureLimit) (hk : ∀ σ, Safe c (n+1) (k (.reply σ)))
    (ho : k .overflow = QuantumComp₂.pure .overflow) :
    Safe c n ((QComp.callBasis (spec := Batch.spec B) (.inl (.sign m)) W () fun _ r => r).bind k) := by
  intro h ρ he hl
  let f : (Free B L).carrier := c.f.1
  have hs (z : SignReply) :
      BasisRun.Acts (K := (Free B L).carrier) (X := Unit) (Y := Unit)
        (SubInstrument.pure z) f f (Equiv.refl Unit) z := by
    intro i M
    rw [SubInstrument.relabel_refl, SubInstrument.pure_bind]
    by_cases hi : i = z
    · subst i
      simp
    · simp [hi]
  have hb := BasisRun.call (spec := Batch.spec B) Batch.advance (SubState.basis f) (Batch.small B c.v)
    (.inl (.sign m)) W () (fun _ r => r) k h ρ f f (fun z => Stop.score false z.1)
      (Equiv.refl Unit) (plantReply c.v h.1 m) (hs _)
  refine hb.trans ?_
  cases hr : plantReply c.v h.1 m with
  | overflow =>
    rw [ho,leafMass_pure]
    simp [Stop.score,Outcome.win]
  | reply σ =>
    exact hk σ _ _ (by change (h.1.log ++ [_]).length = _; simp [he])
      (.extend hl (he ▸ hn) hr)

variable {α : Type}
theorem batchVerify_apply (B : ℕ) (W : QReg) (b : HashInput) :
    batchVerify B W b = QComp.callBasis (spec := Batch.spec B) (.inl GamePort.ver) W
      ((domCell B .keccak b, 0) : AnalysisDom B × ShakeOutput) fun (o : AnalysisDom B × ShakeOutput) _ =>
        lowAnswer o.2 := rfl

theorem verify (x : OracleComp HashSpec α)
    (hx : AllQueriesSatisfy x (fun b => b.length ∈ verifyInputLengths)) (k : α → Outcome)
    (h : History) (ρ : SubState W) :
    leafMass (spec := Batch.spec B) Batch.advance (SubState.basis c.f.1) (Batch.small B c.v)
      ((x.toQuantumAt (batchVerify B W)).bind (fun r => QuantumComp₂.pure (k r))) h
      (ρ.prod (SubState.basis c.f.1)) (fun z => Stop.score false z.1) =
      ENNReal.ofReal (ρ.prod (SubState.basis c.f.1)).matrix.trace.re *
        Stop.score false h.1 (k (evalWithAnswerFn (routedAnswers c.v h.1 c.f) x)) := by
  induction x using OracleComp.inductionOn generalizing h with
  | pure a =>
    rw [OracleComp.toQuantumAt_pure, QuantumComp₂.pure_bind, leafMass_pure, evalWithAnswerFn_pure]
    rfl
  | query_bind b mx ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hx
    have hb : b.length ≤ max B 688 := by
      have ht := hx.1
      rw [verifyInputLengths_eq c.shape.forsTrees_eq] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      omega
    rw [OracleComp.toQuantumAt_query_bind, QuantumComp₂.bind_assoc, batchVerify_apply]
    let F : (Free B L).carrier → AnalysisDom B → ShakeOutput :=
      _root_.AllowedTable.routedRead (route c.v h ∘ id)
    let addr := domCell B .keccak b
    have H := BasisRun.call (spec := Batch.spec B) Batch.advance (SubState.basis c.f.1) (Batch.small B c.v)
      (.inl GamePort.ver) W ((addr, 0) : AnalysisDom B × ShakeOutput)
      (fun (o : AnalysisDom B × ShakeOutput) _ => lowAnswer o.2)
      (fun r => ((mx r).toQuantumAt (batchVerify B W)).bind (fun y => QuantumComp₂.pure (k y)))
      h ρ c.f.1 c.f.1 (fun z => Stop.score false z.1) _ () (BasisRun.xor F c.f.1)
    erw [H, cellXor_apply_zero]
    have he : lowAnswer (F c.f.1 addr) = routedAnswers c.v h.1 c.f b := by
      rw [routedAnswers_apply_of_le _ _ _ hb]
      exact congrArg lowAnswer (read c.v h c.f.1 addr)
    erw [he, ih _ (hx.2 _), evalWithAnswerFn_bind, evalWithAnswerFn_query]
    rfl

variable {E : Type} [Fintype E] [DecidableEq E]

theorem program (read : Candidate → SignedMessage) (p : Strategy B E) (b : Budget)
    (left : n + b.requests ≤ signatureLimit) :
    Safe c n (p.roundProgram read c.v.publicKey b) := by
  induction p generalizing n b with
  | finish y =>
    let g := read y
    intro h ρ _ hl
    rw [Strategy.roundProgram, QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure]
    have he := verify c _ (verify_input_lengths c.v.publicKey g.message g.signature)
      (Outcome.forgery g) h ρ
    refine he.trans ?_
    have hw : Outcome.win (.forgery g (evalWithAnswerFn (routedAnswers c.v h.1 c.f)
        (Concrete.verify c.v.publicKey g.message g.signature))) h.1 = false := by
      rw [Outcome.win]
      by_cases hv : SigningTranscript.Valid h.1.log
      · by_cases ht : evalWithAnswerFn (routedAnswers c.v h.1 c.f)
            (Concrete.verify c.v.publicKey g.message g.signature) = true
        · simp [c.replay c.f _ hl hv g ht]
        simp [ht]
      simp [hv]
    simp [Stop.score, hw]
  | sign m next ih =>
    rw [Strategy.roundProgram]
    split
    · rename_i h
      rw [QuantumComp₂.bind_eq]
      refine sign c _ _ (by omega) ?_ rfl
      intro σ
      exact ih _ b.request (by unfold Budget.request; dsimp; omega)
    · exact ret c .lost (fun _ => rfl)
  | @batch j F l next ih =>
    rw [Strategy.roundProgram]
    split
    · refine direct c (j := j) _ _ _ fun _ => ?_
      exact act c _ _ fun _ => ih (b.spend j) left
    · exact ret c .lost (fun _ => rfl)
  | act op next ih =>
    rw [Strategy.roundProgram, QuantumComp₂.bind_eq]
    refine act c _ _ ?_
    rintro (_ | i)
    · exact ret c .lost (fun _ => rfl)
    · exact ih i b left

theorem compiled (read : Candidate → SignedMessage) (a : Attacker B E) (b : Budget) :
    Safe c 0 (a.roundRun read c.v.publicKey b) := by
  rw [Attacker.roundRun]
  refine act c _ _ ?_
  rintro (_ | _)
  · exact ret c .lost (fun _ => rfl)
  exact program c _ _ _ (by simp)

theorem fixed (shape : KeyShape) (v : Visible signatureLimit L) (wf : v.WellFormed)
    (read : Candidate → SignedMessage) (a : Attacker B E) (b : Budget)
    (f : Table B L) (hf : ∀ i, f i ∈ allowed v i) :
    Batch.sourceMass v (toLeafComp (a.roundRun read v.publicKey b))
      (fun z => Outcome.win z.2.2.2 z.1.1) (SubState.basis f) = 0 := by
  have hp (i : Cell B L) : f i ∉ forbiddenCell v i := Finset.mem_compl.mp (hf i)
  let ctx : Context B L := ⟨v, ⟨f,hp⟩, Terminal.replay _ shape wf, shape⟩
  refine Eq.trans ?_ (compiled ctx read a b start (SubState.basis ()) rfl .empty)
  refine tsum_congr fun z => ?_
  simp only [Stop.score, Bool.false_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero]
  rfl

open QuantumBound Ledger

/-- Averaged planted-game bound for the concrete byte attacker. The final
verification is charged once to both budgets. -/
theorem planted {P : Profile} (shape : KeyShape)
    (cert : Certified signatureLimit subtreeHeight P)
    (read : Candidate → SignedMessage) (a : Attacker B E) (b : Budget) :
    Matching.mean (tapeLaw signatureLimit P.width) (fun t =>
      Matching.mean (visibleGiven t) (fun u =>
        Batch.event (toLeafComp (a.roundRun read u.publicKey b))
          (fun z => Outcome.win z.2.2.2 z.1.1) (Batch.real B u))) ≤
      ENNReal.ofReal ((P.tau + Batch.weight (b.rounds + 812) (b.total + 812) * P.coeff : ℚ) : ℝ) :=
  Batch.structural (fun z => Outcome.win z.2.2.2 z.1.1) shape cert
    (fun u => toLeafComp (a.roundRun read u.publicKey b))
    (fun _ => a.roundRun_budget shape read _ b .rounds)
    (fun _ => a.roundRun_budget shape read _ b .points)
    (fun t _ ω => fixed shape _ (visibleOf_wellFormed t ω) read a b)

end leanSphincs.ByteQrom.RoundReplay
