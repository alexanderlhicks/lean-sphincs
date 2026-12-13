/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Vanish

/-!
# Deterministic replay suffices for reference rejection

A live log records only actual nonoverflow replies, including failed
encoding searches. Every signing call in a compiled run either extends
that log or ends the run in a losing outcome. Once a candidate is fixed,
all verification reads are basis calls to the same routed table.
-/

@[expose] public section
open Quantum OracleComp OracleSpec
open scoped ENNReal
namespace leanSphincs.QuantumProof.Routed
open QuantumGame Hybrid
variable [Params] {B L : ℕ} {A W C : QReg}

inductive Live (v : Visible signatureLimit L) : SlotHistory → Prop
  | empty : Live v ⟨[]⟩
  | extend {h : SlotHistory} {m : Message} {σ : Option Signature} :
      Live v h → h.log.length < signatureLimit → plantReply v h m = .reply σ →
      Live v (ScanBank.record h m σ)

def Replay (B : ℕ) (v : Visible signatureLimit L) : Prop :=
  ∀ (f : AllowedTable v B) (h : SlotHistory), Live v h → SigningTranscript.Valid h.log →
    ∀ g : SignedMessage, evalWithAnswerFn (routedAnswers v h f)
      (Concrete.verify v.publicKey g.message g.signature) = true →
      SigningTranscript.Contains h.log g

structure Context (B L : ℕ) where
  v : Visible signatureLimit L
  f : AllowedTable v B
  replay : Replay B v
  shape : KeyShape

namespace Context
variable (c : Context B L) {n : ℕ}

def Safe (n : ℕ) (x : QComp (gameSpec B) A W Outcome) : Prop :=
  ∀ (h : History) (ρ : SubState A), h.1.log.length = n → Live c.v h.1 →
    leafMass (spec := gameSpec B) tick (SubState.basis c.f.1) (source B c.v) x h
      (ρ.prod (SubState.basis c.f.1)) (fun z => Stop.score false z.1) = 0

theorem ret (o : Outcome) (ho : ∀ h, o.win h = false) :
    Safe c n (QuantumComp₂.pure o : QComp (gameSpec B) W W Outcome) := by
  intro h ρ _ _
  rw [leafMass_pure]
  simp [Stop.score, ho]

theorem act {α : Type} (op : SubInstrument A W α)
    (k : α → QComp (gameSpec B) W C Outcome) (hk : ∀ i, c.Safe n (k i)) :
    c.Safe n ((QComp.act op).bind k) := by
  intro h ρ hn hh
  rw [leafMass_act_bind, tsum_eq_zero_iff]
  intro i
  erw [BasisRun.frame op ρ c.f.1]
  exact hk i h _ hn hh

theorem direct (E : QReg) (e : A ≃ (gameSpec B).In .direct × E)
    (k : (gameSpec B).Result .direct →
      QComp (gameSpec B) (QReg.of ((gameSpec B).Out .direct × E)) C Outcome)
    (hk : ∀ r, c.Safe n (k r)) :
    c.Safe n (QuantumComp₂.queryBind .direct E e k) := by
  intro h ρ hn hh
  rw [leafMass_queryBind, tsum_eq_zero_iff]
  intro r
  let R := QuantumRuntime.mk (spec := gameSpec B) (Free B L) (SubState.basis c.f.1)
    (source B c.v h)
  let F : (Free B L).carrier → Port B → ShakeOutput :=
    _root_.AllowedTable.routedRead (route c.v h ∘ windowCell)
  have hx := BasisRun.query R GamePort.direct E e _ _ _ () (BasisRun.xor F c.f.1) ρ r
  erw [hx]
  exact hk r _ _ hn hh

theorem basis {α : Type} (a : (gameSpec B).In .direct)
    (read : (gameSpec B).Out .direct → (gameSpec B).Result .direct → α)
    (k : α → QComp (gameSpec B) W C Outcome) (hk : ∀ r, c.Safe n (k r)) :
    c.Safe n ((QComp.callBasis (spec := gameSpec B) .direct W a read).bind k) := by
  rw [QComp.callBasis, QuantumComp₂.bind_assoc]
  refine act c _ _ fun _ => ?_
  rw [QuantumComp₂.query_bind, QuantumComp₂.queryBind_bind]
  exact direct c _ _ _ fun _ => act c _ k hk

theorem sign (m : Message) (k : SignReply → QComp (gameSpec B) W W Outcome)
    (hn : n < signatureLimit) (hk : ∀ σ, c.Safe (n+1) (k (.reply σ)))
    (ho : k .overflow = QuantumComp₂.pure .overflow) :
    c.Safe n ((signCall B W m).bind k) := by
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
  have hb := BasisRun.call (spec := gameSpec B) tick (SubState.basis f) (source B c.v)
    (.sign m) W () (fun _ r => r) k h ρ f f (fun z => Stop.score false z.1)
      (Equiv.refl Unit) (plantReply c.v h.1 m) (hs _)
  refine hb.trans ?_
  cases hr : plantReply c.v h.1 m with
  | overflow =>
    rw [ho,leafMass_pure]
    simp [Stop.score,Outcome.win]
  | reply σ =>
    exact hk σ _ _ (by change (h.1.log ++ [_]).length = _; simp [he])
      (.extend hl (he ▸ hn) hr)

variable {α β : Type}

def Good (x : BlockM B W α) : Prop :=
  ∀ n (k : Except Outcome (α × ℕ) → QComp (gameSpec B) W W Outcome),
    (∀ o, k (.error o) = QuantumComp₂.pure o) → (∀ a j, Safe c j (k (.ok (a,j)))) →
    Safe c n (((x.run n).run).bind k)

theorem seq {x : BlockM B W α} {f : α → BlockM B W β} (hx : Good c x)
    (hf : ∀ i, Good c (f i)) : Good c (x >>= f) := by
  intro n k he hk
  rw [StateT.run_bind, ExceptT.run_bind, QuantumComp₂.bind_eq, QuantumComp₂.bind_assoc]
  refine hx n _ (fun o => ?_) (fun a j => ?_)
  · exact (QuantumComp₂.pure_bind _ k).trans (he o)
  · exact hf a j k he hk

theorem liftRun {x : QComp (gameSpec B) W W α}
    (hx : ∀ n, ∀ k : α → QComp (gameSpec B) W W Outcome, (∀ i, Safe c n (k i)) → Safe c n (x.bind k)) :
    Good c (StateT.lift (ExceptT.lift x) : BlockM B W α) := by
  intro n k _ hk
  rw [StateT.run_lift, ExceptT.run_bind_lift, QuantumComp₂.bind_eq, QuantumComp₂.bind_assoc]
  refine hx n _ fun i => ?_
  simp only [ExceptT.run_pure, QuantumComp₂.pure_eq, QuantumComp₂.pure_bind]
  exact hk _ _

theorem request (m : Message) : Good c (blockImpl B W (.inr m)) := by
  intro n k he hk
  rw [blockImpl_run_sign]
  split_ifs with hn
  · rw [QuantumComp₂.bind_assoc]
    refine sign c m _ hn (fun σ => ?_) (by rw [QuantumComp₂.pure_bind, he])
    rw [QuantumComp₂.pure_bind]
    exact hk σ (n+1)
  · rw [QuantumComp₂.pure_bind, he]
    exact ret c .lost (fun _ => rfl)

theorem call (t : (HashWorld + SigningSpec).Domain) : Good c (blockImpl B W t) := by
  rcases t with (m | b | b) | m
  · refine liftRun c fun n k hk => ?_
    exact act c _ _ hk
  · refine liftRun c fun n k hk => ?_
    rw [QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure, QuantumComp₂.bind_assoc]
    exact basis c _ _ _ fun r => by
      rw [QuantumComp₂.pure_bind]
      exact hk _
  · refine liftRun c fun n k hk => ?_
    exact basis c _ _ _ hk
  · exact request c m

theorem block (x : OracleComp (HashWorld + SigningSpec) α) :
    Good c (simulateQ (blockImpl B W) x) := by
  induction x using OracleComp.inductionOn with
  | pure a =>
    rw [simulateQ_pure]
    intro n k _ hk
    simp only [StateT.run_pure, ExceptT.run_pure, QuantumComp₂.pure_eq, QuantumComp₂.pure_bind]
    exact hk a n
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact seq c (call c t) ih



theorem verify (x : OracleComp HashSpec α)
    (hx : AllQueriesSatisfy x (fun b => b.length ∈ verifyInputLengths)) (k : α → Outcome)
    (h : History) (ρ : SubState W) :
    leafMass (spec := gameSpec B) tick (SubState.basis c.f.1) (source B c.v)
      ((x.toQuantumAt (verifyImpl B W)).bind (fun r => QuantumComp₂.pure (k r))) h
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
    rw [OracleComp.toQuantumAt_query_bind, QuantumComp₂.bind_assoc, verifyImpl_apply]
    let F : (Free B L).carrier → AnalysisDom B → ShakeOutput :=
      _root_.AllowedTable.routedRead (route c.v h ∘ id)
    let addr := domCell B .keccak b
    have H := BasisRun.call (spec := gameSpec B) tick (SubState.basis c.f.1) (source B c.v)
      GamePort.ver W ((addr, 0) : AnalysisDom B × ShakeOutput)
      (fun (o : AnalysisDom B × ShakeOutput) _ => lowAnswer o.2)
      (fun r => ((mx r).toQuantumAt (verifyImpl B W)).bind (fun y => QuantumComp₂.pure (k y)))
      h ρ c.f.1 c.f.1 (fun z => Stop.score false z.1) _ () (BasisRun.xor F c.f.1)
    erw [H, cellXor_apply_zero]
    have he : lowAnswer (F c.f.1 addr) = routedAnswers c.v h.1 c.f b := by
      rw [routedAnswers_apply_of_le _ _ _ hb]
      exact congrArg lowAnswer (read c.v h c.f.1 addr)
    erw [he, ih _ (hx.2 _), evalWithAnswerFn_bind, evalWithAnswerFn_query]
    rfl

variable {E : Type} [Fintype E] [DecidableEq E]

theorem program (p : Program B E) (n : ℕ) : Safe c n (compileProgram c.v.publicKey p n) := by
  induction p generalizing n with
  | finish g =>
    intro h ρ _ hl
    rw [compileProgram, QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure]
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
  | block calls fits next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq]
    exact block c calls n _ (fun _ => rfl) (fun z j => ih z j)
  | hash next ih =>
    rw [compileProgram]
    exact direct c _ _ _ fun _ => ih n
  | act op next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq]
    refine act c _ _ ?_
    rintro (_ | i)
    · exact ret c .lost (fun _ => rfl)
    · exact ih i n


theorem compiled (a : Adversary B E) : Safe c 0 (compile a c.v.publicKey) := by
  rw [compile]
  refine act c _ _ ?_
  rintro (_ | i)
  · exact ret c .lost (fun _ => rfl)
  · exact program c _ _

end Context

theorem fixed {E : Type} [Fintype E] [DecidableEq E] (shape : KeyShape)
    (v : Visible signatureLimit L) (hr : Replay B v) (a : Adversary B E) : FixedReject v a := by
  intro f hf
  have hp (i : Cell B L) : f i ∉ forbiddenCell v i := Finset.mem_compl.mp (hf i)
  let c : Context B L := ⟨v,⟨f,hp⟩,hr,shape⟩
  exact c.compiled a start (SubState.basis ()) rfl .empty

end leanSphincs.QuantumProof.Routed
