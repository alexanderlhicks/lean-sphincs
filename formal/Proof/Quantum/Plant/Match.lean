/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Basis

/-!
# Equality of the mass at one final signing log

A pathwise correspondence may depend on the entire target log. Branches
leaving its prefixes have zero weight, which allows the two runs to disagree
on the contents of replies on such branches.
-/

@[expose] public section
open OracleComp OracleSpec Quantum
open scoped ENNReal Kronecker
namespace leanSphincs.QuantumProof.Matching
open QuantumGame

variable [Params] {B L : ℕ} {A W C : QReg}

open Classical in
noncomputable def weight (g h : SlotHistory) (o : Outcome) : ℝ≥0∞ :=
  if h = g then Stop.score false h o else 0

theorem longer (i : GamePort) (r : (gameSpec B).Result i) (h : SlotHistory) :
    h.log <+: (recordReply i r h).log := by
  cases i with
  | direct | ver => exact List.prefix_refl _
  | sign m =>
    change SignReply at r
    cases r
    · exact List.prefix_append ..
    · exact List.prefix_refl _

theorem outside {D : QReg} (σ : SubState D)
    (s : ∀ (_ : SlotHistory) i, SubInstrument ((gameSpec B).In i × D) ((gameSpec B).Out i × D)
      ((gameSpec B).Result i))
    (x : QComp (gameSpec B) A W Outcome) (g h : SlotHistory) (ρ : SubState (A × D))
    (hn : ¬ h.log <+: g.log) :
    leafMass recordReply σ s x h ρ (weight g) = 0 := by
  induction x using QuantumComp₂.inductionOn generalizing h with
  | pure A a =>
    have ne : h ≠ g := by rintro rfl; exact hn (List.prefix_refl _)
    rw [leafMass_pure, weight, ite_eq_right ne, mul_zero]
  | primBind A W o k ih =>
    rw [leafMass, instrRun_eq]
    have hprim : toLeafComp (QuantumComp₂.primBind o k) =
        QuantumComp.primBind o (fun b => toLeafComp (k b)) := rfl
    rw [hprim, QuantumComp.runWithHistory_primBind, outcomeMass_bind]
    apply tsum_eq_zero_iff.mpr
    intro b
    specialize ih b h (((LocalSig.Interp.instruments o).frame D).post ρ b) hn
    rwa [leafMass, instrRun_eq] at ih
  | queryBind A W i E e k ih =>
    rw [leafMass_queryBind]
    exact tsum_eq_zero_iff.mpr fun r => ih r _ _ (fun hp => hn ((longer (B := B) i r h).trans hp))

structure Context (B L : ℕ) where
  g : SlotHistory
  d : ExchangeReg B L
  v : Visible signatureLimit L
  t : PlantReg signatureLimit L B
  cert : PlantPathwise g d v t

namespace Context
variable (c : Context B L)

abbrev pk := c.d.1.keys.1
abbrev current (h : SlotHistory) := exchState c.pk h c.d

def Safe (n : ℕ) (x : QComp (gameSpec B) A C Outcome) : Prop :=
  ∀ (h : SlotHistory) (ρ : SubState A), h.messages.length ≤ n → h.log <+: c.g.log →
    Survived c.v h →
    leafMass recordReply (SubState.basis c.d) ((exchangeRuntime B L).step c.pk) x h
      (ρ.prod (SubState.basis (c.current h))) (weight c.g) =
    leafMass recordReply (SubState.basis c.t) ((plantRuntime B c.v).step c.pk) x h
      (ρ.prod (SubState.basis c.t)) (weight c.g)

variable {n : ℕ}

theorem ret (o : Outcome) : c.Safe n (QuantumComp₂.pure o : QComp (gameSpec B) W W Outcome) := by
  intro h ρ _ _ _
  rw [leafMass_pure, leafMass_pure, SubState.matrix_prod, SubState.matrix_prod,
    Matrix.trace_kronecker, Matrix.trace_kronecker]
  exact congrArg (fun t : ℂ => ENNReal.ofReal (ρ.matrix.trace * t).re * weight c.g h o)
    ((SubState.trace_basis (c.current h)).trans (SubState.trace_basis c.t).symm)

theorem act {α : Type} (op : SubInstrument A W α)
    (k : α → QComp (gameSpec B) W C Outcome) (hk : ∀ i, c.Safe n (k i)) :
    c.Safe n ((QComp.act op).bind k) := by
  intro h ρ hn hh hs
  rw [leafMass_act_bind, leafMass_act_bind]
  refine tsum_congr fun i => ?_
  erw [BasisRun.frame op ρ (c.current h), BasisRun.frame op ρ c.t]
  exact hk i h _ hn hh hs

theorem direct (E : QReg) (e : A ≃ (gameSpec B).In .direct × E)
    (k : (gameSpec B).Result .direct →
      QComp (gameSpec B) (QReg.of ((gameSpec B).Out .direct × E)) C Outcome)
    (hk : ∀ r, c.Safe n (k r)) :
    c.Safe n (QuantumComp₂.queryBind .direct E e k) := by
  intro h ρ hn hh hs
  rw [leafMass_queryBind, leafMass_queryBind]
  refine tsum_congr fun r => ?_
  let R := QuantumRuntime.mk (spec := gameSpec B) (exchangeRuntime B L).D (SubState.basis c.d)
    ((exchangeRuntime B L).step c.pk h)
  let P := QuantumRuntime.mk (spec := gameSpec B) (plantRuntime B c.v).D (SubState.basis c.t)
    ((plantRuntime B c.v).step c.pk h)
  have ht : (exchangeRuntime B L).direct c.pk h (c.current h) =
      (plantRuntime B c.v).direct c.pk h c.t := funext (c.cert.direct h hh)
  have h₁ := BasisRun.xor ((exchangeRuntime B L).direct c.pk h) (c.current h)
  have h₂ := BasisRun.xor ((plantRuntime B c.v).direct c.pk h) c.t
  erw [BasisRun.query R GamePort.direct E e _ _ _ () h₁, BasisRun.query P GamePort.direct E e _ _ _ () h₂]
  erw [ht]
  exact hk r h _ hn hh hs

theorem basis {α : Type} (a : (gameSpec B).In .direct)
    (read : (gameSpec B).Out .direct → (gameSpec B).Result .direct → α)
    (k : α → QComp (gameSpec B) W C Outcome) (hk : ∀ r, c.Safe n (k r)) :
    c.Safe n ((QComp.callBasis (spec := gameSpec B) .direct W a read).bind k) := by
  rw [QComp.callBasis, QuantumComp₂.bind_assoc]
  refine act c _ _ fun _ => ?_
  rw [QuantumComp₂.query_bind, QuantumComp₂.queryBind_bind]
  exact direct c _ _ _ fun _ => act c _ k hk

theorem ver (b : HashInput) (hb : b.length ∈ verifyInputLengths)
    (k : HashOutput → QComp (gameSpec B) W W Outcome) (hk : ∀ r, c.Safe n (k r)) :
    c.Safe n ((verifyImpl B W b).bind k) := by
  intro h ρ hn hh hs
  let a := domCell B .keccak b
  let read := fun (o : AnalysisDom B × ShakeOutput) (_ : Unit) => lowAnswer o.2
  have ht : (exchangeRuntime B L).ver c.pk h (c.current h) a =
      (plantRuntime B c.v).ver c.pk h c.t a := c.cert.ver h hh b hb
  have h₁ := BasisRun.call (spec := gameSpec B) recordReply (SubState.basis c.d)
    ((exchangeRuntime B L).step c.pk) .ver W (a,0) read k h ρ (c.current h) (c.current h)
    (weight c.g) _ () (BasisRun.xor ((exchangeRuntime B L).ver c.pk h) _)
  have h₂ := BasisRun.call (spec := gameSpec B) recordReply (SubState.basis c.t)
    ((plantRuntime B c.v).step c.pk) .ver W (a,0) read k h ρ c.t c.t
    (weight c.g) _ () (BasisRun.xor ((plantRuntime B c.v).ver c.pk h) _)
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  have he : read (cellXor ((exchangeRuntime B L).ver c.pk h (c.current h)) (a,0)) () =
      read (cellXor ((plantRuntime B c.v).ver c.pk h c.t) (a,0)) () :=
    congrArg lowAnswer ((cellXor_apply_zero _ _).trans (ht.trans (cellXor_apply_zero _ _).symm))
  erw [he]
  exact hk (read (cellXor ((plantRuntime B c.v).ver c.pk h c.t) (a,0)) ()) h ρ hn hh hs

theorem sign (m : Message) (k : SignReply → QComp (gameSpec B) W W Outcome)
    (hn : n < signatureLimit) (hk : ∀ σ, c.Safe (n+1) (k (.reply σ)))
    (ho : k .overflow = QuantumComp₂.pure .overflow) :
    c.Safe n ((signCall B W m).bind k) := by
  intro h ρ hlen hh hs
  let d := c.current h
  let d' := exchangeAt c.pk h m d
  let u := cutReply c.pk h m d
  let v := plantReply c.v h m
  have h₁ := BasisRun.call (spec := gameSpec B) recordReply (SubState.basis c.d)
    ((exchangeRuntime B L).step c.pk) (.sign m) W () (fun _ r => r) k h ρ d d'
    (weight c.g) (Equiv.refl Unit) u
    (BasisRun.swap_measure (exchangeAt c.pk h m)
      (fun t : ExchangeReg B L => t.1.stopReply L c.pk h m) d)
  have h₂ := BasisRun.call (spec := gameSpec B) recordReply (SubState.basis c.t)
    ((plantRuntime B c.v).step c.pk) (.sign m) W () (fun _ r => r) k h ρ c.t c.t
    (weight c.g) (Equiv.refl Unit) v (BasisRun.constant c.t v)
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  have ov : u = .overflow ↔ v = .overflow := c.cert.overflow h hh (hlen.trans_lt hn) m
  have he (σ : Option Signature) (hp : (ScanBank.record h m σ).log <+: c.g.log) : u = v :=
    c.cert.reply h m σ hp (hlen.trans_lt hn) hs
  by_cases hv : v = .overflow
  · rw [ov.mpr hv, hv, ho, leafMass_pure, leafMass_pure]
    simp [weight, Stop.score, Outcome.win]
  have hu := mt ov.mp hv
  cases eu : u with
  | overflow => exact absurd eu hu
  | reply σ =>
    by_cases hp : (ScanBank.record h m σ).log <+: c.g.log
    · have ev := (he σ hp).symm.trans eu
      rw [ev]
      have hd : d' = c.current (ScanBank.record h m σ) :=
        (exchState_record c.pk h m σ c.d).symm
      rw [hd]
      refine hk σ _ _ ?_ hp (hs.record σ hv)
      change (ScanBank.record h m σ).messages.length ≤ n+1
      rw [ScanBank.messages_record]
      split
      · omega
      rw [List.length_append, List.length_singleton]
      omega
    · refine (outside _ _ _ _ _ _ hp).trans ?_
      cases ev : v with
      | overflow => exact absurd ev hv
      | reply τ =>
        exact (outside _ _ _ _ _ _ (fun hτ => hp (by
          have eq := SignReply.reply.inj (eu.symm.trans ((he τ hτ).trans ev))
          rwa [eq]))).symm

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
    exact ret c .lost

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
    (hx : AllQueriesSatisfy x (fun b => b.length ∈ verifyInputLengths)) (k : α → QComp (gameSpec B) W W Outcome)
    (hk : ∀ i, Safe c n (k i)) : Safe c n ((x.toQuantumAt (verifyImpl B W)).bind k) := by
  induction x using OracleComp.inductionOn with
  | pure a =>
    rw [OracleComp.toQuantumAt_pure, QuantumComp₂.pure_bind]
    exact hk a
  | query_bind b _ ih =>
    rw [OracleComp.toQuantumAt_query_bind, QuantumComp₂.bind_assoc]
    rw [allQueriesSatisfy_query_bind_iff] at hx
    exact ver c b hx.1 _ fun r => ih r (hx.2 r)

variable {E : Type} [Fintype E] [DecidableEq E]

theorem program (pk : PublicKey) (p : Program B E) (n : ℕ) :
    Safe c n (compileProgram pk p n) := by
  induction p generalizing n with
  | finish g =>
    rw [compileProgram, QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure]
    exact verify c _ (verify_input_lengths _ _ _) _ fun _ => ret c _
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
    · exact ret c .lost
    · exact ih i n

theorem compiled (a : Adversary B E) : Safe c 0 (compile a c.pk) := by
  rw [compile]
  refine act c _ _ ?_
  rintro (_ | i)
  · exact ret c .lost
  · exact program c _ _ _


end Context
end leanSphincs.QuantumProof.Matching
