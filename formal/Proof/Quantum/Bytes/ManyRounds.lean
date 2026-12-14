/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.ManyKeys
public import Proof.Quantum.Bytes.RoundReplay

/-! # Parallel simulation of auxiliary users on the shared hash table

A direct batch costs one round and its lane count in points. Auxiliary key
generation and signing use basis queries, each charged to both resources.
The target lifetime is separate from the aggregate signing budget.
-/

@[expose] public section
open Quantum OracleComp OracleSpec
open scoped ENNReal
namespace leanSphincs.QuantumBytes.Many
open ByteQrom QuantumGame QuantumProof Aux
noncomputable section

variable [Params] {B n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

def basis (B : ℕ) (W : QReg) : QueryImpl HashesSpec (QComp (Batch.spec B) W W) :=
  ⟨fun
    | .inl b => QComp.callBasis (spec := Batch.spec B) (.inl .direct) W
        ((windowPort B .keccak b, 0) : Port B × ShakeOutput)
        fun (o : Port B × ShakeOutput) _ => lowAnswer o.2
    | .inr b => QComp.callBasis (spec := Batch.spec B) (.inl .direct) W
        ((windowPort B .shake b, 0) : Port B × ShakeOutput)
        fun (o : Port B × ShakeOutput) _ => o.2⟩

variable (svc : Service) (j : Fin n) (seeds : Fin n → MasterSeed) (read : Candidate → SignedMessage) (cache : CacheKeys n)

def rounds (pk : PublicKey) : QuantumBytes.Program (Fin n) (Wire B) (Workspace B E) →
    Budget → ℕ → QComp (Batch.spec B) (RoundWorkspace B E) (RoundWorkspace B E) Outcome
  | .finish _ g, _, _ => (Strategy.finish g).roundProgram read pk ⟨0,0,0,0⟩
  | .sign i m next, b, t =>
    if 0 < b.requests then
      if i = j then
        if 0 < t then do
          let r ← QComp.callBasis (spec := Batch.spec B) (.inl (.sign (Spec.decMessage m)))
            (RoundWorkspace B E) () fun _ (r : SignReply) => r
          match r with
          | .reply s => rounds pk (next (s.map Spec.encSignature)) b.request (t-1)
          | .overflow => pure .overflow
        else pure .lost
      else
        ((svc.run (seeds i) (cache i) (Spec.decMessage m)).toQuantumAt (basis B (RoundWorkspace B E))).bind
          fun z => rounds pk (next (z.map Spec.encSignature)) b.request t
    else pure .lost
  | @QuantumBytes.Program.batch _ _ _ _ k F l next, b, t =>
    if b.permits k then
      QuantumComp₂.queryBind (L := LocalSig.instruments) (.inr k) F (Layout.expose l)
        fun _ => (QComp.act (B := RoundWorkspace B E) (SubInstrument.relabel (Layout.expose l).symm)).bind
          fun _ => rounds pk next (b.spend k) t
    else pure .lost
  | .act op next, b, t =>
      QComp.act (op.complete (restState _)) >>= fun
        | none => pure .lost
        | some i => rounds pk (next i) b t

def parallelRun (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E))
    (pk : PublicKey) (b : Budget) :
    QComp (Batch.spec B) (QReg.of Unit) (RoundWorkspace B E) Outcome :=
  (QComp.act ((prepare a.initial).complete (restState _))).bind fun (o : Option Unit) => match o with
    | none => pure .lost
    | some _ => ((prepare j pk seeds).toQuantumAt (basis B (RoundWorkspace B E))).bind fun keys =>
        rounds svc j seeds read (fun i => (keys i).2) pk
          (a.main fun i => Spec.encPublicKey (keys i).1) b signatureLimit

theorem basis_budget (W : QReg) (r : Resource) (i : HashesSpec.Domain) :
    (basis B W i).IsQueryChargeBound r.charge 1 := by
  cases i <;> cases r <;> exact QComp.isQueryChargeBound_callBasis (spec := Batch.spec B)
    (.inl .direct) _ _ _ _

theorem rounds_budget (shape : KeyShape) (pk : PublicKey)
    (x : QuantumBytes.Program (Fin n) (Wire B) (Workspace B E)) (b : Budget) (t : ℕ) (r : Resource) :
    (rounds svc j seeds read cache pk x b t).IsQueryChargeBound r.charge
      (r.cap b + b.requests * svc.limit + 812) := by
  induction x generalizing b t with
  | finish i g =>
    rw [rounds]
    refine (Strategy.roundProgram_budget (B := B) (E := E) shape read pk (.finish g) _ r).mono ?_
    cases r <;> simp [Resource.cap, Budget.total]
  | act op next ih =>
    rw [rounds, QuantumComp₂.bind_eq, QComp.isQueryChargeBound_act_bind_iff]
    rintro (_ | i)
    · exact QuantumComp.isQueryChargeBound_pure _ _ _
    exact ih i b t
  | @batch k F l next ih =>
    rw [rounds]
    split
    · rename_i h
      have hs : r.charge (.inr k) + r.cap (b.spend k) ≤ r.cap b := by
        cases r
        · change 1 + (b.rounds - 1) ≤ b.rounds
          have := h.2.1
          omega
        · exact Budget.total_spend h
      apply (QuantumComp.isQueryChargeBound_queryBind_iff _ _ _ _ _ _).mpr
      refine ⟨by omega, fun _ => ?_⟩
      rw [QComp.isQueryChargeBound_act_bind_iff]
      have he : (b.spend k).requests = b.requests := rfl
      exact fun _ => (ih (b.spend k) t).mono (by rw [he]; omega)
    · exact QuantumComp.isQueryChargeBound_pure _ _ _
  | sign i m next ih =>
    rw [rounds]
    split
    · rename_i h
      have he : b.request.requests * svc.limit + svc.limit = b.requests * svc.limit := by
        rw [← Nat.succ_mul, show b.request.requests.succ = b.requests by
          unfold Budget.request; dsimp; omega]
      have hr : r.cap b.request = r.cap b := by cases r <;> rfl
      split
      · split
        · rw [QuantumComp₂.bind_eq]
          have call := QComp.isQueryChargeBound_callBasis (spec := Batch.spec B)
            (.inl (.sign (Spec.decMessage m))) (RoundWorkspace B E) () (fun _ (z : SignReply) => z) r.charge
          have hz : r.charge (.inl (.sign (Spec.decMessage m))) = 0 := by cases r <;> rfl
          rw [hz] at call
          refine (QuantumComp₂.isQueryChargeBound_bind call (m := r.cap b.request +
            b.request.requests * svc.limit + 812) ?_).mono (by omega)
          rintro (_ | _)
          all_goals first | exact ih _ _ _ | exact QuantumComp.isQueryChargeBound_pure _ _ _
        · exact QuantumComp.isQueryChargeBound_pure _ _ _
      · refine (QuantumComp₂.isQueryChargeBound_bind
          (OracleComp.isQueryChargeBound_toQuantumAt (m := 1) (basis_budget _ r)
            (svc.bound _ _ _)) (fun z => ih (z.map Spec.encSignature) b.request t)).mono ?_
        simp only [Nat.mul_one]
        omega
    · exact QuantumComp.isQueryChargeBound_pure _ _ _

def depthWith (n : ℕ) (b : Budget) : ℕ :=
  (n-1) * keyCost + (b.rounds + b.requests * svc.limit)

def depth (n : ℕ) (b : Budget) : ℕ :=
  (n-1) * keyCost + (b.rounds + b.requests * replyCost)

theorem run_budget (shape : KeyShape)
    (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E))
    (pk : PublicKey) (b : Budget) (r : Resource) :
    (parallelRun svc j seeds read a pk b).IsQueryChargeBound r.charge
      ((n-1) * keyCost + (r.cap b + b.requests * svc.limit) + 812) := by
  rw [parallelRun, QComp.isQueryChargeBound_act_bind_iff]
  rintro (_ | _)
  · exact QuantumComp.isQueryChargeBound_pure _ _ _
  refine (QuantumComp₂.isQueryChargeBound_bind
    (OracleComp.isQueryChargeBound_toQuantumAt (m := 1) (basis_budget _ r)
      (prepare_bound shape j pk seeds).1)
    (fun keys => rounds_budget svc j seeds read (fun i => (keys i).2) shape pk _ b signatureLimit r)).mono ?_
  simp [add_assoc]

open QuantumProof.Hybrid QuantumProof.Routed ByteQrom.RoundReplay
variable {L : ℕ} (c : Context B L)

theorem basis_safe {W : QReg} {α : Type} (o : OracleComp HashesSpec α)
    (k : α → QComp (Batch.spec B) W W Outcome) {d : ℕ} (hk : ∀ y, Safe c d (k y)) :
    Safe c d ((o.toQuantumAt (basis B W)).bind k) := by
  induction o using OracleComp.inductionOn with
  | pure a =>
    rw [OracleComp.toQuantumAt_pure, QuantumComp₂.pure_bind]
    exact hk a
  | query_bind i mx ih =>
    rw [OracleComp.toQuantumAt_query_bind, QuantumComp₂.bind_assoc]
    intro h ρ hn hh
    let F : (Free B L).carrier → Port B → ShakeOutput :=
      _root_.AllowedTable.routedRead (route c.v h ∘ windowCell)
    rcases i with b | b
    · have H := BasisRun.call (spec := Batch.spec B) Batch.advance (SubState.basis c.f.1)
        (Batch.small B c.v) (.inl GamePort.direct) W
        ((windowPort B .keccak b, 0) : Port B × ShakeOutput)
        (fun (o : Port B × ShakeOutput) _ => lowAnswer o.2)
        (fun r => ((mx r).toQuantumAt (basis B W)).bind k)
        h ρ c.f.1 c.f.1 (fun z => Stop.score false z.1) _ () (BasisRun.xor F c.f.1)
      exact H.trans (ih _ _ _ hn hh)
    · have H := BasisRun.call (spec := Batch.spec B) Batch.advance (SubState.basis c.f.1)
        (Batch.small B c.v) (.inl GamePort.direct) W
        ((windowPort B .shake b, 0) : Port B × ShakeOutput)
        (fun (o : Port B × ShakeOutput) _ => o.2)
        (fun r => ((mx r).toQuantumAt (basis B W)).bind k)
        h ρ c.f.1 c.f.1 (fun z => Stop.score false z.1) _ () (BasisRun.xor F c.f.1)
      exact H.trans (ih _ _ _ hn hh)

theorem rounds_safe (x : QuantumBytes.Program (Fin n) (Wire B) (Workspace B E))
    (b : Budget) (t d : ℕ) (left : d + t ≤ signatureLimit) :
    Safe c d (rounds svc j seeds read cache c.v.publicKey x b t) := by
  induction x generalizing b t d with
  | finish i g =>
    rw [rounds]
    exact RoundReplay.program c read _ _ (by dsimp; omega)
  | sign i m next ih =>
    rw [rounds]
    split
    · split
      · split
        · rw [QuantumComp₂.bind_eq]
          refine RoundReplay.sign c _ _ (by omega) ?_ rfl
          intro σ
          exact ih _ _ _ _ (by omega)
        · exact ret c .lost (fun _ => rfl)
      · exact basis_safe c _ _ fun _ => ih _ _ _ _ left
    · exact ret c .lost (fun _ => rfl)
  | @batch k F l next ih =>
    rw [rounds]
    split
    · refine RoundReplay.direct c (j := k) _ _ _ fun _ => ?_
      exact act c _ _ fun _ => ih (b.spend k) _ _ left
    · exact ret c .lost (fun _ => rfl)
  | act op next ih =>
    rw [rounds, QuantumComp₂.bind_eq]
    refine act c _ _ ?_
    rintro (_ | i)
    · exact ret c .lost (fun _ => rfl)
    · exact ih i b _ _ left

theorem run_safe (a : QuantumBytes.Adversary (Fin n) (Wire B) (Workspace B E))
    (b : Budget) : Safe c 0 (parallelRun svc j seeds read a c.v.publicKey b) := by
  rw [parallelRun]
  refine act c _ _ ?_
  rintro (_ | _)
  · exact ret c .lost (fun _ => rfl)
  exact basis_safe c _ _ fun keys => rounds_safe svc j seeds read (fun i => (keys i).2) c _ _ _ _ (by simp)

end
end leanSphincs.QuantumBytes.Many
