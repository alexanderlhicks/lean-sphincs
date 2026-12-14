/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.BatchRuntime
public import Proof.Quantum.Bytes.Transfer

/-! # Byte strategies compiled with one call per parallel round -/

@[expose] public section
open Quantum OracleComp OracleSpec
open scoped ENNReal
namespace leanSphincs.ByteQrom
open QuantumGame QuantumProof
noncomputable section
variable [Params] {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- Expose the batch port and leave the adversary's other registers untouched. -/
def Layout.expose {F : Type} {k : ℕ} (l : Layout B E F k) :
    Workspace B E ≃ Batch.Wires B k × F :=
  (batchRegisters l).trans {
    toFun := fun z => ((z.1.1, z.2), z.1.2)
    invFun := fun z => ((z.1.1, z.2), z.1.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

omit [Fintype E] [DecidableEq E] in
/-- Expose the wires, apply the tagged tuple XOR and restore the workspace. This is
exactly the permutation used by the byte game, including the spectator. -/
theorem Layout.restore_batch {F : Type} {k : ℕ} (l : Layout B E F k)
    (H : QuantumGame.Port B → ShakeOutput) (z : Workspace B E) :
    l.expose.symm ((oracleEquiv (Y := Fin k → Routed.Y)
      (fun x : Fin k → QuantumGame.Port B => fun i => (H (x i) : Routed.Y))
      (l.expose z).1), (l.expose z).2) = batchPerm l H z := by
  apply l.expose.injective
  rw [l.expose.apply_symm_apply]
  have hb := batchRegisters_apply_batchPerm l H z
  exact (congrArg (fun a => ((a.1.1, a.2), a.1.2)) hb).symm

abbrev RoundWorkspace (B : ℕ) (E : Type) [Fintype E] [DecidableEq E] := QReg.of (Workspace B E)

def batchVerify (B : ℕ) (S : QReg) : QueryImpl HashSpec (QComp (Batch.spec B) S S) :=
  ⟨fun b => QComp.callBasis (spec := Batch.spec B) (.inl .ver) S
      ((domCell B .keccak b, 0) : AnalysisDom B × ShakeOutput)
      fun (o : AnalysisDom B × ShakeOutput) _ => lowAnswer o.2⟩

/-- Compile a byte strategy, retaining each coherent batch as a single oracle command.
The terminal verifier uses its own port. Overruns lead to a losing outcome. -/
def Strategy.roundProgram (read : Candidate → SignedMessage) (pk : PublicKey) :
    Strategy B E → Budget → QComp (Batch.spec B) (RoundWorkspace B E) (RoundWorkspace B E) Outcome
  | .finish g, _ =>
      let z := read g
      Outcome.forgery z <$> (Concrete.verify pk z.message z.signature :
        OracleComp HashSpec Bool).toQuantumAt (batchVerify B _)
  | .sign m next, b =>
      if 0 < b.requests then do
        let r ← QComp.callBasis (spec := Batch.spec B) (.inl (.sign (Spec.decMessage m)))
          (RoundWorkspace B E) () fun _ (r : SignReply) => r
        match r with
        | .reply s => (next (s.map Spec.encSignature)).roundProgram read pk b.request
        | .overflow => pure .overflow
      else pure .lost
  | @Strategy.batch _ _ _ _ k F l next, b =>
      if b.permits k then
        QuantumComp₂.queryBind (L := LocalSig.instruments) (.inr k) F l.expose
          fun _ => (QComp.act (B := RoundWorkspace B E) (SubInstrument.relabel l.expose.symm)).bind fun _ =>
            next.roundProgram read pk (b.spend k)
      else pure .lost
  | .act op next, b =>
      QComp.act (op.complete (restState _)) >>= fun
        | none => pure .lost
        | some i => (next i).roundProgram read pk b

inductive Resource where
  | rounds
  | points

def Resource.charge (r : Resource) : (GamePort ⊕ ℕ) → ℕ :=
  match r with
  | .rounds => fun i => (Batch.select i).toNat
  | .points => Batch.width

def Resource.cap (r : Resource) (b : Budget) : ℕ :=
  match r with
  | .rounds => b.rounds
  | .points => b.total

omit [Params] in
private theorem Resource.spend (r : Resource) {b : Budget} {k : ℕ} (hb : b.permits k) :
    r.charge (.inr k) + r.cap (b.spend k) ≤ r.cap b := by
  cases r with
  | points => exact Budget.total_spend hb
  | rounds =>
    change 1 + (b.rounds - 1) ≤ b.rounds
    have := hb.2.1
    omega

/-- Both the pathwise round cap and the effective point cap include at most 812 calls
of the final verifier, independent of the number of signing requests. -/
theorem Strategy.roundProgram_budget (shape : KeyShape) (read : Candidate → SignedMessage)
    (pk : PublicKey) (x : Strategy B E) (b : Budget) (r : Resource) :
    (x.roundProgram read pk b).IsQueryChargeBound r.charge (r.cap b + 812) := by
  induction x generalizing b with
  | finish g =>
    rw [roundProgram]
    refine QuantumComp₂.isQueryChargeBound_map _ ?_
    refine (OracleComp.isQueryChargeBound_toQuantumAt (m := 1) (fun y => ?_)
      (verify_isQueryBound shape pk _ _)).mono (by omega)
    cases r <;> exact QComp.isQueryChargeBound_callBasis (spec := Batch.spec B) (.inl .ver) _ _ _ _
  | sign m next ih =>
    rw [roundProgram]
    split
    · rw [QuantumComp₂.bind_eq]
      have call := QComp.isQueryChargeBound_callBasis (spec := Batch.spec B)
        (.inl (.sign (Spec.decMessage m))) (RoundWorkspace B E) () (fun _ (z : SignReply) => z) r.charge
      have hzero : r.charge (.inl (.sign (Spec.decMessage m))) = 0 := by cases r <;> rfl
      rw [hzero] at call
      rw [← Nat.zero_add (r.cap b + 812)]
      apply QuantumComp₂.isQueryChargeBound_bind call
      intro reply
      cases reply with
      | overflow => exact QuantumComp.isQueryChargeBound_pure _ _ _
      | reply s => cases r <;> exact ih (s.map Spec.encSignature) b.request
    · exact QuantumComp.isQueryChargeBound_pure _ _ _
  | @batch k F l next ih =>
    rw [roundProgram]
    split
    · rename_i h
      have hs := r.spend h
      apply (QuantumComp.isQueryChargeBound_queryBind_iff _ _ _ _ _ _).mpr
      refine ⟨by omega, fun _ => ?_⟩
      rw [QComp.isQueryChargeBound_act_bind_iff]
      exact fun _ => (ih (b.spend k)).mono (by omega)
    · exact QuantumComp.isQueryChargeBound_pure _ _ _
  | act op next ih =>
    rw [roundProgram, QuantumComp₂.bind_eq, QComp.isQueryChargeBound_act_bind_iff]
    rintro (_ | i)
    · exact QuantumComp.isQueryChargeBound_pure _ _ _
    · exact ih i b

/-- Prepare the actual initial adversary substate before starting its byte strategy. -/
def Attacker.roundRun (read : Candidate → SignedMessage) (a : Attacker B E) (pk : PublicKey)
    (b : Budget) : QComp (Batch.spec B) (QReg.of Unit) (RoundWorkspace B E) Outcome :=
  (QComp.act ((prepare a.initial).complete (restState _))).bind fun (o : Option Unit) => match o with
    | none => pure .lost
    | some _ => (a.main (Spec.encPublicKey pk)).roundProgram read pk { b with requests := min b.requests signatureLimit }

theorem Attacker.roundRun_budget (shape : KeyShape) (read : Candidate → SignedMessage)
    (a : Attacker B E) (pk : PublicKey) (b : Budget) (r : Resource) :
    (a.roundRun read pk b).IsQueryChargeBound r.charge (r.cap b + 812) := by
  rw [roundRun, QComp.isQueryChargeBound_act_bind_iff]
  rintro (_ | _)
  · exact QuantumComp.isQueryChargeBound_pure _ _ _
  cases r <;> exact Strategy.roundProgram_budget shape read pk _ _ _

/-- Every missing outcome is recorded as a loss, so both sides of a comparison have
unit total mass whenever the workspace admits a state. -/
theorem Attacker.roundRun_lossless [Nonempty E] (read : Candidate → SignedMessage)
    (a : Attacker B E) (pk : PublicKey) (b : Budget) :
    (a.roundRun read pk b).Lossless .instruments := by
  have := nonempty_workspace B E
  have complete (x : Strategy B E) (c : Budget) :
      (x.roundProgram read pk c).Lossless .instruments := by
    induction x generalizing c with
    | finish g =>
      rw [Strategy.roundProgram, QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure]
      exact QuantumComp₂.lossless_bind (OracleComp.lossless_toQuantumAt
        (fun _ => QComp.lossless_callBasis _ _ _ _) _) fun _ => QuantumComp₂.lossless_pure _
    | sign m next ih =>
      rw [Strategy.roundProgram]
      split
      · rw [QuantumComp₂.bind_eq]
        refine QuantumComp₂.lossless_bind (QComp.lossless_callBasis _ _ _ _) ?_
        intro r
        cases r with
        | reply s => exact ih _ _
        | overflow => exact QuantumComp₂.lossless_pure _
      · exact QuantumComp₂.lossless_pure _
    | @batch k F l next ih =>
      rw [Strategy.roundProgram]
      split
      · refine (QuantumComp.lossless_queryBind_iff _ _ _ _).mpr fun _ => ?_
        rw [QComp.lossless_act_bind_iff]
        exact ⟨SubInstrument.lossless_relabel _, fun _ => ih _⟩
      · exact QuantumComp₂.lossless_pure _
    | act op next ih =>
      rw [Strategy.roundProgram, QuantumComp₂.bind_eq, QComp.lossless_act_bind_iff]
      refine ⟨SubInstrument.complete_lossless _ _ (trace_restState (Workspace B E)), ?_⟩
      rintro (_ | i)
      · exact QuantumComp₂.lossless_pure _
      · exact ih i c
  rw [roundRun, QComp.lossless_act_bind_iff]
  refine ⟨SubInstrument.complete_lossless _ _ (trace_restState (Workspace B E)), ?_⟩
  rintro (_ | _)
  · exact QuantumComp₂.lossless_pure _
  · exact complete _ _

/-- The fixed-tape planted game for the compiled byte adversary. Its work and depth
depend on the adversary's limits and the serial verifier cost. Terminal rejection on
the reference execution is an explicit premise. -/
theorem Attacker.planted_bound {L : ℕ} (v : Visible signatureLimit L)
    (shape : KeyShape) (hg : Certificate.Good (Ledger.ledger v.tape))
    (read : Candidate → SignedMessage) (a : Attacker B E) (b : Budget)
    (reject : Batch.event (toLeafComp (a.roundRun read v.publicKey b))
      (fun z => Outcome.win z.2.2.2 z.1.1) (Batch.ref B v) = 0) :
    Batch.event (toLeafComp (a.roundRun read v.publicKey b))
        (fun z => Outcome.win z.2.2.2 z.1.1) (Batch.real B v) ≤
      ((b.rounds + 812 : ℕ) : ℝ≥0∞) * (Batch.rate v Routed.sevenLimit * ((b.total + 812 : ℕ) : ℝ≥0∞)) :=
  Batch.event_le v _ _ shape (Routed.seven v shape hg) (a.roundRun_budget shape read _ b .rounds)
    (a.roundRun_budget shape read _ b .points) reject

end
end leanSphincs.ByteQrom
