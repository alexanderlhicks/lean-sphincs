/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.Game
public import Proof.Quantum.Numerics

/-!
# Compiling byte adversaries into the typed game

The compiler enforces the resource limits along each branch. On overrun a local instrument with no
outcomes assigns zero mass to every continuation.
For each fixed table and seed, it preserves the full quantum substate, the encoded
signing history and every successful fresh forgery.
-/

@[expose] public section
open OracleComp OracleSpec Quantum
open scoped ENNReal
namespace leanSphincs.ByteQrom
open QuantumGame QuantumProof
section
variable [Params] {B : ℕ} {E : Type} [Fintype E]

def ask (m : Request) : OracleComp (HashWorld + SigningSpec) (Option Signature) :=
  liftM ((HashWorld + SigningSpec).query (.inr (Spec.decMessage m))) >>= pure

theorem ask_fits (m : Request) : Fits B (ask m) := by
  unfold Fits ask
  rw [allQueriesSatisfy_query_bind_iff]
  exact ⟨trivial, fun _ => allQueriesSatisfy_pure _ _⟩

theorem ask_cost (m : Request) :
    IsQueryBoundP (ask m) IsHashQuery 0 ∧ IsQueryBoundP (ask m) IsSignQuery 1 := by
  unfold ask
  rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
  exact ⟨⟨Or.inl id, fun _ => isQueryBoundP_pure _ _ _⟩,
    ⟨Or.inr Nat.one_pos, fun _ => isQueryBoundP_pure _ _ _⟩⟩

/-- A rejected operation has no outcomes and consumes no direct or signing queries. -/
noncomputable def serialLoss : Program B E :=
  .act (n := 0) SubInstrument.fail Fin.elim0

theorem serialLoss_within (q s : ℕ) : (serialLoss (B := B) (E := E)).Within q s :=
  fun i => i.elim0

theorem serialLoss_evalAt (T : AnalysisDom B → ShakeOutput) (H : Port B → ShakeOutput)
    (pk : PublicKey) (sk : Seeded.SecretKey)
    (event : SignedMessage → QueryLog SigningSpec → Bool → ℝ≥0∞)
    (log : QueryLog SigningSpec) (ρ : SubState (Workspace B E)) :
    (serialLoss (B := B) (E := E)).evalAt T H pk sk event log ρ = 0 := by
  simp [serialLoss, Program.evalAt]

variable [DecidableEq E] (read : Candidate → SignedMessage)

noncomputable def Strategy.compile : Strategy B E → Budget → Program B E
  | .finish g, _ => .finish (read g)
  | .sign m next, b =>
      if 0 < b.requests then
        .block (ask m) (ask_fits m) fun z =>
          (next (z.map Spec.encSignature)).compile b.request
      else serialLoss
  | @Strategy.batch _ _ _ _ k _ l next, b =>
      if b.permits k then
        Serial.slots l (next.compile (b.spend k)) (List.finRange k)
      else serialLoss
  | .act op next, b => .act op fun i => (next i).compile b

theorem Strategy.within (x : Strategy B E) (b : Budget) :
    (x.compile read b).Within b.total b.requests := by
  induction x generalizing b with
  | finish => trivial
  | sign m next ih =>
    rw [compile]
    split
    · rename_i h
      exact ⟨0, Nat.zero_le _, 1, h, (ask_cost m).1, (ask_cost m).2, fun z =>
        ih (z.map Spec.encSignature) b.request⟩
    · exact serialLoss_within _ _
  | @batch k F l next ih =>
    rw [compile]
    split
    · rename_i h
      have hs := Budget.total_spend h
      apply Serial.within
      · rw [List.length_finRange]; omega
      · rw [List.length_finRange]
        exact (ih (b.spend k)).mono (by omega)
    · exact serialLoss_within _ _
  | act op next ih => exact fun i => ih i b

theorem Strategy.le_eval (p : Spec.Profile) (T : AnalysisDom B → ShakeOutput) (seed : MasterSeed)
    (agree : Agreement T p seed read) (x : Strategy B E) (b : Budget)
    (log : QueryLog SigningSpec) (ρ : SubState (Workspace B E)) :
    x.eval p T seed b (encodeLog log) ρ ≤
    (x.compile read b).evalAt T (narrowRead T) (keygenAt T seed).1 (keygenAt T seed).2
      wins log ρ := by
  classical
  induction x generalizing b log ρ with
  | finish g =>
    rw [eval, compile, Program.evalAt]
    split
    · rename_i h
      rw [agree.accept g log h, mul_one]
    · exact zero_le
  | sign m next ih =>
    rw [eval, compile]
    split
    · rw [Program.evalAt, ask, observeAt_runBlock_sign, observeAt_runBlock_pure]
      dsimp only
      rw [agree.reply m]
      have h := ih ((signAt T (keygenAt T seed).2 (Spec.decMessage m)).map Spec.encSignature)
        b.request (log ++ [⟨Spec.decMessage m, signAt T (keygenAt T seed).2 (Spec.decMessage m)⟩]) ρ
      simpa only [encodeLog, List.map_append, List.map_cons, List.map_nil,
        Spec.encMessage_decMessage] using h
    · exact zero_le
  | @batch k F l next ih =>
    rw [eval, compile]
    split
    · rw [Serial.eval, Serial.onSlots_all]
      exact ih _ _ _
    · exact zero_le
  | act op next ih =>
    rw [eval, compile, Program.evalAt]
    exact Finset.sum_le_sum fun i _ => ih i _ _ _

noncomputable def Attacker.compile (a : Attacker B E) (b : Budget) : Adversary B E where
  initial := a.initial
  main pk := (a.main (Spec.encPublicKey pk)).compile read b

end

theorem advantage_le (p : Spec.Profile) {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : @Attacker p.params B E _) (b : Budget) :
    advantage p a b ≤ @QuantumGame.advantage p.params B E _ _
      (@Attacker.compile p.params B E _ _ (decode p) a b) := by
  let _ := p.params
  have hs : KeyShape := by cases p <;> first | exact KeyShape.standard | exact KeyShape.automated
  rw [QuantumGame.advantage, experiment_eq_fixedExperiment hs]
  unfold advantage mass fixedExperiment
  refine Finset.sum_le_sum fun d _ => mul_le_mul_right ?_ _
  have h := agreement p d.2 d.1
  rw [h.pk]
  exact Strategy.le_eval _ _ _ _ h _ _ [] _

end leanSphincs.ByteQrom
