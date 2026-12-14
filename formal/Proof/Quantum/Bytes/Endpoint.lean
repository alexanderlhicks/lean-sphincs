/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.ParallelTransfer

/-! # Signing limits and classical table controls for parallel byte security -/

@[expose] public section
open scoped ENNReal
open Quantum QuantumRuntime
open scoped Kronecker
namespace leanSphincs.ByteQrom.Parallel
open QuantumGame QuantumProof QuantumBound QuantumProof.Hybrid
variable {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

section
variable [Params]

/-- Clipping at the remaining lifetime preserves every winning execution. -/
theorem clip (p : Spec.Profile) (T : AnalysisDom B → ShakeOutput) (seed : MasterSeed)
    (x : Strategy B E) (b : Budget) (log : Log) (ρ : SubState (Workspace B E)) :
    x.eval p T seed b log ρ =
      if log.length ≤ p.limit then
        x.eval p T seed { b with requests := min b.requests (p.limit - log.length) } log ρ
      else 0 := by
  induction x generalizing b log ρ with
  | finish g =>
    by_cases h : log.length ≤ p.limit
    · rw [ite_eq_left h, Strategy.eval, Strategy.eval]
    · simp [Strategy.eval, winning, h]
  | act op next ih =>
    simp only [Strategy.eval]
    split
    · rename_i h
      exact Finset.sum_congr rfl fun i _ => (ih i b log _).trans (ite_eq_left h)
    · rename_i h
      exact Finset.sum_eq_zero fun i _ => (ih i b log _).trans (ite_eq_right h)
  | @batch k F l next ih =>
    rw [Strategy.eval]
    by_cases hp : b.permits k
    · rw [ite_eq_left hp, ih]
      split
      · rw [Strategy.eval, ite_eq_left (by exact hp)]
        rfl
      · rfl
    · rw [ite_eq_right hp]
      split
      · rw [Strategy.eval, ite_eq_right (by exact hp)]
      · rfl
  | sign m next ih =>
    rw [Strategy.eval]
    split
    · rename_i h
      rw [ih]
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add]
      by_cases hl : log.length + 1 ≤ p.limit
      · rw [ite_eq_left hl, ite_eq_left (by omega), Strategy.eval, ite_eq_left (by dsimp; omega)]
        simp only [Budget.request, show min (b.requests - 1) (p.limit - (log.length + 1)) =
          min b.requests (p.limit - log.length) - 1 by omega]
      · rw [ite_eq_right hl]
        split
        · rw [Strategy.eval, ite_eq_right (by dsimp; omega)]
        · rfl
    · rename_i h
      split
      · rw [Strategy.eval, ite_eq_right (by dsimp; omega)]
      · rfl
end

def capped (p : Spec.Profile) (b : Budget) : Budget :=
  { b with requests := min b.requests p.limit }

theorem advantage_clip (p : Spec.Profile) (a : @Attacker p.params B E _) (b : Budget) :
    ByteQrom.advantage p a b = ByteQrom.advantage p a (capped p b) := by
  let _ := p.params
  unfold ByteQrom.advantage mass
  refine Finset.sum_congr rfl fun d _ => ?_
  refine congrArg (fun y : ℝ≥0∞ => (Fintype.card (MasterSeed × (AnalysisDom B → ShakeOutput)) : ℝ≥0∞)⁻¹ * y) ?_
  simpa only [List.length_nil, Nat.zero_le, ↓reduceIte, Nat.sub_zero, capped] using
    clip p d.2 d.1 (a.main (keys d.2 p d.1).1) b [] a.initial

section
open _root_.AllowedTable
variable [Params] {L : ℕ} (v : Visible signatureLimit L)

theorem controls (B : ℕ) :
    ClassicalControl (spec := Batch.spec B) (Batch.real B v) := by
  intro h i r
  cases i with
  | inl j => exact Matching.control v v.publicKey h.1 j r
  | inr k =>
    change MatrixMap.conj (tableOracle (Batch.readReal B v h k)) ∘ₗ
        (dephase (Reg B L)).amplifyLeft (Batch.Wires B k) =
      (dephase (Reg B L)).amplifyLeft (Batch.Wires B k) ∘ₗ
        MatrixMap.conj (tableOracle (Batch.readReal B v h k))
    refine conj_comp_amplifyLeft_dephase _ _ Function.injective_id ?_
    intro o a p f haf
    rw [tableOracle_apply, ite_eq_right_iff]
    intro he
    exact (haf (congrArg Prod.snd he)).elim

variable (read : Candidate → SignedMessage) (a : Attacker B E) (b : Budget)

noncomputable def serial (z : PlantReg signatureLimit L B) :=
  leafMass (spec := gameSpec B) recordReply (SubState.basis z)
    ((plantRuntime B v).step v.publicKey) (QuantumProof.compile (a.compile read b) v.publicKey)
    ⟨[]⟩ ((SubState.basis ()).prod (SubState.basis z)) (Stop.score false)

noncomputable def rounds (z : PlantReg signatureLimit L B) :=
  leafMass (spec := Batch.spec B) Batch.advance (SubState.basis z)
    (Batch.real B v) (a.roundRun read v.publicKey b)
    start ((SubState.basis ()).prod (SubState.basis z)) (fun h => Stop.score false h.1)

/-- The two compilers can be compared separately at each classical table, even
when the adversary keeps an entangled workspace across signing requests. -/
theorem compare (h : ∀ z, serial v read a b z ≤ rounds v read a b z) :
    (plantRuntime B v).eventMass Outcome.win (a.compile read b) ≤
      Batch.event (toLeafComp (a.roundRun read v.publicKey b))
        (fun z => Outcome.win z.2.2.2 z.1.1) (Batch.real B v) := by
  have left := eventMass_eq_sum_basis
    (I := LocalSig.Interp.instruments) (localHistory := fun _ _ h => h)
    (queryHistory := recordReply) (fun b => Outcome.win b.2.2.2 b.1)
    ((plantRuntime B v).step v.publicKey) (Matching.control v v.publicKey)
    (init B L) (QuantumProof.compile (a.compile read b) v.publicKey) ⟨[]⟩
    (SubState.basis ()).posSemidef
  have right := eventMass_eq_sum_basis (spec := Batch.spec B)
    (I := LocalSig.Interp.instruments) (localHistory := fun _ _ h => h)
    (queryHistory := Batch.advance) (fun z => Outcome.win z.2.2.2 z.1.1)
    (Batch.real B v) (controls v B) (init B L)
    (toLeafComp (a.roundRun read v.publicKey b)) start (SubState.basis ()).posSemidef
  rw [GameRuntime.eventMass, tsum_eq_single v.publicKey]
  · have hi : (plantRuntime B v).init v.publicKey = init B L := ite_eq_left rfl
    simp only [GameRuntime.run, hi]
    rw [Batch.event, QuantumComp.historyEventMass_eq_branchWeight, DSubInstrument.branchWeight_eq_tsum]
    erw [← runWithRuntimeHistory_eq (spec := Batch.spec B) LocalSig.Interp.instruments
      (fun _ _ h => h) Batch.advance (init B L) (Batch.real B v)
      (toLeafComp (a.roundRun read v.publicKey b)) start]
    refine le_trans left.le (le_trans ?_ right.ge)
    refine Finset.sum_le_sum fun z _ => mul_le_mul_right ?_ _
    specialize h z
    unfold serial rounds leafMass outcomeMass at h
    simp only [Stop.score, Bool.false_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero] at h
    exact h
  · intro pk hp
    have hi : (plantRuntime B v).init pk = nullState _ := ite_eq_right hp
    simp [GameRuntime.run, hi, nullState]
end

/-- Fixed-table compiler simulation at budgets within the profile lifetime. -/
def Fixed [Params] (L : ℕ) (read : Candidate → SignedMessage) (a : Attacker B E) : Prop :=
  ∀ b : Budget, b.requests ≤ signatureLimit →
    ∀ (t : Tape signatureLimit L) ω z,
      serial (visibleOf t ω) read a b z ≤ rounds (visibleOf t ω) read a b z

section
attribute [local instance] standardUsersKey

theorem standard_of_fixed (a : Attacker B E) (b : Budget)
    (hf : Fixed standard.width (decode .standard) a) :
    ByteQrom.advantage .standard a b ≤ parallelBound standard b := by
  rw [advantage_clip]
  exact standard_le_of_plantedAgreement a (capped .standard b)
    fun t ω => compare _ _ _ _ (hf _ (min_le_right _ _) t ω)

end

section
attribute [local instance] automatedUsersKey

theorem automated_of_fixed (a : Attacker B E) (b : Budget)
    (hf : Fixed automated.width (decode .automated) a) :
    ByteQrom.advantage .automated a b ≤ parallelBound automated b := by
  rw [advantage_clip]
  exact automated_le_of_plantedAgreement a (capped .automated b)
    fun t ω => compare _ _ _ _ (hf _ (min_le_right _ _) t ω)

end
end leanSphincs.ByteQrom.Parallel
