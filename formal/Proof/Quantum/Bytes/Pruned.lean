/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.ManyLimited
public import Proof.Quantum.Bytes.ScanTail

/-! # Bounded non-target signing with a pruned top tree

Both searches have a simultaneous guarantee on the same table. Their
exceptional sets need not be independent. The non-target signature uses
at most 179,200 randomizers and 768,000 counters per WOTS+C layer.
-/

@[expose] public section
open OracleComp OracleSpec
open scoped ENNReal
open Cslib.Probability.PMF (uniformOfFintype)
namespace leanSphincs.QuantumProof.ScanTail
open QuantumGame Concrete Rpm Rpm.Cost QuantumBytes.Aux leanSphincs.Cost Transfer
open CounterTail
attribute [local instance] standardUsersKey
attribute [local irreducible] attempts trials

def standardCost : ℕ :=
  randomizerCost + attempts * digestCallCost + digestCalls * digestCallCost +
    forsTrees * treeOpenCost + ∑ lay : Layer, CounterTail.layerCost lay

theorem cost_standard (secretKey : Seeded.SecretKey) (message : Message) :
    CostAtMost (limited secretKey message attempts : OracleComp TwoHash (Option Signature)) standardCost := by
  have hbase : CostAtMost (leanSphincs.deriveRandomizer secretKey.prf secretKey.parameter message :
      OracleComp TwoHash Randomness) randomizerCost := by
    unfold leanSphincs.deriveRandomizer
    refine (CostAtMost.oracleHash _).bind (fun _ ↦ CostAtMost.pure _ 0) ?_
    rw [Security.randomizerHashInput_length]
    simp [randomizerCost]
  unfold limited Concrete.sequenceLayers
  refine hbase.bind (b := attempts * digestCallCost + (digestCalls * digestCallCost +
      (forsTrees * treeOpenCost + ∑ lay : Layer, CounterTail.layerCost lay))) (fun base ↦
    (CostAtMost.signDigestLoop _ _ _ _).bind (fun found ↦ ?_) le_rfl)
    (by simp only [standardCost]; omega)
  rcases found with _ | ⟨randomness, _⟩
  · exact CostAtMost.pure _ _
  · refine (CostAtMost.messageDigest _ _ _ _).bind
      (b := forsTrees * treeOpenCost + ∑ lay : Layer, CounterTail.layerCost lay) (fun digest ↦
      (CostAtMost.forsOpen _ _ _ _).bind (b := ∑ lay : Layer, CounterTail.layerCost lay) (fun _ ↦
        (CostAtMost.sequenceDep _ CounterTail.layerCost fun lay ↦ cost_layer _ _ _).bind
          (b := 0) (fun layers ↦ ?_) (Nat.add_zero _).le) le_rfl) le_rfl
    rcases layers with _ | layers <;> exact CostAtMost.pure _ _

theorem standardCost_eq : standardCost = 2625348 := by decide +kernel

theorem standard_bound (sk : Seeded.SecretKey) (m : Message) :
    IsTotalQueryBound (limited sk m attempts : OracleComp HashesSpec _) standardCost := by
  rw [← map_limited directHom]
  exact isWeightBound_simulateQ direct _ (fun _ => 1) direct_cost (cost_standard sk m)

def exceptional (B : ℕ) := bad B ∪ CounterTail.bad B

theorem exceptional_le (B : ℕ) :
    (uniformOfFintype (AnalysisDom B → ShakeOutput)).toOuterMeasure (exceptional B) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 175 := by
  refine (MeasureTheory.measure_union_le _ _).trans
    ((add_le_add (bad_le B) (CounterTail.bad_le B)).trans ?_)
  rw [← two_mul, show (176 : ℕ) = 175 + 1 from rfl, pow_succ', ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

end leanSphincs.QuantumProof.ScanTail

namespace leanSphincs.QuantumBytes.Many
open ByteQrom QuantumGame QuantumProof CounterTail ScanTail
attribute [local instance] standardUsersKey

def pruned : Service where
  run _ key m := match key with
    | none => pure none
    | some sk => limited sk m attempts
  limit := standardCost
  fits shape _ key m := by
    cases key with
    | none => exact allQueriesSatisfy_pure _ _
    | some sk => exact limited_fits shape sk m attempts
  bound _ key m := by
    cases key with
    | none => trivial
    | some sk => exact standard_bound sk m

theorem pruned_correct {B : ℕ} {T : AnalysisDom B → ShakeOutput} (hg : T ∉ exceptional B) :
    pruned.Correct T := by
  intro s m
  exact limited_eq_of_digest T (fun h => hg (.inr h)) (keygenAt T s).2 m attempts
    (ScanTail.digest_eq T _ _ (fun h => hg (.inl h)))

end leanSphincs.QuantumBytes.Many
