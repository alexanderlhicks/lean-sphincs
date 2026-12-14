/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.AuxiliaryCost

/-!
# A single randomizer attempt in the automated profile

The full index space is retained. Every digest therefore lands immediately,
even for arbitrary oracle answers. No probabilistic cutoff is needed for
this component of the auxiliary signing cost.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.Rpm.Cost
open Concrete leanSphincs.Cost
attribute [local instance] automatedUsersKey

theorem one_digest (sk : Seeded.SecretKey) (m : Message) (r : Randomness) :
    CostAtMost (Seeded.signDigestLoop sk m digestAttemptLimit r :
      OracleComp TwoHash (Option (Randomness × Index))) digestCallCost := by
  have landed (i : Index) : Landed i := Nat.div_eq_of_lt i.isLt
  rw [show digestAttemptLimit = (2^32 - 1 : ℕ) + 1 by decide, Seeded.signDigestLoop]
  unfold Seeded.signAttempt messageDigestCall
  rw [bind_assoc]
  refine (CostAtMost.oracleHash _).bind (b := 0) (fun v => ?_) ?_
  · simp only [landed, ↓reduceIte, pure_bind]
    exact CostAtMost.pure _ _
  · rw [Security.messageDigestInput_length']
    simp [digestCallCost]

def automatedCost : ℕ :=
  randomizerCost + digestCallCost + digestCalls * digestCallCost +
    forsTrees * treeOpenCost + ∑ lay : Layer, signLayerCost lay

theorem automated_sign (secretKey : Seeded.SecretKey) (message : Message) :
    CostAtMost (Seeded.sign secretKey message : OracleComp TwoHash (Option Signature)) automatedCost := by
  have hbase : CostAtMost (leanSphincs.deriveRandomizer secretKey.prf secretKey.parameter message :
      OracleComp TwoHash Randomness) randomizerCost := by
    unfold leanSphincs.deriveRandomizer
    refine (CostAtMost.oracleHash _).bind (fun _ ↦ CostAtMost.pure _ 0) ?_
    rw [Security.randomizerHashInput_length]
    simp [randomizerCost]
  unfold Seeded.sign Concrete.sequenceLayers
  refine hbase.bind (b := digestCallCost + (digestCalls * digestCallCost +
      (forsTrees * treeOpenCost + ∑ lay : Layer, signLayerCost lay))) (fun base ↦
    (one_digest _ _ _).bind (fun found ↦ ?_) le_rfl)
    (by simp only [automatedCost]; omega)
  rcases found with _ | ⟨randomness, _⟩
  · exact CostAtMost.pure _ _
  · refine (CostAtMost.messageDigest _ _ _ _).bind
      (b := forsTrees * treeOpenCost + ∑ lay : Layer, signLayerCost lay) (fun digest ↦
      (CostAtMost.forsOpen _ _ _ _).bind (b := ∑ lay : Layer, signLayerCost lay) (fun _ ↦
        (CostAtMost.sequenceDep _ signLayerCost fun lay ↦ CostAtMost.signLayer _ _ _).bind
          (b := 0) (fun layers ↦ ?_) (Nat.add_zero _).le) le_rfl) le_rfl
    rcases layers with _ | layers <;> exact CostAtMost.pure _ _

theorem automatedCost_eq : automatedCost = 12885044037 := by decide +kernel

end leanSphincs.Rpm.Cost

namespace leanSphincs.QuantumBytes.Aux
open Transfer Rpm
attribute [local instance] automatedUsersKey

theorem automated_sign_bound (sk : Seeded.SecretKey) (m : Message) :
    IsTotalQueryBound (Seeded.sign sk m : OracleComp HashesSpec _) Rpm.Cost.automatedCost := by
  rw [← directHom.map_sign]
  exact isWeightBound_simulateQ direct _ (fun _ => 1) direct_cost (Rpm.Cost.automated_sign sk m)

theorem automated_reply_le : replyCost ≤ Rpm.Cost.keygenCost + Rpm.Cost.automatedCost := by
  apply Finset.sup_le
  intro z _
  apply cost_min
  exact isTotalQueryBound_bind (key_bound z.1) fun sk => automated_sign_bound sk.2 z.2

end leanSphincs.QuantumBytes.Aux
