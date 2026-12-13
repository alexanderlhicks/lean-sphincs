/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryHybrid
import all VCVio.Quantum.Comp.HistoryHybrid

/-!
# A shared leaf budget for both directions of a history hybrid

Two families `s₀`, `s₁` of history-dependent query instruments, with single Kraus operators `U` and
`W` that agree on unselected ports, run the same program from the same matrix.
`QuantumRuntime.historyLeafChord` produces one family `d` of leaf errors that bounds the gap
between the square roots of every leaf mass in both directions, and whose total has square root at
most the sum, over the selected ranks of the reference run `s₀`, of the square roots of the Kraus
weights of `U - W` (`QuantumRuntime.rankKrausWeight`). The rank cost is paid once for both
directions.

`binaryChord` groups the leaves by a binary report: the squared gaps between the square roots of
the masses of the two report classes add up to at most the total leaf error.
-/

@[expose] public section

open Matrix
open scoped ENNReal ComplexOrder

namespace Quantum

namespace QuantumRuntime

open Hybrid

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A D : QReg}
  (I : L.Interp) (select : spec.Port → Bool)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (σ : SubState D)
  {s₀ s₁ : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
  {U W : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
  (hU : ∀ h i r, (s₀ h i).branch r = MatrixMap.conj (U h i r))
  (hW : ∀ h i r, (s₁ h i).branch r = MatrixMap.conj (W h i r))


include hU hW in
/-- One family of leaf errors bounds both root masses and pays the rank cost once. -/
theorem historyLeafChord
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    let mass := fun (s : ∀ (_ : H) i,
        SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) b =>
      ENNReal.ofReal (((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re)
    ∃ d : H × (Σ B, Z B) → ℝ≥0∞,
      (∀ b, (mass s₀ b) ^ (2⁻¹ : ℝ) ≤ (mass s₁ b) ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ)) ∧
      (∀ b, (mass s₁ b) ^ (2⁻¹ : ℝ) ≤ (mass s₀ b) ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ)) ∧
      (∑' b, d b) ^ (2⁻¹ : ℝ) ≤
        ∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
          (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ) := by
  intro mass
  classical
  let Γ := MatrixMap.conj ((sel (D := D) A false)ᴴ + (sel A true)ᴴ) ρ
  have hΓ : Γ.PosSemidef := hρ.mul_mul_conjTranspose_same _
  have project (b : H × (Σ u, Z u)) (flag : Bool) :
      MatrixMap.conj (sel b.2.1 flag)
        ((ctrlRun I localHistory queryHistory hU hW x h).branch b Γ) =
        (runWithRuntimeHistory I localHistory queryHistory σ
        (match flag with | false => s₀ | true => s₁) x h).branch b ρ := by
    rw [project_ctrl_run I localHistory queryHistory σ hU hW x h b flag]
    cases flag <;> simp only [Γ, conj_sel_conj_add]

  refine ⟨fun b => branchDist ((ctrlRun I localHistory queryHistory hU hW x h).branch b Γ),
    ?_, ?_, ?_⟩
  · intro b
    dsimp only [mass]
    rw [← project b true, ← project b false]
    simpa only [MatrixMap.conj_one, LinearMap.id_apply] using
      ofReal_trace_conj_sel_false_rpow_le (1 : Matrix (b.2.1 × D) (b.2.1 × D) ℂ)
        (by simp [Matrix.PosSemidef.zero])
        ((ctrlRun I localHistory queryHistory hU hW x h).posSemidef_branch_apply b hΓ)
  · intro b
    dsimp only [mass]
    rw [← project b true, ← project b false]
    simpa only [MatrixMap.conj_one, LinearMap.id_apply] using
      ofReal_trace_conj_sel_true_rpow_le (1 : Matrix (b.2.1 × D) (b.2.1 × D) ℂ)
        (by simp [Matrix.PosSemidef.zero])
        ((ctrlRun I localHistory queryHistory hU hW x h).posSemidef_branch_apply b hΓ)
  · have dist := rpow_inv_two_historyDist_le I select localHistory queryHistory σ hU hW
      common x h hΓ
    rw [historyDist, DSubInstrument.branchWeight_eq_tsum] at dist
    refine dist.trans_eq ?_
    dsimp only [Γ]
    rw [branchDist, conj_seld_conj_add, conj_sel_conj_add]
    simp

end QuantumRuntime

end Quantum

namespace Quantum

/-- Mass of the class of leaves reporting a given bit. -/
noncomputable def bitMass {B : Type*} (report : B → Bool) (p : B → ℝ≥0∞) (i : Bool) :=
  ∑' b, if report b = i then p b else 0

/-- Grouping leaves by a common binary observation preserves a shared error budget. -/
theorem binaryChord {B : Type*} (report : B → Bool) (p q d : B → ℝ≥0∞)
    (hp : ∀ b, p b ^ (2⁻¹ : ℝ) ≤ q b ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ))
    (hq : ∀ b, q b ^ (2⁻¹ : ℝ) ≤ p b ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ)) :
    let gap := fun i =>
      let x := bitMass report p i ^ (2⁻¹ : ℝ)
      let y := bitMass report q i ^ (2⁻¹ : ℝ)
      max (x - y) (y - x)
    gap false ^ 2 + gap true ^ 2 ≤ ∑' b, d b := by
  intro gap
  have group (a c : B → ℝ≥0∞)
      (h : ∀ b, a b ^ (2⁻¹ : ℝ) ≤ c b ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ)) (i : Bool) :
      bitMass report a i ^ (2⁻¹ : ℝ) - bitMass report c i ^ (2⁻¹ : ℝ) ≤
        bitMass report d i ^ (2⁻¹ : ℝ) := by
    rw [tsub_le_iff_right, add_comm]
    apply rpow_inv_two_tsum_le_of_le_add
    intro b
    by_cases hb : report b = i
    · simpa only [ite_eq_left hb] using h b
    · simp [hb]
  have bound (i : Bool) : gap i ^ 2 ≤ bitMass report d i := by
    have h : gap i ≤ bitMass report d i ^ (2⁻¹ : ℝ) :=
      max_le (group p q hp i) (group q p hq i)
    refine (pow_le_pow_left' h 2).trans_eq ?_
    rw [← ENNReal.rpow_natCast]
    simp only [Nat.cast_ofNat, rpow_inv_two_rpow_two]
  refine (add_le_add (bound false) (bound true)).trans_eq ?_
  rw [bitMass, bitMass, ← tsum_add]
  exact tsum_congr fun b => by cases report b <;> simp

end Quantum
