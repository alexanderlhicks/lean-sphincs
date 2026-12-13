/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Ledger

/-!
# From block chords on good tapes to structural security

The planted experiment is subnormalized on every tape. Only the good
tapes require comparisons. For those tapes the two-outcome chord and
terminal rejection yield the clamped success bound. The FORS certificates
then apply under the exact law of the landing indices.
-/

@[expose] public section
open OracleComp OracleSpec Quantum
open scoped ENNReal
namespace leanSphincs.QuantumProof.Ledger
open Certificate QuantumBound QuantumGame Matching
open Cslib.Probability.PMF (uniformOfFintype)

theorem mean_le_one {X : Type} (p : PMF X) (f : X → ℝ≥0∞) (hf : ∀ x, f x ≤ 1) :
    mean p f ≤ 1 := by
  calc mean p f ≤ ∑' x, p x := tsum_le_tsum fun x => mul_le_of_le_one_right' (hf x)
    _ = 1 := p.tsum_coe

variable [Params] {B L : ℕ} {E : Type} [Fintype E] [DecidableEq E] (a : Adversary B E)

theorem fixed_le_one (G : GameRuntime B) (pk : PublicKey) (d : G.D) :
    ∑' g, atLog a G pk d g ≤ 1 := by
  let p := instrRun (spec := gameSpec B) recordReply (SubState.basis d)
    (G.step pk) (compile a pk) ⟨[]⟩
  let ρ := (SubState.basis ()).prod (SubState.basis d)
  let g : SlotHistory × (Σ u, QuantumComp₂.Leaf (QReg.of (QuantumGame.Workspace B (E × WideAncilla)))
      Outcome u) → ℝ≥0∞ := fun b => if Outcome.win b.2.2.2 b.1 then 1 else 0
  refine le_trans (b := outcomeMass p ρ g) ?_ ((Stop.mass_le p ρ g
    (fun _ => by unfold g; split <;> simp)).trans (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one))
  rw [← split_log]
  apply le_of_eq
  refine tsum_congr fun b => ?_
  simp only [g, mul_ite, mul_one, mul_zero]
  rfl

theorem plant_le_one (t : Tape signatureLimit L) : P_plant a L t ≤ 1 := by
  refine mean_le_one (visibleGiven t) (fun v => (plantRuntime B v).eventMass Outcome.win a) ?_
  intro v
  rw [plant_split, ← mean_sum]
  exact mean_le_one _ _ fun d => fixed_le_one a (plantRuntime B v) v.publicKey d

abbrev ledger (t : Tape signatureLimit L) : Log signatureLimit subtreeHeight := keptEquiv ∘ landIdx t

/-- Squared distances between adjacent binary outcome distributions,
including the probability of losing, and rejection at the final endpoint. -/
def Blocks (L q k : ℕ) : Prop := ∀ t : Tape signatureLimit L, Good (ledger t) →
  ∃ p : ℕ → ℝ, P_plant a L t ≤ ENNReal.ofReal (p 0) ∧
    (∀ j, 0 ≤ p j ∧ p j ≤ 1) ∧
    (∀ j < 2 ^ k,
      (Real.sqrt (1 - p j) - Real.sqrt (1 - p (j + 1))) ^ 2 +
      (Real.sqrt (p j) - Real.sqrt (p (j + 1))) ^ 2 ≤
        (((q + verifyCalls + 2 ^ k - 1) / 2 ^ k : ℕ) : ℝ) ^ 2 *
          cost (ledger t) / 2 ^ 144) ∧ p (2 ^ k) = 0

variable {a} {P : Profile} {q k : ℕ}

theorem pointwise (h : Blocks a L q k) (t : Tape signatureLimit L) :
    P_plant a L t ≤ ENNReal.ofReal (envelope k (q + verifyCalls) Good cost (ledger t)) := by
  unfold envelope
  split
  · rename_i hg
    obtain ⟨p,h₀,hp,hd,hr⟩ := h t hg
    have hc : 0 ≤ cost (ledger t) :=
      div_nonneg (le_max_of_le_left (by norm_num)) (sq_nonneg _)
    exact h₀.trans (ENNReal.ofReal_le_ofReal (curvature_le k _ _ hc p hp hd hr))
  rw [Rat.cast_one, ENNReal.ofReal_one]
  exact plant_le_one a t

theorem structural (cert : Certified signatureLimit subtreeHeight P)
    (h : Blocks a P.width q k) :
    ∑' t, tapeLaw signatureLimit P.width t * P_plant a P.width t ≤
      ENNReal.ofReal (P.tau + (1 - P.tau) * curved k (q + 812) P.coeff) := by
  have ha := certified_average cert k (q + verifyCalls)
  rw [← keptEquiv_landIdx_law signatureLimit P.width, mean_map] at ha
  push_cast at ha
  refine le_trans ?_ ha
  exact tsum_le_tsum fun t => mul_le_mul_right (pointwise h t) _

end leanSphincs.QuantumProof.Ledger
