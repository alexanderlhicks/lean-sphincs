/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Actual

/-!
# Structural reduction to a reference oracle

For each visible seed on a good tape the same reference oracle must
satisfy the rank estimate and reject every winning output. The comparison
takes place before averaging over the visible seed. The hidden table is
a quantum register throughout the comparison.
-/

@[expose] public section
open Quantum
open scoped ENNReal
namespace leanSphincs.QuantumProof.Hybrid
open QuantumGame Certificate QuantumBound Ledger
open Cslib.Probability.PMF (uniformOfFintype)
variable [Params] {B L : ℕ} {E : Type} [Fintype E] [DecidableEq E]

def kappa (t : Tape signatureLimit L) : ℚ :=
  max 6 (2 * coverage t) / factor subtreeHeight

theorem kappa_nonneg (t : Tape signatureLimit L) : 0 ≤ kappa t :=
  div_nonneg (le_max_of_le_left (by norm_num)) (sq_nonneg _)

theorem kappa_le (shape : KeyShape) (t : Tape signatureLimit L) : kappa t ≤ cost (ledger t) :=
  div_le_div_of_nonneg_right (max_le_max le_rfl (mul_le_mul_of_nonneg_left
    (coverage_le_cover shape.forsTrees_eq t) (by norm_num))) (sq_nonneg _)

variable (a : Adversary B E)

/-- The two local obligations use a single lossless reference and the
actual counted compiler, initialized with the full uniform private state. -/
def Reference (L : ℕ) : Prop :=
  ∀ t : Tape signatureLimit L, Good (ledger t) → ∀ ω : VisibleSeed,
    let v := visibleOf t ω
    ∃ ref : Oracle B (Reg B L), Common ref (planted B v) ∧
      (∀ n, weight (init B L) ref.step (diff ref (planted B v))
        (compile a v.publicKey) start (joint B L).matrix n ≤
        ENNReal.ofReal ((kappa t : ℝ) / 2 ^ 144)) ∧
      event (init B L) ref (compile a v.publicKey) (joint B L).matrix
        (win (E := E) (B := B)) = 0

theorem empty [IsEmpty E] (v : Visible signatureLimit L) :
    (plantRuntime B v).eventMass Outcome.win a = 0 := by
  rw [Hybrid.actual]
  unfold Hybrid.event
  rw [tsum_eq_zero_iff]
  rintro ⟨h,u,hu,o⟩
  subst u
  simp [Matrix.trace_eq_zero_of_isEmpty, Workspace]

variable {a} {q s : ℕ}

theorem visible (shape : KeyShape) (cap : ∀ pk, (a.main pk).Within q s)
    (cert : Reference a L) (k : ℕ) (t : Tape signatureLimit L) (hg : Good (ledger t))
    (ω : VisibleSeed) :
    (plantRuntime B (visibleOf t ω)).eventMass Outcome.win a ≤
      ENNReal.ofReal (curved k (q + verifyCalls) (cost (ledger t))) := by
  cases isEmpty_or_nonempty E with
  | inl h => rw [empty]; exact zero_le
  | inr h =>
    obtain ⟨ref,hc,hw,hr⟩ := cert t hg ω
    rw [actual]
    refine (bound (init B L) ref (planted B (visibleOf t ω)) _
      (joint B L).posSemidef (normalized B L) _ hc (compile_lossless a _)
      (q + verifyCalls) k (budget shape cap _) (kappa t) (kappa_nonneg _) hw hr).trans ?_
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (curved_mono k (q + verifyCalls)
      (kappa_nonneg t) (kappa_le shape t)))

theorem tape (shape : KeyShape) (cap : ∀ pk, (a.main pk).Within q s)
    (cert : Reference a L) (k : ℕ) (t : Tape signatureLimit L) :
    P_plant a L t ≤ ENNReal.ofReal (envelope k (q + verifyCalls) Good cost (ledger t)) := by
  unfold envelope
  split
  · rename_i hg
    let p := uniformOfFintype VisibleSeed
    change Matching.mean (p.map (visibleOf t)) (fun v =>
      (plantRuntime B v).eventMass Outcome.win a) ≤ _
    rw [Matching.mean_map, Matching.mean]
    refine le_trans (tsum_le_tsum fun ω => mul_le_mul_right (visible shape cap cert k t hg ω)
      (p ω)) ?_
    rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  rw [Rat.cast_one, ENNReal.ofReal_one]
  exact plant_le_one a t

theorem structural {P : Profile} (shape : KeyShape)
    (cert : Certified signatureLimit subtreeHeight P) (cap : ∀ pk, (a.main pk).Within q s)
    (ref : Reference a P.width) (k : ℕ) :
    ∑' t, tapeLaw signatureLimit P.width t * P_plant a P.width t ≤
      ENNReal.ofReal (P.tau + (1 - P.tau) * curved k (q + 812) P.coeff) := by
  have ha := certified_average cert k (q + verifyCalls)
  rw [← keptEquiv_landIdx_law signatureLimit P.width, Matching.mean_map] at ha
  push_cast at ha
  refine le_trans ?_ ha
  exact tsum_le_tsum fun t => mul_le_mul_right (tape shape cap ref k t) _

end leanSphincs.QuantumProof.Hybrid
