/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Incidence

/-!
# A simultaneous charge for the routed oracle

Only a digest row pays for coverage. All other rows pay for at most one
label collision and at most one hidden input. The denominator uses the
same cap on the forbidden fraction as the profile certificates.
-/

@[expose] public section
open scoped ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
namespace leanSphincs.QuantumProof.Routed
open Completeness Security QuantumGame Concrete
variable [Params] {B L : ℕ}

open Ledger Hybrid Certificate
variable (v : Visible signatureLimit L)

noncomputable def fraction : Row → ℝ
  | .digest _ _ => coverage v.tape / 2 ^ 144
  | _ => 1 / 2 ^ 144

noncomputable def incidenceCap : Row → ℝ
  | .digest _ _ => 0
  | _ => 1 / 2 ^ 144

noncomputable def ceiling : ℝ := 2 ^ subtreeHeight * 7 ^ 16 / 2 ^ 188

theorem ceiling_lt (shape : KeyShape) : ceiling < 1 := by
  have h : (2 : ℝ) ^ subtreeHeight ≤ 2 ^ 28 :=
    pow_le_pow_right₀ (by norm_num) (Params.subtreeHeight_le.trans_eq shape.totalHeight_eq)
  unfold ceiling
  linarith

theorem label_le : 1 / (2 : ℝ) ^ 144 ≤ ceiling := by
  have h : (1 : ℝ) ≤ 2 ^ subtreeHeight := one_le_pow₀ (by norm_num)
  unfold ceiling
  linarith

theorem fraction_nonneg (r : Row) : 0 ≤ fraction v r := by
  have h : 0 ≤ coverage v.tape := by unfold coverage; positivity
  cases r <;> simp only [fraction] <;> positivity

/-- A common strict ceiling for the digest and label rows of one tape. -/
structure DensityBound (u : ℚ) : Prop where
  label : 1 / (2 : ℝ)^144 ≤ u
  digest : (coverage v.tape : ℝ) / 2^144 ≤ u
  lt : (u : ℝ) < 1

def sevenLimit : ℚ := 2 ^ subtreeHeight * 7 ^ 16 / 2 ^ 188

theorem seven (shape : KeyShape) (hg : Good (ledger v.tape)) :
    DensityBound v sevenLimit := by
  have he : (sevenLimit : ℝ) = ceiling := by unfold sevenLimit ceiling; push_cast; rfl
  refine ⟨he.symm ▸ label_le, ?_, by rw [he]; exact ceiling_lt shape⟩
  rw [he]
  have hcov := Rat.cast_le (K := ℝ) |>.mpr (coverage_density shape.forsTrees_eq v.tape hg)
  push_cast at hcov
  exact hcov

variable {u : ℚ}

theorem fraction_le (hg : DensityBound v u) (r : Row) :
    fraction v r ≤ u := by
  cases r with
  | digest => exact hg.digest
  | _ => exact hg.label

theorem thin_bound {S : Finset ShakeOutput} (h : Thin S) :
    (S.card : ℝ) ≤ 1 / 2 ^ 144 * Fintype.card ShakeOutput := by
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  unfold Thin at h
  exact_mod_cast h

theorem forbidden_bound (shape : KeyShape) (x : AnalysisDom B) :
    ((forbidden v x).card : ℝ) ≤ fraction v (v.row x) * Fintype.card ShakeOutput := by
  unfold forbidden
  cases v.row x with
  | digest => exact (digest_density v shape).le
  | none => exact thin_bound thin_empty
  | hidden p _ => exact thin_bound (thin_hidden v p)
  | surrogate => exact thin_bound (thin_label _)
  | encoding =>
    dsimp only
    split
    · exact thin_bound thin_empty
    · exact thin_bound (thin_encoding _)
  | visible =>
    dsimp only
    split
    · exact thin_bound thin_empty
    · exact thin_bound (thin_label _)

theorem route_cell (h : History) (x : AnalysisDom B) (c : Cell B L)
    (he : route v h x = .inl c) : forbiddenCell v c = forbidden v x := by
  unfold route at he
  split at he
  · contradiction
  rename_i c' hc
  cases he
  unfold Visible.route at hc
  cases hr : v.row x <;> rw [hr] at hc
  all_goals
    dsimp only at hc
    repeat' first | split at hc | contradiction | (cases hc; first | rfl | rw [forbiddenCell,forbidden,hr])

theorem available (shape : KeyShape) (hg : DensityBound v u) : Available B v := by
  intro c
  apply Finset.card_pos.mp
  change 0 < (forbiddenCell v c)ᶜ.card
  rw [Finset.card_compl, tsub_pos_iff_lt]
  suffices ((forbiddenCell v c).card : ℝ) < Fintype.card ShakeOutput by exact_mod_cast this
  have h (r : Row) : fraction v r * Fintype.card ShakeOutput < Fintype.card ShakeOutput :=
    mul_lt_of_lt_one_left (by positivity) ((fraction_le v hg r).trans_lt hg.lt)
  cases c with
  | inl x => exact (forbidden_bound v shape x).trans_lt (h _)
  | inr =>
    rw [forbiddenCell, digest_density v shape]
    apply mul_lt_of_lt_one_left (by positivity)
    exact hg.digest.trans_lt hg.lt

theorem incidence_bound (x : AnalysisDom B) :
    ((hits v x).card : ℝ) / Fintype.card HiddenTable ≤ incidenceCap (v.row x) := by
  have h : ((hits v x).card : ℝ) / Fintype.card HiddenTable ≤ 1 / 2 ^ 144 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast incidence v x
  cases hr : v.row x with
  | digest => simp [incidenceCap, hits, hit, hiddenCanonical, hr]
  | _ => exact h

omit [Params] in
theorem gross_bound {d p b k : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ p) (hb : p ≤ b)
    (hlt : b < 1) (hk : 4 * d + 2 * p ≤ k) :
    4 * d + 2 * p / (1 - p) ^ 2 ≤ k / (1 - b) ^ 2 := by
  have ht : 0 < 1 - b := by linarith
  calc
    _ ≤ 4 * d / (1 - b) ^ 2 + 2 * p / (1 - b) ^ 2 := by
      apply add_le_add
      · apply le_div_iff₀ (by positivity) |>.mpr
        exact mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ ht.le (by linarith) : (1 - b) ^ 2 ≤ 1)
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ ht.le (by linarith) _)
    _ ≤ _ := by rw [← add_div]; exact div_le_div_of_nonneg_right hk (sq_nonneg _)

def serialCost (u : ℚ) : ℚ := max 6 (2 * coverage v.tape) / (1 - u)^2

theorem cost_bound (hg : DensityBound v u) (r : Row) :
    4 * incidenceCap r + 2 * fraction v r / (1 - fraction v r) ^ 2 ≤
      (serialCost v u : ℝ) / 2 ^ 144 := by
  unfold serialCost
  simp only [Rat.cast_div, Rat.cast_max, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_one]
  rw [div_right_comm]
  refine gross_bound ?_ (fraction_nonneg v r) (fraction_le v hg r) hg.lt ?_
  · cases r <;> simp only [incidenceCap] <;> positivity
  · cases r with
    | digest =>
      refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
      simp only [fraction, incidenceCap]
      ring_nf
      exact le_rfl
    | _ =>
      refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      norm_num [fraction, incidenceCap]

theorem charge (shape : KeyShape) (hg : DensityBound v u) :
    Charge B v ((serialCost v u : ℝ) / 2 ^ 144) := by
  intro h
  refine ⟨fun x => fraction v (v.row x), fun x => incidenceCap (v.row x),
    fun x => fraction_nonneg v _, fun x => (fraction_le v hg _).trans_lt hg.lt,
    ?_, incidence_bound v, fun x => cost_bound v hg _⟩
  intro x c hc
  change (((forbiddenCell v c)ᶜᶜ.card : ℕ) : ℝ) ≤ fraction v (v.row x) * Fintype.card ShakeOutput
  rw [compl_compl, route_cell v h x c hc]
  exact forbidden_bound v shape x

/-- The reference oracle meets the quantum comparison contract once the
classical verifier on allowed tables has the replay property. -/
theorem sufficient {E : Type} [Fintype E] [DecidableEq E] (shape : KeyShape)
    (a : Adversary B E)
    (hr : ∀ t : Tape signatureLimit L, Good (ledger t) → ∀ ω, Replay B (visibleOf t ω)) :
    Reference a L := by
  intro t hg ω
  let u := visibleOf t ω
  have ha : Available B u := available u shape (seven u shape hg)
  exact ⟨reference B u, common B u, rank u ha (charge u shape (seven u shape hg)) a,
    reject u a ha (fixed shape u (hr t hg ω) a)⟩

end leanSphincs.QuantumProof.Routed
