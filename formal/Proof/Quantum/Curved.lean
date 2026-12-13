/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bound
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Convex.Jensen

/-!
# Planar curvature and Jensen for the curved bound

The comparison hops of the QROM proof walk through `2^k + 1` hybrid runs, from the real game to
a reference run that never wins. Write `P j` for the winning probability of hybrid `j`; the point
`(√(P j), √(1 - P j))` lies on the unit circle in the first quadrant. The squared distance between
the points of two consecutive hybrids is bounded by `Quantum.QuantumRuntime.blockChord`
(`Proof/Quantum/Generic/Curvature.lean`).

* `leanSphincs.QuantumBound.curvature_le`: if every block has squared chord at most
  `⌈Q/2^k⌉² · c / 2^144`, the angles of the blocks add up, and the winning probability of the
  first hybrid is at most `sin²` of `2^k` block angles, capped at a right angle. This is
  `curved k Q c`.
* `curved` is computed by doubling a versine `k` times. With the versine clamped at a right
  angle (`curvedClamped`), every step is concave and monotone, and `curved` agrees with the
  clamped form on nonnegative constants (`curved_eq_clamped`). This gives `curved_mono` and
  `curved_jensen`, which averages `curved` over classes of per-rank constants.
-/

@[expose] public section

namespace leanSphincs.QuantumBound

open Set

/-! ## The clamped form of `curved` -/

/-- The versine `1 - cos θ` of the angle of one block: the square of a chord of length
`⌈Q/2^k⌉ · √(c/D)` between unit vectors, halved. -/
def blockVersine (k Q : ℕ) (c : ℚ) : ℚ :=
  (((Q + 2 ^ k - 1) / 2 ^ k : ℕ) : ℚ) ^ 2 * c / (2 * digestSpace)

/-- `angleStep` with its argument clamped at `1`, the versine of a right angle: it doubles the
angle `θ ∈ [0, π/2]` whose versine is `min a 1`. -/
def clampedAngleStep (a : ℚ) : ℚ := angleStep (min a 1)

/-- `sin² θ = a · (2 - a)` in the versine `a = 1 - cos θ`, with `a` clamped at `1`. -/
def clampedSinSq (a : ℚ) : ℚ := min a 1 * (2 - min a 1)

/-- The clamped form of `curved`: `k` clamped doublings of the block versine, then `sin²`. -/
def curvedClamped (k Q : ℕ) (c : ℚ) : ℚ :=
  clampedSinSq (clampedAngleStep^[k] (blockVersine k Q c))

/-- `curved` with its `let`s and its list test unfolded. -/
theorem curved_eq_ite (k Q : ℕ) (c : ℚ) : curved k Q c =
    if ∀ i ≤ k, 0 ≤ angleStep^[i] (blockVersine k Q c) ∧ angleStep^[i] (blockVersine k Q c) ≤ 1
    then angleStep^[k] (blockVersine k Q c) * (2 - angleStep^[k] (blockVersine k Q c)) else 1 := by
  simp [curved, blockVersine, List.all_eq_true]

/-- `curved` is nonnegative. -/
theorem curved_nonneg (k Q : ℕ) (c : ℚ) : 0 ≤ curved k Q c := by
  rw [curved_eq_ite]
  split_ifs with h
  · obtain ⟨h₀, h₁⟩ := h k le_rfl
    nlinarith
  · exact zero_le_one

/-- `curved` is at most one. -/
theorem curved_le_one (k Q : ℕ) (c : ℚ) : curved k Q c ≤ 1 := by
  rw [curved_eq_ite]
  split_ifs
  · nlinarith [sq_nonneg (angleStep^[k] (blockVersine k Q c) - 1)]
  · exact le_rfl

/-- A doubling of a versine in `[0, 2]` is nonnegative. -/
theorem angleStep_nonneg {a : ℚ} (h₀ : 0 ≤ a) (h₂ : a ≤ 2) : 0 ≤ angleStep a := by
  unfold angleStep
  nlinarith

/-- The block versine of a nonnegative constant is nonnegative. -/
theorem blockVersine_nonneg (k Q : ℕ) {c : ℚ} (hc : 0 ≤ c) : 0 ≤ blockVersine k Q c := by
  unfold blockVersine
  positivity

/-- On nonnegative constants `curved` is its clamped form. While the iterated versines stay in
`[0, 1]` the clamps are inactive; once one exceeds `1`, the clamped iterates stay at or above `1`,
and both forms give `1`. -/
theorem curved_eq_clamped (k Q : ℕ) {c : ℚ} (hc : 0 ≤ c) :
    curved k Q c = curvedClamped k Q c := by
  rw [curvedClamped]
  set a₀ := blockVersine k Q c
  have ha₀ : 0 ≤ a₀ := blockVersine_nonneg k Q hc
  have inv (i : ℕ) :
      (clampedAngleStep^[i] a₀ = angleStep^[i] a₀ ∧ 0 ≤ angleStep^[i] a₀ ∧
        ∀ l < i, 0 ≤ angleStep^[l] a₀ ∧ angleStep^[l] a₀ ≤ 1) ∨
      (1 ≤ clampedAngleStep^[i] a₀ ∧ ∃ l ≤ i, 1 < angleStep^[l] a₀) := by
    induction i with
    | zero => exact .inl ⟨rfl, ha₀, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases ih with ⟨hb, h₀, hl⟩ | ⟨hb, l, hli, hl⟩
      · rcases le_or_gt (angleStep^[i] a₀) 1 with h₁ | h₁
        · refine .inl ⟨by rw [clampedAngleStep, hb, min_eq_left h₁], ?_, fun l hl' => ?_⟩
          · exact angleStep_nonneg h₀ (by linarith)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hl' with hl' | rfl
            · exact hl l hl'
            · exact ⟨h₀, h₁⟩
        · refine .inr ⟨?_, i, Nat.le_succ i, h₁⟩
          rw [clampedAngleStep, hb, min_eq_right h₁.le, angleStep]
          norm_num
      · refine .inr ⟨?_, l, hli.trans (Nat.le_succ i), hl⟩
        rw [clampedAngleStep, min_eq_right hb, angleStep]
        norm_num
  rw [curved_eq_ite, clampedSinSq]
  split_ifs with h
  · rcases inv k with ⟨hb, -, -⟩ | ⟨-, l, hlk, hl⟩
    · rw [hb, min_eq_left (h k le_rfl).2]
    · exact absurd (h l hlk).2 (not_le.mpr hl)
  · rcases inv k with ⟨hb, h₀, hl⟩ | ⟨hb, -, -, -⟩
    · have h₁ : 1 < angleStep^[k] a₀ := by
        by_contra h₁
        refine h fun l hl' => ?_
        rcases Nat.lt_or_eq_of_le hl' with hl' | rfl
        · exact hl l hl'
        · exact ⟨h₀, not_lt.mp h₁⟩
      rw [hb, min_eq_right h₁.le]
      norm_num
    · rw [min_eq_right hb]
      norm_num

/-! ## Concavity and monotonicity of the clamped form -/

/-- A concave function that is monotone on a set containing every value of a concave function
composes with it to a concave function. -/
private theorem concaveOn_univ_comp {f g : ℚ → ℚ} {t : Set ℚ} (hg : ConcaveOn ℚ t g)
    (hgm : MonotoneOn g t) (hf : ConcaveOn ℚ univ f) (hft : ∀ x, f x ∈ t) :
    ConcaveOn ℚ univ (g ∘ f) :=
  ⟨convex_univ, fun x _ y _ _ _ ha hb hab =>
    (hg.2 (hft x) (hft y) ha hb hab).trans
      (hgm (hg.1 (hft x) (hft y) ha hb hab) (hft _) (hf.2 trivial trivial ha hb hab))⟩

/-- A downward parabola `y ↦ α · y · (β - y)` with `0 ≤ α` is concave. -/
private theorem concaveOn_parabola (α β : ℚ) (hα : 0 ≤ α) :
    ConcaveOn ℚ univ fun y : ℚ => α * y * (β - y) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab => by
    simp only [smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg hα (mul_nonneg ha hb)) (sq_nonneg (x - y))]⟩

/-- The parabola `y ↦ α · y · (2 - y)` increases up to its vertex at `1`. -/
private theorem monotoneOn_parabola (α : ℚ) (hα : 0 ≤ α) :
    MonotoneOn (fun y : ℚ => α * y * (2 - y)) (Iic 1) := fun x hx y hy hxy => by
  simp only [mem_Iic] at hx hy
  nlinarith [mul_nonneg hα (mul_nonneg (sub_nonneg.mpr hxy) (by linarith : (0 : ℚ) ≤ 2 - x - y))]

/-- Clamping at `1` is concave. -/
private theorem concaveOn_min_one : ConcaveOn ℚ univ fun a : ℚ => min a 1 :=
  (concaveOn_id convex_univ).inf (concaveOn_const 1 convex_univ)

/-- The clamped doubling is concave. -/
theorem concaveOn_clampedAngleStep : ConcaveOn ℚ univ clampedAngleStep :=
  concaveOn_univ_comp (g := fun y => 2 * y * (2 - y)) (f := fun a => min a 1)
    ((concaveOn_parabola 2 2 zero_le_two).subset (subset_univ _) (convex_Iic 1))
    (monotoneOn_parabola 2 zero_le_two) concaveOn_min_one fun _ => mem_Iic.mpr (min_le_right _ _)

/-- The clamped doubling is monotone. -/
theorem monotone_clampedAngleStep : Monotone clampedAngleStep := fun x y hxy =>
  monotoneOn_parabola 2 zero_le_two (mem_Iic.mpr (min_le_right x 1))
    (mem_Iic.mpr (min_le_right y 1)) (min_le_min_right 1 hxy)

/-- The clamped `sin²` is concave. -/
theorem concaveOn_clampedSinSq : ConcaveOn ℚ univ clampedSinSq := by
  have eq : clampedSinSq = (fun y => 1 * y * (2 - y)) ∘ fun a => min a 1 := by
    funext a
    simp [clampedSinSq]
  rw [eq]
  exact concaveOn_univ_comp (g := fun y => 1 * y * (2 - y)) (f := fun a => min a 1)
    ((concaveOn_parabola 1 2 zero_le_one).subset (subset_univ _) (convex_Iic 1))
    (monotoneOn_parabola 1 zero_le_one) concaveOn_min_one fun _ => mem_Iic.mpr (min_le_right _ _)

/-- The clamped `sin²` is monotone. -/
theorem monotone_clampedSinSq : Monotone clampedSinSq := fun x y hxy => by
  simpa only [one_mul, clampedSinSq] using monotoneOn_parabola 1 zero_le_one
    (mem_Iic.mpr (min_le_right x 1)) (mem_Iic.mpr (min_le_right y 1)) (min_le_min_right 1 hxy)

/-- Every iterate of the clamped doubling is concave and monotone. -/
theorem concaveOn_iterate_clampedAngleStep (k : ℕ) :
    ConcaveOn ℚ univ clampedAngleStep^[k] ∧ Monotone clampedAngleStep^[k] := by
  induction k with
  | zero => exact ⟨concaveOn_id convex_univ, monotone_id⟩
  | succ k ih =>
    rw [Function.iterate_succ']
    exact ⟨concaveOn_univ_comp concaveOn_clampedAngleStep (monotone_clampedAngleStep.monotoneOn _)
      ih.1 fun _ => mem_univ _, monotone_clampedAngleStep.comp ih.2⟩

/-- The block versine is linear in the constant. -/
theorem blockVersine_affine (k Q : ℕ) (x y a b : ℚ) :
    blockVersine k Q (a * x + b * y) = a * blockVersine k Q x + b * blockVersine k Q y := by
  unfold blockVersine
  ring

/-- The block versine is monotone in the constant. -/
theorem monotone_blockVersine (k Q : ℕ) : Monotone (blockVersine k Q) := fun x y hxy => by
  unfold blockVersine
  gcongr

/-- The clamped form of `curved` is concave in the constant. -/
theorem concaveOn_curvedClamped (k Q : ℕ) : ConcaveOn ℚ univ (curvedClamped k Q) := by
  have hv : ConcaveOn ℚ univ (blockVersine k Q) :=
    ⟨convex_univ, fun x _ y _ _ _ _ _ _ => by simp only [smul_eq_mul, blockVersine_affine]; rfl⟩
  have hi := concaveOn_iterate_clampedAngleStep k
  exact concaveOn_univ_comp concaveOn_clampedSinSq (monotone_clampedSinSq.monotoneOn _)
    (concaveOn_univ_comp hi.1 (hi.2.monotoneOn _) hv fun _ => mem_univ _) fun _ => mem_univ _

/-- The clamped form of `curved` is monotone in the constant. -/
theorem monotone_curvedClamped (k Q : ℕ) : Monotone (curvedClamped k Q) :=
  monotone_clampedSinSq.comp ((concaveOn_iterate_clampedAngleStep k).2.comp
    (monotone_blockVersine k Q))

/-- `curved` is monotone in the per-rank constant, on nonnegative constants. -/
theorem curved_mono (k Q : ℕ) {c c' : ℚ} (hc : 0 ≤ c) (hcc : c ≤ c') :
    curved k Q c ≤ curved k Q c' := by
  rw [curved_eq_clamped k Q hc, curved_eq_clamped k Q (hc.trans hcc)]
  exact monotone_curvedClamped k Q hcc

/-- **Jensen for `curved`.** On nonnegative constants `curved` agrees with its clamped form, which
is concave: a weighted average of the bounds is at most the bound at the weighted average. -/
theorem curved_jensen (k Q : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) (c : ι → ℚ) (hc : ∀ i, 0 ≤ c i) :
    ∑ i, w i * curved k Q (c i) ≤ (∑ i, w i) * curved k Q ((∑ i, w i * c i) / ∑ i, w i) := by
  have hmean : 0 ≤ (∑ i, w i * c i) / ∑ i, w i :=
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hc i)) hW.le
  have jensen := (concaveOn_curvedClamped k Q).le_map_centerMass (t := Finset.univ) (w := w)
    (p := c) (fun i _ => hw i) hW fun i _ => mem_univ _
  simp only [Finset.centerMass, smul_eq_mul, Function.comp_apply, inv_mul_eq_div] at jensen
  rw [curved_eq_clamped k Q hmean, mul_comm, ← div_le_iff₀ hW]
  refine (le_of_eq ?_).trans jensen
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [curved_eq_clamped k Q (hc i)]

/-! ## Planar curvature -/

/-- The clamped doubling doubles the angle `θ₀ = arccos (1 - a₀)` until it reaches a right angle:
after `i` steps the clamped versine is `1 - cos (min (2^i θ₀) (π/2))`. -/
theorem one_sub_min_iterate_clampedAngleStep {a₀ : ℚ} (ha₀ : 0 ≤ a₀) (i : ℕ) :
    1 - min ((clampedAngleStep^[i] a₀ : ℚ) : ℝ) 1 =
      Real.cos (min (2 ^ i * Real.arccos (1 - a₀)) (Real.pi / 2)) := by
  have hθ : 0 ≤ Real.arccos (1 - a₀) := Real.arccos_nonneg _
  have ha₀' : (0 : ℝ) ≤ a₀ := Rat.cast_nonneg.mpr ha₀
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id, pow_zero, one_mul]
    rcases le_or_gt (a₀ : ℝ) 1 with h | h
    · rw [min_eq_left h, min_eq_left (Real.arccos_le_pi_div_two.mpr (by linarith)),
        Real.cos_arccos (by linarith) (by linarith)]
    · rw [min_eq_right h.le, min_eq_right (Real.pi_div_two_le_arccos.mpr (by linarith)),
        Real.cos_pi_div_two, sub_self]
  | succ i ih =>
    set u := min (2 ^ i * Real.arccos (1 - a₀)) (Real.pi / 2)
    have hu₀ : 0 ≤ u := le_min (by positivity) (by positivity)
    have hu₁ : u ≤ Real.pi / 2 := min_le_right _ _
    have hmin : min (2 ^ (i + 1) * Real.arccos (1 - a₀)) (Real.pi / 2) =
        min (2 * u) (Real.pi / 2) := by
      rcases le_total (2 ^ i * Real.arccos (1 - a₀)) (Real.pi / 2) with h | h
      · rw [show u = 2 ^ i * Real.arccos (1 - a₀) from min_eq_left h, pow_succ, mul_comm _ 2,
          mul_assoc]
      · rw [show u = Real.pi / 2 from min_eq_right h, min_eq_right (by rw [pow_succ]; nlinarith),
          min_eq_right (by linarith [Real.pi_pos])]
    set m := min ((clampedAngleStep^[i] a₀ : ℚ) : ℝ) 1
    have hstep : ((clampedAngleStep (clampedAngleStep^[i] a₀) : ℚ) : ℝ) = 2 * m * (2 - m) := by
      simp only [clampedAngleStep, angleStep, m]
      push_cast
      rfl
    have hcos : 1 - 2 * m * (2 - m) = Real.cos (2 * u) := by
      rw [Real.cos_two_mul, ← ih]
      ring
    rw [Function.iterate_succ_apply', hmin, hstep]
    rcases le_or_gt (2 * u) (Real.pi / 2) with h | h
    · have hpos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h
      rw [min_eq_left h, min_eq_left (by linarith), hcos]
    · have hneg := Real.cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith [Real.pi_pos])
      rw [min_eq_right h.le, min_eq_right (by linarith), Real.cos_pi_div_two, sub_self]

/-- **Planar curvature.** The points `(√P j, √(1 - P j))` lie on the unit circle in the first
quadrant. If each of the `2^k` consecutive blocks has squared chord at most `h² · c / 2^144`, with
`h = ⌈Q/2^k⌉`, and the last point is the reference `P (2^k) = 0`, then the angles add up and
`P 0 ≤ sin² (min (2^k θ₀) (π/2)) = curved k Q c`, where `1 - cos θ₀ = h² · c / 2^145`. -/
theorem curvature_le (k Q : ℕ) (c : ℚ) (hc : 0 ≤ c) (P : ℕ → ℝ)
    (hP : ∀ j, 0 ≤ P j ∧ P j ≤ 1)
    (chord : ∀ j < 2 ^ k, (√(1 - P j) - √(1 - P (j + 1))) ^ 2 + (√(P j) - √(P (j + 1))) ^ 2 ≤
      (((Q + 2 ^ k - 1) / 2 ^ k : ℕ) : ℝ) ^ 2 * c / 2 ^ 144)
    (ref : P (2 ^ k) = 0) : P 0 ≤ curved k Q c := by
  set a₀ := blockVersine k Q c with ha₀_def
  have ha₀ : 0 ≤ a₀ := blockVersine_nonneg k Q hc
  set θ := Real.arccos (1 - (a₀ : ℝ))
  have hθ : 0 ≤ θ := Real.arccos_nonneg _
  set φ : ℕ → ℝ := fun j => Real.arcsin √(P j)
  have sin_φ (j : ℕ) : Real.sin (φ j) = √(P j) := by
    refine Real.sin_arcsin (by linarith [Real.sqrt_nonneg (P j)]) ?_
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (hP j).2
  have cos_φ (j : ℕ) : Real.cos (φ j) = √(1 - P j) := by
    rw [Real.cos_arcsin, Real.sq_sqrt (hP j).1]
  have φ_nonneg (j : ℕ) : 0 ≤ φ j := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  have φ_le (j : ℕ) : φ j ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have step (j : ℕ) (hj : j < 2 ^ k) : φ j - φ (j + 1) ≤ θ := by
    have hcos : 1 - (a₀ : ℝ) ≤ Real.cos (φ j - φ (j + 1)) := by
      have h := chord j hj
      rw [← sin_φ, ← sin_φ, ← cos_φ, ← cos_φ] at h
      have hv : (a₀ : ℝ) = (((Q + 2 ^ k - 1) / 2 ^ k : ℕ) : ℝ) ^ 2 * c / 2 ^ 144 / 2 := by
        rw [ha₀_def, blockVersine]
        push_cast
        ring
      rw [Real.cos_sub]
      nlinarith [Real.sin_sq_add_cos_sq (φ j), Real.sin_sq_add_cos_sq (φ (j + 1))]
    rcases le_or_gt (φ j - φ (j + 1)) 0 with h | h
    · linarith
    · rw [← Real.arccos_cos h.le (by linarith [φ_nonneg (j + 1), φ_le j, Real.pi_pos])]
      exact Real.arccos_le_arccos hcos
  have telescope (m : ℕ) (hm : m ≤ 2 ^ k) : φ 0 ≤ φ m + m * θ := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := step m hm
      have := ih (Nat.le_of_succ_le hm)
      push_cast
      linarith
  have hφ : φ 0 ≤ min (2 ^ k * θ) (Real.pi / 2) := by
    refine le_min ?_ (φ_le 0)
    have h := telescope (2 ^ k) le_rfl
    simp only [φ, ref, Real.sqrt_zero, Real.arcsin_zero, zero_add, Nat.cast_pow,
      Nat.cast_ofNat] at h
    exact h
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [φ_nonneg 0, Real.pi_pos])
    (min_le_right _ _) hφ
  have hsin₀ : 0 ≤ Real.sin (φ 0) := by rw [sin_φ]; exact Real.sqrt_nonneg _
  have key := one_sub_min_iterate_clampedAngleStep ha₀ k
  rw [curved_eq_clamped k Q hc, curvedClamped]
  calc P 0 = Real.sin (φ 0) ^ 2 := by rw [sin_φ, Real.sq_sqrt (hP 0).1]
    _ ≤ Real.sin (min (2 ^ k * θ) (Real.pi / 2)) ^ 2 := pow_le_pow_left₀ hsin₀ hsin 2
    _ = 1 - Real.cos (min (2 ^ k * θ) (Real.pi / 2)) ^ 2 := Real.sin_sq _
    _ = _ := by
      rw [← key]
      simp only [clampedSinSq]
      push_cast
      ring

end leanSphincs.QuantumBound
