/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exchanging one fresh interval of a queried table

A purified random table on `X` is read in its Fourier basis: a joint state is a vector
`v : (X → Y) → E`, where the frequency vector `f : X → Y` lists the frequency of every cell and `E`
carries the rest of the system. A cell of frequency `0` is in the uniform state; the cells of
nonzero frequency are `occupied f`, and `occupancy v` is the mass-weighted number of occupied
cells.

A fresh bank table starts with every cell uniform (`initial`). For a start `r` and an offset set
`L`, `exchange L r` swaps the cells of the translate `r + L` between the table and the bank. The
exchange moves the state only on frequency vectors whose occupied cells meet `r + L`
(`overlap`), so its squared displacement is twice the mass of those frequency vectors
(`swap_cost`). Every occupied cell meets `L.card` translates, so the displacement summed over all
starts is at most `2 · L.card · occupancy v` (`cost_le_occupancy`).

A continuation splits its output into a winning and a losing sector (`Finish`). Cauchy–Schwarz
turns the per-start displacements into a bound on the change of the winning mass summed over
histories and starts (`finish_le_occupancy`); averaged over a uniform start the change is at most
`√(2 · L.card · occupancy / card X)` (`abs_finish_sub_le_sqrt`). The occupancy forms need no bound
on the number of occupied cells; `cost_le`, `release` and `finish_le` are their corollaries under a
uniform support bound `q`.

Two structural facts complete the toolkit: a call that changes one cell raises the number of
occupied cells by at most one (`card_occupied_le_succ`), and a fresh private coordinate that the
continuation does not read may be sampled after the continuation's branch (`deferred`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace IntervalSwap

variable {X Y E : Type*}

/-! ## Occupied cells and hit starts -/

section Hits

variable [Fintype X] [Zero Y] [DecidableEq Y]

/-- The cells at which the frequency vector `f` is nonzero, i.e. the cells that are not in the
uniform state. -/
def occupied (f : X → Y) : Finset X :=
  univ.filter fun i => f i ≠ 0

/-- A cell is occupied exactly when its frequency is nonzero. -/
@[simp]
theorem mem_occupied {f : X → Y} {i : X} : i ∈ occupied f ↔ f i ≠ 0 := by
  simp [occupied]

variable [AddCommGroup X] [DecidableEq X]

/-- The starts `r` whose translate `r + L` meets an occupied cell of `f`. -/
def hits (L : Finset X) (f : X → Y) : Finset X :=
  (occupied f).biUnion fun i => L.image fun j => i - j

/-- A start is hit exactly when some cell of its translate is occupied. -/
theorem mem_hits {L : Finset X} {f : X → Y} {r : X} :
    r ∈ hits L f ↔ ∃ i, i - r ∈ L ∧ f i ≠ 0 := by
  simp only [hits, mem_biUnion, mem_occupied, mem_image]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, by simpa using hj, hi⟩
  · rintro ⟨i, hL, hi⟩
    exact ⟨i, hi, i - r, hL, sub_sub_cancel i r⟩

/-- Each occupied cell is met by at most `L.card` translates. -/
theorem card_hits_le (L : Finset X) (f : X → Y) :
    (hits L f).card ≤ (occupied f).card * L.card := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := occupied f)
    (fun i _ => card_image_le (f := fun j => i - j) (s := L))

end Hits

/-! ## The exchange of one interval -/

section Exchange

variable [AddCommGroup X] [DecidableEq X]

/-- Swaps the cells of the translate `r + L` between the table (first component) and the bank
(second component). The swap is an involution. -/
def exchange (L : Finset X) (r : X) : Equiv.Perm ((X → Y) × (X → Y)) :=
  Function.Involutive.toPerm
    (fun p => (fun i => if i - r ∈ L then p.2 i else p.1 i,
      fun i => if i - r ∈ L then p.1 i else p.2 i))
    fun p => by ext i <;> dsimp only <;> split <;> rfl

/-- The exchange takes the translated cells from the bank and the remaining cells from the table,
and vice versa. -/
theorem exchange_apply (L : Finset X) (r : X) (p : (X → Y) × (X → Y)) :
    exchange L r p = (fun i => if i - r ∈ L then p.2 i else p.1 i,
      fun i => if i - r ∈ L then p.1 i else p.2 i) :=
  rfl

/-- The exchange is its own inverse. -/
@[simp]
theorem exchange_symm (L : Finset X) (r : X) : (exchange L r (Y := Y)).symm = exchange L r :=
  rfl

/-- Exchanging twice restores the joint table. -/
@[simp]
theorem exchange_exchange (L : Finset X) (r : X) (p : (X → Y) × (X → Y)) :
    exchange L r (exchange L r p) = p :=
  (exchange L r).symm_apply_apply p

variable [Fintype X] [Zero Y] [DecidableEq Y]

/-- Against an empty bank, the exchange at a start that hits no occupied cell is the identity. -/
theorem exchange_zero_of_notMem_hits {L : Finset X} {f : X → Y} {r : X} (hr : r ∉ hits L f) :
    exchange L r (f, 0) = (f, 0) := by
  have hz (i : X) (hi : i - r ∈ L) : f i = 0 := by
    by_contra hn
    exact hr (mem_hits.mpr ⟨i, hi, hn⟩)
  ext i <;> simp only [exchange_apply, Pi.zero_apply] <;> split <;> simp_all

/-- Against an empty bank, the exchange at a start that hits an occupied cell leaves a nonzero
frequency in the bank. -/
theorem exchange_zero_snd_ne_zero {L : Finset X} {f : X → Y} {r : X} (hr : r ∈ hits L f) :
    (exchange L r (f, 0)).2 ≠ 0 := by
  obtain ⟨i, hL, hi⟩ := mem_hits.mp hr
  intro he
  have := congrFun he i
  simp only [exchange_apply, hL, ↓reduceIte, Pi.zero_apply] at this
  exact hi this

end Exchange

/-! ## The displacement of one exchange -/

section Displacement

variable [Fintype X] [Zero Y] [DecidableEq Y] [NormedAddCommGroup E]

/-- The joint state of the table and a fresh bank: the table carries `v` and every bank cell is
uniform, i.e. the bank's frequency vector is `0`. -/
def initial (v : (X → Y) → E) (p : (X → Y) × (X → Y)) : E :=
  if p.2 = 0 then v p.1 else 0

variable [DecidableEq X] [Fintype Y]

/-- The mass-weighted number of occupied cells of `v`: `∑_f |occupied f| · ‖v f‖²`. -/
noncomputable def occupancy (v : (X → Y) → E) : ℝ :=
  ∑ f, ((occupied f).card : ℝ) * ‖v f‖ ^ 2

/-- The occupancy is nonnegative. -/
theorem occupancy_nonneg (v : (X → Y) → E) : 0 ≤ occupancy v :=
  sum_nonneg fun _ _ => by positivity

/-- Under a uniform bound `q` on the number of occupied cells in the support of `v`, the occupancy
is at most `q` times the mass. -/
theorem occupancy_le (v : (X → Y) → E) (q : ℕ)
    (support : ∀ f, v f ≠ 0 → (occupied f).card ≤ q) :
    occupancy v ≤ q * ∑ f, ‖v f‖ ^ 2 := by
  rw [occupancy, mul_sum]
  refine sum_le_sum fun f _ => ?_
  by_cases hv : v f = 0
  · simp [hv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast support f hv) (sq_nonneg _)

/-- The joint state has the mass of `v`. -/
theorem sum_norm_initial_sq (v : (X → Y) → E) :
    ∑ p, ‖initial v p‖ ^ 2 = ∑ f, ‖v f‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_eq_single (0 : X → Y)]
  · simp [initial]
  · intro g _ hg
    simp [initial, hg]
  · simp

variable [AddCommGroup X] [InnerProductSpace ℝ E]

omit [Fintype Y] in
/-- The exchange at start `r` is orthogonal to the incoming state on the frequency vectors whose
occupied cells meet `r + L`, and fixes it on all others. -/
theorem overlap (L : Finset X) (r : X) (v : (X → Y) → E) (f : X → Y) :
    ⟪initial v (f, 0), initial v (exchange L r (f, 0))⟫ =
      if r ∈ hits L f then 0 else ‖v f‖ ^ 2 := by
  by_cases hr : r ∈ hits L f
  · simp [initial, hr, exchange_zero_snd_ne_zero hr]
  · simp [initial, hr, exchange_zero_of_notMem_hits hr]

/-- The squared displacement of one exchange is twice the mass of the frequency vectors whose
occupied cells meet `r + L`. -/
theorem swap_cost (L : Finset X) (r : X) (v : (X → Y) → E) :
    ∑ p, ‖initial v p - initial v (exchange L r p)‖ ^ 2 =
      ∑ f, if r ∈ hits L f then 2 * ‖v f‖ ^ 2 else 0 := by
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib]
  rw [Equiv.sum_comp (exchange L r) (fun p => ‖initial v p‖ ^ 2)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_eq_single (0 : X → Y), sum_eq_single (0 : X → Y), overlap]
  · by_cases hr : r ∈ hits L f <;> simp [initial, hr] <;> ring
  all_goals simp_all [initial]

/-- Summed over all starts, the squared displacement is twice the mass weighted by the number of
hit starts. -/
theorem sum_swap_cost (L : Finset X) (v : (X → Y) → E) :
    ∑ r, ∑ p, ‖initial v p - initial v (exchange L r p)‖ ^ 2 =
      2 * ∑ f, ((hits L f).card : ℝ) * ‖v f‖ ^ 2 := by
  simp_rw [swap_cost]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
  ring

/-- Summed over all starts, the squared displacement is at most `2 · L.card` times the
occupancy. -/
theorem cost_le_occupancy (L : Finset X) (v : (X → Y) → E) :
    ∑ r, ∑ p, ‖initial v p - initial v (exchange L r p)‖ ^ 2 ≤
      2 * L.card * occupancy v := by
  rw [sum_swap_cost, mul_assoc, occupancy, mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun f _ => ?_
  have h : ((hits L f).card : ℝ) ≤ L.card * (occupied f).card := by
    rw [mul_comm]
    exact_mod_cast card_hits_le L f
  have := mul_le_mul_of_nonneg_right h (sq_nonneg ‖v f‖)
  linarith only [this]

/-- Summed over all starts, the squared displacement is at most `2 · q · L.card` times the mass
when every frequency vector in the support of `v` has at most `q` occupied cells. -/
theorem cost_le (L : Finset X) (v : (X → Y) → E) (q : ℕ)
    (support : ∀ f, v f ≠ 0 → (occupied f).card ≤ q) :
    ∑ r, ∑ p, ‖initial v p - initial v (exchange L r p)‖ ^ 2 ≤
      2 * (q : ℝ) * L.card * ∑ f, ‖v f‖ ^ 2 := by
  refine (cost_le_occupancy L v).trans ?_
  have := mul_le_mul_of_nonneg_left (occupancy_le v q support)
    (by positivity : (0 : ℝ) ≤ 2 * L.card)
  linarith only [this]

end Displacement

/-! ## The change of a two-outcome probability -/

section Release

variable [AddCommGroup X] [Fintype X] [DecidableEq X] [Zero Y] [Fintype Y] [DecidableEq Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two vectors of the same squared norm `m` in the plane: the change of the squared first
coordinate is controlled by the squared chord. -/
private theorem sq_sub_sq_sq_le (a b c d m : ℝ) (h : a ^ 2 + b ^ 2 = m) (h' : c ^ 2 + d ^ 2 = m) :
    (a ^ 2 - c ^ 2) ^ 2 ≤ m * ((a - c) ^ 2 + (b - d) ^ 2) := by
  have he : 2 * (a ^ 2 - c ^ 2) = (a - c) * (a + c) - (b - d) * (b + d) := by linarith
  have hu : (a + c) ^ 2 + (b + d) ^ 2 ≤ 4 * m := by
    linarith [sq_nonneg (a - c), sq_nonneg (b - d)]
  have hq := mul_le_mul_of_nonneg_left hu (add_nonneg (sq_nonneg (a - c)) (sq_nonneg (b - d)))
  linarith only [hq, congrArg (fun x : ℝ => x ^ 2) he,
    sq_nonneg ((a - c) * (b + d) + (b - d) * (a + c))]

/-- The change of a two-outcome probability across one exchange, summed over histories `h` and
starts `r`, without normalization. At history `h` the table carries `v h`; `(a h r, b h r)` and
`(c h r, d h r)` are the norms of the two outcome sectors without and with the exchange, and the
chord between them is at most the displacement of the exchange. The squared change is at most
`card X` times the total mass times the start-summed displacement bound
`2 · L.card · ∑_h occupancy (v h)`. -/
theorem release_occupancy {H : Type*} [Fintype H] (L : Finset X) (v : H → (X → Y) → E)
    (a b c d : H → X → ℝ)
    (realLaw : ∀ h r, a h r ^ 2 + b h r ^ 2 = ∑ f, ‖v h f‖ ^ 2)
    (swapLaw : ∀ h r, c h r ^ 2 + d h r ^ 2 = ∑ f, ‖v h f‖ ^ 2)
    (contract : ∀ h r, (a h r - c h r) ^ 2 + (b h r - d h r) ^ 2 ≤
      ∑ p, ‖initial (v h) p - initial (v h) (exchange L r p)‖ ^ 2) :
    (∑ h, ∑ r, (a h r ^ 2 - c h r ^ 2)) ^ 2 ≤
      Fintype.card X * (∑ h, ∑ f, ‖v h f‖ ^ 2) *
        (2 * L.card * ∑ h, occupancy (v h)) := by
  let mass (h : H) : ℝ := ∑ f, ‖v h f‖ ^ 2
  let err (z : H × X) : ℝ := ∑ p, ‖initial (v z.1) p - initial (v z.1) (exchange L z.2 p)‖ ^ 2
  have hn (h : H) : 0 ≤ mass h := sum_nonneg fun _ _ => sq_nonneg _
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (H × X))
    (r := fun z => a z.1 z.2 ^ 2 - c z.1 z.2 ^ 2)
    (f := fun z => mass z.1) (g := err) (fun z _ => hn z.1)
    (fun z _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun z _ => (sq_sub_sq_sq_le _ _ _ _ _ (realLaw z.1 z.2) (swapLaw z.1 z.2)).trans
      (mul_le_mul_of_nonneg_left (contract z.1 z.2) (hn z.1)))
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul] at hs
  rw [← mul_sum] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (sum_le_sum fun h _ => cost_le_occupancy L (v h)).trans_eq ?_
  rw [mul_sum]

omit [AddCommGroup X] [InnerProductSpace ℝ E] in
/-- Under total mass at most one and a uniform support bound `q`, the bound of
`release_occupancy` and `finish_le_occupancy` is at most `card X · 2 · q · L.card`. -/
theorem occupancy_bound_le {H : Type*} [Fintype H] (L : Finset X) (q : ℕ)
    (v : H → (X → Y) → E) (support : ∀ h f, v h f ≠ 0 → (occupied f).card ≤ q)
    (ht : ∑ h, ∑ f, ‖v h f‖ ^ 2 ≤ 1) :
    Fintype.card X * (∑ h, ∑ f, ‖v h f‖ ^ 2) * (2 * L.card * ∑ h, occupancy (v h)) ≤
      Fintype.card X * (2 * (q : ℝ) * L.card) := by
  have hO : ∑ h, occupancy (v h) ≤ q := by
    refine (sum_le_sum fun h _ => occupancy_le (v h) q (support h)).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (Nat.cast_nonneg q) ht
  have hL : (0 : ℝ) ≤ 2 * L.card := by positivity
  calc (Fintype.card X : ℝ) * (∑ h, ∑ f, ‖v h f‖ ^ 2) * (2 * L.card * ∑ h, occupancy (v h))
      ≤ Fintype.card X * 1 * (2 * L.card * q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hO hL)
          (mul_nonneg hL (sum_nonneg fun h _ => occupancy_nonneg (v h))) (by positivity)
    _ = Fintype.card X * (2 * (q : ℝ) * L.card) := by ring

/-- `release_occupancy` under a uniform support bound `q` and total mass at most one. Dividing by
the square of the number of starts gives the price `2 · q · L.card / card X` of one release. -/
theorem release {H : Type*} [Fintype H] (L : Finset X) (q : ℕ)
    (v : H → (X → Y) → E)
    (support : ∀ h f, v h f ≠ 0 → (occupied f).card ≤ q)
    (mass : H → ℝ) (hm : ∀ h, mass h = ∑ f, ‖v h f‖ ^ 2)
    (ht : ∑ h, mass h ≤ 1)
    (a b c d : H → X → ℝ)
    (realLaw : ∀ h r, a h r ^ 2 + b h r ^ 2 = mass h)
    (swapLaw : ∀ h r, c h r ^ 2 + d h r ^ 2 = mass h)
    (contract : ∀ h r, (a h r - c h r) ^ 2 + (b h r - d h r) ^ 2 ≤
      ∑ p, ‖initial (v h) p - initial (v h) (exchange L r p)‖ ^ 2) :
    (∑ h, ∑ r, (a h r ^ 2 - c h r ^ 2)) ^ 2 ≤
      Fintype.card X * (2 * (q : ℝ) * L.card) := by
  have hM : ∑ h, ∑ f, ‖v h f‖ ^ 2 ≤ 1 := by simpa only [hm] using ht
  exact (release_occupancy L v a b c d (fun h r => (realLaw h r).trans (hm h))
    (fun h r => (swapLaw h r).trans (hm h)) contract).trans
    (occupancy_bound_le L q v support hM)

end Release

/-! ## Arbitrary continuations -/

/-- A continuation with two orthogonal output sectors. The losing sector also holds aborted paths
and private garbage. Both maps may depend on the measured history and on the sampled start. -/
structure Finish (X Y E F : Type*) [DecidableEq X] [Fintype X] [Fintype Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The winning sector. -/
  win : (((X → Y) × (X → Y)) → E) →ₗ[ℝ] F
  /-- The losing sector. -/
  lose : (((X → Y) × (X → Y)) → E) →ₗ[ℝ] F
  /-- The two sectors together preserve the squared norm. -/
  total : ∀ z, ‖win z‖ ^ 2 + ‖lose z‖ ^ 2 = ∑ p, ‖z p‖ ^ 2

section Continuation

variable [AddCommGroup X] [Fintype X] [DecidableEq X] [Zero Y] [Fintype Y] [DecidableEq Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One exchange followed by an arbitrary continuation, which may revisit the exchanged cells. At
history `h` every start meets the same incoming table state `v h`, and `K h r` is the continuation
at start `r`. The squared change of the winning mass, summed over histories and starts, is at most
`card X` times the total mass times `2 · L.card · ∑_h occupancy (v h)`. -/
theorem finish_le_occupancy {H F : Type*} [Fintype H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Finset X) (v : H → (X → Y) → E) (K : H → X → Finish X Y E F) :
    (∑ h, ∑ r, (‖(K h r).win (initial (v h))‖ ^ 2 -
      ‖(K h r).win (initial (v h) ∘ exchange L r)‖ ^ 2)) ^ 2 ≤
      Fintype.card X * (∑ h, ∑ f, ‖v h f‖ ^ 2) *
        (2 * L.card * ∑ h, occupancy (v h)) := by
  apply release_occupancy L v
    (fun h r => ‖(K h r).win (initial (v h))‖)
    (fun h r => ‖(K h r).lose (initial (v h))‖)
    (fun h r => ‖(K h r).win (initial (v h) ∘ exchange L r)‖)
    (fun h r => ‖(K h r).lose (initial (v h) ∘ exchange L r)‖)
  · exact fun h r => ((K h r).total _).trans (sum_norm_initial_sq (v h))
  · intro h r
    rw [(K h r).total]
    exact (Equiv.sum_comp (exchange L r) (fun p => ‖initial (v h) p‖ ^ 2)).trans
      (sum_norm_initial_sq (v h))
  · intro h r
    have e := (K h r).total (initial (v h) - (initial (v h) ∘ exchange L r))
    rw [map_sub, map_sub] at e
    refine le_trans (add_le_add ?_ ?_) e.le
    all_goals
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) _

/-- `finish_le_occupancy` under a uniform support bound `q` and total mass at most one. -/
theorem finish_le {H F : Type*} [Fintype H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Finset X) (q : ℕ) (v : H → (X → Y) → E)
    (support : ∀ h f, v h f ≠ 0 → (occupied f).card ≤ q)
    (ht : ∑ h, ∑ f, ‖v h f‖ ^ 2 ≤ 1) (K : H → X → Finish X Y E F) :
    (∑ h, ∑ r, (‖(K h r).win (initial (v h))‖ ^ 2 -
      ‖(K h r).win (initial (v h) ∘ exchange L r)‖ ^ 2)) ^ 2 ≤
      Fintype.card X * (2 * (q : ℝ) * L.card) :=
  (finish_le_occupancy L v K).trans (occupancy_bound_le L q v support ht)

/-- The change of the winning probability across one exchange at a uniform start, for incoming
states of total mass at most one, is at most `√(2 · L.card · ∑_h occupancy (v h) / card X)`. -/
theorem abs_finish_sub_le_sqrt {H F : Type*} [Fintype H] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : Finset X) (v : H → (X → Y) → E)
    (ht : ∑ h, ∑ f, ‖v h f‖ ^ 2 ≤ 1) (K : H → X → Finish X Y E F) :
    |(∑ h, ∑ r, (‖(K h r).win (initial (v h))‖ ^ 2 -
      ‖(K h r).win (initial (v h) ∘ exchange L r)‖ ^ 2)) / Fintype.card X| ≤
      Real.sqrt (2 * L.card * (∑ h, occupancy (v h)) / Fintype.card X) := by
  refine Real.abs_le_sqrt ?_
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hO : 0 ≤ 2 * L.card * ∑ h, occupancy (v h) :=
    mul_nonneg (by positivity) (sum_nonneg fun h _ => occupancy_nonneg (v h))
  have h := (finish_le_occupancy L v K).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hX.le ht) hO)
  rw [div_pow, div_le_div_iff₀ (by positivity) hX]
  calc _ ≤ Fintype.card X * (2 * L.card * ∑ h, occupancy (v h)) * Fintype.card X :=
        mul_le_mul_of_nonneg_right (by simpa only [mul_one] using h) hX.le
    _ = _ := by ring

end Continuation

/-! ## Locality of one call and deferred sampling -/

/-- A call made of address blocks, where block `i` maps a frequency vector `g` only to frequency
vectors that agree with `g` off cell `i`, raises the number of occupied cells by at most one. The
sum over blocks allows a coherent superposition of addresses and arbitrary spectators. -/
theorem card_occupied_le_succ [Fintype X] [DecidableEq X] [Zero Y] [Fintype Y] [DecidableEq Y]
    [AddCommGroup E] (q : ℕ) (v : (X → Y) → E)
    (support : ∀ f, v f ≠ 0 → (occupied f).card ≤ q)
    (block : X → (X → Y) → (X → Y) → E → E)
    (zero : ∀ i f g, block i f g 0 = 0)
    (locality : ∀ i f g, block i f g (v g) ≠ 0 → ∀ j, j ≠ i → f j = g j)
    (f : X → Y) (live : ∑ i, ∑ g, block i f g (v g) ≠ 0) :
    (occupied f).card ≤ q + 1 := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero live
  obtain ⟨g, _, hg⟩ := exists_ne_zero_of_sum_ne_zero hi
  have h := support g (by intro hv; rw [hv, zero] at hg; contradiction)
  refine (card_le_card (t := insert i (occupied g)) ?_).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right h 1))
  intro j hj
  by_cases he : j = i
  · exact mem_insert.mpr (.inl he)
  · exact mem_insert.mpr (.inr (mem_occupied.mpr
      ((locality i f g hg j he) ▸ mem_occupied.mp hj)))

/-- Deferred sampling of an unread coordinate. If the value `g t x` does not depend on coordinate
`m` of the private table `t : M → X`, then evaluating at `x = t m` and averaging over uniform `t`
equals averaging over `t` and an independent uniform `x`. -/
theorem deferred {M : Type*} [AddCommGroup X] [Fintype X] [Fintype M] [DecidableEq M] (m : M)
    (g : (M → X) → X → ℝ)
    (unused : ∀ t t' : M → X, (∀ i, i ≠ m → t i = t' i) → ∀ x, g t x = g t' x) :
    (Fintype.card X : ℝ) * ∑ t, g t (t m) = ∑ t, ∑ x, g t x := by
  let shift (x : X) : (M → X) ≃ (M → X) :=
    ⟨fun t i => if i = m then t i + x else t i,
     fun t i => if i = m then t i - x else t i,
     by intro t; ext i; by_cases h : i = m <;> simp [h],
     by intro t; ext i; by_cases h : i = m <;> simp [h]⟩
  have h (x : X) : ∑ t, g t (t m + x) = ∑ t, g t (t m) := by
    refine Eq.trans ?_ (Equiv.sum_comp (shift x) (fun t => g t (t m)))
    refine sum_congr rfl fun t _ => ?_
    have he : shift x t m = t m + x := by simp [shift]
    rw [he]
    exact unused _ _ (fun i hi => by simp [shift, hi]) _
  have h' (t : M → X) : ∑ x, g t (t m + x) = ∑ x, g t x :=
    Equiv.sum_comp (Equiv.addLeft (t m)) (g t)
  have eq := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  rw [sum_comm] at eq
  simp_rw [h'] at eq
  simpa using eq.symm

end IntervalSwap
