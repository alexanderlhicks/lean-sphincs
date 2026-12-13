/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Generic.HistoryChord

/-!
# Block chords of a history hybrid

Two families of lossless history-dependent query instruments, with single Kraus operators `U` and
`W` that agree on unselected ports, run the same lossless program from the same density matrix.
Write `P s` for the probability that the run against `s` reaches a winning leaf; the point
`(√(P s), √(1 - P s))` lies on the unit circle in the first quadrant.

`Quantum.QuantumRuntime.blockChord` bounds the squared distance between the points of the two
runs by the square of the sum, over the selected ranks of the reference run, of the square roots
of the Kraus weights of `U - W`. It groups the shared leaf budget of
`Quantum.QuantumRuntime.historyLeafChord` by the winning predicate (`Quantum.binaryChord`).
`Quantum.QuantumRuntime.blockChord_ofReal_le` is the same bound in `ℝ≥0∞`, with no finiteness
hypothesis on the rank sum.

Losslessness enters because `1 - P s` is the losing probability only when the leaves carry the
whole trace: a lossless program run against lossless instruments is lossless
(`Quantum.QuantumRuntime.lossless_runWithRuntimeHistory`), and spreads exactly the trace of its
input over its leaves (`Quantum.QuantumRuntime.tsum_ofReal_trace_runWithRuntimeHistory`).
-/

@[expose] public section

namespace Quantum.QuantumRuntime

open Matrix
open scoped ENNReal ComplexOrder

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

/-- A lossless program run against lossless history-dependent query instruments is lossless. -/
theorem lossless_runWithRuntimeHistory
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    (hs : ∀ h i, (s h i).Lossless) {x : QuantumComp L spec Z A} (hx : x.Lossless I) (h : H) :
    (runWithRuntimeHistory I localHistory queryHistory σ s x h).Lossless := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure _ y =>
    rw [runWithRuntimeHistory_eq, QuantumComp.runWithHistory_pure_eq]
    exact DSubInstrument.lossless_ret _ _
  | primBind _ o k ih =>
    rw [QuantumComp.lossless_primBind_iff] at hx
    rw [runWithRuntimeHistory_eq, QuantumComp.runWithHistory_primBind]
    refine (hx.1.frame D).bind fun b => ?_
    simpa only [runWithRuntimeHistory_eq] using ih b (hx.2 b) (localHistory o b h)
  | queryBind _ i E e k ih =>
    rw [QuantumComp.lossless_queryBind_iff] at hx
    rw [runWithRuntimeHistory_eq, QuantumComp.runWithHistory_queryBind]
    refine DSubInstrument.Lossless.bind
      ((QuantumRuntime.mk D σ (s h)).lossless_queryStep (hs h i) E e) fun r => ?_
    simpa only [runWithRuntimeHistory_eq] using ih r (hx r) (queryHistory i r h)

/-- A lossless run from a positive semidefinite matrix spreads exactly its trace over the leaves. -/
theorem tsum_ofReal_trace_runWithRuntimeHistory
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    (hs : ∀ h i, (s h i).Lossless) {x : QuantumComp L spec Z A} (hx : x.Lossless I) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    ∑' b, ENNReal.ofReal
        (((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re) =
      ENNReal.ofReal ρ.trace.re := by
  set R := runWithRuntimeHistory I localHistory queryHistory σ s x h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun b => R.trace_re_branch_apply_nonneg b hρ)
    (R.isCPTNIFamily.summable_trace_re_apply hρ), ← R.isCPTNIFamily.re_tsum_trace_apply,
    (lossless_runWithRuntimeHistory I localHistory queryHistory σ hs hx h).tsum_trace_eq]

/-- The squared gap between two finite reals, as the square of the larger truncated difference. -/
private theorem ofReal_sub_toReal_sq {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    ENNReal.ofReal ((p.toReal - q.toReal) ^ 2) = max (p - q) (q - p) ^ 2 := by
  rcases le_total p q with h | h
  · rw [tsub_eq_zero_of_le h, max_eq_right zero_le, ← neg_sub, neg_sq,
      ← ENNReal.toReal_sub_of_le h hq, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.sub_ne_top hq)]
  · rw [tsub_eq_zero_of_le h, max_eq_left zero_le, ← ENNReal.toReal_sub_of_le h hp,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.sub_ne_top hp)]

include hU hW in
/-- **Block chord, in `ℝ≥0∞`.** Two lossless families of query instruments that agree on unselected
ports run a lossless program from a density matrix. With `P s` the probability that the run
against `s` reaches a winning leaf, the planar points `(√P s, √(1 - P s))` of the two runs are at
squared distance at most the square of the sum, over the selected ranks of the reference run, of
the square roots of the Kraus weights of `U - W`. -/
theorem blockChord_ofReal_le
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (lossless₀ : ∀ h i, (s₀ h i).Lossless) (lossless₁ : ∀ h i, (s₁ h i).Lossless)
    (x : QuantumComp L spec Z A) (hx : x.Lossless I) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (win : H × (Σ B, Z B) → Bool) :
    let P := fun (s : ∀ (_ : H) i,
        SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) =>
      (∑' b, if win b then ENNReal.ofReal
        (((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re)
        else 0).toReal
    ENNReal.ofReal ((√(1 - P s₀) - √(1 - P s₁)) ^ 2 + (√(P s₀) - √(P s₁)) ^ 2) ≤
      (∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
        (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ)) ^ 2 := by
  intro P
  have leaf := historyLeafChord I select localHistory queryHistory σ hU hW common x h hρ
  dsimp only at leaf
  obtain ⟨d, hd₀, hd₁, hd⟩ := leaf
  set mass := fun (s : ∀ (_ : H) i,
      SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) b =>
    ENNReal.ofReal
      (((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re)
  have chord := binaryChord win (mass s₀) (mass s₁) d hd₀ hd₁
  dsimp only at chord
  have total (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
      (hs : ∀ h i, (s h i).Lossless) :
      bitMass win (mass s) false + bitMass win (mass s) true = 1 := by
    rw [bitMass, bitMass, ← tsum_add]
    refine (tsum_congr fun b => ?_).trans
      ((tsum_ofReal_trace_runWithRuntimeHistory I localHistory queryHistory σ hs hx h hρ).trans ?_)
    · cases win b <;> simp [mass]
    · simp [hρ1]
  have finite (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
      (hs : ∀ h i, (s h i).Lossless) (flag : Bool) : bitMass win (mass s) flag ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ((total s hs).symm ▸ ?_)
    cases flag
    · exact le_self_add
    · exact le_add_self
  have win_eq (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) :
      P s = (bitMass win (mass s) true).toReal := rfl
  have lose_eq (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
      (hs : ∀ h i, (s h i).Lossless) : 1 - P s = (bitMass win (mass s) false).toReal := by
    rw [win_eq, ← ENNReal.toReal_one, ← total s hs,
      ENNReal.toReal_add (finite s hs false) (finite s hs true), add_sub_cancel_right]
  have sqrt_eq (t : ℝ≥0∞) : √t.toReal = (t ^ (2⁻¹ : ℝ)).toReal := by
    rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, one_div]
  have root_ne_top (s : ∀ (_ : H) i,
      SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
      (hs : ∀ h i, (s h i).Lossless) (flag : Bool) :
      bitMass win (mass s) flag ^ (2⁻¹ : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (finite s hs flag)
  rw [lose_eq s₀ lossless₀, lose_eq s₁ lossless₁, win_eq, win_eq, sqrt_eq, sqrt_eq, sqrt_eq,
    sqrt_eq, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ofReal_sub_toReal_sq (root_ne_top s₀ lossless₀ false) (root_ne_top s₁ lossless₁ false),
    ofReal_sub_toReal_sq (root_ne_top s₀ lossless₀ true) (root_ne_top s₁ lossless₁ true)]
  refine chord.trans ?_
  calc ∑' b, d b = ((∑' b, d b) ^ (2⁻¹ : ℝ)) ^ 2 := by
        rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, rpow_inv_two_rpow_two]
    _ ≤ _ := pow_le_pow_left' hd 2

include hU hW in
/-- **Block chord.** The real form of `blockChord_ofReal_le`, for a finite rank sum: the squared
distance between the planar points `(√P s, √(1 - P s))` of the two runs is at most the square of
the sum, over the selected ranks of the reference run, of the square roots of the Kraus weights
of `U - W`. -/
theorem blockChord
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (lossless₀ : ∀ h i, (s₀ h i).Lossless) (lossless₁ : ∀ h i, (s₁ h i).Lossless)
    (x : QuantumComp L spec Z A) (hx : x.Lossless I) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (win : H × (Σ B, Z B) → Bool)
    (hfin : ∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
      (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ) ≠ ⊤) :
    let P := fun (s : ∀ (_ : H) i,
        SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) =>
      (∑' b, if win b then ENNReal.ofReal
        (((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re)
        else 0).toReal
    (√(1 - P s₀) - √(1 - P s₁)) ^ 2 + (√(P s₀) - √(P s₁)) ^ 2 ≤
      (∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
        (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ)).toReal ^ 2 := by
  intro P
  have bound := blockChord_ofReal_le I select localHistory queryHistory σ hU hW common lossless₀
    lossless₁ x hx h hρ hρ1 win
  rw [← ENNReal.toReal_pow, ← ENNReal.ofReal_le_iff_le_toReal (ENNReal.pow_ne_top hfin)]
  exact bound

end Quantum.QuantumRuntime
