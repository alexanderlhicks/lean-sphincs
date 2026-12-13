/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Interval
public import Proof.Quantum.Curved

/-!
# Curvature for a bounded compiled execution

Every hybrid runs the same lossless program. It uses the reference oracle
for a prefix of the ranked calls, leaving unranked calls unchanged. A
uniform bound on each reference rank and zero terminal mass suffice.
-/

@[expose] public section
open Quantum QuantumRuntime QuantumComp
open scoped ENNReal ComplexOrder
namespace leanSphincs.QuantumProof.Hybrid
open QuantumBound
variable [Params] {B : ℕ} {D A : QReg} {Z : QReg → Type}
variable (σ : SubState D) (ref real : Oracle B D)

def Common : Prop := ∀ h i r, ranked i = false → ref.op h i r = real.op h i r

theorem same (hc : Common ref real) (h : History) (i : GamePort) (hi : ranked i = false) :
    ref.step h i = real.step h i := by
  apply DSubInstrument.ext
  funext r
  rw [ref.branch, real.branch, hc h i r hi]

theorem endpoint (hc : Common ref real) (v : ℕ)
    (x : QuantumComp LocalSig.instruments (gameSpec B) Z A)
    (h : History) {n : ℕ} (hx : x.IsQueryChargeBound charge n) (hv : h.2 + n ≤ v) :
    runWithRuntimeHistory (spec := gameSpec B) LocalSig.Interp.instruments
      (fun _ _ h => h) tick σ (threshold ref real v).step x h =
    runWithRuntimeHistory (spec := gameSpec B) LocalSig.Interp.instruments
      (fun _ _ h => h) tick σ ref.step x h := by
  simp only [runWithRuntimeHistory_eq]
  induction x using QuantumComp.inductionOn generalizing h n with
  | pure => rw [runWithHistory_pure_eq, runWithHistory_pure_eq]
  | primBind _ o k ih =>
    rw [isQueryChargeBound_primBind_iff] at hx
    rw [runWithHistory_primBind, runWithHistory_primBind]
    exact congrArg _ (funext fun b => ih b h (hx b) hv)
  | queryBind _ i E e k ih =>
    rw [isQueryChargeBound_queryBind_iff] at hx
    rw [runWithHistory_queryBind, runWithHistory_queryBind]
    have he : (threshold ref real v).step h i = ref.step h i := by
      by_cases hl : h.2 < v
      · simp [threshold,hl]
      have hi : ranked i = false := by
        have hn := hx.1
        unfold charge at hn
        split at hn
        · omega
        · simpa using ‹¬ranked i = true›
      simp [threshold,hl,same ref real hc h i hi]
    have hs : (QuantumRuntime.mk D σ ((threshold ref real v).step h)).queryStep i E e =
        (QuantumRuntime.mk D σ (ref.step h)).queryStep i E e := by
      simp only [QuantumRuntime.queryStep,he]
    rw [hs]
    refine congrArg _ (funext fun r => ih r _ (hx.2 r) ?_)
    change h.2 + (ranked i).toNat + (n - charge i) ≤ v
    have hr := hx.1
    cases hi : ranked i <;> simp [charge,hi] at hr ⊢ <;> omega

noncomputable def event (o : Oracle B D) (x : QuantumComp LocalSig.instruments (gameSpec B) Z A)
    (ρ : Matrix (A × D) (A × D) ℂ) (win : History × (Σ W, Z W) → Bool) : ℝ≥0∞ :=
  ∑' b, if win b then ENNReal.ofReal (((runWithRuntimeHistory (spec := gameSpec B)
    LocalSig.Interp.instruments (fun _ _ h => h) tick σ o.step x start).branch b ρ).trace.re)
    else 0

variable (x : QuantumComp LocalSig.instruments (gameSpec B) Z A)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (win : History × (Σ W, Z W) → Bool)

include hρ ht in
theorem probability (hx : x.Lossless LocalSig.Interp.instruments) : event σ ref x ρ win ≤ 1 := by
  have h := tsum_ofReal_trace_runWithRuntimeHistory (spec := gameSpec B)
    LocalSig.Interp.instruments (fun _ _ h => h) tick σ ref.lossless hx start hρ
  rw [ht, Complex.one_re, ENNReal.ofReal_one] at h
  refine le_trans ?_ h.le
  exact tsum_le_tsum fun b => by split <;> simp

omit [Params] in
theorem sum_sq (u v : ℕ) (f : ℕ → ℝ≥0∞) (δ : ℝ)
    (h : ∀ n, f n ≤ ENNReal.ofReal δ) :
    (∑' n, (if n ∈ Finset.Ico u v then f n else 0) ^ (2⁻¹ : ℝ)) ^ 2 ≤
      ENNReal.ofReal (((v-u : ℕ) : ℝ) ^ 2 * δ) := by
  have hp : 0 < (2⁻¹ : ℝ) := by norm_num
  rw [tsum_eq_sum (s := Finset.Ico u v) (fun n hn => by
    simp [hn, ENNReal.zero_rpow_of_pos hp])]
  refine le_trans (pow_le_pow_left' (Finset.sum_le_sum (g := fun _ =>
    ENNReal.ofReal δ ^ (2⁻¹ : ℝ)) fun n hn => ENNReal.rpow_le_rpow
      (by rw [ite_eq_left hn]; exact h n) hp.le) 2) ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_pow,
    ← ENNReal.rpow_natCast (ENNReal.ofReal δ ^ (2⁻¹ : ℝ)), ← ENNReal.rpow_mul,
    Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]

include hρ ht in
theorem chord (hc : Common ref real) (hx : x.Lossless LocalSig.Interp.instruments)
    (u v : ℕ) (hu : u ≤ v) (δ : ℝ) (hδ : 0 ≤ δ)
    (hw : ∀ n, weight σ ref.step (diff ref real) x start ρ n ≤ ENNReal.ofReal δ) :
    let p := fun j => (event σ (threshold ref real j) x ρ win).toReal
    (Real.sqrt (1 - p v) - Real.sqrt (1 - p u)) ^ 2 +
      (Real.sqrt (p v) - Real.sqrt (p u)) ^ 2 ≤ ((v-u : ℕ) : ℝ) ^ 2 * δ := by
  have hm : Common (threshold ref real v) (threshold ref real u) := by
    intro h i r hi
    simp only [threshold]
    split_ifs <;> first | rfl | exact hc _ _ _ hi | exact (hc _ _ _ hi).symm
  have H := blockChord_ofReal_le (spec := gameSpec B)
    LocalSig.Interp.instruments ranked (fun _ _ h => h) tick σ
    (threshold ref real v).branch (threshold ref real u).branch hm
    (threshold ref real v).lossless (threshold ref real u).lossless x hx start hρ ht win
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hδ)).mp (H.trans ?_)
  have hs := sum_sq u v _ δ hw
  simp_rw [← interval σ ref real u v hu] at hs
  exact hs

omit [Params] in
theorem covers (q k : ℕ) : q ≤ 2 ^ k * ((q + 2 ^ k - 1) / 2 ^ k) := by
  have hp : 0 < 2 ^ k := by positivity
  have := Nat.div_add_mod (q + 2 ^ k - 1) (2 ^ k)
  have := Nat.mod_lt (q + 2 ^ k - 1) hp
  omega

include hρ ht in
theorem bound (hc : Common ref real) (hx : x.Lossless LocalSig.Interp.instruments)
    (q k : ℕ) (cap : x.IsQueryChargeBound charge q) (c : ℚ) (hn : 0 ≤ c)
    (hw : ∀ n, weight σ ref.step (diff ref real) x start ρ n ≤
      ENNReal.ofReal ((c : ℝ) / 2 ^ 144))
    (hr : event σ ref x ρ win = 0) :
    event σ real x ρ win ≤ ENNReal.ofReal (curved k q c) := by
  let width := (q + 2 ^ k - 1) / 2 ^ k
  let p (j : ℕ) := (event σ (threshold ref real (j * width)) x ρ win).toReal
  have hp (j : ℕ) : 0 ≤ p j ∧ p j ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (by rw [ENNReal.ofReal_one]; exact probability σ _ x hρ ht win hx)⟩
  have he : (threshold ref real 0).step = real.step := by
    funext h
    simp [threshold]
  have hz : p 0 = (event σ real x ρ win).toReal := by simp only [p,zero_mul,event,he]
  have hf : p (2 ^ k) = 0 := by
    have hv : start.2 + q ≤ 2 ^ k * width := by
      rw [show start.2 = 0 from rfl, zero_add]
      exact covers q k
    have e : event σ (threshold ref real (2 ^ k * width)) x ρ win = event σ ref x ρ win := by
      unfold event
      rw [endpoint σ ref real hc _ x start cap hv]
    simp only [p, e, hr, ENNReal.toReal_zero]
  have hd (j : ℕ) (_hj : j < 2 ^ k) :
      (Real.sqrt (1 - p j) - Real.sqrt (1 - p (j+1))) ^ 2 +
        (Real.sqrt (p j) - Real.sqrt (p (j+1))) ^ 2 ≤ (width : ℝ) ^ 2 * c / 2 ^ 144 := by
    have hj : j * width ≤ (j+1) * width := by rw [Nat.add_mul j 1 width, one_mul]; exact Nat.le_add_right _ _
    have h := chord σ ref real x hρ ht win hc hx _ _ hj _ (by positivity) hw
    have hw' : (j+1) * width - j * width = width := by rw [Nat.add_mul j 1 width, one_mul, Nat.add_sub_cancel_left]
    rw [hw', ← mul_div_assoc] at h
    rw [← neg_sub (Real.sqrt (1 - p (j+1))), neg_sq, ← neg_sub (Real.sqrt (p (j+1))), neg_sq]
    exact h
  have h := curvature_le k q c hn p hp hd hf
  rw [hz] at h
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (probability σ real x hρ ht win hx))).symm.le.trans (ENNReal.ofReal_le_ofReal h)

end leanSphincs.QuantumProof.Hybrid
