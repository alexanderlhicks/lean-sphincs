/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Charge
public import Proof.Quantum.Generic.Intertwine

/-!
# Localizing hybrid disagreement to an interval of query ranks

The rank prefix counts direct and verification calls. Its arrival history
records that same count. For thresholds u and v the difference of the
Kraus operators therefore contributes exactly the reference weight on
[u,v) and zero elsewhere.
-/

@[expose] public section
open Quantum QuantumRuntime QuantumComp
open scoped ENNReal
namespace leanSphincs.QuantumProof.Hybrid

variable [Params] {B : ℕ} {D A : QReg} {Z : QReg → Type}

abbrev History := SlotHistory × ℕ

def tick (i : GamePort) (r : i.Result) (h : History) : History :=
  (recordReply i r h.1,h.2 + (ranked i).toNat)

abbrev Step (B : ℕ) (D : QReg) := ∀ (_ : History) i,
  SubInstrument ((gameSpec B).In i × D) ((gameSpec B).Out i × D) ((gameSpec B).Result i)

abbrev Op (B : ℕ) (D : QReg) := ∀ (_ : History) i, (gameSpec B).Result i →
  Matrix ((gameSpec B).Out i × D) ((gameSpec B).In i × D) ℂ

structure Oracle (B : ℕ) (D : QReg) where
  step : Step B D
  op : Op B D
  branch : ∀ h i r, (step h i).branch r = MatrixMap.conj (op h i r)
  lossless : ∀ h i, (step h i).Lossless

variable (σ : SubState D) (s : Step B D)

noncomputable def arrival (x : QuantumComp LocalSig.instruments (gameSpec B) Z A)
    (h : History) (n : ℕ) :=
  rankPrefix (spec := gameSpec B) D ranked (fun _ _ h => h) tick
    (fun o _ => (LocalSig.Interp.instruments o).frame D)
    (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h n

theorem rank (x : QuantumComp LocalSig.instruments (gameSpec B) Z A)
    (h : History) (n : ℕ) (a : QueryArrival (gameSpec B) History)
    (ha : a.history.2 ≠ h.2 + n) : (arrival σ s x h n).branch a = 0 := by
  unfold arrival
  induction x using QuantumComp.inductionOn generalizing h n with
  | pure => rw [rankPrefix_pure, DSubInstrument.branch_fail]; rfl
  | primBind A o k ih =>
    rw [rankPrefix_primBind]
    refine LinearMap.ext fun ρ => ?_
    rw [DSubInstrument.branch_bind_apply]
    simp only [fun b => ih b h n ha, LinearMap.zero_apply, tsum_zero]
  | queryBind A i E e k ih =>
    rw [rankPrefix_queryBind]
    split
    · rename_i hhit
      have hn := (Bool.and_eq_true _ _).mp hhit |>.2
      have hn' : n = 0 := by simpa using hn
      subst n
      apply DSubInstrument.branch_ret_of_ne
      intro he
      exact ha (congrArg (fun z => z.history.2) he)
    · rename_i hm
      refine LinearMap.ext fun ρ => ?_
      rw [DSubInstrument.branch_bind_apply]
      have ht (r : (gameSpec B).Result i) :
          a.history.2 ≠ (tick i r h).2 + (n - (ranked i).toNat) := by
        change a.history.2 ≠ h.2 + (ranked i).toNat + (n - (ranked i).toNat)
        cases hi : ranked i <;> simp [hi] at hm ⊢ <;> omega
      simp only [fun r => ih r _ _ (ht r), LinearMap.zero_apply, tsum_zero]

noncomputable def weight (F : Op B D) (x : QuantumComp LocalSig.instruments (gameSpec B) Z A)
    (h : History) (ρ : Matrix (A × D) (A × D) ℂ) (n : ℕ) : ℝ≥0∞ :=
  rankKrausWeight (spec := gameSpec B) LocalSig.Interp.instruments ranked (fun _ _ h => h)
    tick σ (s₀ := s) F x h ρ n

theorem localize (F G : Op B D) (x : QuantumComp LocalSig.instruments (gameSpec B) Z A)
    (h : History) (ρ : Matrix (A × D) (A × D) ℂ) (n : ℕ)
    (he : ∀ a : History, a.2 = h.2 + n → F a = G a) :
    weight σ s F x h ρ n = weight σ s G x h ρ n := by
  rw [weight, weight, rankKrausWeight_eq, rankKrausWeight_eq,
    DSubInstrument.branchWeight_eq_tsum, DSubInstrument.branchWeight_eq_tsum]
  refine tsum_congr fun a => ?_
  change arrivalKrausWeight (spec := gameSpec B) F a ((arrival σ s x h n).branch a ρ) =
    arrivalKrausWeight (spec := gameSpec B) G a ((arrival σ s x h n).branch a ρ)
  rw [arrivalKrausWeight_eq, arrivalKrausWeight_eq]
  by_cases ha : a.history.2 = h.2 + n
  · rw [he _ ha]
  rw [rank σ s x h n a ha]
  simp [krausWeight]

theorem zero (x : QuantumComp LocalSig.instruments (gameSpec B) Z A)
    (h : History) (ρ : Matrix (A × D) (A × D) ℂ) (n : ℕ) :
    weight σ s (fun _ _ _ => 0) x h ρ n = 0 := by
  rw [weight, rankKrausWeight_eq, DSubInstrument.branchWeight_eq_tsum]
  simp [arrivalKrausWeight_eq, krausWeight]

variable (ref real : Oracle B D)

def threshold (k : ℕ) : Oracle B D where
  step h := if h.2 < k then ref.step h else real.step h
  op h := if h.2 < k then ref.op h else real.op h
  branch h i r := by split <;> [exact ref.branch _ _ _; exact real.branch _ _ _]
  lossless h i := by split <;> [exact ref.lossless _ _; exact real.lossless _ _]

def diff (a b : Oracle B D) : Op B D := fun h i r => a.op h i r - b.op h i r

abbrev start : History := (⟨[]⟩,0)

theorem interval (u v : ℕ) (hu : u ≤ v)
    (x : QuantumComp LocalSig.instruments (gameSpec B) Z A)
    (ρ : Matrix (A × D) (A × D) ℂ) (n : ℕ) :
    weight σ (threshold ref real v).step (diff (threshold ref real v) (threshold ref real u))
        x start ρ n =
      if n ∈ Finset.Ico u v then weight σ ref.step (diff ref real) x start ρ n else 0 := by
  let F := diff (threshold ref real v) (threshold ref real u)
  have he : weight σ (threshold ref real v).step F x start ρ n =
      weight σ ref.step F x start ρ n := by
    refine rankKrausWeight_congr_of_live (spec := gameSpec B)
      LocalSig.Interp.instruments ranked (fun _ _ h => h) tick σ σ
      (s₀ := (threshold ref real v).step) (s₀' := ref.step)
      (fun h => h.2 < v) (fun _ _ _ h => h) ?_ ?_ F ?_ x start ρ n
    · intro i r h hh
      exact lt_of_le_of_lt (Nat.le_add_right _ _) hh
    · intro h i r hh
      have hlt : h.2 < v := lt_of_le_of_lt (Nat.le_add_right _ _) hh
      simp [threshold,hlt]
    · intro h hh i r
      have hn : ¬h.2 < u := by omega
      simp [F, diff, threshold, hh, hn]
  rw [he]
  split
  · rename_i hin
    rw [Finset.mem_Ico] at hin
    apply localize
    intro a ha
    have hn : a.2 = n := by simpa [start] using ha
    funext i r
    simp [F, diff, threshold, hn, hin.2, not_lt.mpr hin.1]
  rename_i hout
  rw [Finset.mem_Ico] at hout
  refine (localize σ ref.step F (fun _ _ _ => 0) x start ρ n ?_).trans (zero ..)
  intro a ha
  have hn : a.2 = n := by simpa [start] using ha
  by_cases hv : n < v
  · have hl : n < u := by omega
    funext i r
    simp [F, diff, threshold, hn, hv, hl]
  have hl : ¬ n < u := by omega
  funext i r
  simp [F, diff, threshold, hn, hv, hl]

end leanSphincs.QuantumProof.Hybrid
