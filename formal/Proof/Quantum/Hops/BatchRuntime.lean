/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.ParallelRoutes
public import Proof.Quantum.Generic.HistoryPointBound
public import VCVio.Quantum.Comp.HistoryEventHybrid

/-!
# Parallel structural comparison for a fixed visible history

The left summand of the signature keeps the signing, verification and serial
ports. The right summand adds a single simultaneous tagged query of any width.
Signing updates the classical history, costs no direct points and has the
same response in both executions. A verification call costs one round and point.
-/

@[expose] public section
open Quantum QuantumRuntime Matrix
open scoped ENNReal ComplexOrder Kronecker

namespace leanSphincs.QuantumProof.Batch
open QuantumGame Hybrid Routed Ledger Certificate
open _root_.AllowedTable
noncomputable section
variable [Params] {B L : ℕ}

abbrev Wires (B k : ℕ) := (Fin k → Port B) × (Fin k → Y)

abbrev spec (B : ℕ) : QuantumOracleSpec where
  Port := GamePort ⊕ ℕ
  In := Sum.elim (GamePort.Reg B) (fun k => QReg.of (Wires B k))
  Out := Sum.elim (GamePort.Reg B) (fun k => QReg.of (Wires B k))
  Result := Sum.elim GamePort.Result (fun _ => Unit)

def select : GamePort ⊕ ℕ → Bool := Sum.elim ranked (fun _ => true)
def width : GamePort ⊕ ℕ → ℕ := Sum.elim (fun i => (ranked i).toNat) id

def advance : ∀ i, (spec B).Result i → History → History
  | .inl i, r, h => tick i r h
  | .inr _, _, h => (h.1, h.2 + 1)

abbrev Steps (B : ℕ) (D : QReg) := ∀ (_ : History) i,
  SubInstrument ((spec B).In i × D) ((spec B).Out i × D) ((spec B).Result i)

abbrev Ops (B : ℕ) (D : QReg) := ∀ (_ : History) i, (spec B).Result i →
  Matrix ((spec B).Out i × D) ((spec B).In i × D) ℂ

variable (B) (v : Visible signatureLimit L)
local instance (B L : ℕ) : DecidableEq (Table B L) := Fintype.decidablePiFintype

def readFree (h : History) (k : ℕ) (f : Table B L) (x : Fin k → Port B) (i : Fin k) : Y :=
  narrowRead (routedRead (route v h) f) (x i)

def readReal (h : History) (k : ℕ) (z : Table B L × HiddenTable)
    (x : Fin k → Port B) (i : Fin k) : Y := narrowRead (v.answer z.2 h.1 z.1) (x i)

def refGate (h : History) (k : ℕ) :=
  beside HiddenTable (Parallel.referenceQuery (allowed v) (readFree B v h k))

theorem isometry (h : History) (k : ℕ) :
    (refGate B v h k)ᴴ * refGate B v h k = 1 :=
  beside_isometry (G := HiddenTable) (Parallel.referenceQuery_unitary _ _)

def small : Steps B (Free B L)
  | h, .inl i => source B v h i
  | h, .inr k => SubInstrument.ofIsometry (tableOracle (readFree B v h k))
      (conjTranspose_tableOracle_mul_self _)

def ref : Steps B (Reg B L)
  | h, .inl i => (Routed.reference B v).step h i
  | h, .inr k => SubInstrument.ofIsometry (refGate B v h k) (isometry B v h k)

def real : Steps B (Reg B L)
  | h, .inl i => (planted B v).step h i
  | h, .inr k => SubInstrument.ofIsometry (tableOracle (readReal B v h k))
      (conjTranspose_tableOracle_mul_self _)

def refOp : Ops B (Reg B L)
  | h, .inl i, r => (Routed.reference B v).op h i r
  | h, .inr k, _ => refGate B v h k

def realOp : Ops B (Reg B L)
  | h, .inl i, r => (planted B v).op h i r
  | h, .inr k, _ => tableOracle (readReal B v h k)

theorem sim (h : History) (i : (spec B).Port) (r : (spec B).Result i) :
    (ref B v h i).branch r ∘ₗ (liftTable B v).amplifyLeft ((spec B).In i) =
      (liftTable B v).amplifyLeft ((spec B).Out i) ∘ₗ (small B v h i).branch r := by
  cases i with
  | inl j => exact intertwine B v h j r
  | inr k => exact Parallel.referenceQuery_simulate (allowed v) (readFree B v h k) _

variable {u : ℚ}

def rate (u : ℚ) : ℝ≥0∞ :=
  max (ENNReal.ofReal ((serialCost v u : ℝ) / 2^144)) (ENNReal.ofReal (batchPrice v u))

theorem price (shape : KeyShape) (hg : DensityBound v u)
    (h : History) (i : (spec B).Port)
    (ρ : Matrix ((spec B).In i × Free B L) ((spec B).In i × Free B L) ℂ) (hp : ρ.PosSemidef) :
    krausWeight (spec := spec B) (D := Reg B L)
      (fun j r => refOp B v h j r - realOp B v h j r) i
      ((liftTable B v).amplifyLeft ((spec B).In i) ρ) ≤
        rate v u * (width i * ENNReal.ofReal ρ.trace.re) := by
  cases i with
  | inl j =>
    cases j with
    | sign m =>
      have eq (r : (spec B).Result (.inl (.sign m))) :
          refOp B v h (.inl (.sign m)) r - realOp B v h (.inl (.sign m)) r = 0 := sub_self _
      rw [krausWeight]
      refine le_trans (b := 0) (le_of_eq (tsum_eq_zero_iff.mpr ?_)) bot_le
      intro r
      rw [eq r, MatrixMap.conj_zero]
      change ENNReal.ofReal (0 : Matrix (Unit × Reg B L) (Unit × Reg B L) ℂ).trace.re = 0
      simp
    | direct =>
      simp only [width, Sum.elim_inl, ranked, Bool.toNat_true, Nat.cast_one, one_mul]
      exact
        (step v h (charge v shape hg) .direct ρ hp).trans
          (mul_le_mul_left (le_max_left _ (ENNReal.ofReal (batchPrice v u))) _)
    | ver =>
      simp only [width, Sum.elim_inl, ranked, Bool.toNat_true, Nat.cast_one, one_mul]
      exact
        (step v h (charge v shape hg) .ver ρ hp).trans
          (mul_le_mul_left (le_max_left _ (ENNReal.ofReal (batchPrice v u))) _)
  | inr k =>
    rw [krausWeight]
    erw [unit_sum]
    refine le_trans ?_ (mul_le_mul_left (le_max_right _ (ENNReal.ofReal (batchPrice v u))) _)
    have flip {I : Type} [Fintype I] (M N : Matrix I I ℂ) :
        MatrixMap.conj (M - N) = MatrixMap.conj (N - M) := by
      refine LinearMap.ext fun S => ?_
      rw [← neg_sub N M, MatrixMap.conj_apply, MatrixMap.conj_apply, conjTranspose_neg,
        neg_mul, neg_mul, mul_neg, neg_neg]
    rw [flip]
    refine (ENNReal.ofReal_le_ofReal (narrow_reference_call_price v h shape hg
      (fun x : Fin k → Port B => x) hp)).trans_eq ?_
    erw [ENNReal.ofReal_mul hp.trace_nonneg.1, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ k),
      ENNReal.ofReal_natCast]
    simp only [width, Sum.elim_inr, id_eq]
    ac_rfl

theorem ref_branch (h : History) (i : (spec B).Port) (r : (spec B).Result i) :
    (ref B v h i).branch r = MatrixMap.conj (refOp B v h i r) := by
  cases i with
  | inl j => exact (Routed.reference B v).branch h j r
  | inr => rfl

theorem real_branch (h : History) (i : (spec B).Port) (r : (spec B).Result i) :
    (real B v h i).branch r = MatrixMap.conj (realOp B v h i r) := by
  cases i with
  | inl j => exact (planted B v).branch h j r
  | inr => rfl

theorem same (h : History) (i : (spec B).Port) (r : (spec B).Result i)
    (hi : select i = false) : refOp B v h i r = realOp B v h i r := by
  cases i with
  | inl j => exact common B v h j r hi
  | inr => contradiction

variable {B} {Z : QReg → Type}
  (x : QuantumComp LocalSig.instruments (spec B) Z (QReg.of Unit))
  (accept : History × (Σ A, Z A) → Bool)

def event (s : Steps B (Reg B L)) :=
  QuantumComp.historyEventMass (spec := spec B) (L := LocalSig.instruments)
    (fun _ _ h => h) advance (Reg B L) (fun o _ => (LocalSig.Interp.instruments o).frame _)
    (fun i E e h => (QuantumRuntime.mk _ (init B L) (s h)).queryStep i E e)
    accept x start (joint B L).matrix

/-- Adaptive structural comparison on a good tape with no independence
assumption on intermediate query states. Both budgets include verification. -/
theorem event_le (shape : KeyShape) (hg : DensityBound v u)
    {d Q : ℕ} (hd : x.IsQueryChargeBound (fun i => (select i).toNat) d)
    (hq : x.IsQueryChargeBound width Q) (reject : event x accept (ref B v) = 0) :
    event x accept (real B v) ≤ d * (rate v u * Q) := by
  let σ := initial (allowed v) (available (B := B) v shape hg)
  let ρ := (SubState.basis ()).prod σ
  have he : (liftTable B v).amplifyLeft Unit ρ.matrix = (joint B L).matrix := by
    change (liftTable B v).amplifyLeft Unit ((SubState.basis ()).matrix ⊗ₖ σ.matrix) = _
    rw [MatrixMap.amplifyLeft_kronecker]
    exact congrArg (fun M => (SubState.basis ()).matrix ⊗ₖ M)
      (initial_eq (G := HiddenTable) (allowed v) (available (B := B) v shape hg))
  have gap := rpow_inv_two_historyEventMass_le (spec := spec B) LocalSig.Interp.instruments
    select (fun _ _ h => h) advance (init B L) (ref_branch B v) (real_branch B v) (same B v)
    accept x start (joint B L).posSemidef
  have sum := rankKrausWeight_root_sum_le_of_rounds_points (spec := spec B)
    LocalSig.Interp.instruments (fun _ _ h => h) advance σ (small B v) select
    (init B L) (ref B v) (liftTable B v) (sim B v)
    (fun h i r => refOp B v h i r - realOp B v h i r) (rate v u) width
    (price B v shape hg) hd hq start ρ.posSemidef
  erw [he] at sum
  change event x accept (real B v) ^ (2⁻¹ : ℝ) ≤ event x accept (ref B v) ^ (2⁻¹ : ℝ) + _ at gap
  rw [reject, ENNReal.zero_rpow_of_pos (by norm_num), zero_add] at gap
  refine (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2⁻¹)).mp
    ((gap.trans sum).trans (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  exact mul_le_mul_right (mul_le_mul_right
    (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one)) _) _

/-- The source uses its table as a control on every port, including batches. -/
theorem control (B : ℕ) : ClassicalControl (spec := spec B) (small B v) := by
  intro h i r
  cases i with
  | inl j => exact Routed.control v B h j r
  | inr k =>
    change MatrixMap.conj (tableOracle (readFree B v h k)) ∘ₗ
        (dephase (Free B L)).amplifyLeft (Wires B k) =
      (dephase (Free B L)).amplifyLeft (Wires B k) ∘ₗ
        MatrixMap.conj (tableOracle (readFree B v h k))
    refine conj_comp_amplifyLeft_dephase _ _ Function.injective_id ?_
    intro o a p f haf
    rw [tableOracle_apply, ite_eq_right_iff]
    intro he
    exact (haf (congrArg Prod.snd he)).elim

def sourceMass (σ : SubState (Free B L)) : ℝ≥0∞ :=
  ∑' b, if accept b then
    ENNReal.ofReal (((runWithRuntimeHistory (spec := spec B) LocalSig.Interp.instruments
      (fun _ _ h => h) advance σ (small B v) x start).branch b
        ((SubState.basis ()).matrix ⊗ₖ σ.matrix)).trace.re) else 0

/-- It suffices to establish rejection at each allowed classical table. -/
theorem ref_zero (ha : Available B v)
    (hf : ∀ f : Table B L, (∀ c, f c ∈ allowed v c) →
      sourceMass v x accept (SubState.basis f) = 0) :
    event x accept (ref B v) = 0 := by
  let σ := initial (allowed v) ha
  have hz : sourceMass v x accept σ = 0 := by
    refine (eventMass_eq_sum_basis (spec := spec B) (I := LocalSig.Interp.instruments)
      (localHistory := fun _ _ h => h) (queryHistory := advance) accept (small B v)
      (control v B) σ x start (SubState.basis ()).posSemidef).trans ?_
    refine Finset.sum_eq_zero fun f _ => ?_
    by_cases ok : ∀ c, f c ∈ allowed v c
    · exact mul_eq_zero_of_right _ (hf f ok)
    · have hz : σ.matrix f f = 0 := density_zero _ _ ok _
      rw [hz]
      simp
  let V := liftTable B v
  let run := runWithRuntimeHistory (spec := spec B) LocalSig.Interp.instruments
    (fun _ _ h => h) advance σ (small B v) x start
  let target := runWithRuntimeHistory (spec := spec B) LocalSig.Interp.instruments
    (fun _ _ h => h) advance (init B L) (ref B v) x start
  have he : DSubInstrument.Intertwines (V.amplifyLeft Unit)
      (fun b : History × (Σ u, Z u) => V.amplifyLeft b.2.1) run target := by
    unfold run target
    erw [runWithRuntimeHistory_eq, runWithRuntimeHistory_eq]
    exact QuantumComp.intertwines_runWithHistory (spec := spec B)
      (fun _ _ h => h) advance V
      (fun o _ => DSubInstrument.Intertwines.frame_amplifyLeft (LocalSig.Interp.instruments o) V)
      (fun i E e h => intertwines_queryStep (R₁ := QuantumRuntime.mk (Free B L) σ (small B v h))
        (R₂ := QuantumRuntime.mk (Reg B L) (init B L) (ref B v h)) (V := V)
        (fun r => sim B v h i r) E e) x start
  let ρ := (SubState.basis ()).prod σ
  have hv : V.amplifyLeft Unit ρ.matrix = (joint B L).matrix := by
    rw [SubState.matrix_prod, MatrixMap.amplifyLeft_kronecker,
      show V σ.matrix = (init B L).matrix from initial_eq (G := HiddenTable) (allowed v) ha]
    rfl
  rw [sourceMass, tsum_eq_zero_iff] at hz
  rw [event, QuantumComp.historyEventMass_eq_branchWeight, DSubInstrument.branchWeight_eq_tsum,
    tsum_eq_zero_iff]
  intro b
  specialize hz b
  split
  · rename_i hw
    rw [ite_eq_left hw, ENNReal.ofReal_eq_zero] at hz
    have hp := run.posSemidef_branch_apply b ρ.posSemidef
    obtain ⟨hr,him⟩ := Complex.nonneg_iff.mp hp.trace_nonneg
    have h0 := hp.trace_eq_zero_iff.mp (Complex.ext (le_antisymm hz hr) him.symm)
    have hc := LinearMap.congr_fun (he b) ρ.matrix
    change target.branch b (V.amplifyLeft Unit ρ.matrix) =
      V.amplifyLeft b.2.1 (run.branch b ρ.matrix) at hc
    rw [hv, h0, map_zero] at hc
    erw [← runWithRuntimeHistory_eq (spec := spec B) LocalSig.Interp.instruments
      (fun _ _ h => h) advance (init B L) (ref B v) x start]
    change ENNReal.ofReal (target.branch b (joint B L).matrix).trace.re = 0
    rw [hc]
    simp
  · rfl

theorem event_le_of_fixed (shape : KeyShape) (hg : DensityBound v u)
    {d Q : ℕ} (hd : x.IsQueryChargeBound (fun i => (select i).toNat) d)
    (hq : x.IsQueryChargeBound width Q)
    (hf : ∀ f : Table B L, (∀ c, f c ∈ allowed v c) →
      sourceMass v x accept (SubState.basis f) = 0) :
    event x accept (real B v) ≤ d * (rate v u * Q) :=
  event_le v x accept shape hg hd hq (ref_zero v x accept (available v shape hg) hf)

end
end leanSphincs.QuantumProof.Batch
