/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import Proof.Quantum.Bytes.Batch
public import Proof.Quantum.Hops.BatchReference
public import Proof.Quantum.Hops.Prices

/-! # Parallel XOR calls on the visible and hidden tables of leanSPHINCS -/

@[expose] public section
open Quantum Matrix
open scoped ComplexOrder
namespace leanSphincs.ByteQrom
open QuantumGame QuantumProof
variable [Params] {B k : ℕ} {E F : Type}

/-- Group all addresses with the untouched spectator and group the XOR answers separately. -/
def batchRegisters (l : Layout B E F k) :
    Workspace B E ≃ ((Fin k → Port B) × F) × (Fin k → Routed.Y) :=
  l.trans {
    toFun := fun z => ((fun i => (z.1 i).1, z.2), fun i => (z.1 i).2)
    invFun := fun z => (fun i => (z.1.1 i, z.2 i), z.1.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- In these coordinates the game's batch is precisely an additive table query on answer tuples. -/
theorem batchRegisters_apply_batchPerm (l : Layout B E F k) (H : Port B → ShakeOutput)
    (z : Workspace B E) :
    batchRegisters l (batchPerm l H z) =
      oracleEquiv (Y := Fin k → Routed.Y) (fun x : (Fin k → Port B) × F => fun i : Fin k => (H (x.1 i) : Routed.Y))
        (batchRegisters l z) := by
  apply Prod.ext
  · simp [batchRegisters, batchPerm, oracleEquiv, queryPerm]
  · funext i
    change (((l (l.symm _)).1 i).2 : Routed.Y) = _
    rw [l.apply_symm_apply]
    rfl

end leanSphincs.ByteQrom

namespace leanSphincs.QuantumProof.Routed
open QuantumGame Hybrid Certificate Ledger
open _root_.AllowedTable _root_.AllowedTable.Parallel
noncomputable section
variable [Params] {B L k : ℕ} (v : Visible signatureLimit L)

/-- Multiplier converting a forbidden fraction into eight times the overlap deficit. -/
def overlapFactor (b : ℝ) : ℝ := 8 / (1 + Real.sqrt (1 - b))

theorem overlapFactor_nonneg (b : ℝ) : 0 ≤ overlapFactor b := by unfold overlapFactor; positivity

variable {u : ℚ}

/-- Per-lane price on a fixed disclosure tape, in squared-distance units. -/
def batchPrice (u : ℚ) : ℝ := max (4 + overlapFactor u) (overlapFactor u * coverage v.tape) / 2 ^ 144

private theorem row_price (r : Row) :
    4 * incidenceCap r + overlapFactor u * fraction v r ≤ batchPrice v u := by
  cases r with
  | digest =>
    simpa [batchPrice, incidenceCap, fraction, mul_div_assoc] using
      (div_le_div_of_nonneg_right (le_max_right (4 + overlapFactor u)
        (overlapFactor u * (coverage v.tape : ℝ))) (by positivity : (0 : ℝ) ≤ 2^144))
  | _ =>
    change 4 * (1 / 2 ^ 144) + overlapFactor u * (1 / 2 ^ 144) ≤ _
    rw [← add_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

private theorem cell_loss (shape : KeyShape) (hg : DensityBound v u)
    (h : History) (x : AnalysisDom B) (c : Cell B L) (hc : route v h x = .inl c) :
    8 * (1 - overlap (allowed v c)) ≤ overlapFactor u * fraction v (v.row x) := by
  let p := fraction v (v.row x)
  have hn : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hp : p ≤ (u : ℝ) := fraction_le v hg _
  have hcard := forbidden_bound v shape x
  rw [← route_cell v h x c hc] at hcard
  have hav : 1 - p ≤ ((allowed v c).card : ℝ) / Fintype.card Y := by
    rw [le_div_iff₀ hn]
    change (1 - p) * Fintype.card ShakeOutput ≤ (((forbiddenCell v c)ᶜ.card : ℕ) : ℝ)
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
    change (1 - fraction v (v.row x)) * Fintype.card ShakeOutput ≤ _
    linarith
  have hle : Real.sqrt (1 - (u : ℝ)) ≤ overlap (allowed v c) :=
    Real.sqrt_le_sqrt ((sub_le_sub_left hp 1).trans hav)
  have hs := Real.sq_sqrt (show 0 ≤ ((allowed v c).card : ℝ) / Fintype.card Y by positivity)
  have hl := (overlap_mem (allowed v c)).2
  have prod := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hle)
  change 8 * (1 - overlap (allowed v c)) ≤ (8 / (1 + Real.sqrt (1-(u : ℝ)))) * p
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  change (overlap (allowed v c)) ^ 2 = _ at hs
  nlinarith only [prod, hav, hs]

variable {X : Type} [Fintype X] [DecidableEq X]
variable (h : History) (addr : X → Fin k → AnalysisDom B)

/-- Squared trace cost of a planted simultaneous XOR batch on the reference input with a
uniform hidden register. A superposition of address tuples may include a spectator in its index. -/
theorem batch_trace_price (shape : KeyShape) (hg : DensityBound v u)
    (decode : X → Fin k → Y → Y)
    {ρ : Matrix ((X × (Fin k → Y)) × Table B L) ((X × (Fin k → Y)) × Table B L) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference (W := Fin k → Y) (allowed v)
      (fun f x i => decode x i (answers (fun x i => route v h (addr x i)) f x i))
      (fun g f x i => decode x i (v.answer g h.1 f (addr x i)))) *
      tensorColumn (_root_.AllowedTable.uniformState HiddenTable).ofLp) ρ).trace.re ≤
      ρ.trace.re * (k * batchPrice v u) := by
  apply lanes_trace_le_of_localRead (allowed v) (fun x i => route v h (addr x i)) (available v shape hg)
    _ (fun x f g hfg => funext fun i => congrArg (decode x i)
      (congrFun (answers_local (fun x i => route v h (addr x i)) x f g hfg) i))
    (fun g f x i => decode x i (v.answer g h.1 f (addr x i))) (fun g x i => hit v g (addr x i))
    _ _ _ hρ
  · intro g x i he f
    rw [← override v h g f, overrideRead, ite_eq_right (by simp [he])]
    rfl
  · intro x i
    let t := addr x i
    have hi := incidence_bound v t
    apply le_trans _ (row_price v (u := u) (v.row t))
    apply add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num))
    unfold laneLoss
    change 8 * Sum.elim _ _ (route v h t) ≤ _
    cases hc : route v h t with
    | inl c => exact cell_loss v shape hg h t c hc
    | inr y => simpa using mul_nonneg (overlapFactor_nonneg u) (fraction_nonneg v (v.row t))

set_option maxHeartbeats 1200000 in
/-- At a byte-game port, Keccak returns its low 256 bits and SHAKE returns the whole word.
Both tables are read through the same lane interface, at the price of the original row. -/
theorem narrow_batch_trace_price (shape : KeyShape) (hg : DensityBound v u)
    (ports : X → Fin k → Port B)
    {ρ : Matrix ((X × (Fin k → Y)) × Table B L) ((X × (Fin k → Y)) × Table B L) ℂ}
    (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference (W := Fin k → Y) (allowed v)
      (fun f x i => (narrowRead (B := B) (routedRead (route (B := B) v h) f)
        (ports x i) : Y))
      (fun g f x i => (narrowRead (B := B) (v.answer g h.1 f) (ports x i) : Y))) *
      tensorColumn (_root_.AllowedTable.uniformState HiddenTable).ofLp) ρ).trace.re ≤
      ρ.trace.re * (k * batchPrice v u) := by
  let decode (x : X) (i : Fin k) (y : Y) : Y :=
    match (ports x i).1 with
    | .keccak => pad (lowAnswer y)
    | .shake => y
  have hn (T : AnalysisDom B → ShakeOutput) (x : X) (i : Fin k) :
      (narrowRead T (ports x i) : Y) = decode x i (T (windowCell (ports x i))) := by
    cases he : (ports x i).1 <;> simp [narrowRead, decode, he]
  simp_rw [hn]
  apply batch_trace_price v h (fun x i => windowCell (ports x i)) shape hg decode hρ

/-- The same price in the runtime's register order, on the encoded source state. -/
theorem narrow_reference_call_price (shape : KeyShape) (hg : DensityBound v u)
    (ports : X → Fin k → Port B)
    {ρ : Matrix ((X × (Fin k → Y)) × Table B L) ((X × (Fin k → Y)) × Table B L) ℂ}
    (hρ : ρ.PosSemidef) :
    let read : Table B L → X → Fin k → Y := fun f x i => (narrowRead (B := B)
      (routedRead (route v h) f) (ports x i) : Y)
    let actual : Table B L × HiddenTable → X → Fin k → Y := fun z x i =>
      (narrowRead (B := B) (v.answer z.2 h.1 z.1) (ports x i) : Y)
    (MatrixMap.conj (tableOracle (Y := Fin k → Y) actual -
      beside HiddenTable (referenceQuery (W := Fin k → Y) (allowed v) read))
      ((liftTable B v).amplifyLeft (X × (Fin k → Y)) ρ)).trace.re ≤
      ρ.trace.re * (k * batchPrice v u) := by
  intro read actual
  have eq := referenceQuery_trace_eq (allowed v) read
    (fun (g : HiddenTable) (f : Table B L) => actual (f,g)) ρ
  exact (congrArg Complex.re eq).le.trans (narrow_batch_trace_price v h shape hg ports hρ)

end
end leanSphincs.QuantumProof.Routed
