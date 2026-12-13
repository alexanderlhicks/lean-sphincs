/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Routes

/-!
# From row counts to the reference rank estimate

The charge is a maximum over inputs. The hidden incidence and the
forbidden fraction on the same input are combined before taking that
maximum. The reference prefix is simulated on a smaller table register.
-/

@[expose] public section
open Quantum QuantumRuntime Matrix
open scoped ComplexOrder ENNReal Kronecker
namespace leanSphincs.QuantumProof.Routed
open QuantumGame Hybrid _root_.AllowedTable
variable [Params] {B L : ℕ} {X : Type} [Fintype X] [DecidableEq X]
variable (v : Visible signatureLimit L) (h : History) (port : X → AnalysisDom B)

def Charge (B : ℕ) (v : Visible signatureLimit L) (κ : ℝ) : Prop :=
  ∀ h, Nonempty (Prices (route (B := B) v h) (allowed v) (hit v) κ)

variable {κ : ℝ}

local instance (B L : ℕ) : DecidableEq (Table B L) := Fintype.decidablePiFintype

noncomputable def xorOp : Matrix ((X × Y) × Table B L × HiddenTable)
    ((X × Y) × Table B L × HiddenTable) ℂ :=
  basisMatrix (xorPerm (fun z : PlantReg signatureLimit L B => fun i : X =>
      v.answer z.2 h.1 z.1 (port i)))

omit [Fintype X] in
theorem read_op : xorOp v h port =
      tableOracle (Y := Y) (fun z : Table B L × HiddenTable => overrideRead
        (route v h ∘ port) (fun g => hit v g ∘ port) (fun g => output v g ∘ port) z.2 z.1) := by
  have he (g : HiddenTable) (f : Table B L) :
      overrideRead (route v h ∘ port) (fun g => hit v g ∘ port) (fun g => output v g ∘ port) g f =
        (fun i => v.answer g h.1 f (port i)) := funext fun i => override v h g f (port i)
  simp_rw [he]
  rfl

theorem call (hc : Charge B v κ)
    (ρ : Matrix ((X × Y) × Table B L) ((X × Y) × Table B L) ℂ) (hρ : ρ.PosSemidef) :
    ENNReal.ofReal (MatrixMap.conj
      (gate v h port - xorOp v h port)
      ((liftTable B v).amplifyLeft (X × Y) ρ)).trace.re ≤
        ENNReal.ofReal κ * ENNReal.ofReal ρ.trace.re := by
  obtain ⟨a⟩ := hc h
  rw [read_op]
  exact price (route v h ∘ port) (allowed v) (fun g => hit v g ∘ port)
    (fun g => output v g ∘ port)
    ⟨a.p ∘ port, a.δ ∘ port, fun i => a.nonneg _, fun i => a.small _,
      fun i => a.forbidden _, fun i => a.incidence _, fun i => a.cost _⟩ hρ

omit [Params] in
theorem unit_sum (f : Unit → ℝ≥0∞) : ∑' i, f i = f () :=
  tsum_eq_single () (fun _ hi => (hi (Subsingleton.elim _ _)).elim)

theorem step (hc : Charge B v κ) (i : GamePort)
    (ρ : Matrix ((gameSpec B).In i × Free B L) ((gameSpec B).In i × Free B L) ℂ)
    (hρ : ρ.PosSemidef) :
    krausWeight (spec := gameSpec B) (D := Reg B L)
      (diff (reference B v) (planted B v) h) i
      ((liftTable B v).amplifyLeft ((gameSpec B).In i) ρ) ≤
        ENNReal.ofReal κ * ENNReal.ofReal ρ.trace.re := by
  rw [krausWeight]
  cases i with
  | direct =>
    erw [unit_sum]
    exact call v h windowCell hc _ hρ
  | ver =>
    erw [unit_sum]
    exact call v h id hc _ hρ
  | sign m =>
    have he (r : (gameSpec B).Result (.sign m)) :
        diff (reference B v) (planted B v) h (.sign m) r = 0 := sub_self _
    simp [he, MatrixMap.conj_zero]

variable {E : Type} [Fintype E] [DecidableEq E]

theorem rank_bound (hc : Charge B v κ) (σ : SubState (Free B L))
    (he : liftTable B v σ.matrix = (init B L).matrix) (a : Adversary B E) (n : ℕ) :
    weight (init B L) (reference B v).step (diff (reference B v) (planted B v))
      (compile a v.publicKey) start (joint B L).matrix n ≤ ENNReal.ofReal κ := by
  let ρ := (SubState.basis ()).prod σ
  have ha := rankKrausWeight_intertwines_le (spec := gameSpec B)
    LocalSig.Interp.instruments ranked (fun _ _ h => h) tick σ (init B L) (liftTable B v)
    (s₀ := source B v) (s₀' := (reference B v).step) (intertwine B v)
    (diff (reference B v) (planted B v)) (ENNReal.ofReal κ) (fun h => step v h hc)
    (compile a v.publicKey) start ρ.posSemidef n
  have hb := rankMass_le_trace (spec := gameSpec B)
    LocalSig.Interp.instruments ranked (fun _ _ h => h) tick σ (source B v)
    (compile a v.publicKey) start ρ.posSemidef n
  have hi : (liftTable B v).amplifyLeft Unit ρ.matrix = (joint B L).matrix := by
    change (liftTable B v).amplifyLeft Unit ((SubState.basis ()).matrix ⊗ₖ σ.matrix) = _
    rw [MatrixMap.amplifyLeft_kronecker, he]
    rfl
  erw [hi] at ha
  exact ha.trans (mul_le_of_le_one_right' (hb.trans (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one)))

end leanSphincs.QuantumProof.Routed
