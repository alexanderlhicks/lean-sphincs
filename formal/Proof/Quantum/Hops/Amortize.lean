/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Occupancy
public import Proof.Quantum.Hops.Secret.Ranks

/-!
# Total occupancy charged by signing

An additional history bit stops counting after overflow or after verification
begins. It has no effect on the runtime steps or on the actual signing log.
The potential is the occupancy of the still unsigned digest slices.
-/

@[expose] public section
open Quantum QuantumRuntime Matrix SliceOccupancy
open scoped ComplexOrder Kronecker ENNReal

namespace leanSphincs.QuantumProof.ScanLayout
open QuantumGame

section Charge
variable {spec : QuantumOracleSpec} {G : LocalSig} {X : QReg → Type} {H : Type}
  {A D : QReg} (I : G.Interp)
  (lh : ∀ {R : QReg} (o : G.Op R), G.Outcome o → H → H)
  (qh : ∀ i, spec.Result i → H → H)
  (σ : SubState D)
  (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))

/-- A pathwise charge budget bounds the mean charge even for history-dependent steps. -/
theorem charged (c : spec.Port → ℕ) {x : QuantumComp G spec X A} {q : ℕ}
    (hx : x.IsQueryChargeBound c q) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hp : ρ.PosSemidef) :
    historyArrivalWeight I lh qh σ s (fun _ i M => c i * ENNReal.ofReal M.trace.re) x h ρ ≤
      q * ENNReal.ofReal ρ.trace.re := by
  induction x using QuantumComp.inductionOn generalizing h q with
  | pure _ _ => rw [historyArrivalWeight_pure]; exact bot_le
  | primBind _ o k ih =>
    rw [QuantumComp.isQueryChargeBound_primBind_iff] at hx
    rw [historyArrivalWeight_primBind]
    refine (tsum_le_tsum fun b =>
      ih b (hx b) _ (((I o).frame D).posSemidef_branch_apply b hp)).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (((I o).frame D).isCPTNIFamily.tsum_ofReal_trace_re_le hp) _
  | queryBind _ i E f k ih =>
    rw [QuantumComp.isQueryChargeBound_queryBind_iff] at hx
    rw [historyArrivalWeight_queryBind]
    let R := QuantumRuntime.mk D σ (s h)
    refine (add_le_add le_rfl (tsum_le_tsum fun r =>
      ih r (hx.2 r) _ ((R.queryStep i E f).posSemidef_branch_apply r hp))).trans ?_
    rw [trace_callInput, ENNReal.tsum_mul_left]
    refine (add_le_add le_rfl (mul_le_mul_right
      ((R.queryStep i E f).isCPTNIFamily.tsum_ofReal_trace_re_le hp) _)).trans_eq ?_
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hx.1]
end Charge

variable [Params] {B L : ℕ}

abbrev Record := SlotHistory × Bool

def track (i : GamePort) (r : i.Result) (h : Record) : Record :=
  (recordReply i r h.1, h.2 && match i,r with
    | .ver, _ => false
    | .sign _, .overflow => false
    | _, _ => true)

noncomputable def counted (pk : PublicKey) (h : Record) : Finset (Cell B L) :=
  if h.2 then live pk h.1 else ∅

def retire (pk : PublicKey) (_ : Record) : GamePort → Finset (Cell B L)
  | .sign m => cells pk m
  | _ => ∅

theorem empty_occ {A : Type} [Fintype A]
    {M : Matrix (A × ExchangeReg B L) (A × ExchangeReg B L) ℂ} (hM : M.PosSemidef) :
    potential (occ ∅) M = 0 := (sum_cells ∅ hM).trans (Finset.sum_empty)

noncomputable def steps (B L : ℕ) (pk : PublicKey) (h : Record) :=
  (exchangeRuntime B L).step pk h.1

theorem balance (pk : PublicKey) (h : Record) (i : GamePort)
    (M : Matrix ((gameSpec B).In i × ExchangeReg B L)
      ((gameSpec B).In i × ExchangeReg B L) ℂ) (hp : M.PosSemidef) :
    ∑' r, potential (occ (counted pk (track i r h))) ((steps B L pk h i).branch r M) ≤
      potential (occ (counted pk h \ retire pk h i)) M +
        directCharge i * ENNReal.ofReal M.trace.re := by
  rcases h with ⟨h,b⟩
  cases b
  · have he (r : i.Result) : potential (occ (counted pk (track i r (h,false))))
        ((steps B L pk (h,false) i).branch r M) = 0 := by
      simp only [counted, track, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact empty_occ ((steps B L pk (h,false) i).posSemidef_branch_apply r hp)
    simp only [he, tsum_zero]
    exact bot_le
  · cases i with
    | direct =>
      rw [tsum_eq_single (show GamePort.direct.Result from ()) (by
        intro u hu; exact (hu (Subsingleton.elim (α := Unit) _ _)).elim)]
      simp only [retire, Finset.sdiff_empty, directCharge, Nat.cast_one, one_mul]
      exact direct_growth pk h (live pk h) hp
    | ver =>
      have he (r : GamePort.ver.Result) : potential (occ (counted pk (track .ver r (h,true))))
          ((steps B L pk (h,true) .ver).branch r M) = 0 :=
        empty_occ ((steps B L pk (h,true) .ver).posSemidef_branch_apply r hp)
      simp only [he, tsum_zero]
      exact bot_le
    | sign m =>
      refine (tsum_le_tsum fun r => ?_).trans ((sign_retained pk h m hp).trans le_self_add)
      change SignReply at r
      cases r with
      | overflow =>
        exact (empty_occ ((steps B L pk (h,true) (.sign m)).posSemidef_branch_apply
          SignReply.overflow hp)).le.trans bot_le
      | reply u =>
        simp only [counted, track, Bool.true_and, ↓reduceIte, after_sign]
        exact le_rfl

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Arrival mass weighted by occupancy of cells retiring at that call. -/
noncomputable def spent (L : ℕ) (a : Adversary B E) (pk : PublicKey) : ℝ≥0∞ :=
  historyArrivalWeight (spec := gameSpec B) (D := QReg.of (ExchangeReg B L))
    LocalSig.Interp.instruments (fun _ _ h => h) track
    ((exchangeRuntime B L).init pk) (steps B L pk)
    (fun h i M => potential (occ (counted pk h ∩ retire pk h i)) M)
    (compile a pk) (⟨[]⟩,true)
    ((SubState.basis ()).matrix ⊗ₖ ((exchangeRuntime B L).init pk).matrix)

theorem spent_le (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (pk : PublicKey) :
    spent L a pk ≤ q * ENNReal.ofReal ((exchangeRuntime B L).init pk).matrix.trace.re := by
  let D := QReg.of (ExchangeReg B L)
  let Z : SubState D := (exchangeRuntime B L).init pk
  have hpos := (SubState.basis ()).posSemidef.kronecker Z.posSemidef
  have hc : (compile a pk).IsQueryChargeBound directCharge q := by
    classical
    have he : directCharge = fun j : GamePort => if j = GamePort.direct then 1 else 0 := by
      funext j
      cases j <;> simp [directCharge]
    rw [he]
    exact (QuantumComp.isQueryChargeBound_ite_iff _ _ _).mpr (compile_isQueryBoundAt_direct cap pk)
  have ht := potential_retire (spec := gameSpec B) (D := D) LocalSig.Interp.instruments
    (fun _ _ h => h) track Z (steps B L pk) occ
    (fun _ S T _ hp => potential_layoutOccupancy_eq_sdiff_add MasterSeed (layout B L) S T hp)
    (counted pk) (retire pk) (fun _ _ _ _ _ => le_rfl)
    (fun _ i M => directCharge i * ENNReal.ofReal M.trace.re)
    (balance pk) (compile a pk) (⟨[]⟩,true) hpos
  have h0 : potential (occ (B := B) (L := L) (counted pk (⟨[]⟩,true)))
      ((SubState.basis ()).matrix ⊗ₖ Z.matrix) = 0 :=
    init_zero pk ⟨[]⟩ _ (SubState.basis ()).posSemidef
  refine ht.trans ((add_le_add h0.le (charged (spec := gameSpec B) (D := D)
    LocalSig.Interp.instruments (fun _ _ h => h) track Z (steps B L pk)
    directCharge hc _ hpos)).trans_eq ?_)
  rw [zero_add, trace_kronecker, SubState.matrix_basis, Matrix.trace_single_eq_same, one_mul]
  rfl

/-- Across all adaptive requests and all public keys the retired occupancy is
at most the direct query budget. -/
theorem total_spent_le (L : ℕ) (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) : ∑' pk, spent L a pk ≤ q := by
  refine (tsum_le_tsum (spent_le (L := L) a cap)).trans ?_
  rw [ENNReal.tsum_mul_left]
  let p := fiberMeasure fun z : ExchangeReg B L => z.1.keys.1
  let u := uniformState (ExchangeReg B L)
  have hh : ∑' pk, ENNReal.ofReal (p.post u pk).matrix.trace.re ≤ 1 := by
    simp only [DSubInstrument.matrix_post]
    exact (p.isCPTNIFamily.tsum_ofReal_trace_re_le u.posSemidef).trans
      (ENNReal.ofReal_le_one.mpr u.trace_re_le_one)
  exact (mul_le_mul_right hh (q : ℝ≥0∞)).trans_eq (mul_one _)

end leanSphincs.QuantumProof.ScanLayout
