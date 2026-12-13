/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Spec
public import Proof.Quantum.Hops.Stop

/-!
# Overflow of the exchanged scans

For a fixed initial register, any first request that overflows with a free slot
witnesses a bank row with no landing. The event quantifies over all histories and
messages, so choosing a message adaptively costs no extra factor.
-/

@[expose] public section
open OracleComp OracleSpec Quantum
open scoped ENNReal Kronecker
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
namespace leanSphincs.QuantumProof.Overflow
open QuantumGame
variable [Params] {B L : ℕ}

def row (j : Fin signatureLimit) (d : ExchangeReg B L) (i : Fin L) : ShakeOutput :=
  d.2 (j,i)

theorem row_law (j : Fin signatureLimit) :
    (cutGameClassicalLaw B L).map (row j) = uniformOfFintype (Fin L → ShakeOutput) := by
  classical
  let e := (Equiv.prodComm (SeededReg B) (Bank L)).trans
    (Equiv.prodCongr ((Equiv.curry (Fin signatureLimit) (Fin L) ShakeOutput).trans
      (Equiv.funSplitAt j (Fin L → ShakeOutput))) (Equiv.refl (SeededReg B)))
  change ((uniformOfFintype (ExchangeReg B L)).map (Prod.fst ∘ Prod.fst ∘ e)) = _
  rw [← PMF.map_comp, ← PMF.map_comp, uniformOfFintype_map_equiv,
    map_fst_uniformOfFintype, map_fst_uniformOfFintype]

def miss (j : Fin signatureLimit) : Set (ExchangeReg B L) :=
  {d | ∀ i : Fin L, ¬ Landed (parseIndex (row j d i))}

theorem miss_prob (j : Fin signatureLimit) :
    (cutGameClassicalLaw B L).toOuterMeasure (miss j) =
      (1 - (2 ^ subtreeHeight : ℝ≥0∞) / 2 ^ totalHeight) ^ L := by
  change (cutGameClassicalLaw B L).toOuterMeasure
    (row j ⁻¹' {a | ∀ i : Fin L, ¬ Landed (parseIndex (a i))}) = _
  rw [← PMF.toOuterMeasure_map_apply, row_law, toOuterMeasure_noLanding]

/-- Registers allowing an overflow at any history with a free slot. -/
def possible (B L : ℕ) : Set (ExchangeReg B L) :=
  {d | ∃ (pk : PublicKey) (h : SlotHistory) (m : Message), h.messages.length < signatureLimit ∧
      cutReply pk h m (exchState pk h d) = .overflow}

theorem possible_subset (hL : L ≤ 2 ^ digestBits) : possible B L ⊆ ⋃ j, miss j := by
  rintro d ⟨pk,h,m,hs,e⟩
  have hn : ¬h.Signed m := by
    intro hm
    simp [cutReply, SeededReg.stopReply, hm] at e
  exact Set.mem_iUnion.mpr ⟨⟨h.messages.length,hs⟩,(ScanBank.overflow hL pk h d hs m hn).mp e⟩

theorem possible_le (hL : L ≤ 2 ^ digestBits) :
    (cutGameClassicalLaw B L).toOuterMeasure (possible B L) ≤
      signatureLimit * (1 - (2 ^ subtreeHeight : ℝ≥0∞) / 2 ^ totalHeight) ^ L := by
  refine (MeasureTheory.measure_mono (possible_subset hL)).trans
    ((MeasureTheory.measure_iUnion_le _).trans ?_)
  simp_rw [miss_prob]
  simp [tsum_fintype]

theorem possible_le_ofReal (hh : totalHeight = 28) (hL : L ≤ 2 ^ digestBits) :
    (cutGameClassicalLaw B L).toOuterMeasure (possible B L) ≤
      ENNReal.ofReal (signatureLimit * (1 - (2 : ℝ) ^ subtreeHeight / 2 ^ 28) ^ L) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← overflow_prob_eq_ofReal hh,
    rowLaw_overflow]
  exact possible_le hL

theorem xor_control {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    (f : D → X → ShakeOutput) (r : Unit) :
    (SubInstrument.relabel (xorPerm f)).branch r ∘ₗ (dephase D).amplifyLeft _ =
      (dephase D).amplifyLeft _ ∘ₗ (SubInstrument.relabel (xorPerm f)).branch r := by
  refine LinearMap.ext fun ρ => ?_
  ext a b
  simp only [LinearMap.comp_apply, SubInstrument.relabel_branch_apply, Matrix.submatrix_apply,
    MatrixMap.amplifyLeft_apply, dephase_apply]
  rfl

omit [Params] in
theorem sign_control {D α : Type} [Fintype D] [DecidableEq D] (e : Equiv.Perm D)
    (f : D → α) (r : α) :
    (((SubInstrument.relabel e).bind fun _ => fiberMeasure f).reindex
      (Equiv.uniqueProd D Unit).symm (Equiv.uniqueProd D Unit).symm).branch r ∘ₗ
        (dephase D).amplifyLeft Unit =
      (dephase D).amplifyLeft Unit ∘ₗ (((SubInstrument.relabel e).bind fun _ =>
        fiberMeasure f).reindex (Equiv.uniqueProd D Unit).symm (Equiv.uniqueProd D Unit).symm).branch r := by
  classical
  refine LinearMap.ext fun ρ => ?_
  ext a b
  simp only [LinearMap.comp_apply, SubInstrument.branch_reindex_apply, DSubInstrument.branch_bind_unit,
    branch_fiberMeasure, SubInstrument.relabel_branch_apply, MatrixMap.conj_apply,
    MatrixMap.amplifyLeft_apply, dephase_apply, Matrix.submatrix_apply]
  simp [fiberProj, Matrix.mul_apply, Matrix.diagonal_apply, MatrixMap.amplifyLeft_apply]
  split_ifs <;> simp_all

theorem control (pk : PublicKey) :
    QuantumRuntime.ClassicalControl (spec := gameSpec B) (D := (exchangeRuntime B L).D)
      ((exchangeRuntime B L).step pk) := by
  intro h i r
  cases i with
  | direct => exact xor_control ((exchangeRuntime B L).direct pk h) r
  | ver => exact xor_control ((exchangeRuntime B L).ver pk h) r
  | sign m =>
    exact sign_control (exchangeAt pk h m)
      (fun d : ExchangeReg B L => d.1.stopReply L pk h m) r

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The event probability starting at one basis register of the exchanged game. -/
noncomputable def basisMass (a : Adversary B E) (event : Outcome → SlotHistory → Bool)
    (pk : PublicKey) (d : ExchangeReg B L) : ℝ≥0∞ :=
  ∑' b, if event b.2.2.2 b.1 then
    ENNReal.ofReal ((QuantumRuntime.runWithRuntimeHistory LocalSig.Interp.instruments
      (fun _ _ h => h) recordReply (SubState.basis d) ((exchangeRuntime B L).step pk)
      (compile a pk) ⟨[]⟩).branch b
        ((SubState.basis ()).matrix ⊗ₖ (SubState.basis d).matrix)).trace.re
  else 0

theorem average (a : Adversary B E) (event : Outcome → SlotHistory → Bool) :
    (exchangeRuntime B L).eventMass event a =
      ∑ d : ExchangeReg B L, cutGameClassicalLaw B L d * basisMass a event d.1.keys.1 d := by
  have hfix (pk : PublicKey) := QuantumRuntime.eventMass_eq_sum_basis
    (I := LocalSig.Interp.instruments) (localHistory := fun _ _ h => h)
    (queryHistory := recordReply) (fun b => event b.2.2.2 b.1)
    ((exchangeRuntime B L).step pk) (control pk) ((exchangeRuntime B L).init pk)
    (compile a pk) ⟨[]⟩ (SubState.basis ()).posSemidef
  calc (exchangeRuntime B L).eventMass event a
      = ∑' pk, ∑ d : (exchangeRuntime B L).D,
          ENNReal.ofReal (((exchangeRuntime B L).init pk).matrix d d).re *
          basisMass a event pk d := tsum_congr fun pk => hfix pk
    _ = ∑ d : (exchangeRuntime B L).D, ∑' pk,
          ENNReal.ofReal (((exchangeRuntime B L).init pk).matrix d d).re *
          basisMass a event pk d :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ = _ := by
      simp_rw [exchangeRuntime_init_diag, ite_mul, zero_mul, tsum_ite_eq]
      rfl

theorem basis_le_one (a : Adversary B E) (event : Outcome → SlotHistory → Bool)
    (pk : PublicKey) (d : ExchangeReg B L) : basisMass a event pk d ≤ 1 := by
  let p := instrRun (spec := gameSpec B) recordReply (SubState.basis d)
    ((exchangeRuntime B L).step pk) (compile a pk) ⟨[]⟩
  let ρ := (SubState.basis ()).prod (SubState.basis d)
  let g : SlotHistory × (Σ u, QuantumComp₂.Leaf (QReg.of (QuantumGame.Workspace B (E × WideAncilla)))
      Outcome u) → ℝ≥0∞ := fun b => if event b.2.2.2 b.1 then 1 else 0
  have e : basisMass a event pk d = outcomeMass p ρ g := by
    refine tsum_congr fun b => ?_
    simp only [g, mul_ite, mul_one, mul_zero]
    rfl
  rw [e]
  exact (Stop.mass_le p ρ g (fun _ => by unfold g; split <;> simp)).trans
    (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one)

/-- Once the two basis masses agree on registers that cannot overflow, count the exceptional
registers once under the initial uniform law. -/
theorem bound_of_basis (a : Adversary B E) (hh : totalHeight = 28) (hL : L ≤ 2 ^ digestBits)
    (agree : ∀ d : ExchangeReg B L, d ∉ possible B L →
      basisMass a Outcome.winOrOverflow d.1.keys.1 d = basisMass a Outcome.win d.1.keys.1 d) :
    P_exch a L ≤ P_cut a L + ENNReal.ofReal
      (signatureLimit * (1 - (2 : ℝ) ^ subtreeHeight / 2 ^ 28) ^ L) := by
  refine le_trans ?_ (add_le_add_right (possible_le_ofReal (B := B) hh hL) (P_cut a L))
  rw [P_exch, P_cut, average, average, PMF.toOuterMeasure_apply_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases h : d ∈ possible B L
  · rw [Set.indicator_of_mem h]
    exact (mul_le_of_le_one_right (by exact bot_le) (basis_le_one a _ _ d)).trans
      le_add_self
  · rw [Set.indicator_of_notMem h, add_zero, agree d h]

end leanSphincs.QuantumProof.Overflow
