/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Secret.Ranks
public import VCVio.Quantum.Comp.HistoryEventHybrid

/-!
# Secret disconnection

The two hops from the real game `C` to the disconnected game `G1`.

* **H2, reparametrization (exact).** The real game reads a uniform seed and table, the
  reparametrized game a uniform seeded register (a seed, a label table and a base table) through
  its honest view. Both read their register only as a computational-basis control, so their win
  masses are uniform averages of fixed-view masses (`eventMass_viewRuntime`), and the honest view
  of a uniform seeded register is a uniform real register (`mean_view_eq_mean`, through
  `reparamEquiv`). So the two win masses are equal (`real_eq_reparam`).
* **H3, disconnection (root form).** The reparametrized game and `G1` differ only at `direct`,
  which reads the honest view in one and the base table in the other. The two tables differ only
  at the ports carrying the seed or keyed by the PRF key, and the state arriving at each call of
  `direct` reads neither secret word (`Secrets.Agree.arrival_compile`), so the mean Kraus
  disagreement at each call of `direct` is at most `4 / 2 ^ 256` (`rankKrausWeight_disc_le`).
  VCVio's hybrid argument (`rpow_inv_two_meanHistoryEventMass_le`) over at most `q` calls of
  `direct` (`compile_isQueryBoundAt_direct`) gives `√P_C' ≤ √P_G1 + q √(4 / 2 ^ 256)`, that is
  `√P_C ≤ √P_G1 + 2q / 2 ^ 128` (`sqrt_real_le_disc`).
-/

@[expose] public section

open OracleComp OracleSpec Quantum Matrix
open scoped ENNReal Kronecker

namespace leanSphincs.QuantumProof

variable [Params]

open QuantumGame

variable {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-! ## H2: reparametrization -/

/-- **The honest view of a uniform seeded register is a uniform real register.** Averaging over
the seeded register a function of its seed and honest view is averaging over the real register:
the seeded register is the real register together with the base answers at the keyed cells
(`reparamEquiv`). -/
theorem mean_view_eq_mean (f : MasterSeed × (AnalysisDom B → ShakeOutput) → ℝ≥0∞) :
    Eager.mean (fun d : SeededReg B => f (d.1, d.view)) = Eager.mean f := by
  have he : Eager.mean (fun d : SeededReg B => f (reparamEquiv d).1) =
      Eager.mean fun z : (MasterSeed × (AnalysisDom B → ShakeOutput)) × (Role → ShakeOutput) =>
        f z.1 := by
    unfold Eager.mean
    rw [Fintype.card_congr reparamEquiv]
    exact Equiv.sum_comp reparamEquiv fun z => _ * f z.1
  refine he.trans ?_
  rw [Eager.mean_prod]
  simp only [Eager.mean_const]

/-- **H2.** The real game and the reparametrized game have the same win mass: both read their
registers classically, and the honest view of a uniform seeded register is a uniform real
register. -/
theorem real_eq_reparam (a : Adversary B E) : P_real a = P_reparam a := by
  rw [P_real, P_reparam, realRuntime_eq_viewRuntime, seededRuntime_eq_viewRuntime,
    eventMass_viewRuntime, eventMass_viewRuntime]
  exact (mean_view_eq_mean fun x =>
    (realView x).mass Outcome.win (compile a (realView x).publicKey)).symm

/-! ## H3: disconnection -/

/-- The masses of a classical view are history event masses of its fixed steps. -/
theorem ClassicalView.mass_eq_historyEventMass (v : ClassicalView B) {W : QReg}
    (event : Outcome → SlotHistory → Bool) (x : QComp (gameSpec B) (QReg.of Unit) W Outcome) :
    v.mass event x = QuantumComp.historyEventMass (fun _ _ h => h) recordReply (QReg.of Unit)
      (fun o _ => (LocalSig.Interp.instruments o).frame (QReg.of Unit))
      (fun i E e _ => (QuantumRuntime.mk (QReg.of Unit) (SubState.basis ()) v.step).queryStep i
        E e)
      (fun b => event b.2.2.2 b.1) x ⟨[]⟩
      ((SubState.basis ()).matrix ⊗ₖ (SubState.basis ()).matrix) := by
  have hv := QuantumRuntime.runWithRuntimeHistory_eq (spec := gameSpec B)
    (D := QReg.of Unit) LocalSig.Interp.instruments (fun _ _ h => h) recordReply
    (SubState.basis ()) (fun _ => v.step) x ⟨[]⟩
  change v.run x = _ at hv
  simp only [mass, hv]
  exact ((QuantumComp.historyEventMass_eq_branchWeight (spec := gameSpec B)
    (fun _ _ h => h) recordReply (QReg.of Unit)
    (fun o _ => (LocalSig.Interp.instruments o).frame (QReg.of Unit))
    (fun i E e _ => (QuantumRuntime.mk (QReg.of Unit) (SubState.basis ()) v.step).queryStep i
      E e) (fun b => event b.2.2.2 b.1) x ⟨[]⟩
    ((SubState.basis ()).matrix ⊗ₖ (SubState.basis ()).matrix)).trans
      (DSubInstrument.branchWeight_eq_tsum _ _ _)).symm

omit [Params] in
/-- The root of the disagreement weight: `q √(4 / 2 ^ 256) = 2q / 2 ^ 128`. -/
theorem natCast_mul_rpow_four_div (q : ℕ) :
    (q : ℝ≥0∞) * (4 / 2 ^ 256 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = ENNReal.ofReal (2 * q / 2 ^ 128) := by
  have hsq : (4 / 2 ^ 256 : ℝ≥0∞) = (2 / 2 ^ 128) ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← pow_mul]
    norm_num
  have hroot : ((2 / 2 ^ 128 : ℝ≥0∞) ^ 2) ^ (2⁻¹ : ℝ) = 2 / 2 ^ 128 := by
    simpa using ENNReal.pow_rpow_inv_natCast (x := (2 / 2 ^ 128 : ℝ≥0∞)) two_ne_zero
  rw [hsq, hroot, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    ← mul_div_assoc, mul_comm (q : ℝ≥0∞)]

/-- **H3.** Over at most `q` calls of `direct`, the root of the win mass of the reparametrized
game is at most that of the disconnected game plus `2q / 2 ^ 128`: the two games differ only at
`direct`, where the mean Kraus disagreement at each rank is at most `4 / 2 ^ 256`
(`rankKrausWeight_disc_le`). -/
theorem sqrt_reparam_le_disc (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) :
    P_reparam a ^ (2⁻¹ : ℝ) ≤ P_disc a ^ (2⁻¹ : ℝ) + ENNReal.ofReal (2 * q / 2 ^ 128) := by
  have hybrid := QuantumRuntime.rpow_inv_two_meanHistoryEventMass_le (spec := gameSpec B)
    LocalSig.Interp.instruments isDirect (fun _ _ h => h) recordReply (SubState.basis ())
    (fun _ : SeededReg B => (Fintype.card (SeededReg B) : ℝ≥0∞)⁻¹)
    (fun key _ i r => (seededView true key).branch_step i r)
    (fun key _ i r => (seededView false key).branch_step i r)
    (fun key _ i r hi => kraus_seededView_of_isDirect_eq_false key i r hi)
    (fun _ b => Outcome.win b.2.2.2 b.1) (fun key => compile a key.keys.1) ⟨[]⟩
    ((SubState.basis ()).posSemidef.kronecker (SubState.basis ()).posSemidef)
    .direct isDirect_iff q (fun key => compile_isQueryBoundAt_direct cap key.keys.1)
    (4 / 2 ^ 256) (rankKrausWeight_disc_le a)
  dsimp only at hybrid
  rw [natCast_mul_rpow_four_div] at hybrid
  convert hybrid using 3
  · rw [P_reparam, seededRuntime_eq_viewRuntime, eventMass_viewRuntime, tsum_fintype]
    exact Finset.sum_congr rfl fun key _ =>
      congrArg (_ * ·) ((seededView false key).mass_eq_historyEventMass _ _)
  · rw [P_disc, seededRuntime_eq_viewRuntime, eventMass_viewRuntime, tsum_fintype]
    exact Finset.sum_congr rfl fun key _ =>
      congrArg (_ * ·) ((seededView true key).mass_eq_historyEventMass _ _)

/-- **H2 and H3.** Over at most `q` calls of `direct`, the root of the win mass of the real game is
at most that of the disconnected game plus `2q / 2 ^ 128`. -/
theorem sqrt_real_le_disc (a : Adversary B E) {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) :
    P_real a ^ (2⁻¹ : ℝ) ≤ P_disc a ^ (2⁻¹ : ℝ) + ENNReal.ofReal (2 * q / 2 ^ 128) := by
  rw [real_eq_reparam]
  exact sqrt_reparam_le_disc a cap

end leanSphincs.QuantumProof
