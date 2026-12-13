/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Match

/-!
# Averaging the pathwise comparison

The correspondence is allowed to depend on the final history. We split
the win mass by that history before changing variables in the classical
register law, then sum the equalities.
-/

@[expose] public section
open OracleComp OracleSpec Quantum
open scoped ENNReal Kronecker
open Cslib.Probability.PMF (uniformOfFintype)
namespace leanSphincs.QuantumProof.Matching
open QuantumGame

noncomputable def mean {X : Type} (p : PMF X) (f : X → ℝ≥0∞) := ∑' x, p x * f x

theorem mean_bind {X Y : Type} (p : PMF X) (k : X → PMF Y) (f : Y → ℝ≥0∞) :
    mean (p.bind k) f = mean p (fun x => mean (k x) f) := by
  unfold mean
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]

theorem mean_map {X Y : Type} (p : PMF X) (k : X → Y) (f : Y → ℝ≥0∞) :
    mean (p.map k) f = mean p (fun x => f (k x)) := by
  classical
  unfold mean
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  simp [ite_mul]

theorem mean_sum {X Y : Type} (p : PMF X) (f : X → Y → ℝ≥0∞) :
    mean p (fun x => ∑' y, f x y) = ∑' y, mean p fun x => f x y := by
  unfold mean
  simp_rw [← ENNReal.tsum_mul_left]
  exact tsum_comm

variable [Params] {B L : ℕ} {E : Type} [Fintype E] [DecidableEq E]

theorem control (v : Visible signatureLimit L) (pk : PublicKey) :
    QuantumRuntime.ClassicalControl (spec := gameSpec B) (D := (plantRuntime B v).D)
      ((plantRuntime B v).step pk) := by
  intro h i r
  cases i with
  | direct => exact Overflow.xor_control ((plantRuntime B v).direct pk h) r
  | ver => exact Overflow.xor_control ((plantRuntime B v).ver pk h) r
  | sign m =>
    change SignReply at r
    let D := PlantReg signatureLimit L B
    suffices hc : ∀ (u : SignReply),
        ((SubInstrument.pure u : SubInstrument D D SignReply).reindex
          (Equiv.uniqueProd D Unit).symm (Equiv.uniqueProd D Unit).symm).branch r ∘ₗ
          (dephase D).amplifyLeft Unit =
          (dephase D).amplifyLeft Unit ∘ₗ
            ((SubInstrument.pure u : SubInstrument D D SignReply).reindex
              (Equiv.uniqueProd D Unit).symm (Equiv.uniqueProd D Unit).symm).branch r from
      hc (plantReply v h m)
    intro u
    refine LinearMap.ext fun ρ => ?_
    by_cases hr : r = u
    · subst u
      simp only [LinearMap.comp_apply, SubInstrument.branch_reindex_apply,
        SubInstrument.branch_pure_self, LinearMap.id_apply]
      rfl
    simp [SubInstrument.branch_reindex_apply, SubInstrument.branch_pure_of_ne hr]

variable (a : Adversary B E)

noncomputable def atLog (G : GameRuntime B) (pk : PublicKey) (d : G.D) (g : SlotHistory) :=
  leafMass recordReply (SubState.basis d) (G.step pk) (compile a pk) ⟨[]⟩
    ((SubState.basis ()).prod (SubState.basis d)) (weight g)

theorem split_log (G : GameRuntime B) (pk : PublicKey) (d : G.D) :
    (∑' b, if Outcome.win b.2.2.2 b.1 then
      ENNReal.ofReal ((QuantumRuntime.runWithRuntimeHistory LocalSig.Interp.instruments
        (fun _ _ h => h) recordReply (SubState.basis d) (G.step pk) (compile a pk) ⟨[]⟩).branch b
          ((SubState.basis ()).matrix ⊗ₖ (SubState.basis d).matrix)).trace.re
      else 0) = ∑' g, atLog a G pk d g := by
  classical
  unfold atLog leafMass outcomeMass
  rw [tsum_comm (ι := SlotHistory)]
  refine tsum_congr fun b => ?_
  rw [tsum_eq_single b.1]
  · simp only [weight, ↓reduceIte, Stop.score, Bool.false_eq_true, mul_ite, mul_one, mul_zero]
    rfl
  · intro g hg
    simp [weight, Ne.symm hg]

noncomputable abbrev cut (d : ExchangeReg B L) :=
  atLog a (exchangeRuntime B L) d.1.keys.1 d

noncomputable abbrev plant (v : Visible signatureLimit L) (t : PlantReg signatureLimit L B) :=
  atLog a (plantRuntime B v) v.publicKey t

theorem cut_split (L : ℕ) :
    P_cut a L = ∑' g, mean (cutGameClassicalLaw B L) fun d => cut a d g := by
  rw [P_cut, Overflow.average, ← mean_sum]
  unfold mean
  rw [tsum_fintype]
  exact Finset.sum_congr rfl fun d _ => congrArg (_ * ·)
    (split_log a (exchangeRuntime B L) d.1.keys.1 d)


theorem plant_split (v : Visible signatureLimit L) :
    (plantRuntime B v).eventMass Outcome.win a = ∑' g,
      mean (uniformOfFintype (PlantReg signatureLimit L B)) fun t => plant a v t g := by
  have hfix (pk : PublicKey) := QuantumRuntime.eventMass_eq_sum_basis
    (I := LocalSig.Interp.instruments) (localHistory := fun _ _ h => h)
    (queryHistory := recordReply) (fun b => Outcome.win b.2.2.2 b.1)
    ((plantRuntime B v).step pk) (control v pk) ((plantRuntime B v).init pk)
    (compile a pk) ⟨[]⟩ (SubState.basis ()).posSemidef
  calc (plantRuntime B v).eventMass Outcome.win a
      = ∑' pk, ∑ t : (plantRuntime B v).D,
          ENNReal.ofReal (((plantRuntime B v).init pk).matrix t t).re *
          ∑' g, atLog a (plantRuntime B v) pk t g := by
        simp_rw [← split_log]
        exact tsum_congr fun pk => hfix pk
    _ = ∑ t : (plantRuntime B v).D, ∑' pk,
          ENNReal.ofReal (((plantRuntime B v).init pk).matrix t t).re *
          ∑' g, atLog a (plantRuntime B v) pk t g :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ = _ := by
      simp_rw [plantRuntime_init_diag, ite_mul, zero_mul, tsum_ite_eq]
      rw [← mean_sum]
      unfold mean
      rw [tsum_fintype]
      rfl

theorem paired (hL : L ≤ digestAttemptLimit) (g : SlotHistory)
    (z : ExchangeReg B L × PlantAux signatureLimit L B) :
    cut a z.1 g = plant a (plantedOf g z).1 (plantedOf g z).2 g := by
  let c : Context B L := ⟨g,z.1,_,_,plantedOf_pathwise hL g z⟩
  unfold plant
  rw [pathwise_publicKey]
  exact c.compiled a ⟨[]⟩ (SubState.basis ()) le_rfl List.nil_prefix (survived_empty _)

theorem at_log_eq (hu : UniformCoords B L) (hL : L ≤ digestAttemptLimit) (g : SlotHistory) :
    mean (cutGameClassicalLaw B L) (fun d => cut a d g) =
      mean (visibleLaw signatureLimit L) (fun v =>
        mean (uniformOfFintype (PlantReg signatureLimit L B)) fun t => plant a v t g) := by
  have he := congrArg (fun p => mean p (fun z : Visible signatureLimit L ×
    PlantReg signatureLimit L B => plant a z.1 z.2 g)) (planted_law hu g)
  simp only [mean_bind, mean_map] at he
  rw [← he]
  congr 1
  funext d
  simp_rw [← paired a hL]
  unfold mean
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- For every adversary, the classical law of the planting coordinates
suffices for equality of the full quantum success probabilities. -/
theorem cut_eq_plant (hL : L ≤ digestAttemptLimit) (hu : UniformCoords B L) :
    P_cut a L = ∑' t, tapeLaw signatureLimit L t * P_plant a L t := by
  rw [cut_split]
  simp_rw [at_log_eq a hu hL]
  rw [← mean_sum]
  simp_rw [← plant_split]
  rw [visibleLaw, mean_bind]
  rfl

end leanSphincs.QuantumProof.Matching
