/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.Endpoint

/-! # Charging signing exchange to the byte adversary's request budget -/

@[expose] public section
open Quantum OracleComp OracleSpec
open scoped ENNReal
namespace leanSphincs.ByteQrom.RequestExchange
open QuantumProof QuantumGame QuantumProof.Swaps QuantumProof.ScanLayout
variable [Params] {B L : ℕ} {E : Type} [Fintype E] [DecidableEq E]
variable (c : Context B L) (pk : PublicKey) (n j : ℕ)

theorem localStep {m : ℕ} (op : SubInstrument (Workspace B E) (Workspace B E) (Fin m))
    (next : Fin m → Program B E) (hk : ∀ i, Safe c j (compileProgram pk (next i) n)) :
    Safe c j (compileProgram pk (.act op next) n) := by
  rw [compileProgram, QuantumComp₂.bind_eq]
  refine act c _ _ ?_
  rintro (_|i)
  · exact of_same c (pure_same c _)
  · exact hk i

theorem move {m : ℕ} (op : SubInstrument (Workspace B E) (Workspace B E) (Fin m))
    (next : Fin m → Program B E) (hk : ∀ i, Safe c j (compileProgram pk (next i).widen n)) :
    Safe c j (compileProgram pk (Program.act op next).widen n) := by
  rw [Program.widen]
  exact localStep c pk n j _ _ hk

theorem slots {k : ℕ} {F : QReg} (l : Layout B E F k) (p : Program B E) (is : List (Fin k))
    (hp : Safe c j (compileProgram pk p.widen n)) :
    Safe c j (compileProgram pk (Serial.slots l p is).widen n) := by
  induction is with
  | nil => exact hp
  | cons i is ih =>
    rw [Serial.slots]
    refine move c pk n j _ _ fun _ => ?_
    rw [Program.widen]
    refine localStep c pk n j _ _ fun _ => ?_
    rw [compileProgram]
    exact direct c _ _ _ fun _ => localStep c pk n j _ _ fun _ =>
      move c pk n j _ _ fun _ => ih

theorem loss : Safe c j (compileProgram pk (serialLoss (B := B) (E := E)).widen n) :=
  move c pk n j _ _ fun i => Fin.elim0 i

/-- The compiler's genuine call counter n is independent of the potential's
initial offset. Only an accepted signing request advances the latter. -/
theorem strategy (read : Candidate → SignedMessage) (x : Strategy B E) (b : Budget)
    (hb : b.requests ≤ signatureLimit) :
    Safe c (signatureLimit - b.requests) (compileProgram pk (x.compile read b).widen n) := by
  induction x generalizing n b with
  | finish g =>
    rw [Strategy.compile, Program.widen, compileProgram, QuantumComp₂.map_eq,
      QuantumComp₂.map_eq_bind_pure]
    exact of_same c (verify c _ _ fun _ => pure_same c _)
  | act op next ih =>
    rw [Strategy.compile]
    exact move c pk n _ _ _ fun i => ih i _ _ hb
  | batch l next ih =>
    rw [Strategy.compile]
    split
    · exact slots c pk n _ _ _ _ (ih n _ hb)
    · exact loss c pk n _
  | sign m next ih =>
    rw [Strategy.compile]
    split
    · rename_i hh
      rw [Program.widen, compileProgram, QuantumComp₂.bind_eq]
      unfold ask
      erw [simulateQ_bind, simulateQ_spec_query, blockM_run_bind_bind, blockImpl_run_sign]
      split
      · rw [QuantumComp₂.bind_assoc]
        refine sign c _ _ (by omega) (fun σ => ?_) ?_
        · simp only [QuantumComp₂.pure_bind, simulateQ_pure, StateT.run_pure, ExceptT.run_pure,
            QuantumComp₂.pure_eq]
          rw [show signatureLimit - b.requests + 1 = signatureLimit - b.request.requests by
            unfold Budget.request; dsimp; omega]
          exact ih _ _ _ (by unfold Budget.request; dsimp; omega)
        · rw [QuantumComp₂.pure_bind]
          rfl
      · rw [QuantumComp₂.pure_bind]
        exact of_same c (pure_same c .lost)
    · exact loss c pk n _

variable (read : Candidate → SignedMessage) (a : Attacker B E) (b : Budget)

theorem compiled (hb : b.requests ≤ signatureLimit) :
    Safe c (signatureLimit - b.requests) (QuantumProof.compile (a.compile read b) c.pk) := by
  rw [QuantumProof.compile]
  refine act c _ _ ?_
  rintro (_ | i)
  · exact of_same c (pure_same c .lost)
  · exact strategy c _ _ read _ b hb

theorem exchange {q : ℕ} (hw : b.total ≤ q) (hL : L ≤ 2 ^ digestBits) (hb : b.requests ≤ signatureLimit) :
    P_stop (a.compile read b) L ^ (2⁻¹ : ℝ) ≤ P_exch (a.compile read b) L ^ (2⁻¹ : ℝ) +
      ENNReal.ofReal (Real.sqrt (2 * b.requests * q * L / 2 ^ 144)) := by
  let A := a.compile read b
  have cap : ∀ pk, (A.main pk).Within q b.requests :=
    fun pk => ((a.main (Spec.encPublicKey pk)).within read b).mono hw
  have hc (pk : PublicKey) :=
    compiled (B := B) (L := L) ⟨pk,0,le_rfl,hL⟩ read a b hb ⟨[]⟩ (seed B L pk)
      (Reach.init (A := QReg.of Unit) (SubState.basis ()).matrix)
  have hs := sum_root (α := PublicKey)
    (P := fun pk => Swaps.mass (B := B) (L := L) ⟨pk,0,le_rfl,hL⟩ false (QuantumProof.compile A pk) ⟨[]⟩ (seed B L pk))
    (Q := fun pk => Swaps.mass (B := B) (L := L) ⟨pk,0,le_rfl,hL⟩ true (QuantumProof.compile A pk) ⟨[]⟩ (seed B L pk))
    (D := spent L A) (u := ((signatureLimit - (signatureLimit - b.requests) : ℕ) : ℝ≥0∞))
    (w := coeff L) (fun pk => (hc pk).2)
  rw [total_mass A 0 le_rfl hL, total_mass A 0 le_rfl hL, Nat.sub_sub_self hb] at hs
  refine hs.trans (add_le_add le_rfl ?_)
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right (mul_le_mul_right
    (total_spent_le L A cap) _) _) (by norm_num)).trans_eq ?_
  rw [coeff, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_inv_two]
  congr 2
  ring

end leanSphincs.ByteQrom.RequestExchange
