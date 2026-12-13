/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Secret
public import Proof.Quantum.Hops.Stop
public import Proof.Quantum.Hops.Compare
public import Proof.Quantum.Hops.Profiles
public import Proof.Quantum.Interface.Hops
public import Proof.Quantum.Curved
public import Proof.Quantum.Terminal.Reject
public import Proof.Quantum.Plant.Recover

/-!
# From comparison estimates to the public quantum game

The final square keeps the cross term for secret disconnection. The two profile
theorems instantiate the graph law and verifier replay at the certified budget.
-/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.QuantumProof
open QuantumGame QuantumBound

variable {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

section General
variable [Params] {a : Adversary B E} {q k : ℕ} {P : Profile}

/-- The public game through stopping the signing scan, at any width. -/
theorem sqrt_advantage_le_stop (shape : KeyShape) (a : Adversary B E)
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) (L : ℕ) :
    advantage a ^ (2⁻¹ : ℝ) ≤ P_stop a L ^ (2⁻¹ : ℝ) + ENNReal.ofReal (2 * q / 2 ^ 128) := by
  rw [advantage_eq_real shape a]
  exact (sqrt_real_le_disc a cap).trans
    (add_le_add_left (ENNReal.rpow_le_rpow (Stop.disc_le_stop a L) (by norm_num)) _)

/-- The public advantage up to the game that discards overflowing scans. -/
theorem sqrt_advantage_le_cut (shape : KeyShape) (a : Adversary B E)
    {q s L : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (hq : 0 < q) (hs : 0 < signatureLimit) (hw : 0 < L) (hL : L ≤ 2 ^ digestBits)
    {δ : ℝ} (overflow : P_exch a L ≤ P_cut a L + ENNReal.ofReal δ) :
    advantage a ^ (2⁻¹ : ℝ) ≤
      (P_cut a L + ENNReal.ofReal δ +
        ENNReal.ofReal (Real.sqrt (2 * signatureLimit * q * L / 2 ^ 144))) ^ (2⁻¹ : ℝ) +
        ENNReal.ofReal (2 * q / 2 ^ 128) := by
  refine (sqrt_advantage_le_stop shape a cap L).trans (add_le_add_left
    (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
  exact (Swaps.stop_le_exch a hL cap hq hs hw).trans (add_le_add_left overflow _)

/-- The disconnected estimate and the root comparison give the full advantage bound. -/
theorem HopChain.advantage_le (hc : HopChain a q P k)
    (hp : P = standard ∨ P = automated) : advantage a ≤ ENNReal.ofReal (bound P k q) := by
  rw [hc.compile, bound_eq]
  refine le_ofReal_sq_sqrt_add (by positivity) hc.secret ?_
  have ht : 0 ≤ (P.tau : ℝ) := by exact_mod_cast (tau_mem_Icc hp).1
  have ht' : (P.tau : ℝ) ≤ 1 := by exact_mod_cast (tau_mem_Icc hp).2
  have hv : 0 ≤ (P.overflow : ℝ) := by exact_mod_cast overflow_nonneg hp
  have hc' : 0 ≤ (curved k (q + verifyCalls) P.coeff : ℝ) := by
    exact_mod_cast curved_nonneg k (q + verifyCalls) P.coeff
  have hmain := add_nonneg ht (mul_nonneg (sub_nonneg.mpr ht') hc')
  rw [ENNReal.ofReal_add (add_nonneg hmain (Real.sqrt_nonneg _)) hv,
    ENNReal.ofReal_add hmain (Real.sqrt_nonneg _), digestSpace, Nat.cast_pow, Nat.cast_ofNat]
  exact hc.disc_le

/-- Assemble the exact compiler, hybrid comparison, stopping and overflow proofs. -/
theorem security_chain (shape : KeyShape)
    (cert : Ledger.Certified signatureLimit subtreeHeight P)
    (slots : P.slots = signatureLimit) {s : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (hq : 0 < q) (hs : 0 < signatureLimit) (hw : 0 < P.width) (hL : P.width ≤ 2 ^ digestBits)
    (hwidth : P.width ≤ digestAttemptLimit)
    (overflow : P_exch a P.width ≤ P_cut a P.width + ENNReal.ofReal P.overflow) :
    HopChain a q P k where
  slots := slots
  compile := advantage_eq_real shape a
  secret := sqrt_real_le_disc a cap
  stop := Stop.disc_le_stop a P.width
  exchange := by rw [slots]; exact Swaps.stop_le_exch a hL cap hq hs hw
  overflow := overflow
  plant := Matching.cut_eq_plant a hwidth (PlantLaw.uniformCoords (PlantLaw.graphLaw shape B P.width))
  structural := Hybrid.structural shape cert cap (Terminal.reference shape a P.width) k

/-- The direct query budget certified by both profile calculations. -/
abbrev refinedCap : ℕ := 1508796091276851645775

theorem HopChain.lt_half (hc : HopChain a refinedCap P 5)
    (hp : P = standard ∨ P = automated) : advantage a < 1 / 2 := by
  have hb : bound P 5 refinedCap < 1 / 2 := by
    rcases hp with rfl | rfl
    · exact bound_standard_lt_half
    · exact bound_automated_lt_half
  have h := (hc.advantage_le hp).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hb)
  rwa [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at h

end General

section
attribute [local instance] standardUsersKey

/-- Public game reduction with the standard signing lifetime. -/
theorem standard_sqrt_advantage_le_cut (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : 0 < q) :
    advantage a ^ (2⁻¹ : ℝ) ≤
      (P_cut a standard.width + ENNReal.ofReal standard.overflow +
        ENNReal.ofReal (Real.sqrt (2 * signatureLimit * q * standard.width / 2 ^ 144))) ^ (2⁻¹ : ℝ) +
        ENNReal.ofReal (2 * q / 2 ^ 128) :=
  sqrt_advantage_le_cut KeyShape.standard a cap hq (by decide) (by decide)
    (by rw [digestBits_eq]; decide) (Overflow.standard_le a)

/-- Strong unforgeability for the standard key at the refined budget. -/
theorem standard_lt_half (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ refinedCap) : advantage a < 1 / 2 :=
  (security_chain (a := a) (P := standard) KeyShape.standard Ledger.standard_cert rfl (fun pk => (cap pk).mono hq)
    (by decide) (by decide) (by decide) (by rw [digestBits_eq]; decide)
    (by decide) (Overflow.standard_le a)).lt_half (Or.inl rfl)

end

section
attribute [local instance] automatedUsersKey

/-- Public game reduction with the automated signing lifetime. -/
theorem automated_sqrt_advantage_le_cut (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : 0 < q) :
    advantage a ^ (2⁻¹ : ℝ) ≤
      (P_cut a automated.width + ENNReal.ofReal automated.overflow +
        ENNReal.ofReal (Real.sqrt (2 * signatureLimit * q * automated.width / 2 ^ 144))) ^ (2⁻¹ : ℝ) +
        ENNReal.ofReal (2 * q / 2 ^ 128) :=
  sqrt_advantage_le_cut KeyShape.automated a cap hq (by decide) (by decide)
    (by rw [digestBits_eq]; decide) (Overflow.automated_le a)

/-- Strong unforgeability for the automated key at the refined budget. -/
theorem automated_lt_half (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ refinedCap) : advantage a < 1 / 2 :=
  (security_chain (a := a) (P := automated) KeyShape.automated Ledger.automated_cert rfl (fun pk => (cap pk).mono hq)
    (by decide) (by decide) (by decide) (by rw [digestBits_eq]; decide)
    (by decide) (Overflow.automated_le a)).lt_half (Or.inr rfl)

end

end leanSphincs.QuantumProof
