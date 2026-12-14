/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.CounterTail
public import Proof.Quantum.Plant.Scan

/-! # Uniform bound for all standard randomizer searches

The union runs over every public parameter, root, message and starting
randomizer. Each individual scan has distinct cells, including at wraparound.
The choice of a starting point may depend on the table.
-/

@[expose] public section
open OracleComp OracleSpec
open scoped ENNReal
open Cslib.Probability.PMF (uniformOfFintype)
namespace leanSphincs.QuantumProof.ScanTail
open QuantumGame Concrete
attribute [local instance] standardUsersKey
variable {B : ℕ}

def attempts : ℕ := 179200
abbrev Start := Digest × PublicParameter × Message × Randomness

def cells (B : ℕ) (x : Start) : Fin attempts ↪ AnalysisDom B :=
  ⟨fun i => scanCell ⟨x.1,x.2.1⟩ x.2.2.1 x.2.2.2 i.val,
    ScanBank.injective (by decide) _ _ _⟩

def miss (B : ℕ) (x : Start) : Set (AnalysisDom B → ShakeOutput) :=
  {T | ∀ i, ¬ Landed (parseIndex (T (cells B x i)))}

theorem miss_le (x : Start) :
    (uniformOfFintype (AnalysisDom B → ShakeOutput)).toOuterMeasure (miss B x) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 896 := by
  change (uniformOfFintype _).toOuterMeasure
    ((fun T => T ∘ cells B x) ⁻¹' {a | ∀ i, ¬ Landed (parseIndex (a i))}) ≤ _
  rw [← PMF.toOuterMeasure_map_apply, ByteQrom.Padded.uniform_restrict, toOuterMeasure_noLanding]
  have he : 1 - (2 ^ subtreeHeight : ℝ≥0∞) / 2 ^ totalHeight = (255 : ℝ≥0∞) / 256 := by
    change 1 - (2 ^ 20 : ℝ≥0∞) / 2 ^ 28 = _
    apply ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness) |>.mp
    have he : (2:ℝ≥0∞)^20 / 2^28 ≤ 1 := by
      rw [ENNReal.div_le_iff (by positivity) (by finiteness), one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    rw [ENNReal.toReal_sub_of_le he (by finiteness)]
    norm_num
  have h : ((255 : ℝ≥0∞) / 256)^200 ≤ 2⁻¹ := by
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ← one_div,
      ENNReal.div_le_iff (by positivity) (by finiteness), div_eq_mul_inv, mul_right_comm,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      one_mul]
    exact_mod_cast (show (255:ℕ)^200 * 2 ≤ 256^200 by decide +kernel)
  rw [he, show attempts = 200 * 896 by decide, pow_mul]
  exact pow_le_pow_left' h _

def bad (B : ℕ) : Set (AnalysisDom B → ShakeOutput) := ⋃ x, miss B x

theorem bad_le (B : ℕ) :
    (uniformOfFintype (AnalysisDom B → ShakeOutput)).toOuterMeasure (bad B) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 176 := by
  have hc : Fintype.card Start = 2^720 := by
    simp only [Start, Fintype.card_prod, Fintype.card_bitVec]
    decide +kernel
  refine (MeasureTheory.measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun x _ => miss_le x).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, Nat.cast_pow, Nat.cast_ofNat,
    show (896:ℕ) = 720 + 176 by decide, pow_add, ← mul_assoc, ← ENNReal.inv_pow,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

variable (T : AnalysisDom B → ShakeOutput) (sk : Seeded.SecretKey) (m : Message)

theorem prefix_eq {n a i : ℕ} (h : n ≤ a) (hi : i < n) (r : Randomness)
    (hit : Landed (parseIndex (T (scanCell ⟨sk.root,sk.parameter⟩ m r i)))) :
    simulateQ (tableImpl T) (Seeded.signDigestLoop sk m n r) =
    simulateQ (tableImpl T) (Seeded.signDigestLoop sk m a r) := by
  induction n generalizing a i r with
  | zero => omega
  | succ n ih =>
    cases a with
    | zero => omega
    | succ a =>
      have ht : simulateQ (tableImpl T) (Seeded.signAttempt sk m r) =
          pure (let idx := parseIndex (T (scanCell ⟨sk.root,sk.parameter⟩ m r 0))
                if Landed idx then some idx else none) := by
        unfold Seeded.signAttempt
        rw [simulateQ_bind]
        change simulateQ (tableImpl T) (liftM (HashesSpec.query (.inl
          (messageDigestInput sk.parameter sk.root m r))) : OracleComp HashesSpec HashOutput) >>= _ = _
        rw [simulateQ_spec_query]
        change pure (lowAnswer (T (domCell B .keccak
          (messageDigestInput sk.parameter sk.root m r)))) >>= _ = _
        rw [pure_bind]
        simp only [parseIndex, scanCell, show BitVec.ofNat digestBits 0 = (0 : Randomness) from rfl, add_zero]
        split <;> rw [simulateQ_pure]
      rw [Seeded.signDigestLoop, Seeded.signDigestLoop, simulateQ_bind, simulateQ_bind,
        ht, pure_bind, pure_bind]
      dsimp only
      split
      · rfl
      · rename_i miss₀
        cases i with
        | zero => simp [hit] at miss₀
        | succ i =>
          apply ih (by omega) (i := i) (by omega)
          simp only [scanCell, BitVec.ofNat_add, add_assoc, add_comm (1 : Randomness)] at hit ⊢
          exact hit

theorem digest_eq (good : T ∉ bad B) (r : Randomness) :
    simulateQ (tableImpl T) (Seeded.signDigestLoop sk m attempts r) =
    simulateQ (tableImpl T) (Seeded.signDigestLoop sk m digestAttemptLimit r) := by
  by_contra h
  apply good
  refine Set.mem_iUnion.mpr ⟨(sk.root,sk.parameter,m,r), fun i hi => h ?_⟩
  exact prefix_eq T sk m (by decide) i.isLt r hi

end leanSphincs.QuantumProof.ScanTail
