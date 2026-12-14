/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.AuxiliaryCost
public import Statements.RootSecurity

/-!
# Strong forgery under a shared pair of quantum random oracles

Each of n users has an independent seed. The reduction charges the non-target
public keys and the work of regenerating and signing under non-target keys.
The query window must admit the honest algorithms. The estimate serializes
batches, and the factor n is a sum over the final target of the forgery.
-/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.QuantumBytes
open ByteQrom QuantumProof QuantumBound QuantumProof.AllHistory

variable {n B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

section
attribute [local instance] standardUsersKey

/-- Work bound for standard users, at any admissible comparison length and block count. -/
theorem standard_many_of_le (a : Adversary (Fin n) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (k blocks : ℕ) (hblocks : blocks ≤ 2^24)
    (q : ℕ) (hw : Many.work n b ≤ q) :
    hashMass .standard a b ≤ n * rootBound (scanProfile blocks) q
      (curved k (q + verifyCalls) (6135785405 / 10^9)) := by
  refine Many.hashMass_le KeyShape.standard wide (decode .standard) .standard
    (agreement .standard) a b _ ?_
  intro x cap₀
  have cap : ∀ pk, (x.main pk).Within q b.requests := fun pk => (cap₀ pk).mono hw
  have hw : (scanProfile blocks).width ≤ digestAttemptLimit := by
    change 256 * blocks ≤ 2^32
    omega
  exact ByteQrom.finish KeyShape.standard
    (Swaps.root_stop_le_exch x (hw.trans (by rw [digestBits_eq]; decide)) cap)
    cap (scan_overflow x blocks hblocks)
    (serial_cut KeyShape.standard ⟨by decide, by decide⟩ cap k hw
      Certificate.standard_serial_mean)

theorem standard_many (a : Adversary (Fin n) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (k blocks : ℕ) (hblocks : blocks ≤ 2^24) :
    hashMass .standard a b ≤ n * rootBound (scanProfile blocks) (Many.work n b)
      (curved k (Many.work n b + verifyCalls) (6135785405 / 10^9)) :=
  standard_many_of_le a b wide k blocks hblocks _ le_rfl

/-- Sixty-four keys, 2^64 direct hash points and the full signing lifetime on every key. -/
theorem standard_many_64 (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^64) (hs : b.requests ≤ 64 * 340000) :
    hashMass .standard a b < ENNReal.ofReal (6237204 / 10^9) := by
  let q : ℕ := 18820593420343562870
  have hc : Many.work 64 b ≤ q := by
    refine (Aux.work_le 64 b).trans ((Nat.add_le_add_left
      (Nat.add_le_add hw (Nat.mul_le_mul_right _ hs)) _).trans ?_)
    decide +kernel
  refine (standard_many_of_le a b wide 12 37 (by decide) q hc).trans_lt ?_
  have ht := encloseRoot (scanProfile 37) q
    (curved 12 (q + verifyCalls) (6135785405 / 10^9))
    (73727968856962713982549113000 / 10^36) (9871921922628038482215798327977528 / 10^36)
    (97456299 / 10^12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine lt_of_le_of_lt (mul_le_mul_right ht.le _) ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by norm_num)

end

section
attribute [local instance] automatedUsersKey

/-- Work bound for automated users, with all digest indices kept. -/
theorem automated_many_of_le (a : Adversary (Fin n) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (k : ℕ)
    (q : ℕ) (hw : Many.work n b ≤ q) :
    hashMass .automated a b ≤ n * rootBound automated q
      (curved k (q + verifyCalls) (6039929382 / 10^9)) := by
  refine Many.hashMass_le KeyShape.automated wide (decode .automated) .automated
    (agreement .automated) a b _ ?_
  intro x cap₀
  have cap : ∀ pk, (x.main pk).Within q b.requests := fun pk => (cap₀ pk).mono hw
  exact ByteQrom.finish KeyShape.automated
    (Swaps.root_stop_le_exch x (by rw [digestBits_eq]; decide) cap) cap
    (Overflow.automated_le x)
    (serial_cut KeyShape.automated ⟨by decide, by decide⟩ cap k (by decide)
      Certificate.automated_serial_mean)

theorem automated_many (a : Adversary (Fin n) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (k : ℕ) :
    hashMass .automated a b ≤ n * rootBound automated (Many.work n b)
      (curved k (Many.work n b + verifyCalls) (6039929382 / 10^9)) :=
  automated_many_of_le a b wide k _ le_rfl

/-- Sixty-four keys, 2^64 direct hash points and the full signing lifetime on every key. -/
theorem automated_many_64 (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^64) (hs : b.requests ≤ 64 * 32610000) :
    hashMass .automated a b < ENNReal.ofReal (51668603 / 10^9) := by
  let q : ℕ := 54604116900758671360
  have hc : Many.work 64 b ≤ q := by
    refine (Aux.work_le 64 b).trans ((Nat.add_le_add_left
      (Nat.add_le_add hw (Nat.mul_le_mul_right _ hs)) _).trans ?_)
    decide +kernel
  refine (automated_many_of_le a b wide 12 q hc).trans_lt ?_
  have ht := encloseRoot automated q
    (curved 12 (q + verifyCalls) (6039929382 / 10^9))
    (12636983059778064780004345891 / 10^36) (28413398164606515925881724083281208 / 10^36)
    (807321914 / 10^12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine lt_of_le_of_lt (mul_le_mul_right ht.le _) ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by norm_num)

end

end leanSphincs.QuantumBytes
