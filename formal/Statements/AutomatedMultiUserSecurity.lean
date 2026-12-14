/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.AutomatedCost
public import Statements.ParallelMultiUserSecurity

/-! # Automated multi-user bounds with one randomizer attempt

Every digest index is retained, so the auxiliary signers never retry the
randomizer search. All three WOTS+C searches retain their full costs.
-/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.QuantumBytes
open ByteQrom QuantumProof QuantumBound QuantumProof.AllHistory

variable {n B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

attribute [local instance] automatedUsersKey

theorem Many.automated_resources (b : Budget) {s w d h : ℕ}
    (hs : b.requests ≤ s) (hw : b.total ≤ w) (hd : b.rounds ≤ d)
    (hh : (n-1) * Rpm.Cost.keygenCost + s * (Rpm.Cost.keygenCost + Rpm.Cost.automatedCost) ≤ h) :
    Many.work n b ≤ w + h ∧ Many.depth n b ≤ d + h := by
  have ha := Nat.mul_le_mul_left (n-1) Aux.keyCost_le
  have hr := Nat.mul_le_mul hs Aux.automated_reply_le
  unfold Many.work Many.depth
  omega

theorem automated_many_64_one_attempt (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^64) (hs : b.requests ≤ 64 * 32610000) :
    hashMass .automated a b < ENNReal.ofReal (36100159 / 10^9) := by
  let q : ℕ := 45640348357401871360
  have hc : Many.work 64 b ≤ q :=
    (Many.automated_resources (n := 64) b (h := 27193604283692319744) hs hw
      (le_refl b.rounds) (by decide +kernel)).1
  refine (automated_many_of_le a b wide 12 q hc).trans_lt ?_
  have ht := encloseRoot automated q
    (curved 12 (q + verifyCalls) (6039929382 / 10^9))
    (11553276964332064831353034370 / 10^36) (23750040604369097744396473731105949 / 10^36)
    (56406497750 / 10^14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine lt_of_le_of_lt (mul_le_mul_right ht.le _) ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by norm_num)

theorem automated_parallel_64_full_one_attempt (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^66) (hd : b.rounds ≤ 2^40)
    (hs : b.requests ≤ 2087040000) :
    hashMass .automated a b < ENNReal.ofReal (64353358 / 10^9) := by
  obtain ⟨h₁,h₂⟩ := Many.automated_resources (n := 64) b
    (h := 27193604283692319744) hs hw hd (by decide +kernel)
  refine (automated_many_parallel a b wide _ _ h₁ h₂).trans_lt ?_
  have ht := encloseRoot automated 100980580578530526208
    (Batch.weight (27193605383203947520 + 812) (100980580578530526208 + 812) * ((8165926907 / 10^9)/2))
    (17185004139268961086621151891 / 10^36) (31709937314028801707259614900338459 / 10^36)
    (100552121434 / 10^14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine lt_of_le_of_lt (mul_le_mul_right ht.le _) ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by norm_num)

theorem automated_parallel_64_short_one_attempt (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^80) (hd : b.rounds ≤ 2^40)
    (hs : b.requests ≤ 4096) :
    hashMass .automated a b < ENNReal.ofReal (1544626 / 10^9) := by
  obtain ⟨h₁,h₂⟩ := Many.automated_resources (n := 64) b
    (h := 53378962182144) hs hw hd (by decide +kernel)
  refine (automated_many_parallel a b wide _ _ h₁ h₂).trans_lt ?_
  have ht := encloseRoot automated 1208925819668008136888320
    (Batch.weight (54478473809920 + 812) (1208925819668008136888320 + 812) * ((8165926907 / 10^9)/2))
    (1880314677023859284426838597443 / 10^36) (4910835075785674514011281256958141 / 10^36)
    (2413477251 / 10^14)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine lt_of_le_of_lt (mul_le_mul_right ht.le _) ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by norm_num)

end leanSphincs.QuantumBytes
