/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Statements.MultiUserQuantumSecurity
public import Proof.Quantum.Bytes.ManyAlignment

/-! # Multi-user strong unforgeability with independent work and round budgets

The simulation preserves parallel direct batches. Auxiliary users are simulated
sequentially, so their cost is added to work and depth. The target key is
selected by partitioning the final forgery, with no guess in the game.
-/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.QuantumBytes
open ByteQrom QuantumProof QuantumBound QuantumProof.AllHistory

variable {n B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

theorem Many.resources [Params] (b : Budget) {s w d h : ℕ}
    (hs : b.requests ≤ s) (hw : b.total ≤ w) (hd : b.rounds ≤ d)
    (hh : (n-1) * Rpm.Cost.keygenCost + s * (Rpm.Cost.keygenCost + Rpm.Cost.signCost) ≤ h) :
    Many.work n b ≤ w + h ∧ Many.depth n b ≤ d + h := by
  have ha := Nat.mul_le_mul_left (n-1) Aux.keyCost_le
  have hr := Nat.mul_le_mul hs Aux.replyCost_le
  unfold Many.work Many.depth
  omega

section
attribute [local instance] standardUsersKey

theorem standard_many_parallel (a : Adversary (Fin n) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (blocks : ℕ) (hb : blocks ≤ 2^24)
    (q d : ℕ) (hq : Many.work n b ≤ q) (hd : Many.depth n b ≤ d) :
    hashMass .standard a b ≤ n * rootBound (scanProfile blocks) q
      (Batch.weight (d + 812) (q + 812) * ((8340127982 / 10^9)/2)) := by
  unfold hashMass
  rw [← experiment_partition]
  refine (Finset.sum_le_sum fun j _ => Many.target_of_reduce KeyShape.standard wide j
    (decode .standard) .standard (agreement .standard) a b
    (rootBound (scanProfile blocks) q (Batch.weight (d + 812) (q + 812) * ((8340127982 / 10^9)/2))) ?_).trans
    (by simp)
  intro seeds
  let x := Many.reduce KeyShape.standard wide j seeds (decode .standard) a b
  have cap : ∀ pk, (x.main pk).Within q b.requests := fun pk =>
    (Many.reduce_within KeyShape.standard wide j seeds (decode .standard) a b pk).mono hq
  have hw : (scanProfile blocks).width ≤ digestAttemptLimit := by
    change 256 * blocks ≤ 2^32
    omega
  refine ByteQrom.finish KeyShape.standard
    (Swaps.root_stop_le_exch x (hw.trans (by rw [digestBits_eq]; decide)) cap)
    cap (scan_overflow x blocks hb) ?_
  refine (Many.cut KeyShape.standard wide j seeds (decode .standard) a b
    ⟨by decide, by decide⟩ hw Certificate.standard_parallel_mean).trans ?_
  unfold Batch.weight
  gcongr

theorem standard_parallel_64_full (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^72) (hd : b.rounds ≤ 2^40)
    (hs : b.requests ≤ 21760000) :
    hashMass .standard a b < ENNReal.ofReal (42263434 / 10^9) := by
  obtain ⟨h₁,h₂⟩ := Many.resources (n := 64) b (h := 373849346634011254) hs hw hd (by decide +kernel)
  refine (standard_many_parallel a b wide 37 (by decide) _ _ h₁ h₂).trans_lt ?_
  have ht := encloseRoot (scanProfile 37) 4722740332216279224950
    (Batch.weight (373850446145639030 + 812) (4722740332216279224950 + 812) * ((8340127982 / 10^9)/2))
    (1167918793898063914 / 10^24) (25696422485364454982630 / 10^24) (660366153 / 10^12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine lt_of_le_of_lt (mul_le_mul_right ht.le _) ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by norm_num)

theorem standard_parallel_64_short (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^80) (hd : b.rounds ≤ 2^40)
    (hs : b.requests ≤ 4096) :
    hashMass .standard a b < ENNReal.ofReal (2128955 / 10^9) := by
  obtain ⟨h₁,h₂⟩ := Many.resources (n := 64) b (h := 72000000000000) hs hw hd (by decide +kernel)
  refine (standard_many_parallel a b wide 37 (by decide) _ _ h₁ h₂).trans_lt ?_
  have ht := encloseRoot (scanProfile 37) 1208925819686629174706176
    (Batch.weight (73099511627776 + 812) (1208925819686629174706176 + 812) * ((8340127982 / 10^9)/2))
    (18685961074170280999 / 10^24) (5748888841349719318179 / 10^24) (33264920 / 10^12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine lt_of_le_of_lt (mul_le_mul_right ht.le _) ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by norm_num)

end

section
attribute [local instance] automatedUsersKey

theorem automated_many_parallel (a : Adversary (Fin n) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B)
    (q d : ℕ) (hq : Many.work n b ≤ q) (hd : Many.depth n b ≤ d) :
    hashMass .automated a b ≤ n * rootBound automated q
      (Batch.weight (d + 812) (q + 812) * ((8165926907 / 10^9)/2)) := by
  unfold hashMass
  rw [← experiment_partition]
  refine (Finset.sum_le_sum fun j _ => Many.target_of_reduce KeyShape.automated wide j
    (decode .automated) .automated (agreement .automated) a b
    (rootBound automated q (Batch.weight (d + 812) (q + 812) * ((8165926907 / 10^9)/2))) ?_).trans
    (by simp)
  intro seeds
  let x := Many.reduce KeyShape.automated wide j seeds (decode .automated) a b
  have cap : ∀ pk, (x.main pk).Within q b.requests := fun pk =>
    (Many.reduce_within KeyShape.automated wide j seeds (decode .automated) a b pk).mono hq
  refine ByteQrom.finish KeyShape.automated
    (Swaps.root_stop_le_exch x (by rw [digestBits_eq]; decide) cap)
    cap (Overflow.automated_le x) ?_
  refine (Many.cut KeyShape.automated wide j seeds (decode .automated) a b
    ⟨by decide, by decide⟩ (by decide) Certificate.automated_parallel_mean).trans ?_
  unfold Batch.weight
  gcongr

theorem automated_parallel_64_full (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^66) (hd : b.rounds ≤ 2^40)
    (hs : b.requests ≤ 2087040000) :
    hashMass .automated a b < ENNReal.ofReal (93161461 / 10^9) := by
  obtain ⟨h₁,h₂⟩ := Many.resources (n := 64) b (h := 36157372827049119744) hs hw hd (by decide +kernel)
  refine (automated_many_parallel a b wide _ _ h₁ h₂).trans_lt ?_
  have ht := encloseRoot automated 109944349121887326208
    (Batch.weight (36157373926560747520 + 812) (109944349121887326208 + 812) * ((8165926907 / 10^9)/2))
    (17931522509403467 / 10^24) (38152935020894340583872 / 10^24) (1455647819 / 10^12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine lt_of_le_of_lt (mul_le_mul_right ht.le _) ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by norm_num)

theorem automated_parallel_64_short (a : Adversary (Fin 64) (Wire B) (QuantumGame.Workspace B E))
    (b : Budget) (wide : 688 ≤ B) (hw : b.total ≤ 2^80) (hd : b.rounds ≤ 2^40)
    (hs : b.requests ≤ 4096) :
    hashMass .automated a b < ENNReal.ofReal (2072370 / 10^9) := by
  obtain ⟨h₁,h₂⟩ := Many.resources (n := 64) b (h := 72000000000000) hs hw hd (by decide +kernel)
  refine (automated_many_parallel a b wide _ _ h₁ h₂).trans_lt ?_
  have ht := encloseRoot automated 1208925819686629174706176
    (Batch.weight (73099511627776 + 812) (1208925819686629174706176 + 812) * ((8165926907 / 10^9)/2))
    (1880314677038340492 / 10^24) (5688530888496455072196 / 10^24) (32380780 / 10^12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine lt_of_le_of_lt (mul_le_mul_right ht.le _) ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by norm_num)

end

end leanSphincs.QuantumBytes
