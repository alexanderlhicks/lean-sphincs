/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Support
public import Proof.Quantum.Numerics

/-!
# Overflow at each signing lifetime

The standard profile uses 8192 digest cells per row. The automated profile keeps
every digest index and its one-cell scan has zero overflow mass.
-/

@[expose] public section
open scoped ENNReal

namespace leanSphincs.QuantumProof.Overflow
open QuantumGame QuantumBound

variable {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

section Standard
local instance : Params := standardUsersKey

theorem standard_le (a : Adversary B E) :
    P_exch a standard.width ≤ P_cut a standard.width + ENNReal.ofReal standard.overflow := by
  have hw : standard.width ≤ 2 ^ digestBits := by rw [digestBits_eq]; decide
  refine (exch_le_cut a KeyShape.standard.totalHeight_eq hw).trans ?_
  refine add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _
  change (340000 : ℕ) * (1 - (2 : ℝ) ^ 20 / 2 ^ 28) ^ 8192 ≤ _
  rw [show (1 - (2 : ℝ) ^ 20 / 2 ^ 28) = 255 / 256 by norm_num]
  exact_mod_cast overflow_standard

end Standard

section Automated
local instance : Params := automatedUsersKey

theorem automated_le (a : Adversary B E) :
    P_exch a automated.width ≤ P_cut a automated.width + ENNReal.ofReal automated.overflow := by
  have hw : automated.width ≤ 2 ^ digestBits := by rw [digestBits_eq]; decide
  refine (exch_le_cut a KeyShape.automated.totalHeight_eq hw).trans ?_
  refine add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _
  change (32610000 : ℕ) * (1 - (2 : ℝ) ^ 28 / 2 ^ 28) ^ 1 ≤ _
  norm_num [automated]

end Automated
end leanSphincs.QuantumProof.Overflow
