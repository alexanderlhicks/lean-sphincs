/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Statements.QuantumSecurity
public import Proof.Quantum.Bytes.Transfer

/-!
# Single-key strong unforgeability of the byte algorithms in the two-hash QROM

The game enforces total points, sequential rounds, maximum width and signing requests.
Signing and verification use the byte algorithms of `Spec.Gen` instantiated with two
independent ideal hash functions. The serial simulation charges the sum of batch widths,
bounded by `min points (rounds * width)`. Its bound can be loose at large widths.
-/

@[expose] public section
open scoped ENNReal
namespace leanSphincs.ByteQrom
open QuantumProof QuantumBound
variable {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

section
attribute [local instance] standardUsersKey

variable (a : Attacker B E) (b : Budget)

/-- Success for any budget and block schedule using one serial call per lane. -/
theorem standard_le (k : ℕ) :
    advantage .standard a b ≤ ENNReal.ofReal (bound standard k (max 1 b.total)) := by
  refine (advantage_le .standard a b).trans
    (standard_advantage_le _ (s := b.requests) (fun pk => ?_) (by omega) k)
  exact ((a.main (Spec.encPublicKey pk)).within (decode .standard) b).mono (le_max_right _ _)

/-- The common refined budget for standard users, with arbitrary candidate bytes. -/
theorem standard_refined (hq : b.total ≤ qromRefinedQueryCap) :
    advantage .standard a b < 499371 / 1000000 := by
  refine (advantage_le .standard a b).trans_lt
    (qrom_standardUsers_refined_bound _ (s := b.requests) (fun pk => ?_) hq)
  exact (a.main (Spec.encPublicKey pk)).within (decode .standard) b

/-- The standard user's individual half-success guarantee. -/
theorem standard_lt_half (hq : b.total ≤ qromStandardQueryCap) :
    advantage .standard a b < 1 / 2 := by
  refine (advantage_le .standard a b).trans_lt
    (qrom_standardUsers_profile_lt_half _ (s := b.requests) (fun pk => ?_) hq)
  exact (a.main (Spec.encPublicKey pk)).within (decode .standard) b

/-- Explicit bound through 2^64 total tagged calls. -/
theorem standard_64 (hq : b.total ≤ 2 ^ 64) :
    advantage .standard a b < 2487 / 1000000 := by
  have h := standard_advantage_le (a.compile (decode .standard) b)
    (fun pk => ((a.main (Spec.encPublicKey pk)).within (decode .standard) b).mono hq)
    (by decide) 12
  have hb := below_millionths (n := 2487) (by decide) h
    (numeric (s := 67882 / 10 ^ 12) (r := 4986913 / 10 ^ 8) (by decide +kernel))
  norm_num at hb ⊢
  exact (advantage_le .standard a b).trans_lt hb

end

section
attribute [local instance] automatedUsersKey

variable (a : Attacker B E) (b : Budget)

/-- Success for any budget and block schedule using one serial call per lane. -/
theorem automated_le (k : ℕ) :
    advantage .automated a b ≤ ENNReal.ofReal (bound automated k (max 1 b.total)) := by
  refine (advantage_le .automated a b).trans
    (automated_advantage_le _ (s := b.requests) (fun pk => ?_) (by omega) k)
  exact ((a.main (Spec.encPublicKey pk)).within (decode .automated) b).mono (le_max_right _ _)

/-- The common refined budget for automated users, with arbitrary candidate bytes. -/
theorem automated_refined (hq : b.total ≤ qromRefinedQueryCap) :
    advantage .automated a b < 498640 / 1000000 := by
  refine (advantage_le .automated a b).trans_lt
    (qrom_automatedUsers_refined_bound _ (s := b.requests) (fun pk => ?_) hq)
  exact (a.main (Spec.encPublicKey pk)).within (decode .automated) b

/-- The automated user's individual half-success guarantee. -/
theorem automated_lt_half (hq : b.total ≤ qromAutomatedQueryCap) :
    advantage .automated a b < 1 / 2 := by
  refine (advantage_le .automated a b).trans_lt
    (qrom_automatedUsers_profile_lt_half _ (s := b.requests) (fun pk => ?_) hq)
  exact (a.main (Spec.encPublicKey pk)).within (decode .automated) b

/-- Explicit bound through 2^64 total tagged calls. -/
theorem automated_64 (hq : b.total ≤ 2 ^ 64) :
    advantage .automated a b < 376 / 1000000 := by
  have h := automated_advantage_le (a.compile (decode .automated) b)
    (fun pk => ((a.main (Spec.encPublicKey pk)).within (decode .automated) b).mono hq)
    (by decide) 12
  have hb := below_millionths (n := 376) (by decide) h
    (numeric (s := 7345 / 10 ^ 12) (r := 1937606 / 10 ^ 8) (by decide +kernel))
  norm_num at hb ⊢
  exact (advantage_le .automated a b).trans_lt hb

end

end leanSphincs.ByteQrom
