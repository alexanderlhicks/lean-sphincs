/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Game
public import Proof.Quantum.Hops.Certified

/-!
# leanSPHINCS: strong unforgeability against quantum adversaries

The game is `Proof/Quantum/Game.lean`: Keccak-256 and SHAKE256 are independent random functions,
the adversary calls them coherently on any finite byte window and requests classical signatures.
For either key, an adversary that makes at most `qromHalfSuccessQueryCap` direct hash calls,
classical or coherent, on every path forges with probability below one half. Signing requests are
unbounded in the hypothesis; a winning transcript has at most `signatureLimit` of them. The
honest parties' hash calls are not charged. The refined theorems certify the same game through
`qromRefinedQueryCap`. The profile-specific caps use 4096 comparison blocks.
-/

@[expose] public section

namespace leanSphincs

open QuantumGame

/-- `⌊1.26 · 2⁷⁰⌋` direct hash calls, about `2^70.33`. -/
abbrev qromHalfSuccessQueryCap : ℕ := 1487545442103938242314

/-- `⌊1.278 · 2⁷⁰⌋` direct hash calls, about `2^70.354`. -/
abbrev qromRefinedQueryCap : ℕ := 1278 * 2 ^ 70 / 1000

theorem qromRefinedQueryCap_eq : qromRefinedQueryCap = QuantumProof.refinedCap := by
  decide +kernel

section standardUsers

attribute [local instance] standardUsersKey

/-- About `2^70.35505` direct hash calls for the standard profile. -/
abbrev qromStandardQueryCap : ℕ := QuantumProof.standardCap

/-- Half-success guarantee at the standard profile's individual budget. -/
theorem qrom_standardUsers_profile_lt_half {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ qromStandardQueryCap) :
    advantage a < 1 / 2 :=
  QuantumProof.below_half
    (QuantumProof.standard_advantage_le a (fun pk => (cap pk).mono hq) (by decide) 12)
    QuantumProof.bound_standardCap

/-- Explicit success bound at the common refined query budget. -/
theorem qrom_standardUsers_refined_bound {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ qromRefinedQueryCap) :
    advantage a < 499371 / 1000000 :=
  QuantumProof.standard_success a cap (hq.trans_eq qromRefinedQueryCap_eq)

/-- The standard users' key: below one half at `qromRefinedQueryCap` direct calls. -/
theorem qrom_standardUsers_refined_lt_half {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ qromRefinedQueryCap) :
    advantage a < 1 / 2 :=
  QuantumProof.standard_lt_half a cap (hq.trans_eq qromRefinedQueryCap_eq)

/-- The standard users' key: below one half at `qromHalfSuccessQueryCap` direct calls. -/
theorem qrom_standardUsers_lt_half {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ qromHalfSuccessQueryCap) :
    advantage a < 1 / 2 :=
  qrom_standardUsers_refined_lt_half a cap (hq.trans (by decide +kernel))

end standardUsers

section automatedUsers

attribute [local instance] automatedUsersKey

/-- About `2^70.35639` direct hash calls for the automated profile. -/
abbrev qromAutomatedQueryCap : ℕ := QuantumProof.automatedCap

/-- Half-success guarantee at the automated profile's individual budget. -/
theorem qrom_automatedUsers_profile_lt_half {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ qromAutomatedQueryCap) :
    advantage a < 1 / 2 :=
  QuantumProof.below_half
    (QuantumProof.automated_advantage_le a (fun pk => (cap pk).mono hq) (by decide) 12)
    QuantumProof.bound_automatedCap

/-- Explicit success bound at the common refined query budget. -/
theorem qrom_automatedUsers_refined_bound {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ qromRefinedQueryCap) :
    advantage a < 498640 / 1000000 :=
  QuantumProof.automated_success a cap (hq.trans_eq qromRefinedQueryCap_eq)

/-- The automated users' key: below one half at `qromRefinedQueryCap` direct calls. -/
theorem qrom_automatedUsers_refined_lt_half {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ qromRefinedQueryCap) :
    advantage a < 1 / 2 :=
  QuantumProof.automated_lt_half a cap (hq.trans_eq qromRefinedQueryCap_eq)

/-- The automated users' key: below one half at `qromHalfSuccessQueryCap` direct calls. -/
theorem qrom_automatedUsers_lt_half {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Adversary B E) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ qromHalfSuccessQueryCap) :
    advantage a < 1 / 2 :=
  qrom_automatedUsers_refined_lt_half a cap (hq.trans (by decide +kernel))

end automatedUsers

end leanSphincs
