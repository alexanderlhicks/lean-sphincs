/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Terminal.Chains

/-!
# Binding a Merkle path on a pruned graph

A matching node fixes both children in the indicated order. At the boundary
of the kept tree a surrogate cannot itself be reached by a verifier call.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.Terminal
open Security Concrete Completeness QuantumGame ScanBank
variable [Params] {B L : ℕ}
variable (v : Visible signatureLimit L) (h : SlotHistory) (f : AllowedTable v B)

open GraphCorrectness

def Reach (p : Position) := Planted p ∨ ∃ sp, surrogateAt p = some sp

noncomputable def label (p : Position) := answerLabel (v.labelAt v.revealed p)

theorem reach_planted (p : Position) (hr : Reach p)
    (b : HashInput) (hn : b.length ≠ 2 * hashBytes + 56) (hs : b.length ≤ 648)
    (he : read v h f p b = label v p) : Planted p := by
  by_contra hp
  obtain ⟨sp,hsp⟩ := hr.resolve_left hp
  have hb : (tweakableHashInput v.publicKey.parameter p.domain b).length ≤ 688 := by
    rw [tweakableHashInput_length_eq, hashBytes_eq]
    omega
  have hy := row_tweakable (B := B) v p hn hb
  rw [positionRow, ite_eq_right hp, hsp] at hy
  rw [read, truncateHash_routedAnswers v h f hb, label,
    show v.labelAt v.revealed p = v.surrogate sp by
      rw [← surrogatePosition_of_surrogateAt hsp, Visible.labelAt_surrogatePosition]] at he
  exact answerLabel_ne_of_row_surrogate v h f hy he

theorem pair_len (bit : Bool) (a b : Digest) :
    (orderedPayload bit a b).length = 36 := by
  have l (d : Digest) : (bytesLE hashBytes d).length = hashBytes := bytesLE_length _ _
  cases bit <;> simp only [orderedPayload, nodePayload, Bool.false_eq_true, ↓reduceIte,
    List.length_append, l] <;> rw [hashBytes_eq]

structure Path (N : ℕ) (dom : ℕ → ℕ → HashDomain) (i : ℕ) where
  pos : ∀ n, n ≤ N → Position
  sibling : ∀ n, n < N → Position
  domain : ∀ n (hn : n < N), (pos (n+1) hn).domain = dom (n+1) (i / 2 ^ (n+1))
  visible : ∀ n (hn : n < N), v.hiddenForbidden (pos (n+1) hn) =
    labelSet (v.labelAt v.revealed (pos (n+1) hn))
  children : ∀ n (hn : n < N), Planted (pos (n+1) hn) → Reach (pos n hn.le)
  payload : ∀ n (hn : n < N),
    (slots v (pos (n+1) hn)).flatMap (bytesLE hashBytes) =
      orderedPayload (i.testBit n) (label v (pos n hn.le)) (label v (sibling n hn))

theorem path_back {N : ℕ} {dom : ℕ → ℕ → HashDomain} {i : ℕ}
    (p : Path v N dom i) (path : ℕ → Digest) (d : Digest) (n : ℕ) (hn : n ≤ N)
    (hr : Reach (p.pos n hn))
    (he : merkleValue (routedAnswers v h f) v.publicKey.parameter dom i path d n =
      label v (p.pos n hn)) :
    Reach (p.pos 0 (Nat.zero_le _)) ∧ d = label v (p.pos 0 (Nat.zero_le _)) ∧
      ∀ j (hj : j < n), path j = label v (p.sibling j (hj.trans_le hn)) := by
  induction n with
  | zero =>
    exact ⟨hr,by simpa only [merkleValue, merkleFold, evalWithAnswerFn_pure] using he,
      fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    let b := orderedPayload (i.testBit n)
      (merkleValue (routedAnswers v h f) v.publicKey.parameter dom i path d n) (path n)
    rw [merkleValue_succ, merkleInput, ← p.domain n hn] at he
    have hl : b.length = 36 := pair_len _ _ _
    have ht := hashBytes_eq
    have hp := reach_planted v h f _ hr b (by omega) (by omega) he
    have hb := (bind_payload v h f _ hp (p.visible n hn) b (by omega) (by omega) he).2
    rw [p.payload] at hb
    obtain ⟨hx,hs⟩ := orderedPayload_injective _ hb
    obtain ⟨ha,hd,hh⟩ := ih (Nat.le_of_lt hn) (p.children n hn hp) hx
    refine ⟨ha,hd,fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact hh j hlt
    · exact hs

def ancestor {n : ℕ} (i : Fin (2 ^ n)) (j : ℕ) : Fin (2 ^ n) :=
  ⟨i.val / 2 ^ j, (Nat.div_le_self _ _).trans_lt i.isLt⟩

omit [Params] in
theorem ancestor_succ {n : ℕ} (i : Fin (2 ^ n)) (j : ℕ) :
    ancestor i (j+1) = ⟨(ancestor i j).val / 2,
      (Nat.div_le_self _ _).trans_lt (ancestor i j).isLt⟩ := by
  apply Fin.ext
  simp only [ancestor, Nat.pow_succ, Nat.div_div_eq_div_mul]

omit [Params] in
theorem ancestor_bit {n : ℕ} (i : Fin (2 ^ n)) (j : ℕ) :
    (ancestor i j).val.testBit 0 = i.val.testBit j := by
  simpa only [ancestor, Nat.zero_add] using (Nat.testBit_add i.val 0 j).symm

end leanSphincs.QuantumProof.Terminal
