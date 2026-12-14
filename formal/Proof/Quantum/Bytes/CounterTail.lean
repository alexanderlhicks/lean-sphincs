/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.PaddedAddress
public import Proof.Quantum.Terminal.Targets
public import Proof.Signing.Searches
public import Proof.Transfer.Keccak

/-!
# Simultaneous WOTS+C search bound for the two-hash table

A WOTS+C input consists of 58 prefix bytes and a four-byte counter.
A union bound over the prefixes covers all keys and adaptively chosen
messages on the same table. Only the counters within one row must be
independent. No claim about a permutation-generated table is used.
-/

@[expose] public section
open scoped ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
namespace leanSphincs.QuantumProof.CounterTail
open QuantumGame
variable [Params] {B : ℕ}

abbrev Prefix := Vector UInt8 58

def trials : ℕ := 768000

def cell (B : ℕ) (x : Prefix) : Fin trials ↪ AnalysisDom B where
  toFun i := domCell B .keccak (x.toList ++ bytesBE 4 (BitVec.ofNat 32 i.val))
  inj' := by
    intro i j h
    have he := congrArg (fun a : AnalysisDom B => a.2.bytes) h
    dsimp only at he
    rw [Terminal.domCell_bytes (by simp [bytesBE_length]),
        Terminal.domCell_bytes (by simp [bytesBE_length])] at he
    have hc := bytesBE_injective (List.append_cancel_left he)
    have hl (k : Fin trials) : k.val < 2^32 := k.isLt.trans_le (by decide)
    exact Fin.ext (by simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hl i),
      Nat.mod_eq_of_lt (hl j)] using congrArg BitVec.toNat hc)

def row (x : Prefix) (T : AnalysisDom B → ShakeOutput) (i : Fin trials) : HashOutput :=
  lowAnswer (T (cell B x i))

theorem row_uniform (x : Prefix) :
    (uniformOfFintype (AnalysisDom B → ShakeOutput)).map (row x) =
      uniformOfFintype (Fin trials → HashOutput) := by
  have h : (uniformOfFintype ShakeOutput).map lowAnswer = uniformOfFintype HashOutput := by
    rw [show lowAnswer = Prod.fst ∘ ⇑splitAnswer by funext y; exact (splitAnswer_fst y).symm,
      ← PMF.map_comp, uniformOfFintype_map_equiv, map_fst_uniformOfFintype]
  rw [show @row _ B x = (fun t i => lowAnswer (t i)) ∘
    (fun T : AnalysisDom B → ShakeOutput => T ∘ cell B x) from rfl,
    ← PMF.map_comp, ByteQrom.Padded.uniform_restrict, map_uniformOfFintype_pi h]

abbrev accepts (u : HashOutput) : Prop := (TargetSum.decodeOutput u).isSome = true

def miss (B : ℕ) (x : Prefix) : Set (AnalysisDom B → ShakeOutput) :=
  {T | ∀ i, ¬ accepts (row x T i)}

theorem miss_le (x : Prefix) :
    (uniformOfFintype (AnalysisDom B → ShakeOutput)).toOuterMeasure (miss B x) ≤
      ((1719 : ℝ≥0∞) / 1720) ^ trials := by
  classical
  change (uniformOfFintype _).toOuterMeasure
    (row x ⁻¹' {a | ∀ i, ¬ accepts (a i)}) ≤ _
  rw [← PMF.toOuterMeasure_map_apply, row_uniform, toOuterMeasure_uniformOfFintype,
    Fintype.card_congr (Equiv.subtypePiEquivPi
      (β := fun _ : Fin trials => HashOutput) (p := fun _ y => ¬ accepts y))]
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, ENNReal.inv_pow, ← mul_pow]
  apply pow_le_pow_left'
  have ha : Signing.codeWords * 2^112 ≤ Fintype.card {u : HashOutput // accepts u} := by
    rw [Fintype.card_subtype]
    exact Signing.codeWords_mul_le_card_accepting
  rw [Fintype.card_subtype_compl, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by simp) (by simp), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  have hc : Fintype.card HashOutput = 2^256 := by simp [hashOutputBits]
  have ht : (2^256 - Signing.codeWords * 2^112) * 1720 ≤ 1719 * 2^256 := by decide +kernel
  rw [hc]
  exact_mod_cast (Nat.mul_le_mul_right 1720 (Nat.sub_le_sub_left ha (2^256))).trans ht

theorem miss_small (x : Prefix) :
    (uniformOfFintype (AnalysisDom B → ShakeOutput)).toOuterMeasure (miss B x) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 640 := by
  have h : ((1719 : ℝ≥0∞) / 1720)^1200 ≤ 2⁻¹ := by
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ← one_div, ENNReal.div_le_iff (by positivity) (by finiteness),
      div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      one_mul]
    exact_mod_cast (show (1719:ℕ)^1200 * 2 ≤ 1720^1200 by decide +kernel)
  refine (miss_le x).trans ?_
  rw [show trials = 1200 * 640 by decide, pow_mul]
  exact pow_le_pow_left' h _

def bad (B : ℕ) : Set (AnalysisDom B → ShakeOutput) := ⋃ x, miss B x

theorem bad_le (B : ℕ) :
    (uniformOfFintype (AnalysisDom B → ShakeOutput)).toOuterMeasure (bad B) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 176 := by
  refine (MeasureTheory.measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun x _ => miss_small x).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Transfer.card_vector_uInt8,
    show (256:ℕ)^58 = 2^464 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat,
    show (640:ℕ) = 464 + 176 by decide, pow_add, ← mul_assoc, ← ENNReal.inv_pow,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

/-- Every well-sized encoding message has a successful search prefix,
even if the parameter, address and message depend on the entire table. -/
theorem exists_counter {T : AnalysisDom B → ShakeOutput} (good : T ∉ bad B)
    (P : PublicParameter) (l : Layer) (t : TreeIndex) (j : LeafIndex)
    (m : HashInput) (hm : m.length = hashBytes) :
    ∃ i < trials, accepts (lowAnswer (T (domCell B .keccak
      (Completeness.encodeInput P l t j m i)))) := by
  let a := tweakableHashInput P (.encoding l t j) m
  have ha : a.length = 58 := by
    unfold a
    rw [Security.tweakableHashInput_length', hm, hashBytes_eq]
  let x : Prefix := ⟨a.toArray, by simp [ha]⟩
  have hn : T ∉ miss B x := fun h => good (Set.mem_iUnion.mpr ⟨x,h⟩)
  by_contra! h
  apply hn
  intro i
  have e : cell B x i = domCell B .keccak (Completeness.encodeInput P l t j m i.val) := by
    change domCell B .keccak (x.toList ++ bytesBE 4 (BitVec.ofNat 32 i.val)) = _
    have hx : x.toList = a := by simp [x, Vector.toList]
    rw [hx]
    simp only [a, Completeness.encodeInput, tweakableHashInput, List.append_assoc, counterBits]
  rw [row, e]
  exact h i.val i.isLt

open OracleComp OracleSpec Concrete

variable (T : AnalysisDom B → ShakeOutput) (P : PublicParameter) (l : Layer)
  (t : TreeIndex) (j : LeafIndex) (s : MasterSeed) (m : HashInput)

theorem encode_at (k : ℕ) :
    simulateQ (tableImpl T) (encode P l t j m (BitVec.ofNat counterBits k) :
      OracleComp HashesSpec (Option Encoding)) =
    pure (TargetSum.decodeOutput (lowAnswer (T (domCell B .keccak
      (Completeness.encodeInput P l t j m k))))) := by
  unfold encode
  rw [simulateQ_bind]
  change simulateQ (tableImpl T) (liftM (HashesSpec.query (.inl
    (Completeness.encodeInput P l t j m k))) : OracleComp HashesSpec HashOutput) >>= _ = _
  rw [simulateQ_spec_query]
  change pure _ >>= _ = _
  rw [pure_bind, simulateQ_pure]
  rfl

theorem prefix_eq {n a i k : ℕ} (h : n ≤ a) (lo : k ≤ i) (hi : i < k+n)
    (hit : accepts (lowAnswer (T (domCell B .keccak (Completeness.encodeInput P l t j m i))))) :
    simulateQ (tableImpl T) (Seeded.otsSignFrom P l t j s m n k) =
    simulateQ (tableImpl T) (Seeded.otsSignFrom P l t j s m a k) := by
  induction n generalizing k a with
  | zero => omega
  | succ n ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [Seeded.otsSignFrom, Seeded.otsSignFrom, simulateQ_bind, simulateQ_bind,
        encode_at, pure_bind, pure_bind]
      cases he : TargetSum.decodeOutput (lowAnswer
        (T (domCell B .keccak (Completeness.encodeInput P l t j m k)))) with
      | some _ => rfl
      | none =>
        have hne : k ≠ i := by
          rintro rfl
          simp [accepts, he] at hit
        exact ih (by omega) (by omega) (by omega)

/-- On a single good table, the first successful counter and every returned
chain value agree with the original WOTS+C signer. -/
theorem otsSign_eq (good : T ∉ bad B) (hm : m.length = hashBytes) :
    simulateQ (tableImpl T) (Seeded.otsSignFrom P l t j s m trials 0) =
    simulateQ (tableImpl T) (Seeded.otsSign P l t j s m) := by
  obtain ⟨i,hi,hit⟩ := exists_counter good P l t j m hm
  exact prefix_eq T P l t j s m (i := i) (by decide) (Nat.zero_le _) (by simpa) hit

end leanSphincs.QuantumProof.CounterTail
