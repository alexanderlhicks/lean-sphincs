/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Interface.Games
public import VCVio.Quantum.Oracle.Compressed.Oracle

/-!
# The XOR group on answer registers

The games add answers into the answer register by bitwise XOR (`QuantumGame.queryPerm`,
`leanSphincs.QuantumProof.xorPerm`). The generic oracle layer of VCVio and of
`Proof/Quantum/Generic` adds answers in an `AddCommGroup`: `Quantum.oracleUnitary`,
`Quantum.tableOracle`, `Quantum.purifiedRuntime`. On `BitVec n` the `AddCommGroup` instance of
Mathlib is addition modulo `2^n`, not XOR.

`XorWord n` is a type synonym of `BitVec n` whose `AddCommGroup` is XOR: zero is the zero word,
addition is `^^^`, and every word is its own negative. Being a separate type, it carries no second
`AddCommGroup` on `BitVec n`. With it:

* the game's coherent call is the additive oracle permutation (`queryPerm_eq_oracleEquiv`), and its
  relabelling gate is the additive oracle query (`relabel_queryPerm`);
* the runtime's XOR into the answer register from a table read off a control register is the
  additive table oracle (`xorPerm_eq_tableOracleEquiv`), whose relabelling gate is conjugation by
  `Quantum.tableOracle` (`branch_relabel_xorPerm`);
* splitting a full-width answer into its low 256 bits and its high bits (`splitAnswer`) is additive
  (`xorSplit`), so the wide answer register is the product of two XOR groups, as
  `Quantum.controlledSwapHi_xor_plus_invariant` requires.
-/

@[expose] public section

open Quantum Matrix

namespace leanSphincs.QuantumProof

/-! ## Words with the XOR group -/

/-- `n`-bit words with bitwise XOR as the group operation. -/
def XorWord (n : ℕ) : Type := BitVec n

namespace XorWord

variable {n : ℕ}

/-- The identification of a bit vector with its XOR word. -/
def ofBitVec : BitVec n ≃ XorWord n := Equiv.refl _

/-- Decidable equality of XOR words, that of bit vectors. -/
instance : DecidableEq (XorWord n) := inferInstanceAs (DecidableEq (BitVec n))

/-- XOR words are finite, as bit vectors are. -/
instance : Fintype (XorWord n) := inferInstanceAs (Fintype (BitVec n))

/-- XOR words are nonempty. -/
instance : Inhabited (XorWord n) := ⟨ofBitVec 0⟩

/-- The zero XOR word is the zero bit vector. -/
instance : Zero (XorWord n) := ⟨ofBitVec 0⟩

/-- Addition of XOR words is bitwise XOR. -/
instance : Add (XorWord n) := ⟨fun a b => ofBitVec (ofBitVec.symm a ^^^ ofBitVec.symm b)⟩

/-- Every XOR word is its own negative. -/
instance : Neg (XorWord n) := ⟨id⟩

/-- Subtraction of XOR words is bitwise XOR. -/
instance : Sub (XorWord n) := ⟨fun a b => ofBitVec (ofBitVec.symm a ^^^ ofBitVec.symm b)⟩

/-- The XOR group on `n`-bit words: the zero word, bitwise XOR, and every word its own negative. -/
instance : AddCommGroup (XorWord n) where
  add_assoc a b c := BitVec.xor_assoc (ofBitVec.symm a) (ofBitVec.symm b) (ofBitVec.symm c)
  zero_add a := BitVec.zero_xor (x := ofBitVec.symm a)
  add_zero a := BitVec.xor_zero (x := ofBitVec.symm a)
  add_comm a b := BitVec.xor_comm (ofBitVec.symm a) (ofBitVec.symm b)
  neg_add_cancel a := BitVec.xor_self (x := ofBitVec.symm a)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Addition of XOR words is bitwise XOR. -/
@[simp]
theorem ofBitVec_xor (a b : BitVec n) : ofBitVec (a ^^^ b) = ofBitVec a + ofBitVec b :=
  rfl

/-- The zero XOR word is the zero bit vector. -/
@[simp]
theorem ofBitVec_zero : ofBitVec (0 : BitVec n) = 0 :=
  rfl

/-- Every XOR word is its own negative. -/
@[simp]
theorem neg_eq (a : XorWord n) : -a = a :=
  rfl

end XorWord

/-! ## The coherent call and the runtime's XOR -/

variable [Params]

open QuantumGame

/-- The game's coherent call is the additive oracle permutation of the XOR group. -/
theorem queryPerm_eq_oracleEquiv {B : ℕ} (H : Port B → ShakeOutput) :
    queryPerm H = oracleEquiv (Y := XorWord shakeOutputBits) H :=
  rfl

/-- The relabelling gate of the game's coherent call is the additive oracle query of the XOR
group. -/
theorem relabel_queryPerm {B : ℕ} (H : Port B → ShakeOutput) :
    SubInstrument.relabel (queryPerm H) = oracleQuery (Y := XorWord shakeOutputBits) H := by
  rfl

/-- The runtime's XOR from a table read off the control register is the additive table oracle of
the XOR group. -/
theorem xorPerm_eq_tableOracleEquiv {X D : Type*} (r : D → X → ShakeOutput) :
    xorPerm r = tableOracleEquiv (Y := XorWord shakeOutputBits) r :=
  rfl

/-- The relabelling gate of the runtime's XOR is conjugation by the additive table oracle of the
XOR group. -/
theorem branch_relabel_xorPerm {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D]
    [DecidableEq D] (r : D → X → ShakeOutput) (u : Unit) :
    (SubInstrument.relabel (xorPerm r)).branch u =
      MatrixMap.conj (tableOracle (Y := XorWord shakeOutputBits) r) := by
  rw [SubInstrument.branch_relabel, xorPerm_eq_tableOracleEquiv]
  rfl

/-! ## The split of a full-width answer -/

/-- XOR commutes with the split of a full-width answer into its low and high bits. -/
theorem splitAnswer_xor (y y' : ShakeOutput) :
    splitAnswer (y ^^^ y') =
      ((splitAnswer y).1 ^^^ (splitAnswer y').1, (splitAnswer y).2 ^^^ (splitAnswer y').2) := by
  have hle := hashOutputBits_le_shakeOutputBits
  have hpow : 2 ^ shakeOutputBits = 2 ^ (shakeOutputBits - hashOutputBits) * 2 ^ hashOutputBits :=
    by rw [← pow_add, Nat.sub_add_cancel hle]
  have hdiv (z : ShakeOutput) :
      z.toNat / 2 ^ hashOutputBits < 2 ^ (shakeOutputBits - hashOutputBits) :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow]; exact z.isLt)
  refine Prod.ext ?_ (BitVec.eq_of_toNat_eq ?_)
  · exact BitVec.setWidth_xor
  · have h := hdiv (y ^^^ y')
    rw [BitVec.toNat_xor] at h
    simp only [splitAnswer, Equiv.coe_fn_mk, BitVec.toNat_ofNat, BitVec.toNat_xor,
      Nat.mod_eq_of_lt (hdiv _), Nat.mod_eq_of_lt h]
    exact Nat.xor_div_two_pow

/-- The split of a full-width answer into its low 256 bits and its high bits, as an isomorphism of
XOR groups. -/
def xorSplit : XorWord shakeOutputBits ≃+
    XorWord hashOutputBits × XorWord (shakeOutputBits - hashOutputBits) where
  toEquiv := splitAnswer
  map_add' y y' := splitAnswer_xor y y'

/-- The split is `splitAnswer`. -/
@[simp]
theorem xorSplit_apply (y : XorWord shakeOutputBits) : xorSplit y = splitAnswer y :=
  rfl

end leanSphincs.QuantumProof
