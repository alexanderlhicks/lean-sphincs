/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Arrivals
public import Proof.Seed.Keys
public import VCVio.Quantum.Oracle.OracleDisagreement

/-!
# The Kraus disagreement at a call of `direct`

At each call of `direct`, the reparametrized game reads the honest view and the disconnected game
`G1` reads the base table. Averaged over the uniform seeded register, the weight of the difference
of their Kraus operators on the state arriving at the `n`-th call of `direct` in `G1` is at most
`4 / 2 ^ 256` (`rankKrausWeight_disc_le`).

The proof masks both secret words by the same uniform 256-bit word `k`: the master seed by XOR and
the PRF part of the label of the key derivation by XOR (`Secrets.mask`). For each `k` this permutes
the uniform register, and the masked register agrees with the original off the secret words
(`Secrets.agree_mask`), so the state arriving at each call of `direct` does not depend on `k`
(`Secrets.Agree.arrival_compile`). The two tables differ only at the window ports that carry the
masked seed or are keyed by the masked PRF key (`Secrets.maskedSecretPorts`), and a port determines
the mask through the word it carries (`Secrets.eq_of_mem_maskedSecretPorts`). So VCVio's uniform
oracle-disagreement bound applies over the key space of the `2 ^ 256` masks.

## Main definitions

* `Secrets.mask d k`: the register `d` with both secret words masked by `k`.
* `Secrets.directDelta z`: the difference of the Kraus operators of the disconnected and the
  reparametrized games' fixed steps on the register value `z`.
* `Secrets.rankWeight a n z`: the weight of that difference at the `n`-th call of `direct` in the
  disconnected game on `z`.
-/

@[expose] public section

open Quantum Matrix
open scoped ENNReal Kronecker ComplexOrder

namespace leanSphincs.QuantumProof

open QuantumGame Security.SeedModel

variable [Params] {B : ℕ}

namespace Secrets

/-! ## Masking the secret words -/

/-- A mask of the master seed read as a mask of the PRF key: both are 256-bit words. -/
def prfMask (k : MasterSeed) : HashOutput := k

/-- XOR the mask `k` into the PRF part of an answer of the key derivation, keeping its public
parameter and the rest of its bits. -/
def maskKeyLabel (k : MasterSeed) (y : ShakeOutput) : ShakeOutput :=
  keysAnswer (keyParameter y) (keyPrf y ^^^ prfMask k) (keyRest y)

/-- Masking the PRF part of an answer twice by the same mask is the identity. -/
theorem maskKeyLabel_maskKeyLabel (k : MasterSeed) (y : ShakeOutput) :
    maskKeyLabel k (maskKeyLabel k y) = y := by
  obtain ⟨⟨p, u, r⟩, rfl⟩ := keysAnswer_bijective.2 y
  simp only [maskKeyLabel, keyParameter_keysAnswer, keyPrf_keysAnswer, keyRest_keysAnswer,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- The register `d` with both secret words masked by `k`: the master seed and the PRF part of the
label of the key derivation. -/
def mask (d : SeededReg B) (k : MasterSeed) : SeededReg B :=
  (d.1 ^^^ k, Function.update d.2.1 keysRole (maskKeyLabel k (d.2.1 keysRole)), d.2.2)

/-- Masking by a fixed `k` is an involution of the seeded register. -/
theorem mask_involutive (k : MasterSeed) :
    Function.Involutive fun d : SeededReg B => mask d k := by
  rintro ⟨S, lab, F⟩
  simp only [mask, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, Function.update_self,
    maskKeyLabel_maskKeyLabel, Function.update_idem, Function.update_eq_self]

/-- A masked register agrees with the register off the secret words. -/
theorem agree_mask (d : SeededReg B) (k : MasterSeed) : Agree (mask d k) d where
  base := rfl
  labels _ hr := Function.update_of_ne hr _ _
  parameter := by
    simp only [mask, Function.update_self, maskKeyLabel]
    exact keyParameter_keysAnswer _ _ _

/-! ## The ports that read a masked secret word -/

/-- The window ports whose cells carry the masked seed of `d` or are keyed by its masked PRF
key. -/
def maskedSecretPorts (d : SeededReg B) (k : MasterSeed) : Set (Port B) :=
  {x | windowCell x ∈ shakeSecretInputs (d.1 ^^^ k) ∨
    windowCell x ∈ keccakPrfInputs (keyPrf (d.2.1 keysRole) ^^^ prfMask k)}

/-- A window port reads the masked secret words of at most one mask: a SHAKE256 port determines
the masked seed it carries, and a Keccak-256 port the masked PRF key it is keyed by. -/
theorem eq_of_mem_maskedSecretPorts (d : SeededReg B) (x : Port B) (k l : MasterSeed)
    (hk : x ∈ maskedSecretPorts d k) (hl : x ∈ maskedSecretPorts d l) : k = l := by
  rcases hk with hk | hk <;> rcases hl with hl | hl
  · exact (BitVec.xor_right_inj _).mp (bytesLE_injective (n := 32) (hk.2.2.symm.trans hl.2.2))
  · exact (Set.disjoint_left.mp (disjoint_shakeSecretInputs_keccakPrfInputs _ _) hk hl).elim
  · exact (Set.disjoint_left.mp (disjoint_shakeSecretInputs_keccakPrfInputs _ _) hl hk).elim
  · exact (BitVec.xor_right_inj _).mp (bytesLE_injective (n := 32) (hk.2.2.symm.trans hl.2.2))

/-- The table that `direct` reads on the masked register: the base table if `disconnect` holds,
the honest view otherwise. -/
def maskedDirect (disconnect : Bool) (d : SeededReg B) (k : MasterSeed) :
    Port B → XorWord shakeOutputBits :=
  (seededView disconnect (mask d k)).direct

/-- Off the ports that read a masked secret word, the honest view of the masked register is its
base table. -/
theorem maskedDirect_eq_of_notMem (d : SeededReg B) (k : MasterSeed) (x : Port B)
    (hx : x ∉ maskedSecretPorts d k) : maskedDirect true d k x = maskedDirect false d k x := by
  have hn : keyedRole (mask d k).1 (keyPrf ((mask d k).2.1 keysRole)) (windowCell x) = none := by
    apply Option.not_isSome_iff_eq_none.mp
    rw [isSome_keyedRole_iff]
    simp only [mask, Function.update_self, maskKeyLabel]
    erw [keyPrf_keysAnswer]
    exact hx
  simp only [maskedDirect, seededView, SeededReg.view, honestTable, hn, Bool.false_eq_true,
    ↓reduceIte]
  rfl

/-! ## The disagreement at one call -/

/-- The difference of the Kraus operators of the disconnected and the reparametrized games' fixed
steps on the register value `z`. -/
noncomputable def directDelta (z : SeededReg B) (_ : SlotHistory) (i : GamePort)
    (r : (gameSpec B).Result i) :=
  (seededView true z).kraus i r - (seededView false z).kraus i r

/-- The difference of two table oracles beside the trivial register. -/
private theorem tableOracle_sub_tableOracle_unit (f g : Port B → XorWord shakeOutputBits) :
    (tableOracle (fun _ : Unit => f) - tableOracle (fun _ : Unit => g)) =
      (oracleUnitary f - oracleUnitary g) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  simp [tableOracle_apply, tableOracleEquiv_apply, kroneckerMap_apply, oracleUnitary_apply]

/-- Averaged over the mask, the Kraus disagreement of `direct` on a fixed input `ρ` is at most
`4 / 2 ^ 256` times its trace. -/
theorem mean_krausWeight_direct_le (d : SeededReg B) (h : SlotHistory)
    {ρ : Matrix ((Port B × XorWord shakeOutputBits) × Unit)
      ((Port B × XorWord shakeOutputBits) × Unit) ℂ} (hρ : ρ.PosSemidef) :
    Eager.mean (fun k => QuantumRuntime.krausWeight (spec := gameSpec B) (D := QReg.of Unit)
      (directDelta (mask d k) h) GamePort.direct ρ) ≤
        4 / 2 ^ 256 * ENNReal.ofReal ρ.trace.re := by
  have hu := uniform_oracle_disagreement_le (maskedDirect true d) (maskedDirect false d)
    (maskedSecretPorts d) (maskedDirect_eq_of_notMem d) (eq_of_mem_maskedSecretPorts d)
    (fun _ => ρ) ρ hρ (fun _ => hρ) (fun _ => by rw [sub_self]; exact PosSemidef.zero)
  refine (le_trans (le_of_eq ?_) hu).trans_eq ?_
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl fun k _ =>
      congrArg ((Fintype.card MasterSeed : ℝ≥0∞)⁻¹ * ·) ?_
    unfold QuantumRuntime.krausWeight
    refine (tsum_eq_single (show (gameSpec B).Result GamePort.direct from ()) fun u hu =>
      (hu (Subsingleton.elim (α := Unit) _ _)).elim).trans ?_
    change ENNReal.ofReal (MatrixMap.conj (tableOracle (fun _ : Unit => maskedDirect true d k) -
      tableOracle (fun _ : Unit => maskedDirect false d k)) ρ).trace.re = _
    rw [tableOracle_sub_tableOracle_unit]
  · rw [show Fintype.card MasterSeed = 2 ^ 256 from Fintype.card_bitVec _, Nat.cast_pow,
      Nat.cast_ofNat]

/-- Averaged over the mask, the Kraus disagreement at an arrival is at most `4 / 2 ^ 256` times
the trace of its input; it vanishes off `direct`. -/
theorem mean_arrivalKrausWeight_le (d : SeededReg B) (a : QueryArrival (gameSpec B) SlotHistory)
    {ρ : Matrix (a.input × Unit) (a.input × Unit) ℂ} (hρ : ρ.PosSemidef) :
    Eager.mean (fun k => QuantumRuntime.arrivalKrausWeight (D := QReg.of Unit)
      (directDelta (mask d k)) a ρ) ≤ 4 / 2 ^ 256 * ENNReal.ofReal ρ.trace.re := by
  have hw (k : MasterSeed) := QuantumRuntime.arrivalKrausWeight_eq (spec := gameSpec B)
    (D := QReg.of Unit) (directDelta (mask d k)) a ρ
  simp_rw [hw]
  clear hw
  by_cases hi : a.port = GamePort.direct
  · have hp := QuantumRuntime.posSemidef_callInput a.expose hρ
    have ht := QuantumRuntime.trace_callInput a.expose ρ
    generalize QuantumRuntime.callInput a.expose Unit ρ = σ at *
    rw [← ht]
    revert σ
    rw [hi]
    exact fun _ hσ _ => mean_krausWeight_direct_le d _ hσ
  · have hzero (k : MasterSeed) (r : (gameSpec B).Result a.port) :
        directDelta (mask d k) a.history a.port r = 0 :=
      sub_eq_zero.mpr (kraus_seededView_of_isDirect_eq_false _ _ _
        (Bool.eq_false_iff.mpr fun hh => hi ((isDirect_iff _).mp hh)))
    simp [Eager.mean, QuantumRuntime.krausWeight, hzero]

/-! ## Averages over the register and the mask -/

omit [Params] in
/-- A mean of values below `c` is below `c`. -/
private theorem mean_le_of_forall_le {K : Type} [Fintype K] [Nonempty K] {f : K → ℝ≥0∞}
    {c : ℝ≥0∞} (hf : ∀ k, f k ≤ c) : Eager.mean f ≤ c :=
  (Finset.sum_le_sum fun k _ => mul_le_mul_right (hf k) _).trans_eq (Eager.mean_const c)

omit [Params] in
/-- A mean of sums is the sum of the means. -/
private theorem mean_tsum {K : Type} {I : Type*} [Fintype K] (f : K → I → ℝ≥0∞) :
    Eager.mean (fun k => ∑' i, f k i) = ∑' i, Eager.mean fun k => f k i := by
  unfold Eager.mean
  simp_rw [← ENNReal.tsum_mul_left]
  exact (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm

/-- The mean over the uniform register is the mean over the register and an independent mask. -/
theorem mean_eq_mean_mask (f : SeededReg B → ℝ≥0∞) :
    Eager.mean f = Eager.mean fun d => Eager.mean fun k => f (mask d k) := by
  rw [Eager.mean_comm (fun d k => f (mask d k))]
  have he (k : MasterSeed) : Eager.mean (fun d => f (mask d k)) = Eager.mean f :=
    Equiv.sum_comp (mask_involutive k).toPerm
      fun d => (Fintype.card (SeededReg B) : ℝ≥0∞)⁻¹ * f d
  simp_rw [he]
  exact (Eager.mean_const _).symm

/-! ## The disagreement at a rank -/

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The trivial input of the compiled game beside the trivial register. -/
noncomputable def trivialInput : Matrix (Unit × Unit) (Unit × Unit) ℂ :=
  (SubState.basis ()).matrix ⊗ₖ (SubState.basis ()).matrix

/-- The Kraus disagreement at the `n`-th call of `direct` in the disconnected game on the register
value `z`. -/
noncomputable def rankWeight (a : Adversary B E) (n : ℕ) (z : SeededReg B) : ℝ≥0∞ :=
  QuantumRuntime.rankKrausWeight LocalSig.Interp.instruments isDirect (fun _ _ h => h)
    recordReply (SubState.basis ()) (s₀ := fun _ => (seededView true z).step)
    (directDelta z) (compile a z.keys.1) ⟨[]⟩ trivialInput n

/-- The rank weight on a masked register is the disagreement of the masked register on the
arrivals of the unmasked one. -/
theorem rankWeight_mask (a : Adversary B E) (n : ℕ) (d : SeededReg B) (k : MasterSeed) :
    rankWeight a n (mask d k) = ∑' b, QuantumRuntime.arrivalKrausWeight
      (D := QReg.of Unit) (directDelta (mask d k)) b
      ((arrival d (compile a d.keys.1) ⟨[]⟩ n).branch b trivialInput) := by
  rw [← (agree_mask d k).arrival_compile a ⟨[]⟩ n]
  exact (QuantumRuntime.rankKrausWeight_eq (spec := gameSpec B) (D := QReg.of Unit)
    LocalSig.Interp.instruments isDirect (fun _ _ h => h) recordReply (SubState.basis ())
    (s₀ := fun _ => (seededView true (mask d k)).step) (directDelta (mask d k))
    (compile a (mask d k).keys.1) ⟨[]⟩ trivialInput n).trans
    (DSubInstrument.branchWeight_eq_tsum _ _ _)

/-- The mean rank weight over the uniform register is at most `4 / 2 ^ 256`. -/
theorem mean_rankWeight_le (a : Adversary B E) (n : ℕ) :
    Eager.mean (rankWeight a n) ≤ 4 / 2 ^ 256 := by
  rw [mean_eq_mean_mask]
  refine mean_le_of_forall_le fun d => ?_
  simp_rw [rankWeight_mask]
  rw [mean_tsum]
  have hp : trivialInput.PosSemidef :=
    (SubState.basis ()).posSemidef.kronecker (SubState.basis ()).posSemidef
  have hi : ENNReal.ofReal trivialInput.trace.re = 1 := by
    simp [trivialInput, trace_kronecker, SubState.matrix_basis]
  have ht := (arrival d (compile a d.keys.1) ⟨[]⟩ n).isCPTNIFamily
  refine (tsum_le_tsum fun b =>
    mean_arrivalKrausWeight_le d b ((ht.isCP b).posSemidef hp)).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact (mul_le_mul_right (ht.tsum_ofReal_trace_re_le hp) _).trans_eq (by rw [hi, mul_one])

end Secrets

variable {E : Type} [Fintype E] [DecidableEq E]

/-- **The disagreement at a rank.** At each rank of `direct` in the disconnected game, the Kraus
disagreement between `direct` reading the honest view and `direct` reading the base table,
averaged over the uniform seeded register, is at most `4 / 2 ^ 256`: the two tables differ only at
the cells keyed by the seed or by the PRF key, and the state reaching the rank depends on neither.
-/
theorem rankKrausWeight_disc_le (a : Adversary B E) (n : ℕ) :
    ∑' key : SeededReg B, (Fintype.card (SeededReg B) : ℝ≥0∞)⁻¹ *
      QuantumRuntime.rankKrausWeight LocalSig.Interp.instruments isDirect (fun _ _ h => h)
        recordReply (SubState.basis ()) (s₀ := fun _ => (seededView true key).step)
        (fun _ i r => (seededView true key).kraus i r - (seededView false key).kraus i r)
        (compile a key.keys.1) ⟨[]⟩
        ((SubState.basis ()).matrix ⊗ₖ (SubState.basis ()).matrix) n ≤ 4 / 2 ^ 256 := by
  rw [tsum_fintype]
  exact Secrets.mean_rankWeight_le a n

end leanSphincs.QuantumProof
