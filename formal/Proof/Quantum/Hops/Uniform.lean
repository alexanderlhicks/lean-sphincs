/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Layout

/-!
# Uniformity of unused scan coordinates

A matrix with equal rows on register values agreeing off a set of cells is
fixed by their joint uniform projector. This applies to the key-generation
fiber at each public key, including its off-diagonal entries.
-/

@[expose] public section
open Matrix Quantum Exchange SliceOccupancy
open scoped ENNReal Kronecker ComplexOrder
namespace leanSphincs.QuantumProof.ScanLayout
open QuantumGame

section Project
variable {X Y G D A : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype G] [DecidableEq G] [Fintype D] [Fintype A] [DecidableEq A]

theorem sum_uniform (T : Finset X) (f : X → Y) :
    ∑ g, intervalUniform T f g = 1 := by
  simp only [intervalUniform, piKron_apply]
  rw [← Fintype.prod_sum fun x y => (if x ∈ T then uniformProj Y else 1) (f x) y]
  refine Finset.prod_eq_one fun x _ => ?_
  by_cases h : x ∈ T
  · simp only [h, ↓reduceIte, uniformProj_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · simp [h, Matrix.one_apply]

omit [Nonempty Y] in
theorem off_eq {T : Finset X} {f g : X → Y} (hne : intervalUniform T f g ≠ 0) :
    ∀ x ∉ T, f x = g x := by
  intro x hx
  by_contra h
  apply hne
  rw [intervalUniform, piKron_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx, h])

def Blind (e : D ≃ (X → Y) × G) (T : Finset X) (ρ : Matrix (A × D) (A × D) ℂ) : Prop :=
  ∀ d d', (e d).2 = (e d').2 → (∀ x ∉ T, (e d).1 x = (e d').1 x) →
    ∀ a b, ρ (a,d) b = ρ (a,d') b

theorem project (e : D ≃ (X → Y) × G) (T : Finset X) (ρ : Matrix (A × D) (A × D) ℂ)
    (h : Blind e T ρ) :
    ((1 : Matrix A A ℂ) ⊗ₖ
      (intervalUniform T ⊗ₖ (1 : Matrix G G ℂ)).submatrix e e) * ρ = ρ := by
  ext ⟨a,d⟩ b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [← one_mul (ρ _ _), ← sum_uniform T (e d).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hz : intervalUniform T (e d).1 f = 0
  · simp [hz]
  · exact congrArg (_ * ·) (h d (e.symm (f,(e d).2)) (by simp)
      (by simpa only [Equiv.apply_symm_apply] using off_eq hz) a b).symm

end Project

variable [Params] {B L : ℕ}

def Unused (T : Finset (Cell B L)) : Prop :=
  (∀ j, Sum.inl (Sum.inl j) ∉ T) ∧
    (∀ x : AnalysisDom B, x.2.bytes.length ≠ 132 → Sum.inr (Sum.inl x) ∉ T)

theorem unused_row (j : Fin signatureLimit) : Unused (row (B := B) (L := L) j) := by
  simp [Unused, row, Finset.mem_map, slot_apply]

theorem unused_control (pk : PublicKey) (m : Message) :
    Unused (B := B) (L := L) {control pk m} := by
  simp [Unused, control, randomizerRole]

theorem unused_slice (pk : PublicKey) (m : Message) :
    Unused (B := B) (L := L) (Finset.univ.map (slice pk m)) := by
  constructor
  · intro j h
    obtain ⟨r,_,e⟩ := Finset.mem_map.mp h
    simp [slice] at e
  · intro x hx h
    obtain ⟨r,_,e⟩ := Finset.mem_map.mp h
    have he : scanCell pk m r 0 = x := Sum.inl.inj (Sum.inr.inj e)
    apply hx
    rw [← he, ScanBank.scan_bytes, Security.messageDigestInput_length', hashBytes_eq]

theorem same_keys {T : Finset (Cell B L)} (ht : Unused T) (d d' : ExchangeReg B L)
    (hs : (layout B L d).2 = (layout B L d').2)
    (he : ∀ x ∉ T, (layout B L d).1 x = (layout B L d').1 x) :
    d.1.keys = d'.1.keys := by
  change d.1.1 = d'.1.1 at hs
  have lab (j : Fin 40 → UInt8) : d.1.2.1 (.inl j) = d'.1.2.1 (.inl j) :=
    he _ (ht.1 j)
  have base (x : AnalysisDom B) (h : x.2.bytes.length ≠ 132) :
      d.1.2.2 x = d'.1.2.2 x := he _ (ht.2 x h)
  unfold SeededReg.keys
  rw [hs]
  refine Deferred.simulate_eq (keygenFromSeed_queries d'.1.1) d.1.view d'.1.view ?_
  rintro (x|x) h
  · change x.length ∈ tweakLengths at h
    have h128 : x.length ≠ 128 := fun e =>
      seed_prf_lengths_notMem_verifyInputLengths.2
        (e ▸ tweakLengths_subset_verifyInputLengths h)
    have h132 : x.length ≠ 132 := by simp [tweakLengths] at h; omega
    have hg : ∀ k : ℕ, k ≠ 0 → x.length ≠ k →
        (domCell B .keccak x).2.bytes.length ≠ k := by
      intro k hk hn
      by_cases hx : x.length ≤ max B 688
      · rw [domCell_of_le .keccak hx, addressOf_bytes]
        exact hn
      · simp [domCell, hx, Address.bytes, Ne.symm hk]
    have hk (s : MasterSeed) (prf : HashOutput) :
        keyedRole s prf (domCell B .keccak x) = none :=
      ite_eq_right (fun e => hg _ (by decide) h128 e.1)
    change lowAnswer (d.1.view _) = lowAnswer (d'.1.view _)
    simp only [SeededReg.view, honestTable, hk, base _ (hg _ (by decide) h132)]
  · change IsSeedInput d'.1.1 x at h
    change d.1.view (domCell B .shake x) = d'.1.view (domCell B .shake x)
    rw [domCell_of_le .shake (by have := h.1; omega)]
    simp only [SeededReg.view, honestTable, keyedRole, hs, addressOf_bytes, h.1, h.2,
      and_self, ↓reduceIte, lab]

theorem fiber_row {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (f : D → PublicKey) (pk : PublicKey) (d d' t : D) (he : f d = f d') :
    (keygenFiber f pk).matrix d t = (keygenFiber f pk).matrix d' t := by
  rw [keygenFiber, DSubInstrument.matrix_post, branch_fiberMeasure, MatrixMap.conj_apply,
    matrix_uniformState, MatrixMap.conj_apply]
  simp [fiberProj, Matrix.mul_apply, Matrix.diagonal_apply, uniformColumnOn, he]

theorem init_blind (pk : PublicKey) {T : Finset (Cell B L)} (ht : Unused T)
    {A : Type} (M : Matrix A A ℂ) :
    Blind (layout B L) T (M ⊗ₖ ((exchangeRuntime B L).init pk).matrix) := by
  intro d d' hs he a b
  exact congrArg (M a b.1 * ·) (fiber_row (fun z : ExchangeReg B L => z.1.keys.1) pk d d' b.2
    (congrArg Prod.fst (same_keys ht d d' hs he)))

end leanSphincs.QuantumProof.ScanLayout
