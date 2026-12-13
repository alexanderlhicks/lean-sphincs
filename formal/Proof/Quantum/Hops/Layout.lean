/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Fresh
public import Proof.Quantum.Generic.Exchange

/-!
# The controlled exchange of one signing interval

The master seed is a spectator. Label cells, base cells and bank cells form a
single table. The label for the requested message controls a permutation of
the base and bank coordinates, preserving every label.
-/

@[expose] public section
open Quantum Exchange
open scoped ENNReal Kronecker ComplexOrder

namespace leanSphincs.QuantumProof.ScanLayout
open QuantumGame
variable [Params] {B L : ℕ}

abbrev Cell (B L : ℕ) := Role ⊕ AnalysisDom B ⊕ (Fin signatureLimit × Fin L)

def pack (lab : Role → ShakeOutput) (z : (AnalysisDom B → ShakeOutput) × Bank L) :
    Cell B L → ShakeOutput := Sum.elim lab (Sum.elim z.1 z.2)

def layout (B L : ℕ) : ExchangeReg B L ≃ (Cell B L → ShakeOutput) × MasterSeed where
  toFun d := (pack d.1.2.1 (d.1.2.2,d.2), d.1.1)
  invFun v := ((v.2, fun j => v.1 (.inl j), fun x => v.1 (.inr (.inl x))),
    fun i => v.1 (.inr (.inr i)))
  left_inv _ := rfl
  right_inv v := by
    refine Prod.ext (funext ?_) rfl
    rintro (_|_|_) <;> rfl

def slot (j : Fin signatureLimit) : Fin L ↪ Cell B L :=
  ⟨fun i => .inr (.inr (j,i)), fun _ _ h =>
    congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj h))⟩

theorem slot_apply (j : Fin signatureLimit) (i : Fin L) :
    slot (B := B) j i = .inr (.inr (j,i)) := rfl

def slice (pk : PublicKey) (m : Message) : Randomness ↪ Cell B L where
  toFun r := .inr (.inl (scanCell pk m r 0))
  inj' := by
    intro r t h
    have e := congrArg (fun y : AnalysisDom B => y.2.bytes) (Sum.inl.inj (Sum.inr.inj h))
    rw [ScanBank.scan_bytes, ScanBank.scan_bytes] at e
    exact add_right_cancel (Security.messageDigestInput_injective e).2.2.2

def addr (c : Fin L → AnalysisDom B) (i : Fin L) : Cell B L := .inr (.inl (c i))

def perm (c : Fin L → AnalysisDom B) (j : Fin signatureLimit) (l : List (Fin L)) :
    Equiv.Perm (Cell B L) :=
  (l.map fun i => Equiv.swap (addr c i) (slot j i)).prod

theorem cons (c : Fin L → AnalysisDom B) (j : Fin signatureLimit) (l : List (Fin L))
    (i : Fin L) (x : Cell B L) :
    perm c j (i :: l) x = Equiv.swap (addr c i) (slot j i) (perm c j l x) := by
  simp [perm]

theorem pack_swap (lab : Role → ShakeOutput) (z : (AnalysisDom B → ShakeOutput) × Bank L)
    (c : Fin L → AnalysisDom B) (j : Fin signatureLimit) (i : Fin L) :
    pack lab (cellSwap (c i) (j,i) z) =
      cellPerm ShakeOutput (Equiv.swap (addr c i) (slot j i)) (pack lab z) := by
  funext x
  rw [cellPerm_apply, Equiv.symm_swap]
  rcases x with r | x | a
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [addr]) (by simp [slot_apply])]
    rfl
  · by_cases e : x = c i
    · subst x
      rw [show (Sum.inr (Sum.inl (c i)) : Cell B L) = addr c i from rfl,
        Equiv.swap_apply_left]
      exact Function.update_self _ _ _
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [addr, e]) (by simp [slot_apply])]
    exact Function.update_of_ne e _ _
  · by_cases e : a = (j,i)
    · subst a
      rw [show (Sum.inr (Sum.inr (j,i)) : Cell B L) = slot j i from rfl,
        Equiv.swap_apply_right]
      exact Function.update_self _ _ _
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [addr]) (by simp [slot_apply, e])]
    exact Function.update_of_ne e _ _

theorem pack_swaps (lab : Role → ShakeOutput) (z : (AnalysisDom B → ShakeOutput) × Bank L)
    (c : Fin L → AnalysisDom B) (j : Fin signatureLimit) (l : List (Fin L)) :
    pack lab (ScanBank.swaps c j l z) = cellPerm ShakeOutput (perm c j l) (pack lab z) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [ScanBank.swaps_cons, pack_swap, ih]
    rfl

theorem fixed (c : Fin L → AnalysisDom B) (j : Fin signatureLimit) (l : List (Fin L))
    (x : Cell B L) (h : ∀ i ∈ l, x ≠ addr c i ∧ x ≠ slot j i) : perm c j l x = x := by
  induction l with
  | nil => simp [perm]
  | cons a l ih =>
    rw [cons, ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    exact Equiv.swap_apply_of_ne_of_ne (h a (by simp)).1 (h a (by simp)).2

theorem moved (c : Fin L → AnalysisDom B) (hc : Function.Injective c) (j : Fin signatureLimit)
    (l : List (Fin L)) (hn : l.Nodup) (i : Fin L) (hi : i ∈ l) :
    perm c j l (slot j i) = addr c i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    rw [cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [fixed, Equiv.swap_apply_right]
      exact fun k hk => ⟨by simp [addr,slot_apply], (slot j).injective.ne (fun e => hn.1 (e ▸ hk))⟩
    · rw [ih hn.2 hi]
      have ne := hc.ne (show i ≠ a from fun e => hn.1 (e ▸ hi))
      exact Equiv.swap_apply_of_ne_of_ne (by simp [addr, ne]) (by simp [addr,slot_apply])

def offsets (L : ℕ) : Finset Randomness :=
  Finset.univ.image fun i : Fin L => BitVec.ofNat digestBits i.val

theorem card_offsets (hL : L ≤ 2 ^ digestBits) : (offsets L).card = L := by
  have hi : Function.Injective (fun i : Fin L => BitVec.ofNat digestBits i.val) :=
    fun i j h => Fin.ext (ofNat_inj_of_lt (i.isLt.trans_le hL) (j.isLt.trans_le hL) h)
  rw [offsets, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

def start (y : ShakeOutput) := truncateHashBE (lowAnswer y)

theorem balanced (r : Randomness) :
    Fintype.card Randomness * (Finset.univ.filter fun y => start y = r).card =
      Fintype.card ShakeOutput := by
  rw [mul_comm, ← Fintype.card_subtype]
  exact card_fiber_mul_card_of_map Deferred.uniform_start r

variable (pk : PublicKey) (m : Message) (j : Fin signatureLimit)

def control (pk : PublicKey) (m : Message) : Cell B L := .inl (randomizerRole pk.parameter m)

def row (j : Fin signatureLimit) : Finset (Cell B L) := Finset.univ.map (slot j)

def route (pk : PublicKey) (m : Message) (j : Fin signatureLimit) (r : Randomness) :
    Equiv.Perm (Cell B L) :=
  perm (fun i => scanCell pk m r i.val) j (List.finRange L)

theorem control_fixed (r : Randomness) :
    route (B := B) (L := L) pk m j r (control pk m) = control pk m :=
  fixed _ _ _ _ fun _ _ => by simp [addr, slot_apply, control]

theorem bank_moves (hL : L ≤ 2 ^ digestBits) (r : Randomness) (i : Fin L) :
    route (B := B) pk m j r (slot j i) =
      slice pk m (r + BitVec.ofNat digestBits i.val) := by
  rw [route, moved _ (ScanBank.injective hL pk m r) _ _ (List.nodup_finRange L) _ (List.mem_finRange i)]
  change addr _ _ = Sum.inr (Sum.inl (scanCell pk m (r + BitVec.ofNat digestBits i.val) 0))
  simp [addr, scanCell]

theorem route_fixed (hL : L ≤ 2 ^ digestBits) (r : Randomness) (z : Cell B L)
    (h : z ∉ row j) (ht : z ∉ (row j).map (route pk m j r).toEmbedding) :
    route pk m j r z = z := by
  apply fixed
  intro i hi
  have hmem : slot (B := B) j i ∈ row j := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine ⟨fun e => ht (Finset.mem_map.mpr ⟨slot j i,hmem,?_⟩),fun e => h (e ▸ hmem)⟩
  exact (moved _ (ScanBank.injective hL pk m r) _ _ (List.nodup_finRange L) _ hi).trans e.symm

theorem route_image (hL : L ≤ 2 ^ digestBits) (r : Randomness) :
    (row (B := B) (L := L) j).map (route pk m j r).toEmbedding ⊆
      (translate (offsets L) r).map (slice pk m) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  refine Finset.mem_map.mpr ⟨_,?_,(bank_moves pk m j hL r i).symm⟩
  rw [mem_translate, add_sub_cancel_left]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem layout_exchange (d : ExchangeReg B L) :
    layout B L (exchangePerm pk m j d) =
      (controlledCellPerm (control pk m) (fun y => route pk m j (start y))
        (fun y => control_fixed pk m j (start y)) (layout B L d).1, (layout B L d).2) :=
  Prod.ext (pack_swaps d.1.2.1 (d.1.2.2,d.2)
    (fun i : Fin L => scanCell pk m (scanStart pk d.1.2.1 m) i) j (List.finRange L)) rfl

open Matrix SliceOccupancy

/-- The scheme's squared exchange chord at a positive prefix state. The two uniform
projector hypotheses are on the unused bank row and the unqueried randomizer label. -/
theorem exchange_cost {A : Type} [Fintype A] [DecidableEq A] (hL : L ≤ 2 ^ digestBits)
    {ρ : Matrix (A × ExchangeReg B L) (A × ExchangeReg B L) ℂ} (hρ : ρ.PosSemidef)
    (hr : ((1 : Matrix A A ℂ) ⊗ₖ
      (intervalUniform (row j) ⊗ₖ (1 : Matrix MasterSeed MasterSeed ℂ)).submatrix
        (layout B L) (layout B L)) * ρ = ρ)
    (hc : ((1 : Matrix A A ℂ) ⊗ₖ
      (intervalUniform {control pk m} ⊗ₖ (1 : Matrix MasterSeed MasterSeed ℂ)).submatrix
        (layout B L) (layout B L)) * ρ = ρ) :
    (MatrixMap.conj (1 - (1 : Matrix A A ℂ) ⊗ₖ basisMatrix (exchangePerm pk m j)) ρ).trace.re ≤
      2 * L / (2 : ℝ) ^ 144 *
        (QuantumRuntime.potential (layoutOccupancy MasterSeed (layout B L)
          (Finset.univ.map (slice pk m))) ρ).toReal := by
  have b := re_trace_conj_one_sub_basisMatrix_layout_le (layout B L) (slice pk m) (offsets L)
    (control pk m) start balanced (route pk m j) (fun _ => row j) (control_fixed pk m j)
    (route_fixed pk m j hL) (route_image pk m j hL) (exchangePerm pk m j)
    (layout_exchange pk m j) hρ (fun _ => hr) hc
  rw [card_offsets hL, show Fintype.card Randomness = 2 ^ 144 by
    rw [Fintype.card_bitVec, digestBits_eq], Nat.cast_pow, Nat.cast_ofNat] at b
  exact b

end leanSphincs.QuantumProof.ScanLayout
