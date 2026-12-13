/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Core

/-!
# Message scans and the slot bank

An exchange swaps only the scan addresses of a new message. Once installed,
an answer survives every later exchange and a repeat request leaves it in place.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof
open QuantumGame Security
variable [Params] {B L : ℕ}

/-! ## Scan cells and unused bank rows

Each first request exchanges exactly one row. At offsets below the modulus, distinct
counter values give distinct 132-byte digest inputs. The keyed Keccak inputs have length
128, so the honest view reads these cells directly from the exchanged base table.
-/

namespace ScanBank

theorem scan_bytes (pk : PublicKey) (m : Message) (r : Randomness) (i : ℕ) :
    (scanCell (B := B) pk m r i).2.bytes =
      messageDigestInput pk.parameter pk.root m (r + BitVec.ofNat digestBits i) := by
  unfold scanCell
  rw [domCell_of_le .keccak (by rw [messageDigestInput_length', hashBytes_eq]; omega),
    addressOf_bytes]

theorem injective (hL : L ≤ 2 ^ digestBits) (pk : PublicKey) (m : Message) (r : Randomness) :
    Function.Injective (fun i : Fin L => scanCell (B := B) pk m r i.val) := by
  intro i j e
  have he := congrArg (fun y : AnalysisDom B => y.2.bytes) e
  simp only [scan_bytes] at he
  exact Fin.ext (ofNat_inj_of_lt (i.isLt.trans_le hL) (j.isLt.trans_le hL)
    (add_left_cancel (messageDigestInput_injective he).2.2.2))

theorem view (d : SeededReg B) (pk : PublicKey) (m : Message) (r : Randomness) (i : ℕ) :
    d.view (scanCell pk m r i) = d.2.2 (scanCell pk m r i) := by
  have hlen : (scanCell (B := B) pk m r i).2.bytes.length ≠ 128 := by
    rw [scan_bytes, messageDigestInput_length', hashBytes_eq]
    decide
  have hk : keyedRole d.1 (keyPrf (d.2.1 keysRole)) (scanCell (B := B) pk m r i) = none :=
    ite_eq_right fun h => hlen h.1
  simp [SeededReg.view, honestTable, hk]

variable (c : Fin L → AnalysisDom B) (j : Fin signatureLimit)
  (z : (AnalysisDom B → ShakeOutput) × Bank L)

def swaps (l : List (Fin L)) := (l.map fun i => cellSwap (c i) (j, i)).prod

theorem swaps_cons (i : Fin L) (l : List (Fin L)) :
    swaps c j (i :: l) z = cellSwap (c i) (j,i) (swaps c j l z) := by
  simp [swaps]

theorem bank (l : List (Fin L)) (k : Fin signatureLimit) (i : Fin L)
    (h : k ≠ j ∨ i ∉ l) : (swaps c j l z).2 (k,i) = z.2 (k,i) := by
  induction l with
  | nil => simp [swaps]
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    have he : (k,i) ≠ (j,a) := fun e => h.elim (fun hn => hn (congrArg Prod.fst e))
      (fun hn => hn.1 (congrArg Prod.snd e))
    rw [swaps_cons]
    change Function.update _ (j,a) _ (k,i) = _
    rw [Function.update_of_ne he]
    exact ih (h.imp_right And.right)

theorem read (hc : Function.Injective c) (l : List (Fin L)) (hl : l.Nodup) (i : Fin L)
    (hi : i ∈ l) : (swaps c j l z).1 (c i) = z.2 (j,i) := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [swaps_cons]
    change Function.update _ (c a) _ (c i) = _
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [Function.update_self]
      exact bank c j z l j _ (Or.inr hl.1)
    · have ne : i ≠ a := fun e => hl.1 (e ▸ hi)
      rw [Function.update_of_ne (hc.ne ne)]
      exact ih hl.2 hi

theorem exchange_read (hL : L ≤ 2 ^ digestBits) (pk : PublicKey) (m : Message)
    (d : ExchangeReg B L) (i : Fin L) :
    (exchangePerm pk m j d).1.view (scanCell pk m (scanStart pk d.1.2.1 m) i) =
      d.2 (j,i) := by
  rw [view]
  exact read (fun k : Fin L => scanCell (B := B) pk m (scanStart pk d.1.2.1 m) k) j
    (d.1.2.2,d.2) (injective hL pk m _) (List.finRange L) (List.nodup_finRange L)
    i (List.mem_finRange i)

theorem fresh (pk : PublicKey) (h : SlotHistory) (d : ExchangeReg B L)
    (hj : h.messages.length ≤ j.val) (i : Fin L) : (exchState pk h d).2 (j,i) = d.2 (j,i) := by
  rcases h with ⟨log⟩
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton log e ih =>
    rcases e with ⟨m,σ⟩
    let g : SlotHistory := ⟨log⟩
    have hm : (SlotHistory.mk (log ++ [⟨m,σ⟩])).messages =
        if g.Signed m then g.messages else g.messages ++ [m] := by
      simp [SlotHistory.messages, SlotHistory.Signed, g, List.foldl_append]
      rfl
    rw [hm] at hj
    rw [exchState_record pk g m σ]
    unfold exchangeAt
    split
    · rename_i hf
      rw [ite_eq_right hf.1, List.length_append, List.length_singleton] at hj
      let k : Fin signatureLimit := ⟨g.messages.length,hf.2⟩
      have hne : j ≠ k := Ne.symm (Fin.ne_of_lt hj)
      let v := exchState pk g d
      exact (bank (fun a : Fin L => scanCell (B := B) pk m (scanStart pk v.1.2.1 m) a)
        k (v.1.2.2,v.2) (List.finRange L) j i (Or.inl hne)).trans
        (ih (Nat.le_of_succ_le hj))
    · apply ih
      change g.messages.length ≤ j.val
      split at hj
      · exact hj
      · exact Nat.le_of_succ_le (by simpa using hj : g.messages.length + 1 ≤ j.val)

theorem overflow (hL : L ≤ 2 ^ digestBits) (pk : PublicKey) (h : SlotHistory)
    (d : ExchangeReg B L) (hs : h.messages.length < signatureLimit) (m : Message)
    (hn : ¬ h.Signed m) :
    cutReply pk h m (exchState pk h d) = .overflow ↔
      ∀ i : Fin L, ¬ Landed (parseIndex (d.2 (⟨h.messages.length, hs⟩,i))) := by
  let k : Fin signatureLimit := ⟨h.messages.length,hs⟩
  let v := exchState pk h d
  let u := exchangePerm pk m k v
  have hr (i : Fin L) :
      u.1.view (scanCell pk m (scanStart pk u.1.2.1 m) i) = d.2 (k,i) :=
    (exchange_read k hL pk m v i).trans (fresh k pk h d le_rfl i)
  rw [cutReply, exchangeAt, dite_eq_left ⟨hn,hs⟩, SeededReg.stopReply]
  suffices ha : landsWithin L u.1.view pk m (scanStart pk u.1.2.1 m) = false ↔
      ∀ i : Fin L, ¬ Landed (parseIndex (d.2 (k,i))) by
    split
    · rename_i yes
      exact iff_of_true rfl (ha.mp yes.2)
    · rename_i no
      exact iff_of_false (by simp) (fun hf => no ⟨hn,ha.mpr hf⟩)
  simp only [landsWithin, List.any_eq_false, List.mem_range, decide_eq_true_eq]
  constructor
  · intro hmiss i
    rw [← hr i]
    exact hmiss i i.isLt
  · intro hmiss a ha
    exact fun e => hmiss ⟨a,ha⟩ (by rw [← hr]; exact e)


theorem outside (c : Fin L → AnalysisDom B) (j : Fin signatureLimit)
    (z : (AnalysisDom B → ShakeOutput) × Bank L) (l : List (Fin L))
    (a : AnalysisDom B) (hne : ∀ i, a ≠ c i) :
    (swaps c j l z).1 a = z.1 a := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [swaps_cons]
    change Function.update _ (c i) _ a = _
    rw [Function.update_of_ne (hne i)]
    exact ih

theorem meta_eq (pk : PublicKey) (h : SlotHistory) (d : ExchangeReg B L) :
    (exchState pk h d).1.2.1 = d.1.2.1 := by
  rcases h with ⟨log⟩
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton log e ih =>
    rcases e with ⟨m,σ⟩
    rw [exchState_record pk ⟨log⟩ m σ]
    unfold exchangeAt
    split <;> exact ih

def record (h : SlotHistory) (m : Message) (σ : Option Signature) : SlotHistory :=
  ⟨h.log ++ [⟨m,σ⟩]⟩

theorem messages_record (h : SlotHistory) (m : Message) (σ : Option Signature) :
    (record h m σ).messages = if h.Signed m then h.messages else h.messages ++ [m] := by
  simp [record, SlotHistory.messages, SlotHistory.Signed, List.foldl_append]
  rfl

theorem messages_prefix {h g : SlotHistory} (hh : h.log <+: g.log) :
    h.messages <+: g.messages := by
  obtain ⟨s,hs⟩ := hh
  suffices h.messages <+: (SlotHistory.mk (h.log ++ s)).messages by
    rw [hs] at this
    exact this
  clear hs
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s e ih =>
    rcases e with ⟨m,σ⟩
    rw [← List.append_assoc]
    refine ih.trans ?_
    rw [show SlotHistory.mk (h.log ++ s ++ [⟨m,σ⟩]) = record ⟨h.log ++ s⟩ m σ from rfl,
      messages_record]
    split <;> simp

theorem slot_prefix {h g : SlotHistory} (hh : h.log <+: g.log) {m : Message}
    (hm : h.Signed m) : g.Signed m ∧ g.slotOf m = h.slotOf m := by
  obtain ⟨s,hs⟩ := messages_prefix hh
  unfold SlotHistory.Signed SlotHistory.slotOf
  rw [← hs]
  exact ⟨List.mem_append_left _ hm, List.idxOf_append_of_mem hm⟩

variable (pk : PublicKey) (d : ExchangeReg B L)

def cell (m : Message) (i : Fin L) : AnalysisDom B :=
  scanCell pk m (scanStart pk d.1.2.1 m) i

theorem message_of_cell {m n : Message} {i j : Fin L} (he : cell pk d m i = cell pk d n j) :
    m = n := by
  have he' := congrArg (fun y : AnalysisDom B => y.2.bytes) he
  simp only [cell, scan_bytes] at he'
  exact (messageDigestInput_injective he').2.2.1

theorem miss (h : SlotHistory) (m : Message) (σ : Option Signature) (a : AnalysisDom B)
    (hne : ∀ i, a ≠ cell pk d m i) :
    (exchState pk (record h m σ) d).1.2.2 a = (exchState pk h d).1.2.2 a := by
  rw [record, exchState_record, exchangeAt]
  split
  · rename_i hj
    let u := exchState pk h d
    refine outside (fun i : Fin L => scanCell pk m (scanStart pk u.1.2.1 m) i)
      ⟨h.messages.length,hj.2⟩ (u.1.2.2,u.2) (List.finRange L) a ?_
    dsimp only [u]
    rw [meta_eq]
    exact hne
  · rfl

theorem first_slot (h : SlotHistory) (m : Message) (σ : Option Signature) (hn : ¬h.Signed m) :
    (record h m σ).slotOf m = h.messages.length := by
  rw [SlotHistory.slotOf, messages_record, ite_eq_right hn, List.idxOf_append_of_notMem hn]
  simp

theorem placed (hL : L ≤ 2 ^ digestBits) (h : SlotHistory) (m : Message)
    (hm : h.Signed m) (hj : h.slotOf m < signatureLimit) (i : Fin L) :
    (exchState pk h d).1.2.2 (cell pk d m i) = d.2 (⟨h.slotOf m,hj⟩,i) := by
  rcases h with ⟨log⟩
  induction log using List.reverseRecOn with
  | nil => exact absurd hm (by simp [SlotHistory.Signed, SlotHistory.messages])
  | append_singleton log e ih =>
    rcases e with ⟨n,σ⟩
    let h : SlotHistory := ⟨log⟩
    let g := record h n σ
    change g.Signed m at hm
    change g.slotOf m < signatureLimit at hj
    change (exchState pk g d).1.2.2 _ = d.2 (⟨g.slotOf m,hj⟩,i)
    by_cases ho : h.Signed m
    · have hs : g.slotOf m = h.slotOf m :=
        (slot_prefix (h := h) (g := g) (List.prefix_append ..) ho).2
      have hb : h.slotOf m < signatureLimit := hs ▸ hj
      have hp : (⟨g.slotOf m,hj⟩ : Fin signatureLimit) = ⟨h.slotOf m,hb⟩ := Fin.ext hs
      rw [hp, ← ih ho hb]
      by_cases he : m = n
      · subst n
        rw [show g = record h m σ from rfl, record, exchState_record, exchangeAt,
          dite_eq_right (fun he => he.1 ho)]
        rfl
      exact miss pk d h n σ _ fun _ e => he (message_of_cell pk d e)
    · have he : m = n := by
        have hmem := hm
        rw [SlotHistory.Signed, show g = record h n σ from rfl, messages_record] at hmem
        split at hmem
        · exact absurd hmem ho
        exact List.mem_singleton.mp ((List.mem_append.mp hmem).resolve_left ho)
      subst n
      have hs : g.slotOf m = h.messages.length := first_slot h m σ ho
      have hb : h.messages.length < signatureLimit := hs ▸ hj
      let j : Fin signatureLimit := ⟨h.messages.length,hb⟩
      have hp : (⟨g.slotOf m,hj⟩ : Fin signatureLimit) = j := Fin.ext hs
      rw [hp, show g = record h m σ from rfl, record, exchState_record, exchangeAt,
        dite_eq_left ⟨ho,hb⟩]
      have hx := exchange_read j hL pk m (exchState pk h d) i
      rw [view, meta_eq, fresh _ _ _ _ le_rfl] at hx
      exact hx

theorem untouched (h : SlotHistory) (a : AnalysisDom B)
    (hn : ∀ m, h.Signed m → h.slotOf m < signatureLimit → ∀ i, a ≠ cell pk d m i) :
    (exchState pk h d).1.2.2 a = d.1.2.2 a := by
  rcases h with ⟨log⟩
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton log e ih =>
    rcases e with ⟨m,σ⟩
    let h : SlotHistory := ⟨log⟩
    let g := record h m σ
    have he : (exchState pk h d).1.2.2 a = d.1.2.2 a := by
      apply ih
      intro n ho hj
      obtain ⟨hm,hs⟩ := slot_prefix (h := h) (g := g) (List.prefix_append ..) ho
      exact hn n hm (hs ▸ hj)
    refine Eq.trans ?_ he
    by_cases hf : ¬h.Signed m ∧ h.messages.length < signatureLimit
    · have hs := first_slot h m σ hf.1
      have hm : g.Signed m := by
        rw [SlotHistory.Signed, show g = record h m σ from rfl, messages_record, ite_eq_right hf.1]
        simp
      exact miss pk d h m σ a (hn m hm (hs ▸ hf.2))
    rw [exchState_record pk h m σ, exchangeAt, dite_eq_right hf]
    rfl

end ScanBank
end leanSphincs.QuantumProof
