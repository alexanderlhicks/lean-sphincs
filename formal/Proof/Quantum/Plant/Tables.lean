/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Scan
public import Proof.Quantum.Plant.Static
public import Proof.Quantum.Terminal.Targets

/-!
# Table agreement at every prefix

The first request for a message installs a bank row. The splice recovers
its original answer even beyond the first landing, where the visible route
uses replacement cells. Prior to installation the address reads the base table.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof
open QuantumGame Security
variable [Params] {B L : ℕ}

namespace PlantGraph
open ScanBank
variable (hfin : SlotHistory) (z : ExchangeReg B L × PlantAux signatureLimit L B)

theorem row_start (h : SlotHistory) (hh : h.log <+: hfin.log) (m : Message)
    (hm : h.Signed m) (hj : h.slotOf m < signatureLimit) :
    ((vis hfin z).tape ⟨h.slotOf m,hj⟩).start = scanStart z.1.1.keys.1 z.1.1.2.1 m := by
  have hp := messages_prefix (h := h) (g := hfin) hh
  have hl : h.slotOf m < h.messages.length := List.idxOf_lt_length_iff.mpr hm
  have hf := hl.trans_le hp.length_le
  have he : hfin.messages[h.slotOf m] = m :=
    (hp.getElem hl).symm.trans (List.getElem_idxOf hl)
  change (rawTape hfin z.1 z.2 ⟨h.slotOf m,hj⟩).start = _
  simp only [rawTape, hf, ↓reduceDIte, List.get_eq_getElem, he]

theorem restore (j : Fin signatureLimit) (i : Fin L) :
    spliceAnswers ((vis hfin z).tape j) (fun k => free hfin z (.inr (j,k))) i = z.1.2 (j,i) := by
  exact congrArg (fun row => ScanRow.answers row i)
    (splice_splice_spliceRest (rawTape hfin z.1 z.2 j) (fun k => z.2.repl (j,k)))

theorem cell_row (m : Message) (i : Fin L) :
    (vis hfin z).row (cell z.1.1.keys.1 z.1 m i) =
      .digest m (scanStart z.1.1.keys.1 z.1.1.2.1 m + BitVec.ofNat digestBits i.val) := by
  have he := Terminal.row_messageDigestInput (B := B) (vis hfin z) m
    (scanStart z.1.1.keys.1 z.1.1.2.1 m + BitVec.ofNat digestBits i.val)
  rw [show (vis hfin z).publicKey = _ from publicKey hfin z] at he
  exact he

theorem installed (hL : L ≤ 2 ^ digestBits) (h : SlotHistory) (hh : h.log <+: hfin.log)
    (m : Message) (hm : h.Signed m) (hj : h.slotOf m < signatureLimit) (i : Fin L) :
    (vis hfin z).answer (hidden hfin z) h (free hfin z) (cell z.1.1.keys.1 z.1 m i) =
      z.1.2 (⟨h.slotOf m,hj⟩,i) := by
  let j : Fin signatureLimit := ⟨h.slotOf m,hj⟩
  let r := scanStart z.1.1.keys.1 z.1.1.2.1 m + BitVec.ofNat digestBits i.val
  have he : (r - ((vis hfin z).tape j).start).toNat = i.val := by
    unfold j r
    rw [row_start hfin z h hh m hm hj, BitVec.add_comm, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (i.isLt.trans_le hL)]
  have hl : (r - ((vis hfin z).tape j).start).toNat < L := he.trans_lt i.isLt
  have hr := cell_row hfin z m i
  simp only [Visible.answer, hr]
  rw [Visible.refAnswer_of_row_digest _ _ hr hm hj hl, restore,
    show (⟨_,hl⟩ : Fin L) = i from Fin.ext he]

theorem digest_base {s w : ℕ} (v : Visible s w) (x : HiddenTable)
    (f : FreeCell s w B → ShakeOutput) (h : SlotHistory)
    (a : AnalysisDom B) (m : Message) (r : Randomness) (hr : v.row a = .digest m r)
    (hn : h.Signed m → ∀ hj : h.slotOf m < s,
      ¬ (r - (v.tape ⟨h.slotOf m,hj⟩).start).toNat < w) :
    v.answer x h f a = f (.inl a) := by
  simp only [Visible.answer, Visible.refAnswer, Visible.route, hr]
  by_cases he : h.Signed m ∧ h.slotOf m < s
  · simp only [he, and_self, ↓reduceDIte, hn he.1 he.2]
  · simp only [he, ↓reduceDIte]

theorem tables (hL : L ≤ 2 ^ digestBits) (h : SlotHistory) (hh : h.log <+: hfin.log)
    (a : AnalysisDom B) :
    (exchState z.1.1.keys.1 h z.1).1.2.2 a =
      (vis hfin z).answer (hidden hfin z) h (free hfin z) a := by
  by_cases hn : ∀ m, h.Signed m → h.slotOf m < signatureLimit →
      ∀ i, a ≠ cell z.1.1.keys.1 z.1 m i
  · rw [untouched _ _ _ _ hn]
    symm
    by_cases hd : ∀ m r, (vis hfin z).row a ≠ .digest m r
    · exact off_digest hfin z h a hd
    push Not at hd
    obtain ⟨m,r,hr⟩ := hd
    refine (digest_base _ _ _ _ _ m r hr ?_).trans (unplanted _ _ _ ?_)
    · intro hm hj hl
      rw [row_start hfin z h hh m hm hj] at hl
      apply hn m hm hj ⟨_,hl⟩
      obtain ⟨ht,he⟩ := digest_bytes hfin z hr
      have hc := cell_eq_domCell a
      rw [ht, ← he] at hc
      unfold cell scanCell
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      exact hc
    · simp [plantedCell, hr, Visible.route, SlotHistory.Signed, SlotHistory.messages]
  push Not at hn
  obtain ⟨m,hm,hj,i,rfl⟩ := hn
  exact (placed _ _ hL h m hm hj i).trans (installed hfin z hL h hh m hm hj i).symm

end PlantGraph

/-- Along every prefix of the final history, the correspondence's planted `direct` table is the
cut game's (WP-S3). -/
theorem pathwise_direct (hL : L ≤ 2 ^ digestBits) (hfin : SlotHistory)
    (z : ExchangeReg B L × PlantAux signatureLimit L B) (h : SlotHistory)
    (hh : h.log <+: hfin.log) (y : Port B) :
    (exchangeRuntime B L).direct z.1.1.keys.1 h (exchState z.1.1.keys.1 h z.1) y =
      (plantRuntime B (plantedOf hfin z).1).direct z.1.1.keys.1 h (plantedOf hfin z).2 y := by
  exact PlantGraph.tables hfin z hL h hh (windowCell y)

/-- Along every prefix of the final history, the correspondence's planted `ver` table is the cut
game's at every verifier input (WP-S3). -/
theorem pathwise_ver (hL : L ≤ 2 ^ digestBits) (hfin : SlotHistory)
    (z : ExchangeReg B L × PlantAux signatureLimit L B) (h : SlotHistory)
    (hh : h.log <+: hfin.log) (b : HashInput) (hb : b.length ∈ verifyInputLengths) :
    (exchangeRuntime B L).ver z.1.1.keys.1 h (exchState z.1.1.keys.1 h z.1) (domCell B .keccak b) =
      (plantRuntime B (plantedOf hfin z).1).ver z.1.1.keys.1 h (plantedOf hfin z).2
        (domCell B .keccak b) := by
  have hn : (domCell B .keccak b).2.bytes.length ≠ 128 := by
    by_cases hl : b.length ≤ max B 688
    · rw [domCell_of_le _ hl, addressOf_bytes]
      exact fun he => seed_prf_lengths_notMem_verifyInputLengths.2 (he ▸ hb)
    · simp [domCell, hl, Address.bytes]
  exact (PlantGraph.base (exchState z.1.1.keys.1 h z.1).1 (domCell B .keccak b) rfl hn).trans
    (PlantGraph.tables hfin z hL h hh _)


end leanSphincs.QuantumProof
