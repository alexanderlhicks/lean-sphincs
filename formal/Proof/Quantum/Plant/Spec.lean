/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Landing

/-!
# The planted law and the pathwise property

The classical statements from which the exact hop of WP-Q4,
`P_cut a L = ∑' t, tapeLaw signatureLimit L t * P_plant a L t`, follows, for the classical law
(`cutGameClassicalLaw`) and the correspondence (`plantCoords`, `plantedOf`) of `Plant.Core`:

* `UniformCoords B L`: for every final signing history, the correspondence carries the uniform law
  of the cut game's register and the auxiliary data to the uniform law of its coordinates (tape,
  visible seed, planted register);
* `planted_law`: under `UniformCoords`, the correspondence carries the cut game's classical law,
  with uniform auxiliary data, to the visible law (`visibleLaw`) with an independent uniform
  planted register;
* `plantedOf_pathwise`: for an interval within the signer's digest attempt limit, every register
  and auxiliary data satisfy the pathwise property (`PlantPathwise`) with their image under the
  correspondence. Its fields are `pathwise_publicKey`, `pathwise_direct`, `pathwise_ver`,
  `pathwise_overflow` and `sign_planted_eq` (the stopped signer of the cut game and the visible
  signer give the same reply at every surviving prefix).
-/

@[expose] public section

open OracleComp OracleSpec Quantum
open scoped ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

namespace leanSphincs.QuantumProof

variable [Params]

open QuantumGame Security

variable {B L : ℕ}

/-! ## The planted law and the pathwise property -/

/-- **The coordinates of the correspondence are uniform** (WP-S3). For every final history, the
correspondence carries the uniform law of a register of the cut game and independent uniform
auxiliary data to the uniform law of the tape, the visible seed and the planted register. -/
def UniformCoords (B L : ℕ) : Prop := ∀ hfin : SlotHistory,
    (uniformOfFintype (ExchangeReg B L × PlantAux signatureLimit L B)).map (plantCoords hfin) =
      uniformOfFintype (Tape signatureLimit L × VisibleSeed × PlantReg signatureLimit L B)

/-- **The planted law.** For every final history, the correspondence carries the classical law of
the cut game's register, with independent uniform auxiliary data, to the visible law with an
independent uniform planted register. -/
theorem planted_law (hu : UniformCoords B L) (hfin : SlotHistory) :
    ((cutGameClassicalLaw B L).bind fun d =>
      (uniformOfFintype (PlantAux signatureLimit L B)).map fun a => plantedOf hfin (d, a)) =
      (visibleLaw signatureLimit L).bind fun v =>
        (uniformOfFintype (PlantReg signatureLimit L B)).map fun t => (v, t) := by
  have hcomp :
      (fun p : ExchangeReg B L × PlantAux signatureLimit L B => plantedOf hfin (p.1, p.2)) =
      (fun c : Tape signatureLimit L × VisibleSeed × PlantReg signatureLimit L B =>
        (visibleOf c.1 c.2.1, c.2.2)) ∘ plantCoords hfin :=
    rfl
  rw [cutGameClassicalLaw, bind_map_uniformOfFintype (g := fun d a => plantedOf hfin (d, a)),
    hcomp, ← PMF.map_comp, hu hfin, visibleLaw, PMF.bind_bind, tapeLaw]
  simp only [visibleGiven, PMF.bind_map]
  have hinner (t : Tape signatureLimit L) :
      ((uniformOfFintype VisibleSeed).bind
        ((fun v => (uniformOfFintype (PlantReg signatureLimit L B)).map fun r => (v, r)) ∘
          visibleOf t)) =
        (uniformOfFintype (VisibleSeed × PlantReg signatureLimit L B)).map
          fun q => (visibleOf t q.1, q.2) :=
    bind_map_uniformOfFintype (fun ω r => (visibleOf t ω, r))
  simp only [hinner]
  rw [bind_map_uniformOfFintype]

/-- The visible public key of the correspondence is the key of the register (WP-S3). -/
theorem pathwise_publicKey (hfin : SlotHistory)
    (z : ExchangeReg B L × PlantAux signatureLimit L B) :
    (plantedOf hfin z).1.publicKey = z.1.1.keys.1 :=
  PlantGraph.publicKey hfin z

/-- A first request whose slot is the next free one overflows in the planted game exactly when the
tape row of that slot has no landing. -/
theorem plantReply_overflow (v : Visible signatureLimit L) (h : SlotHistory) (m : Message)
    (hn : ¬h.Signed m) (hs : h.messages.length < signatureLimit) :
    plantReply v h m = .overflow ↔ firstLanded (v.tape ⟨h.messages.length, hs⟩) = none := by
  have he : h.slotOf m = h.messages.length := List.idxOf_of_notMem hn
  have hb : h.slotOf m < signatureLimit := he ▸ hs
  rw [plantReply, dite_eq_left ⟨hn,hb⟩,
    show (⟨h.slotOf m,hb⟩ : Fin signatureLimit) = ⟨h.messages.length,hs⟩ from Fin.ext he]
  split <;> simp_all

/-- Along every prefix of the final history, a request with a free slot overflows in the cut game
exactly when it does under the correspondence's visible data (WP-S3, from `firstLanded_splice`). -/
theorem pathwise_overflow (hL : L ≤ 2 ^ digestBits) (hfin : SlotHistory)
    (z : ExchangeReg B L × PlantAux signatureLimit L B) (h : SlotHistory)
    (_hh : h.log <+: hfin.log) (hs : h.messages.length < signatureLimit) (m : Message) :
    cutReply z.1.1.keys.1 h m (exchState z.1.1.keys.1 h z.1) = .overflow ↔
      plantReply (plantedOf hfin z).1 h m = .overflow := by
  by_cases hn : h.Signed m
  · simp [cutReply, SeededReg.stopReply, plantReply, hn]
  rw [ScanBank.overflow hL _ _ _ hs _ hn, plantReply_overflow _ _ _ hn hs]
  let j : Fin signatureLimit := ⟨h.messages.length,hs⟩
  change _ ↔ firstLanded ((rawTape hfin z.1 z.2 j).splice (fun i => z.2.repl (j,i))) = none
  rw [firstLanded_splice, firstLanded_eq_none_iff]
  rfl

/-- The empty history has used no slot, so it survives every overflow check. -/
theorem survived_empty (v : Visible signatureLimit L) : Survived v ⟨[]⟩ := by
  intro j hj
  simp [SlotHistory.messages] at hj

/-- A recorded nonoverflow reply, including a failed encoding search,
preserves the landing invariant. -/
theorem Survived.record {v : Visible signatureLimit L} {h : SlotHistory} (hv : Survived v h)
    {m : Message} (σ : Option Signature) (ho : plantReply v h m ≠ .overflow) :
    Survived v (ScanBank.record h m σ) := by
  intro j hj
  rw [ScanBank.messages_record] at hj
  split at hj
  · exact hv _ hj
  rename_i hn
  rw [List.length_append, List.length_singleton] at hj
  by_cases hb : j.val < h.messages.length
  · exact hv _ hb
  have he : j.val = h.messages.length := by omega
  have hs : h.messages.length < signatureLimit := he ▸ j.isLt
  rw [show j = ⟨h.messages.length,hs⟩ from Fin.ext he]
  exact fun e => ho ((plantReply_overflow v h m hn hs).mpr e)

/-- A planted reply that is not an overflow is the visible signature. -/
theorem plantReply_of_live (v : Visible signatureLimit L) (h : SlotHistory) (m : Message)
    (ho : plantReply v h m ≠ .overflow) :
    plantReply v h m = .reply (v.signVisible h.log m) := by
  unfold plantReply at *
  split_ifs at ho ⊢ <;> first | rfl | contradiction

/-- A cut reply that is not an overflow is the honest reply of the register after the request's
exchange, which is the register after recording the request (with any recorded reply `σ`). -/
theorem cutReply_of_live (pk : PublicKey) (d : ExchangeReg B L) (h : SlotHistory)
    (m : Message) (σ : Option Signature)
    (ho : cutReply pk h m (exchState pk h d) ≠ .overflow) :
    cutReply pk h m (exchState pk h d) =
      .reply ((exchState pk (ScanBank.record h m σ) d).1.reply m) := by
  rw [ScanBank.record, exchState_record]
  unfold cutReply SeededReg.stopReply at *
  split_ifs at ho ⊢ <;> first | rfl | contradiction

/-- At a live prefix, the actual stopped signer and the planted signer
return the same reply, including overflow and encoding exhaustion. -/
theorem sign_planted_eq (hL : L ≤ digestAttemptLimit) (hfin : SlotHistory)
    (z : ExchangeReg B L × PlantAux signatureLimit L B) (h : SlotHistory) (m : Message)
    (σ : Option Signature) (hh : h.log ++ [⟨m, σ⟩] <+: hfin.log)
    (hs : h.messages.length < signatureLimit) (hv : Survived (plantedOf hfin z).1 h) :
    cutReply z.1.1.keys.1 h m (exchState z.1.1.keys.1 h z.1) =
      plantReply (plantedOf hfin z).1 h m := by
  have he := pathwise_overflow (hL.trans digestAttemptLimit_lt.le) hfin z h
    ((List.prefix_append ..).trans hh) hs m
  by_cases ho : plantReply (plantedOf hfin z).1 h m = .overflow
  · exact (he.mpr ho).trans ho.symm
  rw [cutReply_of_live _ _ _ _ σ (mt he.mp ho), plantReply_of_live _ _ _ ho]
  let g := ScanBank.record h m σ
  have hm : g.Signed m := by
    rw [SlotHistory.Signed, ScanBank.messages_record]
    split
    · assumption
    · simp
  have hg : g.slotOf m = h.slotOf m := by
    by_cases hn : h.Signed m
    · exact (ScanBank.slot_prefix (h := h) (g := g) (List.prefix_append ..) hn).2
    exact (ScanBank.first_slot h m σ hn).trans (List.idxOf_of_notMem hn).symm
  have hj : g.slotOf m < signatureLimit := by
    rw [hg]
    exact lt_of_le_of_lt List.idxOf_le_length hs
  have hit := hv.record σ ho ⟨g.slotOf m,hj⟩ (List.idxOf_lt_length_iff.mpr hm)
  exact congrArg SignReply.reply (PlantGraph.landed_reply hfin z g m hL hh hm hj hit h hg.symm)

/-- The entire pathwise comparison for an interval within the signer's
digest attempt limit. -/
theorem plantedOf_pathwise (hL : L ≤ digestAttemptLimit) (hfin : SlotHistory)
    (z : ExchangeReg B L × PlantAux signatureLimit L B) :
    PlantPathwise hfin z.1 (plantedOf hfin z).1 (plantedOf hfin z).2 where
  publicKey := pathwise_publicKey hfin z
  direct h hh y := pathwise_direct (hL.trans digestAttemptLimit_lt.le) hfin z h hh y
  ver h hh b hb := pathwise_ver (hL.trans digestAttemptLimit_lt.le) hfin z h hh b hb
  overflow h hh hs m := pathwise_overflow (hL.trans digestAttemptLimit_lt.le) hfin z h hh hs m
  reply h m σ hh hs hv := sign_planted_eq hL hfin z h m σ hh hs hv

end leanSphincs.QuantumProof
