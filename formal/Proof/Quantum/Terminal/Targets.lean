/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Interface.Analysis
public import Proof.Classification.Verifier

/-!
# The rows the verifier reads under an allowed table

The terminal lemma (`ref_no_win`) reads the verifier's Keccak-256 calls through the reference
oracle on an allowed table: the low bits of the reference answer at the cell of the input
(`Terminal.wideAt`, `Terminal.routedAnswers_apply`). This file fixes the row of every input the
verifier makes and states what an allowed table guarantees on each row.

* **Rows of the verifier's inputs.** A tweakable input of a position parses to the position's row
  (`row_tweakable`): its visible or hidden row when the position is planted, its surrogate when it is
  a boundary node of the top layer (`positionRow`). An encoding input of an active key parses to the
  key's encoding row (`row_encodingInput`), and the digest input at the public key to its digest row
  (`row_messageDigestInput`).
* **Visible rows bind.** An answer with the planted label of a visible row is read at its canonical
  input only (`input_eq_of_row_visible`).
* **Hidden rows and surrogates exclude.** A hidden row whose output is visible never answers the
  output's label (`refAnswer_notMem_hiddenForbidden`), and a surrogate's node never answers the
  surrogate (`answerLabel_ne_of_row_surrogate`).
* **Encodings.** An encoding input whose answer decodes to the prepared word is a planted trial's
  input, and answers the trial's planted answer (`trialAnswer_of_row_encoding`).
* **Digests.** A digest answer with a kept index whose every leaf some landing opens is the landing
  of the slot of a requested message, at the landing's randomizer (`landing_of_row_digest`).
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.QuantumProof.Terminal

variable [Params]

open Security Concrete QuantumGame

variable {s w B : ℕ}

/-! ## The verifier's view -/

/-- The full-width reference answer that the verifier reads at a Keccak-256 input: the reference
answer of the allowed table at the input's cell of the analysis domain. -/
noncomputable def wideAt (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    (b : HashInput) : ShakeOutput :=
  v.refAnswer h f.1 (domCell B .keccak b)

/-- On an input of at most 688 bytes, the verifier's Keccak-256 answer is the low part of the wide
reference answer. -/
theorem routedAnswers_apply (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    {b : HashInput} (hb : b.length ≤ 688) :
    routedAnswers v h f b = lowAnswer (wideAt v h f b) :=
  routedAnswers_apply_of_le v h f (hb.trans (le_max_right _ _))

/-- The 144-bit label of the verifier's Keccak-256 answer on an input of at most 688 bytes. -/
theorem truncateHash_routedAnswers (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    {b : HashInput} (hb : b.length ≤ 688) :
    truncateHash (routedAnswers v h f b) = answerLabel (wideAt v h f b) := by
  rw [routedAnswers_apply v h f hb, answerLabel]

omit [Params] in
/-- The cell of a fitting Keccak-256 input has the input's bytes. -/
theorem domCell_bytes {b : HashInput} (hb : b.length ≤ 688) :
    (domCell B .keccak b).2.bytes = b := by
  rw [domCell_of_le .keccak (hb.trans (le_max_right _ _)), addressOf_bytes]

/-! ## Rows of the verifier's inputs -/

/-- The row of a position's tweakable inputs: its hidden or visible row when the position is
planted, its surrogate when it is the boundary node of a level of the top layer, no row otherwise. -/
noncomputable def positionRow (v : Visible s w) (p : Position) : Row :=
  open Classical in
  if Planted p then
    match v.hiddenEdge p with
    | some slot => .hidden p slot
    | none => .visible p
  else
    match surrogateAt p with
    | some sp => .surrogate sp
    | none => .none

/-- An input of other than `3 n + 78` bytes is no digest input. -/
theorem digestCell_eq_none (v : Visible s w) {b : HashInput}
    (hb : b.length ≠ 3 * hashBytes + 78) : v.digestCell b = none := by
  have hn : ¬ ∃ mr : Message × Randomness,
      messageDigestInput v.publicKey.parameter v.publicKey.root mr.1 mr.2 = b := by
    rintro ⟨mr, hmr⟩
    exact hb (hmr ▸ messageDigestInput_length' _ _ _ _)
  rw [Visible.digestCell, dite_eq_right hn]

/-- The digest input at the public key, for a message and a randomizer, is a digest cell. -/
theorem digestCell_messageDigestInput (v : Visible s w) (m : Message) (r : Randomness) :
    v.digestCell (messageDigestInput v.publicKey.parameter v.publicKey.root m r) = some (m, r) := by
  have hex : ∃ mr : Message × Randomness, messageDigestInput v.publicKey.parameter
      v.publicKey.root mr.1 mr.2 = messageDigestInput v.publicKey.parameter v.publicKey.root m r :=
    ⟨(m, r), rfl⟩
  rw [Visible.digestCell, dite_eq_left hex]
  obtain ⟨-, -, hm, hr⟩ := messageDigestInput_injective hex.choose_spec
  exact congrArg some (Prod.ext hm hr)

/-- The length of a tweakable input: `n + 22` bytes of parameter and address, then the payload. -/
theorem tweakableHashInput_length_eq (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    (tweakableHashInput parameter domain payload).length = hashBytes + 22 + payload.length :=
  tweakableHashInput_length' parameter domain payload

/-- A tweakable input of a position, whose payload is not of the `2 n + 56` bytes that would make
it a digest input, parses to the position's row. -/
theorem row_tweakable (v : Visible s w) (p : Position) {payload : HashInput}
    (hlen : payload.length ≠ 2 * hashBytes + 56)
    (hfit : (tweakableHashInput v.publicKey.parameter p.domain payload).length ≤ 688) :
    v.row (domCell B .keccak (tweakableHashInput v.publicKey.parameter p.domain payload)) =
      positionRow v p := by
  have hdigest : v.digestCell (tweakableHashInput v.publicKey.parameter p.domain payload) = none :=
    digestCell_eq_none v (by rw [tweakableHashInput_length_eq]; omega)
  have hpos : Graph.positionAt (hashDomainFields p.domain) = some p :=
    (Graph.positionAt_some_iff _ p).2 rfl
  rw [domCell_of_le .keccak (hfit.trans (le_max_right _ _))]
  simp only [Visible.row, addressOf_bytes, hdigest,
    TargetAssignment.parseFields_tweakable _ _ _ hlen, hpos, positionRow]
  rfl

/-- The address fields of an active key's encoding determine the key. -/
theorem encodingKeyAt_encoding (key : ActiveKey) :
    encodingKeyAt (hashDomainFields (.encoding key.1.1 key.1.2.1 key.1.2.2)) = some key := by
  have hex : ∃ key' : ActiveKey, hashDomainFields (.encoding key'.1.1 key'.1.2.1 key'.1.2.2) =
      hashDomainFields (.encoding key.1.1 key.1.2.1 key.1.2.2) := ⟨key, rfl⟩
  rw [encodingKeyAt, dite_eq_left hex]
  have hd := hashFields_injective (by trivial) (by trivial) hex.choose_spec
  simp only [HashDomain.encoding.injEq] at hd
  obtain ⟨h1, h2, h3⟩ := hd
  exact congrArg some (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3)))

/-- No position has the address of an encoding. -/
theorem positionAt_encoding (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    Graph.positionAt (hashDomainFields (.encoding lay tree leaf)) = none := by
  cases hp : Graph.positionAt (hashDomainFields (.encoding lay tree leaf)) with
  | none => rfl
  | some p =>
      have hd := hashFields_injective (Position.domain_inRange p) (by trivial)
        ((Graph.positionAt_some_iff _ p).1 hp)
      cases p <;> simp [Position.domain] at hd

/-- The length of an encoding input on an `n`-byte message: `2 n + 26` bytes. -/
theorem encodingInput_length (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) {message : HashInput} (hmsg : message.length = hashBytes)
    (counter : Counter) :
    (Wots.encodingInput parameter lay tree leaf message counter).length = 2 * hashBytes + 26 := by
  rw [Wots.encodingInput, tweakableHashInput_length_eq, List.length_append, hmsg,
      show (bytesBE 4 counter).length = 4 from bytesBE_length _ _]
  omega

/-- An encoding input of an active key on an `n`-byte message parses to the key's encoding row. -/
theorem row_encodingInput (v : Visible s w) (key : ActiveKey) {message : HashInput}
    (hmsg : message.length = hashBytes) (counter : Counter) :
    v.row (domCell B .keccak (Wots.encodingInput v.publicKey.parameter key.1.1 key.1.2.1 key.1.2.2
      message counter)) = .encoding key := by
  have hn := hashBytes_eq
  have hlen := encodingInput_length v.publicKey.parameter key.1.1 key.1.2.1 key.1.2.2 hmsg counter
  have hdigest := digestCell_eq_none v (b := Wots.encodingInput v.publicKey.parameter key.1.1
    key.1.2.1 key.1.2.2 message counter) (by omega)
  have hpay : (message ++ bytesBE 4 counter).length ≠ 2 * hashBytes + 56 := by
    rw [List.length_append, hmsg,
      show (bytesBE 4 counter).length = 4 from bytesBE_length _ _]; omega
  rw [domCell_of_le .keccak (by omega)]
  unfold Wots.encodingInput at hdigest
  simp only [Visible.row, addressOf_bytes, hdigest, Wots.encodingInput,
    TargetAssignment.parseFields_tweakable _ _ _ hpay, positionAt_encoding,
    encodingKeyAt_encoding]

/-- The digest input at the public key parses to its digest row. -/
theorem row_messageDigestInput (v : Visible s w) (m : Message) (r : Randomness) :
    v.row (domCell B .keccak (messageDigestInput v.publicKey.parameter v.publicKey.root m r)) =
      .digest m r := by
  have hn := hashBytes_eq
  have hlen := messageDigestInput_length' v.publicKey.parameter v.publicKey.root m r
  rw [domCell_of_le .keccak (by omega)]
  simp only [Visible.row, addressOf_bytes, digestCell_messageDigestInput]

/-! ## What an allowed table guarantees on each row -/

/-- A cell whose route is its own cell answers the allowed table there, which avoids the input's
forbidden answers. -/
theorem refAnswer_notMem_forbidden (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    {y : AnalysisDom B} (hroute : v.route h y = .cell (.inl y)) :
    v.refAnswer h f.1 y ∉ forbidden v y := by
  rw [Visible.refAnswer, hroute]
  exact f.2 (.inl y)

/-- An answer with the planted label of a visible row is read at the row's canonical input. -/
theorem input_eq_of_row_visible (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    {y : AnalysisDom B} {p : Position} (hrow : v.row y = .visible p)
    (hlabel : answerLabel (v.refAnswer h f.1 y) = answerLabel (v.labelAt v.revealed p)) :
    y.2.bytes = v.input v.revealed p := by
  by_contra hne
  have hroute : v.route h y = .cell (.inl y) := by
    rw [Visible.route, hrow]
    exact ite_eq_right hne
  have hmem := refAnswer_notMem_forbidden v h f hroute
  simp only [forbidden, hrow, hne, ↓reduceIte, mem_labelSet] at hmem
  exact hmem hlabel

/-- A hidden row answers its own cell, which avoids the answers its row forbids: the label of its
output when that label is visible. -/
theorem refAnswer_notMem_hiddenForbidden (v : Visible s w) (h : SlotHistory)
    (f : AllowedTable v B) {y : AnalysisDom B} {p : Position} {slot : HiddenSlot}
    (hrow : v.row y = .hidden p slot) :
    v.refAnswer h f.1 y ∉ v.hiddenForbidden p := by
  have hroute : v.route h y = .cell (.inl y) := by
    rw [Visible.route, hrow]
  have hmem := refAnswer_notMem_forbidden v h f hroute
  rwa [forbidden, hrow] at hmem

/-- The boundary node of a surrogate never answers the surrogate's label. -/
theorem answerLabel_ne_of_row_surrogate (v : Visible s w) (h : SlotHistory)
    (f : AllowedTable v B) {y : AnalysisDom B} {sp : SurrogatePosition}
    (hrow : v.row y = .surrogate sp) :
    answerLabel (v.refAnswer h f.1 y) ≠ answerLabel (v.surrogate sp) := by
  have hroute : v.route h y = .cell (.inl y) := by
    rw [Visible.route, hrow]
  exact fun heq => refAnswer_notMem_forbidden v h f hroute
    ((mem_forbidden_of_row_surrogate hrow).2 heq)

/-- An encoding input whose answer decodes to the prepared word is the input of a planted trial,
and answers the trial's planted answer. -/
theorem trialAnswer_of_row_encoding (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    {y : AnalysisDom B} {key : ActiveKey} (hrow : v.row y = .encoding key)
    (hdecode : TargetSum.decodeOutput (lowAnswer (v.refAnswer h f.1 y)) = some (v.prepared key)) :
    v.trialAnswer key y.2.bytes = some (v.refAnswer h f.1 y) := by
  cases htrial : v.trialAnswer key y.2.bytes with
  | none =>
      have hroute : v.route h y = .cell (.inl y) := by
        rw [Visible.route, hrow]
        simp only [htrial]
      have hmem := refAnswer_notMem_forbidden v h f hroute
      simp [forbidden, hrow, htrial, hdecode] at hmem
  | some z =>
      have hroute : v.route h y = .const z := by
        rw [Visible.route, hrow]
        simp only [htrial]
      rw [Visible.refAnswer, hroute]

/-! ## Tweakable reads of the verifier

The verifier reads a position through a tweakable input `P ‖ ADRS ‖ payload` of at most 688 bytes,
whose payload is not of the `2 n + 56` bytes of a digest input. The label of the read binds as the
position's row dictates. -/

/-- A tweakable read of a planted position that reads no hidden slot, labelled with the position's
planted label, is the position's canonical input. -/
theorem tweakable_eq_input (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    {p : Position} (hp : Planted p) (hedge : v.hiddenEdge p = none) {payload : HashInput}
    (hlen : payload.length ≠ 2 * hashBytes + 56)
    (hfit : (tweakableHashInput v.publicKey.parameter p.domain payload).length ≤ 688)
    (hlabel : truncateHash (routedAnswers v h f
      (tweakableHashInput v.publicKey.parameter p.domain payload)) =
        answerLabel (v.labelAt v.revealed p)) :
    tweakableHashInput v.publicKey.parameter p.domain payload = v.input v.revealed p := by
  have hrow : v.row (domCell B .keccak
      (tweakableHashInput v.publicKey.parameter p.domain payload)) = .visible p := by
    rw [row_tweakable v p hlen hfit, positionRow, ite_eq_left hp, hedge]
  rw [truncateHash_routedAnswers v h f hfit] at hlabel
  rw [← domCell_bytes (B := B) hfit]
  exact input_eq_of_row_visible v h f hrow hlabel

/-- A tweakable read of a planted position that reads a hidden slot never has the label of the
answers its row forbids. -/
theorem truncateHash_ne_of_hiddenEdge (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    {p : Position} (hp : Planted p) {slot : HiddenSlot} (hedge : v.hiddenEdge p = some slot)
    {z : ShakeOutput} (hforbidden : v.hiddenForbidden p = labelSet z) {payload : HashInput}
    (hlen : payload.length ≠ 2 * hashBytes + 56)
    (hfit : (tweakableHashInput v.publicKey.parameter p.domain payload).length ≤ 688) :
    truncateHash (routedAnswers v h f
      (tweakableHashInput v.publicKey.parameter p.domain payload)) ≠ answerLabel z := by
  have hrow : v.row (domCell B .keccak
      (tweakableHashInput v.publicKey.parameter p.domain payload)) = .hidden p slot := by
    rw [row_tweakable v p hlen hfit, positionRow, ite_eq_left hp, hedge]
  rw [truncateHash_routedAnswers v h f hfit]
  intro heq
  exact refAnswer_notMem_hiddenForbidden v h f hrow (by rw [hforbidden, mem_labelSet]; exact heq)

/-- A tweakable read of the boundary node of a surrogate never has the surrogate's label. -/
theorem truncateHash_ne_surrogate (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    {p : Position} (hp : ¬Planted p) {sp : SurrogatePosition} (hsp : surrogateAt p = some sp)
    {payload : HashInput} (hlen : payload.length ≠ 2 * hashBytes + 56)
    (hfit : (tweakableHashInput v.publicKey.parameter p.domain payload).length ≤ 688) :
    truncateHash (routedAnswers v h f
      (tweakableHashInput v.publicKey.parameter p.domain payload)) ≠
        answerLabel (v.surrogate sp) := by
  have hrow : v.row (domCell B .keccak
      (tweakableHashInput v.publicKey.parameter p.domain payload)) = .surrogate sp := by
    rw [row_tweakable v p hlen hfit, positionRow, ite_eq_right hp, hsp]
  rw [truncateHash_routedAnswers v h f hfit]
  exact answerLabel_ne_of_row_surrogate v h f hrow

/-! ## Landings -/

/-- The first landed answer of a scan comes after only unlanded answers. -/
theorem not_landed_of_lt_firstLanded {row : ScanRow w} {i : Fin w} (h : firstLanded row = some i)
    {j : Fin w} (hj : j < i) : ¬Landed (parseIndex (row.answers j)) := by
  obtain ⟨-, k, hk, hki, hbefore⟩ := List.find?_eq_some_iff_getElem.1 h
  have hk' : k = i.val := by
    rw [List.getElem_finRange] at hki
    exact congrArg Fin.val hki ▸ rfl
  have := hbefore j.val (by rw [hk']; exact hj)
  simpa [List.getElem_finRange] using this

/-- A scan without a landed answer has no landed answer at any offset. -/
theorem not_landed_of_firstLanded_eq_none {row : ScanRow w} (h : firstLanded row = none)
    (j : Fin w) : ¬Landed (parseIndex (row.answers j)) := by
  have := List.find?_eq_none.1 h j (List.mem_finRange j)
  simpa using this

/-- The landing value of a scan whose first landed answer is at offset `i`. -/
theorem landingValue_of_firstLanded {row : ScanRow w} {i : Fin w} (h : firstLanded row = some i) :
    landingValue row = row.answers i := by
  unfold landingValue landing
  split <;> simp_all

/-- The landing offset of a scan whose first landed answer is at offset `i`. -/
theorem landingOffset_of_firstLanded {row : ScanRow w} {i : Fin w}
    (h : firstLanded row = some i) : landingOffset row = i.val := by
  simp only [landingOffset, h]

/-- A digest answer with a kept index whose every leaf some landing opens is answered at the landing
of the slot of a requested message: the message holds slot `j`, the randomizer is the landing's, and
the answer is the landing value. -/
theorem landing_of_row_digest (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B)
    {y : AnalysisDom B} {m : Message} {r : Randomness} (hrow : v.row y = .digest m r)
    (hmem : v.refAnswer h f.1 y ∈ v.digestForbidden) :
    ∃ j : Fin s, h.Signed m ∧ h.slotOf m = j.val ∧ landingRandomness (v.tape j) = r ∧
      v.refAnswer h f.1 y = landingValue (v.tape j) := by
  have hlanded : Landed (parseIndex (v.refAnswer h f.1 y)) := by
    obtain ⟨hl, -⟩ := (Finset.mem_filter.1 hmem).2
    exact hl
  have hfree : v.route h y = .cell (.inl y) → False := fun hroute =>
    refAnswer_notMem_forbidden v h f hroute (by rwa [forbidden, hrow])
  unfold Visible.refAnswer at hlanded hmem ⊢
  by_cases hm : h.Signed m ∧ h.slotOf m < s
  swap
  · exact (hfree (by rw [Visible.route, hrow]; exact dite_eq_right hm)).elim
  set j : Fin s := ⟨h.slotOf m, hm.2⟩ with hj
  set offset := (r - (v.tape j).start).toNat with hoffset
  by_cases hoff : offset < w
  swap
  · exact (hfree (by rw [Visible.route, hrow]; simp only [dite_eq_left hm, ← hj, ← hoffset,
      dite_eq_right hoff])).elim
  by_cases hle : offset ≤ landingOffset (v.tape j)
  swap
  · have hroute : v.route h y = .cell (.inr (j, ⟨offset, hoff⟩)) := by
      rw [Visible.route, hrow]
      simp only [dite_eq_left hm, ← hj, ← hoffset, dite_eq_left hoff, ite_eq_right hle]
    rw [hroute] at hmem
    exact (f.2 (.inr (j, ⟨offset, hoff⟩)) hmem).elim
  have hroute : v.route h y = .const ((v.tape j).answers ⟨offset, hoff⟩) := by
    rw [Visible.route, hrow]
    simp only [dite_eq_left hm, ← hj, ← hoffset, dite_eq_left hoff, ite_eq_left hle]
  rw [hroute] at hlanded ⊢
  cases hfirst : firstLanded (v.tape j) with
  | none => exact (not_landed_of_firstLanded_eq_none hfirst _ hlanded).elim
  | some i =>
      rw [landingOffset_of_firstLanded hfirst] at hle
      have hi : (⟨offset, hoff⟩ : Fin w) = i := by
        by_contra hne
        exact not_landed_of_lt_firstLanded hfirst
          (lt_of_le_of_ne (Fin.mk_le_mk.2 hle) hne) hlanded
      refine ⟨j, hm.1, rfl, ?_, by rw [landingValue_of_firstLanded hfirst, hi]⟩
      rw [landingRandomness, landingOffset_of_firstLanded hfirst, ← congrArg Fin.val hi]
      change (v.tape j).start + BitVec.ofNat digestBits (r - (v.tape j).start).toNat = r
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [BitVec.add_comm, BitVec.sub_add_cancel]

end leanSphincs.QuantumProof.Terminal
