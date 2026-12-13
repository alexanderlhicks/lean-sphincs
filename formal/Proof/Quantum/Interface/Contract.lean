/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Game
public import Proof.GraphView.Signer
public import Proof.GraphView.Cache
public import Proof.Classification.Wots

/-!
# The classical contract of the quantum proof

The classical objects shared by the planted game, the visible signer and the terminal lemma of the
quantum strong-unforgeability proof.

* **Wide answers.** Keccak-256 and SHAKE256 answer on one table `AnalysisDom B → ShakeOutput`; a
  Keccak-256 read is the low 256 bits of its wide answer (`lowAnswer`), and a label or a digest is
  read from those bits (`answerLabel`, `parseIndex`, `parseLeaves`).
* **The tape.** Row `j` of a `Tape s w` presamples the scan of signing slot `j`: the start `R0`,
  the first `w` scan answers and a landed filler used on overflow. Its landing is the first answer
  with a kept index, else the filler (`landing`); `openedLeaves` and `coverage` collect the FORS
  leaves the landings select. The rows of a uniform tape are independent (`tapeLaw_apply`).
* **Visible data.** `Visible s w` is the static data the reference signer and the reference oracle
  use: the tape, the public key, the planted labels (among them the surrogates, the labels of the
  boundary nodes of the top layer, `surrogatePosition`), the planted encoding trials and the
  revealed secret values. The secret slots (`HiddenSlot`) that are not revealed are hidden
  (`Visible.isHidden`): the chain values strictly below the prepared digit and the unopened FORS
  secrets. Their values form a `HiddenTable`.
* **Rows.** Every input of the analysis domain parses to at most one row (`Visible.row`), which
  fixes its forbidden answers (`forbidden`), its route under a slot history (`Visible.route`: a
  planted constant or a free cell) and, for a hidden row, whether it is the canonical input under the hidden
  values (`hiddenCanonical`).
* **Free cells.** The reference oracle reads a table on `FreeCell s w B`: the analysis domain and
  one replacement cell per slot and scan offset, which answers the scan cells past the landing once
  the slot has been requested. `AllowedTable v B` is the set of such tables that avoid every
  forbidden answer, and `routedAnswers` is the Keccak-256 function the verifier sees on one.
* **The visible signer.** `Visible.signVisible` assembles the reply to a signing request from the
  visible data alone.
* **The visible law.** Given the tape, the visible data is the image of a uniform `VisibleSeed`
  (`visibleOf`, `visibleGiven`): uniform parameter, labels and secret values, and the stopped
  encoding search of every active key (`stopTrials`). The root is read from the labels. Such data is
  well formed (`Visible.WellFormed`).
* **The prepared word.** A stopped search keeps the first codeword of the full search
  (`findSome?_stopTrials`), so the prepared word is the reference word of the honest signer's search
  (`Visible.prepared_eq_word`). It suffices that the function answers the planted trials
  (`Visible.prepared_eq_word_of_trials`, `Visible.prepared_eq_word_of_wellFormed`): its search
  stops at the same codeword, or exhausts the same counters. A trial that decodes is the selected
  one (`Visible.selection_of_mem_trials`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumProof

variable [Params]

open Security

/-! ## Wide answers -/

/-- The analysis domain: tagged byte strings of length at most `max B 688`. It contains the
adversary's window and every input of key generation, signing and verification. -/
abbrev AnalysisDom (B : ℕ) := QuantumGame.Port (max B 688)

/-- The Keccak-256 answer carried by a wide answer: its low 256 bits. -/
def lowAnswer (y : ShakeOutput) : HashOutput := y.setWidth hashOutputBits

/-- The 144-bit label of a wide answer: the truncated Keccak-256 answer. -/
def answerLabel (y : ShakeOutput) : Digest := truncateHash (lowAnswer y)

/-- The message digest a wide answer of the digest call gives: its first `DIGEST_BYTES` bytes. -/
def parseDigest (y : ShakeOutput) : MessageDigest :=
  BitVec.ofNat messageDigestBits (lowAnswer y).toNat

/-- The index a wide answer of the digest call selects (`Concrete.blockIndex`). -/
def parseIndex (y : ShakeOutput) : Index := Concrete.blockIndex (lowAnswer y)

/-- The FORS leaves a wide answer of the digest call selects. -/
def parseLeaves (y : ShakeOutput) : FTree → FLeaf := Concrete.digestLeaves (parseDigest y)

/-- The address of a byte string of length at most `N`. -/
def addressOf {N : ℕ} (b : HashInput) (h : b.length ≤ N) : QuantumGame.Address N :=
  ⟨⟨b.length, Nat.lt_succ_of_le h⟩, b.get⟩

omit [Params] in
/-- The address of a byte string has exactly its bytes. -/
theorem addressOf_bytes {N : ℕ} (b : HashInput) (h : b.length ≤ N) : (addressOf b h).bytes = b :=
  List.ofFn_get b

/-- The Keccak-256 input of the analysis domain with the given bytes, if they fit. -/
def keccakPort (B : ℕ) (b : HashInput) : Option (AnalysisDom B) :=
  if h : b.length ≤ max B 688 then some (.keccak, addressOf b h) else none

/-! ## Kept instances and the presampled scan -/

/-- A kept instance: an index below `2^r`. -/
abbrev Kept := {i : Index // Landed i}

/-- A wide answer of the digest call whose index is a kept instance. -/
abbrev LandedAnswer := {y : ShakeOutput // Landed (parseIndex y)}

/-- The zero answer selects a kept instance. -/
theorem landed_parseIndex_zero : Landed (parseIndex 0) := by
  simp [parseIndex, lowAnswer, Concrete.blockIndex, Concrete.digestIndex, Concrete.digestTree,
    Concrete.digestKeypair, Concrete.digestInt, Concrete.digestByte, Landed]

/-- The zero answer is a landed answer. -/
instance : Nonempty LandedAnswer := ⟨⟨0, landed_parseIndex_zero⟩⟩

/-- One presampled scan: the start `R0`, the answers of the cells `R0, R0 + 1, …, R0 + width - 1`
and a filler, an answer with a kept index that stands for the landing when no scanned answer has
one. -/
structure ScanRow (width : ℕ) where
  /-- The randomizer `R0` the scan starts from. -/
  start : Randomness
  /-- The answer of the digest call at `R0 + i`. -/
  answers : Fin width → ShakeOutput
  /-- The landing used when no scanned answer has a kept index. -/
  filler : LandedAnswer
deriving DecidableEq

/-- A scan row as a triple. -/
def ScanRow.equivProd (width : ℕ) :
    ScanRow width ≃ Randomness × (Fin width → ShakeOutput) × LandedAnswer where
  toFun r := (r.start, r.answers, r.filler)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Scan rows are finite: they are triples of finite types. -/
instance (width : ℕ) : Fintype (ScanRow width) := Fintype.ofEquiv _ (ScanRow.equivProd width).symm

/-- Scan rows exist: every component type is nonempty. -/
instance (width : ℕ) : Nonempty (ScanRow width) := (ScanRow.equivProd width).nonempty

/-- The presampled scans of the `slots` signing slots. -/
abbrev Tape (slots width : ℕ) := Fin slots → ScanRow width

/-- The law of a scan row: uniform start, independent uniform answers and a uniform landed
filler. -/
noncomputable def rowLaw (width : ℕ) : PMF (ScanRow width) :=
  Cslib.Probability.PMF.uniformOfFintype _

/-- The law of a tape: the uniform tape, whose rows are independent of law `rowLaw`
(`tapeLaw_apply`). -/
noncomputable def tapeLaw (slots width : ℕ) : PMF (Tape slots width) :=
  Cslib.Probability.PMF.uniformOfFintype _

variable {s w : ℕ}

/-- A scan row has mass the inverse of the number of rows. -/
theorem rowLaw_apply (row : ScanRow w) :
    rowLaw w row = (Fintype.card (ScanRow w) : ℝ≥0∞)⁻¹ :=
  Cslib.Probability.PMF.uniformOfFintype_apply row

/-- The rows of a tape are independent of law `rowLaw`: the mass of a tape is the product of the
masses of its rows. -/
theorem tapeLaw_apply (t : Tape s w) : tapeLaw s w t = ∏ j, rowLaw w (t j) := by
  simp only [tapeLaw, rowLaw_apply, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow, ENNReal.inv_pow]

/-- The first scanned answer with a kept index. -/
def firstLanded (row : ScanRow w) : Option (Fin w) :=
  (List.finRange w).find? fun i => decide (Landed (parseIndex (row.answers i)))

/-- The first landed answer has a kept index. -/
theorem landed_of_firstLanded {row : ScanRow w} {i : Fin w} (h : firstLanded row = some i) :
    Landed (parseIndex (row.answers i)) := by
  simpa using List.find?_some h

/-- The landing of a scan: its first answer with a kept index, else the filler. -/
def landing (row : ScanRow w) : LandedAnswer :=
  match h : firstLanded row with
  | some i => ⟨row.answers i, landed_of_firstLanded h⟩
  | none => row.filler

/-- The wide answer of the landing. -/
def landingValue (row : ScanRow w) : ShakeOutput := (landing row).1

/-- The scan offset of the landing; `w` on overflow, where the filler stands one past the last
scanned cell. -/
def landingOffset (row : ScanRow w) : ℕ :=
  match firstLanded row with
  | some i => i.val
  | none => w

/-- The randomizer of the landing, `R0 + landingOffset`, the randomizer of the signature. -/
def landingRandomness (row : ScanRow w) : Randomness :=
  row.start + BitVec.ofNat digestBits (landingOffset row)

/-- The kept instance each slot's landing selects. -/
def landIdx (t : Tape s w) (j : Fin s) : Kept :=
  ⟨parseIndex (landing (t j)).1, (landing (t j)).2⟩

/-- The leaves of FORS tree `tr` of instance `i` that some landing selects. -/
def openedLeaves (t : Tape s w) (i : Kept) (tr : FTree) : Finset FLeaf :=
  (Finset.univ.filter fun j => landIdx t j = i).image fun j => parseLeaves (landingValue (t j)) tr

/-- The covered fraction of digests in units of `2^-144`: `2^-44 · Σ_i Π_t |U_{i,t}|`. For the
keys of the headline theorems (`h = 28` index bits, `k a = 160` leaf bits) a uniform digest has a
kept index whose every leaf is opened with probability `coverage t / 2^144`. -/
def coverage (t : Tape s w) : ℚ :=
  (∑ i : Kept, ∏ tr : FTree, ((openedLeaves t i tr).card : ℚ)) / 2 ^ 44

/-! ## Keys, surrogates and secret slots -/

/-- Whether a WOTS+C key lies on the path of a kept instance is decidable: a search over the
finitely many indices. -/
instance (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    Decidable (PrunedGraph.KeyActive lay tree leaf) :=
  inferInstanceAs (Decidable (∃ index : Index, Landed index ∧ _ ∧ _))

/-- A WOTS+C key on the path of a kept instance: a layer, a tree and a leaf. -/
abbrev ActiveKey :=
  {k : Layer × TreeIndex × LeafIndex // PrunedGraph.KeyActive k.1 k.2.1 k.2.2}

/-- The key of layer `lay` on the path of a kept instance. -/
def keyAt (i : Kept) (lay : Layer) : ActiveKey :=
  ⟨(lay, Concrete.treeIndexAt i.1 lay, Concrete.leafIndexAt i.1 lay), i.1, i.2, rfl, rfl⟩

/-- A surrogate: a level of the top layer's tree at or above the kept subtree, whose off-spine
sibling has no canonical input (`PrunedGraph.boundary`). -/
abbrev SurrogatePosition := {level : Fin maxLayerHeight // keptHeight topLayer ≤ level.val}

/-- The boundary node of a surrogate: the off-spine sibling at its level of the top layer's root
tree (a WOTS public key at level `0`, a tree node above). Its label is the surrogate, and it has no
canonical input. -/
def surrogatePosition (sp : SurrogatePosition) : Position :=
  GraphCorrectness.treePosition topLayer Concrete.rootTree sp.1.val sp.1.isLt.le
    ⟨boundaryIndex sp.1.val, PrunedGraph.boundaryIndex_lt _⟩

/-- The secret slots: the values of the chains of the active keys (`j = 0` is the chain start) and
the FORS secrets of the kept instances. -/
inductive HiddenSlot where
  /-- Value `j` of chain `i` of `key`. -/
  | chain (key : ActiveKey) (i : ChainIndex) (j : Digit)
  /-- The secret of leaf `l` of FORS tree `tr` of instance `i`. -/
  | fors (i : Kept) (tr : FTree) (l : FLeaf)
deriving DecidableEq

/-- The secret slots as a sum. -/
def HiddenSlot.equivSum :
    HiddenSlot ≃ (ActiveKey × ChainIndex × Digit) ⊕ (Kept × FTree × FLeaf) where
  toFun
    | .chain key i j => .inl (key, i, j)
    | .fors i tr l => .inr (i, tr, l)
  invFun
    | .inl p => .chain p.1 p.2.1 p.2.2
    | .inr p => .fors p.1 p.2.1 p.2.2
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl

/-- The secret slots are finite, through `HiddenSlot.equivSum`. -/
instance : Fintype HiddenSlot := Fintype.ofEquiv _ HiddenSlot.equivSum.symm

/-- The values of every secret slot. -/
abbrev HiddenTable := HiddenSlot → ShakeOutput

/-! ## Visible data -/

/-- The static visible data of the planted game, fixed at the start and independent of the
requests. Wide answers are full width; the scheme reads their labels.

* `labels`: the planted labels of the positions other than chain positions (tree and WOTS-pk nodes,
  FORS leaves and nodes, `T_k`), including the off-spine boundary nodes of the top layer, whose
  labels are the surrogates (`Visible.surrogate`); chain values are slot values.
* `trials`: for every active key, the planted answers of its encoding search for the key's
  message, by counter, up to the first success or over all counters on exhaustion.
* `revealed`: the values of the secret slots that are not hidden (`Visible.isHidden`); the entries
  at hidden slots are not read.

The fields are independent; `Visible.WellFormed` states the relations that the law of the visible
data guarantees (the root is read from the labels, and every search is stopped). -/
structure Visible (slots width : ℕ) where
  /-- The presampled scans. -/
  tape : Tape slots width
  /-- The public key `P ‖ root`. -/
  publicKey : PublicKey
  /-- The planted labels of the non-chain positions. -/
  labels : Position → ShakeOutput
  /-- The planted encoding trials of every active key: counters and answers. -/
  trials : ActiveKey → List (Counter × ShakeOutput)
  /-- The revealed secret values. -/
  revealed : HiddenSlot → ShakeOutput

namespace Visible

variable (v : Visible s w)

/-- The public data of the planted graph (roots, paths, FORS keys) read from the labels. -/
def data : GraphView.PublicData := GraphView.publicData fun p => lowAnswer (v.labels p)

/-- The message a key signs: the root of the tree below it, or the FORS key at the bottom layer. -/
def keyMessage (key : ActiveKey) : HashInput := v.data.keyMessage key.1.1 key.1.2.1 key.1.2.2

/-- The first planted trial of a key whose answer decodes to a codeword, with its counter. -/
def selection (key : ActiveKey) : Option (Counter × Encoding) :=
  (v.trials key).findSome? fun trial =>
    (TargetSum.decodeOutput (lowAnswer trial.2)).map fun word => (trial.1, word)

/-- The prepared word of a key: the codeword of its successful trial, or the dummy word on
exhaustion. For a stopped search it is the reference word `ReferenceChoice.word` of any Keccak-256
function that answers the trials (`Visible.prepared_eq_word`). -/
noncomputable def prepared (key : ActiveKey) : Encoding :=
  ((v.selection key).map Prod.snd).getD ReferenceChoice.dummyWord

/-- A secret slot is hidden when it is a chain value strictly below the prepared digit or the
secret of a FORS leaf that no landing opens. -/
noncomputable def isHidden : HiddenSlot → Bool
  | .chain key i j => decide (j < v.prepared key i)
  | .fors i tr l => decide (l ∉ openedLeaves v.tape i tr)

/-- The value of a secret slot: the hidden value at a hidden slot, the revealed one otherwise. -/
noncomputable def slotValue (x : HiddenTable) (slot : HiddenSlot) : ShakeOutput :=
  if v.isHidden slot then x slot else v.revealed slot

end Visible

/-! ## The planted graph -/

/-- The positions the planted graph labels: the chains, WOTS public keys and tree nodes the honest
key computes, and every position of the FORS instances of kept indices. -/
def Planted : Position → Prop
  | .chain lay tree leaf _ _ => PrunedGraph.KeyActive lay tree leaf
  | .leaf lay tree leaf => PrunedGraph.KeyActive lay tree leaf
  | .node lay tree level index => PrunedGraph.NodeActive lay tree (level.val + 1) index.val
  | .fleaf index _ _ => Landed index
  | .fnode index _ _ _ => Landed index
  | .froots index => Landed index

/-- The surrogate whose target sits at a position (`PrunedGraph.boundary`). -/
def surrogateAt : Position → Option SurrogatePosition
  | .leaf lay tree leaf =>
      if h : lay = topLayer ∧ tree = Concrete.rootTree ∧ keptHeight topLayer = 0 ∧
          leaf.val = boundaryIndex 0 then
        some ⟨⟨0, maxLayerHeight_pos⟩, h.2.2.1.le⟩
      else none
  | .node lay tree level index =>
      if hlevel : level.val + 1 < maxLayerHeight then
        if h : lay = topLayer ∧ tree = Concrete.rootTree ∧ keptHeight topLayer ≤ level.val + 1 ∧
            index.val = boundaryIndex (level.val + 1) then
          some ⟨⟨level.val + 1, hlevel⟩, h.2.2.1⟩
        else none
      else none
  | _ => none

/-- The boundary node of a surrogate carries that surrogate. -/
theorem surrogateAt_surrogatePosition (sp : SurrogatePosition) :
    surrogateAt (surrogatePosition sp) = some sp := by
  obtain ⟨⟨level, hlevel⟩, hlower⟩ := sp
  cases level with
  | zero =>
      have hzero : keptHeight topLayer = 0 := Nat.le_zero.mp hlower
      simp [surrogatePosition, GraphCorrectness.treePosition, surrogateAt, hzero]
  | succ level =>
      simp [surrogatePosition, GraphCorrectness.treePosition, surrogateAt, hlevel, hlower]

/-- A position that carries a surrogate is its boundary node. -/
theorem surrogatePosition_of_surrogateAt {p : Position} {sp : SurrogatePosition}
    (h : surrogateAt p = some sp) : surrogatePosition sp = p := by
  cases p with
  | leaf lay tree leaf =>
      simp only [surrogateAt] at h
      split_ifs at h with hp
      cases h
      obtain ⟨rfl, rfl, -, hleaf⟩ := hp
      simp [surrogatePosition, GraphCorrectness.treePosition, ← hleaf]
  | node lay tree level index =>
      simp only [surrogateAt] at h
      split_ifs at h with hlevel hp
      cases h
      obtain ⟨rfl, rfl, -, hindex⟩ := hp
      simp [surrogatePosition, GraphCorrectness.treePosition, ← hindex]
  | chain | fleaf | fnode | froots => cases h

namespace Visible

variable (v : Visible s w)

/-- The surrogate of a level: the planted label of its boundary node. -/
def surrogate (sp : SurrogatePosition) : ShakeOutput := v.labels (surrogatePosition sp)

/-- The public data reads the surrogates on the top layer's authentication paths: above the kept
subtree, the path of a kept leaf passes through the boundary node of each level. -/
theorem data_treePath_boundary (leaf : LeafIndex) (level : Fin (layerHeight topLayer))
    (hlower : keptHeight topLayer ≤ level.val) (hleaf : leaf.val / 2 ^ keptHeight topLayer = 0) :
    v.data.treePath topLayer Concrete.rootTree leaf level =
      answerLabel (v.surrogate ⟨⟨level.val, level.isLt.trans_le (layerHeight_le _)⟩, hlower⟩) := by
  have hdiv : leaf.val / 2 ^ level.val = 0 := by
    rw [show level.val = keptHeight topLayer + (level.val - keptHeight topLayer) by omega, pow_add,
      ← Nat.div_div_eq_div_mul, hleaf, Nat.zero_div]
  simp only [data, GraphView.publicData, surrogate, surrogatePosition, answerLabel, hdiv,
    boundaryIndex, spineIndex, Nat.zero_div]

end Visible

/-- The digit after a chain step: the value the step outputs. -/
def ChainStep.next (step : ChainStep) : Digit :=
  ⟨step.val + 1, by have := step.isLt; have := two_le_chainLength; omega⟩

/-- The digit a chain step reads: the value the step inputs. -/
def ChainStep.input (step : ChainStep) : Digit :=
  ⟨step.val, by have := step.isLt; omega⟩

namespace Visible

variable (v : Visible s w)

open Classical in
/-- The planted labels of every position under the hidden values `x`: a chain position of an
active key is labelled by the chain value its step outputs. -/
noncomputable def labelAt (x : HiddenTable) : Position → ShakeOutput
  | .chain lay tree leaf i step =>
      if h : PrunedGraph.KeyActive lay tree leaf then
        v.slotValue x (.chain ⟨(lay, tree, leaf), h⟩ i (ChainStep.next step))
      else v.labels (.chain lay tree leaf i step)
  | p => v.labels p

/-- The planted label of the boundary node of a surrogate is the surrogate. -/
theorem labelAt_surrogatePosition (x : HiddenTable) (sp : SurrogatePosition) :
    v.labelAt x (surrogatePosition sp) = v.surrogate sp := by
  obtain ⟨⟨level, hlevel⟩, hlower⟩ := sp
  cases level <;> rfl

/-- The planted chain starts under the hidden values `x`. -/
noncomputable def chainStart (x : HiddenTable) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (i : ChainIndex) : Digest :=
  if h : PrunedGraph.KeyActive lay tree leaf then
    answerLabel (v.slotValue x
      (.chain ⟨(lay, tree, leaf), h⟩ i ⟨0, by have := two_le_chainLength; omega⟩))
  else 0

/-- The planted FORS secrets under the hidden values `x`. -/
noncomputable def forsSecret (x : HiddenTable) : ForsSecrets := fun index tr l =>
  if h : Landed index then answerLabel (v.slotValue x (.fors ⟨index, h⟩ tr l)) else 0

/-- The canonical input of a position under the hidden values `x`: its tweak and the labels of its
children, or its secret. -/
noncomputable def input (x : HiddenTable) (p : Position) : HashInput :=
  Graph.canonicalGraphInput v.publicKey.parameter (v.chainStart x) (v.forsSecret x) p
    fun q => lowAnswer (v.labelAt x q)

/-- The hidden secret slot a planted position reads, if it reads one: the input value of a chain
step below the prepared digit, or the secret of an unopened FORS leaf. -/
noncomputable def hiddenEdge : Position → Option HiddenSlot
  | .chain lay tree leaf i step =>
      if h : PrunedGraph.KeyActive lay tree leaf then
        let slot := HiddenSlot.chain ⟨(lay, tree, leaf), h⟩ i (ChainStep.input step)
        if v.isHidden slot then some slot else none
      else none
  | .fleaf index tr l =>
      if h : Landed index then
        let slot := HiddenSlot.fors ⟨index, h⟩ tr l
        if v.isHidden slot then some slot else none
      else none
  | _ => none

end Visible

/-! ## Rows -/

/-- The row of an input of the analysis domain. -/
inductive Row where
  /-- No row: a SHAKE256 input, or a Keccak-256 input outside the scheme's formats. -/
  | none
  /-- A planted position that reads only visible values. -/
  | visible (p : Position)
  /-- A planted position that reads the hidden slot `slot`. -/
  | hidden (p : Position) (slot : HiddenSlot)
  /-- The boundary node of a surrogate (`surrogatePosition`), which has no canonical input. -/
  | surrogate (sp : SurrogatePosition)
  /-- The encoding of an active key. -/
  | encoding (key : ActiveKey)
  /-- The digest call at the public key, for a message and a randomizer. -/
  | digest (m : Message) (r : Randomness)

open Classical in
/-- The active key whose encoding has these address fields. -/
noncomputable def encodingKeyAt (fields : TweakFields) : Option ActiveKey :=
  if h : ∃ key : ActiveKey,
      hashDomainFields (.encoding key.1.1 key.1.2.1 key.1.2.2) = fields then
    some h.choose
  else none

/-- The labels whose 144-bit prefix is that of `z₀`. -/
def labelSet (z₀ : ShakeOutput) : Finset ShakeOutput :=
  Finset.univ.filter fun z => answerLabel z = answerLabel z₀

@[simp]
theorem mem_labelSet {z z₀ : ShakeOutput} : z ∈ labelSet z₀ ↔ answerLabel z = answerLabel z₀ := by
  simp [labelSet]

namespace Visible

variable (v : Visible s w)

open Classical in
/-- The message and randomizer of a digest input at the public key. -/
noncomputable def digestCell (b : HashInput) : Option (Message × Randomness) :=
  @dite _ (∃ mr : Message × Randomness,
      messageDigestInput v.publicKey.parameter v.publicKey.root mr.1 mr.2 = b)
    (Classical.propDecidable _) (fun h => some h.choose) (fun _ => none)

open Classical in
/-- The row of an input: a digest input at the public key, a planted position (hidden when it
reads a hidden slot), a surrogate's node, an active key's encoding, or no row. Address fields
are read as in `TargetAssignment.parseFields`. -/
noncomputable def row {B : ℕ} (y : AnalysisDom B) : Row :=
  match y with
  | (.shake, _) => .none
  | (.keccak, a) =>
    match v.digestCell a.bytes with
    | some mr => .digest mr.1 mr.2
    | none =>
      match TargetAssignment.parseFields v.publicKey.parameter a.bytes with
      | none => .none
      | some fields =>
        match Graph.positionAt fields with
        | some p =>
          if Planted p then
            match v.hiddenEdge p with
            | some slot => .hidden p slot
            | none => .visible p
          else
            match surrogateAt p with
            | some sp => .surrogate sp
            | none => .none
        | none =>
          match encodingKeyAt fields with
          | some key => .encoding key
          | none => .none

/-- The planted answer of a key's encoding trial at these bytes, if they are a trial's input. -/
def trialAnswer (key : ActiveKey) (b : HashInput) : Option ShakeOutput :=
  ((v.trials key).find? fun trial =>
    Wots.encodingInput v.publicKey.parameter key.1.1 key.1.2.1 key.1.2.2 (v.keyMessage key)
      trial.1 = b).map Prod.snd

/-- The answer of the planted table at the canonical input of the hidden row at position `p`: the
label of the step's output, hidden or visible. -/
noncomputable def edgeOutput (x : HiddenTable) (p : Position) : ShakeOutput := v.labelAt x p

/-- The digest answers excluded at a free digest cell: an index that is kept and whose every leaf
some landing opens. -/
def digestForbidden : Finset ShakeOutput :=
  Finset.univ.filter fun z =>
    ∃ h : Landed (parseIndex z), ∀ tr, parseLeaves z tr ∈ openedLeaves v.tape ⟨_, h⟩ tr

/-- The answers a hidden row excludes at every input: the visible label of its output, or nothing
when the output is hidden too. -/
noncomputable def hiddenForbidden (p : Position) : Finset ShakeOutput :=
  match p with
  | .chain lay tree leaf i step =>
      if h : PrunedGraph.KeyActive lay tree leaf then
        if v.isHidden (.chain ⟨(lay, tree, leaf), h⟩ i (ChainStep.next step)) then ∅
        else labelSet (v.labelAt v.revealed p)
      else ∅
  | p => labelSet (v.labels p)

end Visible

variable {B : ℕ}

/-- The forbidden answers at an input, on the 144-bit labels (answers are excluded together with
every answer of the same label, `labelSet`):

* a visible row excludes its label at every input but its canonical one;
* a hidden row excludes the label of its output at every input when that label is visible;
* the boundary node of a surrogate, which has no canonical input, excludes the surrogate (its
  planted label, which its parent's canonical input and the authentication paths read) at every
  input;
* an encoding excludes, at every input but a planted trial's, the answers that decode to the
  prepared word;
* a digest cell excludes the answers with a kept index whose every leaf some landing opens;
* other inputs exclude nothing. -/
noncomputable def forbidden (v : Visible s w) (y : AnalysisDom B) : Finset ShakeOutput :=
  match v.row y with
  | .none => ∅
  | .visible p =>
      if y.2.bytes = v.input v.revealed p then ∅ else labelSet (v.labelAt v.revealed p)
  | .hidden p _ => v.hiddenForbidden p
  | .surrogate sp => labelSet (v.surrogate sp)
  | .encoding key =>
      if (v.trialAnswer key y.2.bytes).isSome then ∅
      else Finset.univ.filter fun z => TargetSum.decodeOutput (lowAnswer z) = some (v.prepared key)
  | .digest _ _ => v.digestForbidden

/-- At the boundary node of a surrogate, an answer is forbidden exactly when it has the surrogate's
label. -/
theorem mem_forbidden_of_row_surrogate {v : Visible s w} {y : AnalysisDom B}
    {sp : SurrogatePosition} (h : v.row y = .surrogate sp) {z : ShakeOutput} :
    z ∈ forbidden v y ↔ answerLabel z = answerLabel (v.surrogate sp) := by
  rw [forbidden, h, mem_labelSet]

/-- The boundary node of a surrogate forbids, at every input, the label that the authentication
path of each kept leaf of the top layer reads at its level. -/
theorem mem_forbidden_of_treePath {v : Visible s w} {y : AnalysisDom B}
    {level : Fin (layerHeight topLayer)} {hlower : keptHeight topLayer ≤ level.val}
    (h : v.row y = .surrogate ⟨⟨level.val, level.isLt.trans_le (layerHeight_le _)⟩, hlower⟩)
    {leaf : LeafIndex} (hleaf : leaf.val / 2 ^ keptHeight topLayer = 0) {z : ShakeOutput}
    (hz : answerLabel z = v.data.treePath topLayer Concrete.rootTree leaf level) :
    z ∈ forbidden v y := by
  rw [mem_forbidden_of_row_surrogate h, hz, v.data_treePath_boundary leaf level hlower hleaf]

/-- The hidden slot whose canonical input `y` is under the hidden values `x`, if any: `y` is the
input of a hidden row computed from the hidden value it reads. -/
noncomputable def hiddenCanonical (v : Visible s w) (x : HiddenTable) (y : AnalysisDom B) :
    Option HiddenSlot :=
  match v.row y with
  | .hidden p slot => if y.2.bytes = v.input x p then some slot else none
  | _ => none

/-! ## Signing history, routes and allowed tables -/

/-- The signing requests so far, with their replies, in order. -/
structure SlotHistory where
  /-- The requests and replies. -/
  log : QueryLog SigningSpec

namespace SlotHistory

/-- The distinct requested messages, in the order of their first request. -/
def messages (h : SlotHistory) : List Message :=
  (h.log.map Sigma.fst).foldl (fun acc m => if m ∈ acc then acc else acc ++ [m]) []

/-- The slot of a message: its rank among the distinct requested messages, or the next free slot
when it has not been requested. -/
def slotOf (h : SlotHistory) (m : Message) : ℕ := h.messages.idxOf m

/-- The message has been requested. -/
def Signed (h : SlotHistory) (m : Message) : Prop := m ∈ h.messages

/-- Whether a message has been requested is decidable: membership in a list. -/
instance (h : SlotHistory) (m : Message) : Decidable (h.Signed m) :=
  inferInstanceAs (Decidable (m ∈ h.messages))

end SlotHistory

/-- A free cell: an input of the analysis domain, or the replacement cell of a slot and a scan
offset. -/
abbrev FreeCell (slots width B : ℕ) := AnalysisDom B ⊕ (Fin slots × Fin width)

/-- Where the planted table answers an input: a planted constant or a free cell. -/
inductive Route (slots width B : ℕ) where
  /-- A constant answer. -/
  | const (z : ShakeOutput)
  /-- The answer of a free cell. -/
  | cell (c : FreeCell slots width B)

namespace Visible

variable (v : Visible s w)

/-- The route of an input under a slot history. A visible row's canonical input and a planted
encoding trial answer their planted constants. Once the message `m` holds slot `j`, the scan cell
`R0_j + i` (`i < w`) of the digest of `m` answers the tape's `i`-th answer up to the landing and the
replacement cell `(j, i)` past it. Every other input answers its own cell. -/
noncomputable def route (h : SlotHistory) (y : AnalysisDom B) : Route s w B :=
  match v.row y with
  | .visible p => if y.2.bytes = v.input v.revealed p then .const (v.labelAt v.revealed p)
      else .cell (.inl y)
  | .encoding key =>
      match v.trialAnswer key y.2.bytes with
      | some z => .const z
      | none => .cell (.inl y)
  | .digest m r =>
      if hm : h.Signed m ∧ h.slotOf m < s then
        let j : Fin s := ⟨h.slotOf m, hm.2⟩
        let offset := (r - (v.tape j).start).toNat
        if hoff : offset < w then
          if offset ≤ landingOffset (v.tape j) then .const ((v.tape j).answers ⟨offset, hoff⟩)
          else .cell (.inr (j, ⟨offset, hoff⟩))
        else .cell (.inl y)
      else .cell (.inl y)
  | _ => .cell (.inl y)

/-- The answer of the reference table: the route, read in the free table `f`. -/
noncomputable def refAnswer (h : SlotHistory) (f : FreeCell s w B → ShakeOutput)
    (y : AnalysisDom B) : ShakeOutput :=
  match v.route h y with
  | .const z => z
  | .cell c => f c

/-- The answer of the planted table: at the canonical input of a hidden row under the hidden
values `x` the planted label of its output, elsewhere the reference answer. -/
noncomputable def answer (x : HiddenTable) (h : SlotHistory) (f : FreeCell s w B → ShakeOutput)
    (y : AnalysisDom B) : ShakeOutput :=
  match v.row y with
  | .hidden p _ => if y.2.bytes = v.input x p then v.edgeOutput x p else v.refAnswer h f y
  | _ => v.refAnswer h f y

end Visible

/-- The forbidden answers of a free cell: those of its input, or those of a digest cell for a
replacement cell. -/
noncomputable def forbiddenCell (v : Visible s w) : FreeCell s w B → Finset ShakeOutput
  | .inl y => forbidden v y
  | .inr _ => v.digestForbidden

/-- The free tables that avoid every forbidden answer. -/
def AllowedTable (v : Visible s w) (B : ℕ) : Type :=
  {f : FreeCell s w B → ShakeOutput // ∀ c, f c ∉ forbiddenCell v c}

/-- The Keccak-256 function the verifier sees under an allowed table and a slot history: the low
bits of the reference answer on the analysis domain, `0` outside it. -/
noncomputable def routedAnswers (v : Visible s w) (h : SlotHistory) (f : AllowedTable v B) :
    QueryImpl HashSpec Id :=
  ⟨fun b => match keccakPort B b with
    | some y => lowAnswer (v.refAnswer h f.1 y)
    | none => 0⟩

/-! ## The visible signer -/

namespace Visible

variable (v : Visible s w)

/-- The FORS opening of a kept instance for the selected leaves: the revealed secrets of the
leaves, the labels of their siblings and the public FORS path. -/
noncomputable def forsOpening (i : Kept) (leaves : FTree → FLeaf) : FTree → TreeOpening :=
  fun tr => ⟨answerLabel (v.revealed (.fors i tr (leaves tr))),
    GraphView.treePathOf v.data i.1 tr (leaves tr)
      (answerLabel (v.labels (.fleaf i.1 tr (Concrete.sib (leaves tr)))))⟩

/-- The reply of the visible signer to a request for `m` after the requests `log`: the slot of
`m` fixes its tape row, whose landing gives the randomizer, the index and the FORS leaves; every
layer signs with its successful trial's counter and the revealed chain values at the prepared
digits. It fails when the slot is past the tape or a key's search is exhausted. -/
noncomputable def signVisible (log : QueryLog SigningSpec) (m : Message) : Option Signature :=
  let h : SlotHistory := ⟨log⟩
  if hj : h.slotOf m < s then
    let row := v.tape ⟨h.slotOf m, hj⟩
    let i : Kept := ⟨parseIndex (landing row).1, (landing row).2⟩
    let leaves := parseLeaves (landingValue row)
    (Completeness.allSome fun lay => v.selection (keyAt i lay)).map fun found =>
      ⟨landingRandomness row, v.forsOpening i leaves,
        GraphView.layerSignatures v.data i.1 found fun lay c =>
          answerLabel (v.revealed (.chain (keyAt i lay) c ((found lay).2 c)))⟩
  else none

end Visible

/-! ## The law of the visible data -/

/-- The uniform randomness of the visible data beside the tape: the public parameter, the planted
labels (the surrogates among them), the answers of every active key's encoding search by counter and
the values of the secret slots. -/
abbrev VisibleSeed :=
  PublicParameter × (Position → ShakeOutput) × (ActiveKey → Counter → ShakeOutput) ×
    (HiddenSlot → ShakeOutput)

/-- The full encoding search over the answers `a`: the trials of the counters
`0, 1, …, encodingAttemptLimit - 1` in order. -/
def allTrials (a : Counter → ShakeOutput) : List (Counter × ShakeOutput) :=
  (List.range encodingAttemptLimit).map fun c =>
    (BitVec.ofNat counterBits c, a (BitVec.ofNat counterBits c))

omit [Params] in
/-- A list up to and including its first element that satisfies `p`, or the whole list when none
does. -/
def takeThrough {α : Type*} (p : α → Bool) : List α → List α
  | [] => []
  | x :: l => if p x then [x] else x :: takeThrough p l

/-- The stopped encoding search over the answers `a`: the trials of `allTrials a` up to and
including the first whose answer decodes to a codeword, or all of them when none does. -/
def stopTrials (a : Counter → ShakeOutput) : List (Counter × ShakeOutput) :=
  takeThrough (fun trial => (TargetSum.decodeOutput (lowAnswer trial.2)).isSome) (allTrials a)

/-- The visible data of a tape and a seed: the public key is the parameter and the root of the
planted labels, and every active key keeps its stopped encoding search. -/
def visibleOf (t : Tape s w) (ω : VisibleSeed) : Visible s w where
  tape := t
  publicKey := ⟨(GraphView.publicData fun p => lowAnswer (ω.2.1 p)).root, ω.1⟩
  labels := ω.2.1
  trials key := stopTrials (ω.2.2.1 key)
  revealed := ω.2.2.2

/-- The law of the visible data given the tape: the image of a uniform seed under `visibleOf`. -/
noncomputable def visibleGiven (t : Tape s w) : PMF (Visible s w) :=
  (Cslib.Probability.PMF.uniformOfFintype VisibleSeed).map (visibleOf t)

/-- Well-formed visible data: the root of the public key is the root the labels give, and the
trials of every active key are a stopped encoding search, so that the counters are `0, 1, …` in
order and only the last trial may decode to a codeword. Every visible data of the law
`visibleGiven` is well formed (`wellFormed_of_mem_support_visibleGiven`). -/
structure Visible.WellFormed (v : Visible s w) : Prop where
  /-- The root of the public key is that of the planted labels. -/
  root : v.publicKey.root = v.data.root
  /-- The trials of every active key are a stopped search. -/
  trials : ∀ key, ∃ a : Counter → ShakeOutput, v.trials key = stopTrials a

/-- The visible data of a tape and a seed is well formed. -/
theorem visibleOf_wellFormed (t : Tape s w) (ω : VisibleSeed) : (visibleOf t ω).WellFormed where
  root := rfl
  trials key := ⟨ω.2.2.1 key, by simp only [visibleOf]⟩

/-- The visible data in the support of the law given the tape `t` is well formed and has tape
`t`. -/
theorem wellFormed_of_mem_support_visibleGiven {t : Tape s w} {v : Visible s w}
    (h : v ∈ (visibleGiven t).support) : v.WellFormed ∧ v.tape = t := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨visibleOf_wellFormed t ω, rfl⟩

/-! ## The prepared word -/

omit [Params] in
/-- A search for a first success through a list cut after its first success is the search
through the whole list. -/
theorem findSome?_takeThrough {α β : Type*} {p : α → Bool} {g : α → Option β}
    (hg : ∀ x, (g x).isSome = p x) (L : List α) :
    (takeThrough p L).findSome? g = L.findSome? g := by
  induction L with
  | nil => rfl
  | cons x l ih =>
      cases hx : p x
      · have hgx : g x = none := Option.not_isSome_iff_eq_none.mp (by rw [hg, hx]; simp)
        simp only [takeThrough, hx, Bool.false_eq_true, ↓reduceIte, List.findSome?_cons, hgx, ih]
      · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hg x).trans hx)
        simp only [takeThrough, hx, ↓reduceIte, List.findSome?_cons, hb]

omit [Params] in
/-- In a list cut after its first success, the success is the only element that satisfies `p`, so
a search for a first success finds it. -/
theorem findSome?_takeThrough_of_mem {α β : Type*} {p : α → Bool} {g : α → Option β}
    (hg : ∀ x, (g x).isSome = p x) {L : List α} {x : α} (hx : x ∈ takeThrough p L)
    (hpx : p x = true) : (takeThrough p L).findSome? g = g x := by
  induction L with
  | nil => cases hx
  | cons y l ih =>
      cases hy : p y
      · have hgy : g y = none := Option.not_isSome_iff_eq_none.mp (by rw [hg, hy]; simp)
        simp only [takeThrough, hy, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx
        · rw [hy] at hpx
          cases hpx
        · rw [List.findSome?_cons, hgy, ih hx]
      · simp only [takeThrough, hy, ↓reduceIte, List.mem_singleton] at hx ⊢
        subst hx
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hg _).trans hy)
        rw [List.findSome?_cons, hb, List.findSome?_nil]

/-- Stopping the encoding search at its first codeword keeps its first codeword: a search for a
first success through the stopped trials is the search through all counters. -/
theorem findSome?_stopTrials {β : Type*} (a : Counter → ShakeOutput)
    {g : Counter × ShakeOutput → Option β}
    (hg : ∀ trial, (g trial).isSome = (TargetSum.decodeOutput (lowAnswer trial.2)).isSome) :
    (stopTrials a).findSome? g = (allTrials a).findSome? g :=
  findSome?_takeThrough hg _

/-- In a stopped search, the only trial that decodes to a codeword is the selected one: a key whose
trials are a stopped search and contain a trial decoding to `word` selects that trial, and its
prepared word is `word`. -/
theorem Visible.selection_of_mem_trials (v : Visible s w) {key : ActiveKey}
    {a : Counter → ShakeOutput} (htrials : v.trials key = stopTrials a)
    {trial : Counter × ShakeOutput} (hmem : trial ∈ v.trials key) {word : Encoding}
    (hword : TargetSum.decodeOutput (lowAnswer trial.2) = some word) :
    v.selection key = some (trial.1, word) ∧ v.prepared key = word := by
  have hsel : v.selection key = some (trial.1, word) := by
    rw [htrials] at hmem
    rw [Visible.selection, htrials, stopTrials,
      findSome?_takeThrough_of_mem (fun _ => Option.isSome_map) hmem (by rw [hword]; rfl), hword]
    rfl
  exact ⟨hsel, by rw [Visible.prepared, hsel]; rfl⟩

omit [Params] in
/-- A search for a first success through a whole list agrees with a search through the list cut
after its first success, as soon as the two searches agree on the cut list: the cut ends at a
success, where both searches stop. -/
theorem findSome?_eq_findSome?_takeThrough {α β : Type*} {p : α → Bool} {g h : α → Option β}
    (hg : ∀ x, (g x).isSome = p x) {L : List α} (hh : ∀ x ∈ takeThrough p L, h x = g x) :
    L.findSome? h = (takeThrough p L).findSome? g := by
  induction L with
  | nil => rfl
  | cons x l ih =>
      have hx : h x = g x := hh x (by cases hp : p x <;> simp [takeThrough, hp])
      cases hp : p x
      · have hgx : g x = none := Option.not_isSome_iff_eq_none.mp (by rw [hg, hp]; simp)
        simp only [takeThrough, hp, Bool.false_eq_true, ↓reduceIte, List.findSome?_cons, hx,
          hgx] at hh ⊢
        exact ih fun y hy => hh y (List.mem_cons_of_mem _ hy)
      · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hg x).trans hp)
        simp only [takeThrough, hp, ↓reduceIte, List.findSome?_cons, hx, hb]

/-- The encoding search of the honest signer as a first success over the counters
`start, …, start + attempts - 1`. -/
theorem firstEncoding_eq_findSome? (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (attempts start : ℕ) :
    Prefix.firstEncoding f parameter lay tree leaf message attempts start =
      (List.range' start attempts).findSome? fun c =>
        (TargetSum.decodeOutput (f (Wots.encodingInput parameter lay tree leaf message
          (BitVec.ofNat counterBits c)))).map fun word => (BitVec.ofNat counterBits c, word) := by
  induction attempts generalizing start with
  | zero => rfl
  | succ attempts ih =>
      have henc : evalWithAnswerFn f (Concrete.encode parameter lay tree leaf message
          (BitVec.ofNat counterBits start) : OracleComp HashSpec (Option Encoding)) =
          TargetSum.decodeOutput (f (Wots.encodingInput parameter lay tree leaf message
            (BitVec.ofNat counterBits start))) := by
        simp only [Concrete.encode, evalWithAnswerFn_bind, Completeness.eval_oracleHash,
          evalWithAnswerFn_pure, Wots.encodingInput]
      rw [List.range'_succ, List.findSome?_cons, Prefix.firstEncoding, henc, ← ih]
      cases TargetSum.decodeOutput (f (Wots.encodingInput parameter lay tree leaf message
        (BitVec.ofNat counterBits start))) <;> rfl

/-- The prepared word of a key whose trials are the stopped search over the answers `a` is the
reference word (`ReferenceChoice.word`) of any Keccak-256 function that answers the key's encoding
input at each counter `c` with the low bits of `a c`. -/
theorem Visible.prepared_eq_word (v : Visible s w) (key : ActiveKey) {a : Counter → ShakeOutput}
    (htrials : v.trials key = stopTrials a) (f : QueryImpl HashSpec Id)
    (hf : ∀ c, f (Wots.encodingInput v.publicKey.parameter key.1.1 key.1.2.1 key.1.2.2
      (v.keyMessage key) c) = lowAnswer (a c)) :
    v.prepared key = ReferenceChoice.word f v.publicKey.parameter key.1.1 key.1.2.1 key.1.2.2
      (v.keyMessage key) := by
  have hsel : v.selection key = ReferenceChoice.selection f v.publicKey.parameter key.1.1
      key.1.2.1 key.1.2.2 (v.keyMessage key) := by
    rw [Visible.selection, htrials, findSome?_stopTrials a fun _ => Option.isSome_map, allTrials,
      List.findSome?_map, ReferenceChoice.selection, firstEncoding_eq_findSome?,
      List.range_eq_range']
    simp only [Function.comp_def, hf]
  rw [Visible.prepared, hsel, ReferenceChoice.word]

/-- The prepared word of a key whose trials are a stopped search is the reference word
(`ReferenceChoice.word`) of any Keccak-256 function that answers the key's encoding input at the
counter of each planted trial with the low bits of the trial's answer. Only the planted trials are
constrained: the search of `f` stops at the same codeword, or exhausts the same counters. -/
theorem Visible.prepared_eq_word_of_trials (v : Visible s w) (key : ActiveKey)
    {a : Counter → ShakeOutput} (htrials : v.trials key = stopTrials a) (f : QueryImpl HashSpec Id)
    (hf : ∀ trial ∈ v.trials key, f (Wots.encodingInput v.publicKey.parameter key.1.1 key.1.2.1
      key.1.2.2 (v.keyMessage key) trial.1) = lowAnswer trial.2) :
    v.prepared key = ReferenceChoice.word f v.publicKey.parameter key.1.1 key.1.2.1 key.1.2.2
      (v.keyMessage key) := by
  have hsel : v.selection key = ReferenceChoice.selection f v.publicKey.parameter key.1.1
      key.1.2.1 key.1.2.2 (v.keyMessage key) := by
    rw [Visible.selection, htrials, stopTrials, ← findSome?_eq_findSome?_takeThrough
      (h := fun trial => (TargetSum.decodeOutput (f (Wots.encodingInput v.publicKey.parameter
        key.1.1 key.1.2.1 key.1.2.2 (v.keyMessage key) trial.1))).map fun word => (trial.1, word))
      (fun _ => Option.isSome_map) fun trial htrial => by
        rw [hf trial (htrials ▸ htrial)],
      allTrials, List.findSome?_map, ReferenceChoice.selection, firstEncoding_eq_findSome?,
      List.range_eq_range']
    rfl
  rw [Visible.prepared, hsel, ReferenceChoice.word]

/-- The prepared word of a key of well-formed visible data is the reference word of any Keccak-256
function that answers the key's encoding input at the counter of each planted trial with the low
bits of the trial's answer. -/
theorem Visible.prepared_eq_word_of_wellFormed {v : Visible s w} (hv : v.WellFormed)
    (key : ActiveKey) (f : QueryImpl HashSpec Id)
    (hf : ∀ trial ∈ v.trials key, f (Wots.encodingInput v.publicKey.parameter key.1.1 key.1.2.1
      key.1.2.2 (v.keyMessage key) trial.1) = lowAnswer trial.2) :
    v.prepared key = ReferenceChoice.word f v.publicKey.parameter key.1.1 key.1.2.1 key.1.2.2
      (v.keyMessage key) :=
  v.prepared_eq_word_of_trials key (hv.trials key).choose_spec f hf

end leanSphincs.QuantumProof
