/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Interface.Games
public import Proof.Quantum.Tape

/-!
# The planted law: the cut game's register as visible, hidden and free data

The exact hop from the cut game `P_cut` (`exchangeRuntime`, outcome `Outcome.win`) to the tape
average of the planted game `P_plant` compares two classical averages of fixed-register runs
(`Quantum.QuantumRuntime.eventMass_eq_sum_basis` on the cut side,
`Quantum.QuantumRuntime.eventMass_eq_sum_fixed` on the planted side). This file fixes the
classical statements the comparison consumes.

* **The cut game's classical law.** The register `ExchangeReg B L` of the cut game is uniform
  (`cutGameClassicalLaw`); the initial substate on the public key `pk` has the diagonal of this law
  on the fibre of key generation at `pk`, and nothing elsewhere (`exchangeRuntime_init_diag`). The
  planted register is uniform on the fibre `pk = v.publicKey` (`plantRuntime_init_diag`).
* **The correspondence.** Given the final signing history `hfin` of a leaf, a register of the cut
  game and independent uniform auxiliary data (`PlantAux`) determine a tape, a visible seed, a free
  table and a hidden table (`plantCoords`), hence visible data and a planted register
  (`plantedOf`):
  - the tape row of slot `j` starts at the randomizer `R0` of the `j`-th requested message of `hfin`
    (an auxiliary start past them), scans the bank row `j`, and is spliced past its landing with the
    replacement answers (`tapeSpliceEquiv`), whose discarded answers fill the replacement cells;
  - the planted labels, the encoding trials and the secret values are those of the honest key on
    the honest view of the register (`SeededReg.wideLabels`, `SeededReg.chainStarts`,
    `SeededReg.forsSecrets`, `SeededReg.surrogateValues`); a secret value is hidden or revealed as
    the visible data decides, and the other side is auxiliary;
  - the free table is the base table, except at the cells whose answers the planted table fixes
    (`plantedCell`), which take auxiliary values.
* **The planted law** (`UniformCoords`, `planted_law`, in `Plant.Spec`). The correspondence
  carries the uniform law of the register and the auxiliary data to the uniform law of the
  coordinates, hence to the visible law (`visibleLaw`) with an independent uniform planted
  register.
* **The pathwise property** (`PlantPathwise`; `plantedOf_pathwise` in `Plant.Spec`). Along every
  prefix of `hfin` the cut game, from the register after the exchanges of the prefix
  (`exchState`), and the planted game agree: the same public key, the same `direct` table on the
  window, the same `ver` table at every verifier input, the same overflow decisions, and, at a
  prefix whose slots have all landed (`Survived`), the same reply to every request whose reply
  extends the prefix within `hfin` (`cutReply`, `plantReply`).
-/

@[expose] public section

open OracleComp OracleSpec Quantum
open scoped ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

namespace leanSphincs.QuantumProof

variable [Params]

open QuantumGame Security

variable {B L : ℕ}

/-! ## The classical laws of the two registers -/

variable (B L) in
/-- The law of the dephased register of the cut game: the uniform law on `ExchangeReg B L` (master
seed, label table, base table and slot bank). The initial substate of the cut game on the public
key `pk` is this law restricted to the fibre of key generation at `pk`
(`exchangeRuntime_init_diag`). -/
noncomputable def cutGameClassicalLaw : PMF (ExchangeReg B L) :=
  uniformOfFintype _

/-- The register of the planted game: the free table and the hidden table. -/
abbrev PlantReg (s w B : ℕ) := (FreeCell s w B → ShakeOutput) × HiddenTable

/-- The law of the visible data: a uniform tape, then the visible data given it. -/
noncomputable def visibleLaw (s w : ℕ) : PMF (Visible s w) :=
  (tapeLaw s w).bind visibleGiven

omit [Params] in
/-- Relabelling the outcomes of a subinstrument by an injective map keeps the branch of each
outcome. -/
private theorem branch_map_apply_of_injective' {A A' α β : Type*} [Fintype A] [Fintype A']
    (p : SubInstrument A A' α) {f : α → β} (hf : Function.Injective f) (a : α) :
    (p.map f).branch (f a) = p.branch a := by
  refine LinearMap.ext fun ρ => ?_
  rw [SubInstrument.branch_map_apply, tsum_eq_single (⟨a, rfl⟩ : f ⁻¹' {f a})
    fun i hi => (hi (Subtype.ext (hf i.2))).elim]

omit [Params] in
open Classical in
/-- A diagonal entry of a fiber measurement's branch at `r`: the entry of the input on the fiber of
`r`, zero off it. -/
private theorem branch_fiberMeasure_apply_self {A α : Type*} [Fintype A] [DecidableEq A]
    (g : A → α) (r : α) (ρ : Matrix A A ℂ) (a : A) :
    (fiberMeasure g).branch r ρ a a = if g a = r then ρ a a else 0 := by
  by_cases hr : r ∈ Set.range g
  · rw [show r = ((⟨r, hr⟩ : Set.range g) : α) from rfl, fiberMeasure,
      branch_map_apply_of_injective' _ Subtype.val_injective, DSubInstrument.branch_ofKraus_apply,
      MatrixMap.conj_apply]
    by_cases ha : g a = r <;> simp [fiberProj, Matrix.mul_apply, Matrix.diagonal_apply, ha]
  · have hne : g a ≠ r := fun h => hr ⟨a, h⟩
    have hempty : IsEmpty ((Subtype.val : Set.range g → α) ⁻¹' {r}) :=
      ⟨fun i => hr (i.2 ▸ i.1.2)⟩
    rw [fiberMeasure, SubInstrument.branch_map_apply, tsum_empty]
    simp [hne]

omit [Params] in
/-- A diagonal entry of the uniform superposition is `1 / |A|`. -/
private theorem matrix_uniformState_apply_self' {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] (a : A) : (uniformState A).matrix a a = (Fintype.card A : ℂ)⁻¹ := by
  rw [matrix_uniformState, MatrixMap.conj_apply]
  simp [Matrix.mul_apply, uniformColumnOn, cellAmp_mul_self]

omit [Params] in
/-- The extended real of the inverse cardinality of a nonempty finite type, read as a complex
number, is the mass of a point under the uniform law. -/
private theorem ofReal_re_inv_card {A : Type*} [Fintype A] [Nonempty A] (a : A) :
    ENNReal.ofReal ((Fintype.card A : ℂ)⁻¹).re = uniformOfFintype A a := by
  rw [uniformOfFintype_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

/-- The diagonal of the cut game's initial substate on the public key `pk` is the classical law of
its register on the fibre of key generation at `pk`. -/
theorem exchangeRuntime_init_diag (pk : PublicKey) (d : (exchangeRuntime B L).D) :
    ENNReal.ofReal (((exchangeRuntime B L).init pk).matrix d d).re =
      if pk = d.1.keys.1 then cutGameClassicalLaw B L d else 0 := by
  have key (d : ExchangeReg B L) :
      ENNReal.ofReal ((keygenFiber (fun d : ExchangeReg B L => d.1.keys.1) pk).matrix d d).re =
        if pk = d.1.keys.1 then cutGameClassicalLaw B L d else 0 := by
    rw [keygenFiber, DSubInstrument.matrix_post, branch_fiberMeasure_apply_self,
      matrix_uniformState_apply_self']
    by_cases h : pk = d.1.keys.1
    · simp only [h, ↓reduceIte]
      exact ofReal_re_inv_card d
    · simp [h, Ne.symm h]
  exact key d

/-- The diagonal of the planted game's initial substate on the public key `pk` is the uniform law
of its register when `pk` is the public key of the visible data, and zero otherwise. -/
theorem plantRuntime_init_diag (v : Visible signatureLimit L) (pk : PublicKey)
    (t : (plantRuntime B v).D) :
    ENNReal.ofReal (((plantRuntime B v).init pk).matrix t t).re =
      if pk = v.publicKey then uniformOfFintype (PlantReg signatureLimit L B) t else 0 := by
  have key (t : PlantReg signatureLimit L B) :
      ENNReal.ofReal ((if pk = v.publicKey then uniformState _ else nullState _ :
        SubState (PlantReg signatureLimit L B)).matrix t t).re =
        if pk = v.publicKey then uniformOfFintype (PlantReg signatureLimit L B) t else 0 := by
    split_ifs
    · rw [matrix_uniformState_apply_self']
      exact ofReal_re_inv_card t
    · simp [nullState]
  exact key t

/-! ## Honest readings of the seeded register -/

/-- A wide answer whose label is `label`: its low `digestBits` bits are `label`, its higher bits
those of `pad`. -/
def withLabel (pad : ShakeOutput) (label : Digest) : ShakeOutput :=
  BitVec.ofNat shakeOutputBits (pad.toNat / 2 ^ digestBits * 2 ^ digestBits + label.toNat)

namespace SeededReg

variable (d : SeededReg B)

/-- A computation of the honest algorithms, run on the honest view of the register. -/
def runView {α : Type} (oa : OracleComp HashesSpec α) : α :=
  Id.run (simulateQ (tableImpl d.view) oa)

/-- The public parameter of the register's key. -/
def parameter : PublicParameter :=
  d.keys.1.parameter

/-- The chain starts of every WOTS+C key, derived from the master seed on the honest view. -/
def chainStarts (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : ChainIndex → Digest :=
  d.runView (Seeded.otsSecrets d.parameter lay tree leaf d.1)

/-- The secrets of every FORS tree, derived from the master seed on the honest view. -/
def forsSecrets : ForsSecrets := fun index κ =>
  d.runView (Seeded.forsSecrets d.parameter index κ d.1)

/-- The surrogates of the top layer by level, derived from the master seed on the honest view. -/
def surrogateValues : ℕ → Digest :=
  d.runView (Seeded.surrogates d.parameter d.1 topLayer)

/-- The labels the honest preparation starts from: the surrogates at the boundary nodes of the top
layer, zero elsewhere. -/
def initialLabels (p : Position) : ShakeOutput :=
  match surrogateAt p with
  | some sp => (d.surrogateValues sp.1.val).setWidth shakeOutputBits
  | none => 0

/-- The full-width labels of the planted graph on the honest view: the positions of
`Graph.graphOrder Planted`, children first, each labelled by the honest view's answer at its
canonical input (`Graph.canonicalGraphInput`) over the honest secrets and the labels so far. -/
noncomputable def wideLabels : Position → ShakeOutput :=
  (Graph.graphOrder Planted).foldl (fun lab p => Function.update lab p
    (d.view (domCell B .keccak (Graph.canonicalGraphInput d.parameter d.chainStarts d.forsSecrets
      p fun q => lowAnswer (lab q))))) d.initialLabels

end SeededReg

/-! ## The correspondence -/

/-- The uniform auxiliary data of the correspondence: the coordinates of the planted game that the
cut game does not determine on the given history.

* `starts` and `fillers`: the starts of the slots past the requested messages and the fillers of
  every slot;
* `repl`: the replacement answers spliced into the tape past each landing;
* `labels`: the labels of the positions without an honest label, and the high bits of the
  surrogates;
* `trials`: the answers of the counters past each stopped encoding search;
* `slots` and `pads`: the side of each secret slot that does not carry its honest value (hidden
  or revealed), and the high bits of the chain starts and FORS secrets;
* `free`: the free cells whose base answer the planted table fixes. -/
structure PlantAux (s w B : ℕ) where
  /-- The starts of the slots past the requested messages. -/
  starts : Fin s → Randomness
  /-- The fillers of the slots. -/
  fillers : Fin s → LandedAnswer
  /-- The replacement answers spliced past the landings. -/
  repl : Fin s × Fin w → ShakeOutput
  /-- The labels without an honest label, and the high bits of the surrogates. -/
  labels : Position → ShakeOutput
  /-- The answers of the counters past each stopped encoding search. -/
  trials : ActiveKey → Counter → ShakeOutput
  /-- The side of each secret slot that does not carry its honest value. -/
  slots : HiddenSlot → ShakeOutput
  /-- The high bits of the chain starts and FORS secrets. -/
  pads : HiddenSlot → ShakeOutput
  /-- The free cells whose base answer the planted table fixes. -/
  free : AnalysisDom B → ShakeOutput

namespace PlantAux

/-- The auxiliary data as a product. -/
def equivProd (s w B : ℕ) :
    PlantAux s w B ≃ (Fin s → Randomness) × (Fin s → LandedAnswer) ×
      (Fin s × Fin w → ShakeOutput) × (Position → ShakeOutput) ×
      (ActiveKey → Counter → ShakeOutput) × (HiddenSlot → ShakeOutput) ×
      (HiddenSlot → ShakeOutput) × (AnalysisDom B → ShakeOutput) where
  toFun a := (a.starts, a.fillers, a.repl, a.labels, a.trials, a.slots, a.pads, a.free)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The auxiliary data is finite. -/
noncomputable instance (s w B : ℕ) : Fintype (PlantAux s w B) :=
  Fintype.ofEquiv _ (equivProd s w B).symm

/-- The auxiliary data is nonempty. -/
instance (s w B : ℕ) : Nonempty (PlantAux s w B) :=
  (equivProd s w B).nonempty

end PlantAux

/-- The cells whose answer the planted table fixes at the empty history, so that it never reads the
free table there: the canonical inputs of the visible rows and the planted encoding trials (a
constant route), and the canonical inputs of the hidden rows under the hidden values `x`. -/
noncomputable def plantedCell {s w : ℕ} (v : Visible s w) (x : HiddenTable) (y : AnalysisDom B) :
    Prop :=
  match v.row y with
  | .hidden p _ => y.2.bytes = v.input x p
  | _ =>
    match v.route ⟨[]⟩ y with
    | .const _ => True
    | .cell _ => False

/-- The planted labels of a seeded register: the honest full-width label at a planted position that
is not a chain position, the surrogate (with auxiliary high bits) at the boundary node of a
surrogate, and an auxiliary label elsewhere. The chain values of active keys are secret slots. -/
noncomputable def plantedLabels (d : SeededReg B) (pad : Position → ShakeOutput) :
    Position → ShakeOutput := by
  classical
  exact fun p =>
    match p with
    | .chain lay tree leaf i step => pad (.chain lay tree leaf i step)
    | p =>
      if Planted p then d.wideLabels p
      else
        match surrogateAt p with
        | some sp => withLabel (pad p) (d.surrogateValues sp.1.val)
        | none => pad p

/-- The honest value of a secret slot of a seeded register: a chain start (with auxiliary high
bits), the honest full-width label of the chain step that outputs a later chain value, or a FORS
secret (with auxiliary high bits). -/
noncomputable def honestSlot (d : SeededReg B) (pad : HiddenSlot → ShakeOutput) :
    HiddenSlot → ShakeOutput
  | .chain key i ⟨0, h⟩ =>
      withLabel (pad (.chain key i ⟨0, h⟩)) (d.chainStarts key.1.1 key.1.2.1 key.1.2.2 i)
  | .chain key i ⟨j + 1, hj⟩ =>
      d.wideLabels (.chain key.1.1 key.1.2.1 key.1.2.2 i ⟨j, by omega⟩)
  | .fors index tr l => withLabel (pad (.fors index tr l)) (d.forsSecrets index.1 tr l)

/-- The tape before the splice: slot `j` starts at the randomizer of the `j`-th requested message
of `hfin` (or at an auxiliary start past them), scans the bank row `j`, and has an auxiliary
filler. -/
def rawTape (hfin : SlotHistory) (d : ExchangeReg B L) (a : PlantAux signatureLimit L B) :
    Tape signatureLimit L := fun j =>
  ⟨if hj : j.val < hfin.messages.length then
      scanStart d.1.keys.1 d.1.2.1 (hfin.messages.get ⟨j.val, hj⟩)
    else a.starts j,
    fun i => d.2 (j, i), a.fillers j⟩

open Classical in
/-- **The correspondence.** For the final signing history `hfin`, the coordinates of the planted
game determined by a register of the cut game and the auxiliary data: the spliced tape, the visible
seed (the public parameter, the planted labels, the encoding answers and the revealed values), the
free table and the hidden table.

The encoding answers of an active key are the honest view's answers at the counters of its stopped
search and auxiliary past it; a secret slot carries its honest value on its hidden side (the hidden
table when the slot is hidden, the revealed values otherwise) and an auxiliary value on the other;
the free table is the base table except at the planted cells (`plantedCell`), and the replacement
cells hold the answers the splice discards. -/
noncomputable def plantCoords (hfin : SlotHistory)
    (z : ExchangeReg B L × PlantAux signatureLimit L B) :
    Tape signatureLimit L × VisibleSeed × PlantReg signatureLimit L B :=
  let d := z.1.1
  let a := z.2
  let spliced := tapeSpliceEquiv signatureLimit L (rawTape hfin z.1 a, a.repl)
  let P := d.parameter
  let labels := plantedLabels d a.labels
  let message (key : ActiveKey) : HashInput :=
    (GraphView.publicData fun p => lowAnswer (labels p)).keyMessage key.1.1 key.1.2.1 key.1.2.2
  let encoding (key : ActiveKey) (c : Counter) : ShakeOutput :=
    d.view (domCell B .keccak
      (Wots.encodingInput P key.1.1 key.1.2.1 key.1.2.2 (message key) c))
  let trials (key : ActiveKey) (c : Counter) : ShakeOutput :=
    if c ∈ (stopTrials (encoding key)).map Prod.fst then encoding key c else a.trials key c
  let honest := honestSlot d a.pads
  let v₀ : Visible signatureLimit L := visibleOf spliced.1 (P, labels, trials, honest)
  let revealed (slot : HiddenSlot) : ShakeOutput :=
    if v₀.isHidden slot then a.slots slot else honest slot
  let x (slot : HiddenSlot) : ShakeOutput :=
    if v₀.isHidden slot then honest slot else a.slots slot
  let v : Visible signatureLimit L := visibleOf spliced.1 (P, labels, trials, revealed)
  let f : FreeCell signatureLimit L B → ShakeOutput
    | .inl y => if plantedCell v x y then a.free y else d.2.2 y
    | .inr k => spliced.2 k
  (spliced.1, (P, labels, trials, revealed), (f, x))

/-- The visible data and the planted register that the correspondence assigns to a register of
the cut game and the auxiliary data, for the final signing history `hfin`. -/
noncomputable def plantedOf (hfin : SlotHistory)
    (z : ExchangeReg B L × PlantAux signatureLimit L B) :
    Visible signatureLimit L × PlantReg signatureLimit L B :=
  (visibleOf (plantCoords hfin z).1 (plantCoords hfin z).2.1, (plantCoords hfin z).2.2)

/-! ## The register along a history -/

/-- The register of the cut game after the exchanges of the requests `rest`, made after the
requests `pre`: each request exchanges at the history of the requests before it
(`exchangeAt`). -/
def exchStateFrom (pk : PublicKey) :
    QueryLog SigningSpec → QueryLog SigningSpec → ExchangeReg B L → ExchangeReg B L
  | _, [], d => d
  | pre, e :: rest, d => exchStateFrom pk (pre ++ [e]) rest (exchangeAt pk ⟨pre⟩ e.1 d)

/-- The register of the cut game after the exchanges of the requests of `h`, from the initial
register `d`: the basis state of the register along a run whose signing history is `h`. -/
def exchState (pk : PublicKey) (h : SlotHistory) (d : ExchangeReg B L) : ExchangeReg B L :=
  exchStateFrom pk [] h.log d

/-- Exchanging after one more request extends the exchanges by that request's exchange. -/
theorem exchStateFrom_append (pk : PublicKey) (pre rest : QueryLog SigningSpec)
    (e : (_ : Message) × Option Signature) (d : ExchangeReg B L) :
    exchStateFrom pk pre (rest ++ [e]) d =
      exchangeAt pk ⟨pre ++ rest⟩ e.1 (exchStateFrom pk pre rest d) := by
  induction rest generalizing pre d with
  | nil => simp [exchStateFrom]
  | cons e' rest ih => simp [exchStateFrom, ih, List.append_assoc]

/-- The register after a recorded reply is the exchange of the request applied to the register
before it. -/
theorem exchState_record (pk : PublicKey) (h : SlotHistory) (m : Message) (σ : Option Signature)
    (d : ExchangeReg B L) :
    exchState pk ⟨h.log ++ [⟨m, σ⟩]⟩ d = exchangeAt pk h m (exchState pk h d) := by
  simpa [exchState] using exchStateFrom_append pk [] h.log ⟨m, σ⟩ d

/-- The cut game's reply to a request for `m` at the history `h`, from the register `d` before the
request: the exchange of the request, then the stopped reply. -/
def cutReply (pk : PublicKey) (h : SlotHistory) (m : Message) (d : ExchangeReg B L) :
    SignReply :=
  (exchangeAt pk h m d).1.stopReply L pk h m

/-! ## The pathwise property -/

/-- Every slot used so far has a landing. Overflow terminates the cut game
before the corresponding request can be added to the log. -/
def Survived (v : Visible signatureLimit L) (h : SlotHistory) : Prop :=
  ∀ j : Fin signatureLimit, j.val < h.messages.length → firstLanded (v.tape j) ≠ none

/-- **The pathwise property** of a register `d` of the cut game and of visible data and a planted
register, for the final signing history `hfin`. Along every prefix `h` of `hfin`, with the cut
game's register after the exchanges of `h`:

* `publicKey`: the visible public key is the key of `d`;
* `direct`: the cut and planted `direct` tables agree on the whole window;
* `ver`: the cut and planted `ver` tables agree at the cell of every verifier input
  (`verifyInputLengths`); they may differ at the keyed inputs, which only the honest algorithms
  read;
* `overflow`: a request with a free slot overflows in one game exactly when it does in the other;
* `reply`: at a prefix whose slots have all landed (`Survived`), a request whose recorded reply
  extends `h` within `hfin` gets the same reply in both games.

These are the classical facts the fixed-register runs of the two games need to agree on every leaf
whose final history is `hfin`: a reply that does not extend `h` within `hfin` leads to no such
leaf. -/
structure PlantPathwise (hfin : SlotHistory) (d : ExchangeReg B L) (v : Visible signatureLimit L)
    (t : PlantReg signatureLimit L B) : Prop where
  /-- The visible public key is the key of the register. -/
  publicKey : v.publicKey = d.1.keys.1
  /-- The `direct` tables agree on the window. -/
  direct : ∀ h : SlotHistory, h.log <+: hfin.log → ∀ y : Port B,
    (exchangeRuntime B L).direct d.1.keys.1 h (exchState d.1.keys.1 h d) y =
      (plantRuntime B v).direct d.1.keys.1 h t y
  /-- The `ver` tables agree at every verifier input. -/
  ver : ∀ h : SlotHistory, h.log <+: hfin.log → ∀ b : HashInput, b.length ∈ verifyInputLengths →
    (exchangeRuntime B L).ver d.1.keys.1 h (exchState d.1.keys.1 h d) (domCell B .keccak b) =
      (plantRuntime B v).ver d.1.keys.1 h t (domCell B .keccak b)
  /-- The overflow decisions agree. -/
  overflow : ∀ h : SlotHistory, h.log <+: hfin.log → h.messages.length < signatureLimit →
    ∀ m : Message, cutReply d.1.keys.1 h m (exchState d.1.keys.1 h d) = .overflow ↔
      plantReply v h m = .overflow
  /-- Replies agree at prefixes that have survived all earlier overflow checks. -/
  reply : ∀ (h : SlotHistory) (m : Message) (σ : Option Signature),
    h.log ++ [⟨m, σ⟩] <+: hfin.log → h.messages.length < signatureLimit → Survived v h →
      cutReply d.1.keys.1 h m (exchState d.1.keys.1 h d) = plantReply v h m

end leanSphincs.QuantumProof
