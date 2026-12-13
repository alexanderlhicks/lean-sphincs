/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Interface.Contract
public import Proof.Quantum.Generic.Completion
public import Proof.Quantum.Generic.WideRegister
public import Proof.Seed.Keys
public import VCVio.Quantum.Oracle.ClassicalCalls

/-!
# The compiled game

The quantum game of `Proof/Quantum/Game.lean`, compiled to one quantum program with three kinds of
oracle port, so that every game of the hop chain is a history run of the same program under its own
runtime (`Proof/Quantum/Interface/Games.lean`).

* **Ports** (`gameSpec`). `direct` is a call of the adversary, coherent or classical, on its own
  window `QuantumGame.Port B` and a full-width answer register. `sign m` is a signing request: it
  acts on no register and returns a `SignReply`. `ver` is one Keccak-256 call of the final
  verification, on the analysis domain `AnalysisDom B`. The `direct` and `ver` calls are ranked
  (`ranked`).
* **Outcomes** (`Outcome`). A run ends with a forgery and the verdict, with `lost` (a request past
  `signatureLimit`, or the loss of a subnormalized instrument or initial state), or with `overflow`
  (a stopped scan). The win event (`Outcome.win`) is that of `QuantumGame.wins`, read from the
  outcome and the signing history.
* **Cells** (`windowCell`, `domCell`). The adversary's window and the inputs of the honest
  algorithms address one table on the analysis domain; a Keccak-256 input that fits it is the cell
  that a `ver` call on it reads, so the verifier's view of the reference oracle (`routedAnswers`) is
  the reference answer at that cell (`keccakPort_eq_some_domCell`, `routedAnswers_apply_of_le`).
* **Widening** (`Adversary.widen`). Keccak-256 and SHAKE256 answer from one table of full-width
  answers. The widened adversary carries an ancilla `WideAncilla` in `|+⟩` beside its memory and
  conjugates each coherent call by the exchange of the high answer bits with the ancilla on
  Keccak-256 ports (`widenSwap`, through `Quantum.controlledSwapHiEquiv`). Since `|+⟩` absorbs the
  high bits of a full-width answer, the conjugated call adds to the answer register the
  zero-extended low 256 bits, as the game's Keccak-256 call does.
* **Compilation** (`compile`). The program prepares the initial state, completed by a `lost`
  outcome. It runs classical blocks with uniform coins, basis calls on `direct` and signing
  requests, stopping with `lost` at the request past `signatureLimit` and with `overflow` on an
  `overflow` reply. It runs each coherent call as one `direct` call, completes each local
  instrument by a `lost` outcome, and verifies the forgery with basis calls on `ver`.
-/

@[expose] public section

open OracleComp OracleSpec Quantum
open scoped ComplexOrder

namespace leanSphincs.QuantumProof

variable [Params]

open QuantumGame

/-- Decidable equality of window ports, as one instance: assembled from its components inside
larger products, it exceeds the instance search budget. -/
instance (B : ℕ) : DecidableEq (Port B) := inferInstance

/-! ## Ports, replies and outcomes -/

/-- The ports of the compiled game. -/
inductive GamePort where
  /-- A call of the adversary on its window, coherent or classical. -/
  | direct
  /-- A signing request for a message. -/
  | sign (m : Message)
  /-- A Keccak-256 call of the final verification. -/
  | ver

/-- The reply to a signing request: the signer's answer, or the end of the run on a stopped scan. -/
inductive SignReply where
  /-- The signer's answer. -/
  | reply (σ : Option Signature)
  /-- The scan of a first request did not land within its interval. -/
  | overflow

/-- The register of a port: the window and an answer for `direct`, nothing for `sign m`, the
analysis domain and an answer for `ver`. -/
def GamePort.Reg (B : ℕ) : GamePort → QReg
  | .direct => QReg.of (Port B × ShakeOutput)
  | .sign _ => QReg.of Unit
  | .ver => QReg.of (AnalysisDom B × ShakeOutput)

/-- The classical result of a port: a `SignReply` for a signing request, nothing otherwise. -/
def GamePort.Result : GamePort → Type
  | .direct => Unit
  | .sign _ => SignReply
  | .ver => Unit

/-- The oracle signature of the compiled game. A call leaves its register in place. -/
abbrev gameSpec (B : ℕ) : QuantumOracleSpec where
  Port := GamePort
  In := GamePort.Reg B
  Out := GamePort.Reg B
  Result := GamePort.Result

/-- The ranked ports, whose arrivals the hybrid arguments count: `direct` and `ver`. -/
def ranked : GamePort → Bool
  | .sign _ => false
  | _ => true

/-- How a run of the compiled game ends. -/
inductive Outcome where
  /-- The adversary output a forgery, and the verification returned `verified`. -/
  | forgery (g : SignedMessage) (verified : Bool)
  /-- The run is lost: a request past `signatureLimit`, or the loss of a local instrument or of the
  initial state. -/
  | lost
  /-- A first signing request whose scan did not land within its interval. -/
  | overflow

/-- The win event of `QuantumGame.wins`: a verified forgery after at most `signatureLimit` requests,
none of whose answers is the forgery. -/
def Outcome.win : Outcome → SlotHistory → Bool
  | .forgery g verified, h =>
      decide (SigningTranscript.Valid h.log ∧ ¬SigningTranscript.Contains h.log g) && verified
  | _, _ => false

/-- A win or an overflow. -/
def Outcome.winOrOverflow : Outcome → SlotHistory → Bool
  | .overflow, _ => true
  | o, h => o.win h

/-- The signing history after a call: a signer's answer to `sign m` is appended to the log. -/
def recordReply : (i : GamePort) → i.Result → SlotHistory → SlotHistory
  | .sign m, .reply σ, h => ⟨h.log ++ [⟨m, σ⟩]⟩
  | .sign _, .overflow, h => h
  | .direct, _, h => h
  | .ver, _, h => h

/-! ## Cells of the analysis domain -/

variable {B : ℕ}

/-- The cell of the analysis domain of a window port. -/
def windowCell (x : Port B) : AnalysisDom B :=
  (x.1, ⟨⟨x.2.1.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ x.2.1.isLt).trans (le_max_left _ _))⟩,
    x.2.2⟩)

variable (B) in
/-- The window port of a classical call to a function: the input's bytes when they fit the
window (`windowPort_of_le`). An input longer than `B` is sent to the empty input; this case never
occurs, since the classical calls of a program fit the window (`Program.block`'s `Fits`). -/
def windowPort (tag : Tag) (b : HashInput) : Port B :=
  (tag, if h : b.length ≤ B then addressOf b h else ⟨0, Fin.elim0⟩)

variable (B) in
/-- The cell of the analysis domain of a call to a function: the input's bytes when they fit
(`domCell_of_le`). An input longer than `max B 688` is sent to the empty input; this case never
occurs, since the adversary's calls fit its window and the inputs of key generation, signing and
verification have at most 688 bytes. -/
def domCell (tag : Tag) (b : HashInput) : AnalysisDom B :=
  (tag, if h : b.length ≤ max B 688 then addressOf b h else ⟨0, Fin.elim0⟩)

omit [Params] in
/-- A fitting input's window port has its bytes. -/
theorem windowPort_of_le (tag : Tag) {b : HashInput} (h : b.length ≤ B) :
    windowPort B tag b = (tag, addressOf b h) := by
  rw [windowPort, dite_eq_left h]

omit [Params] in
/-- A fitting input's cell of the analysis domain has its bytes. -/
theorem domCell_of_le (tag : Tag) {b : HashInput} (h : b.length ≤ max B 688) :
    domCell B tag b = (tag, addressOf b h) := by
  rw [domCell, dite_eq_left h]

omit [Params] in
/-- The cell of a window port has the port's bytes. -/
@[simp]
theorem windowCell_bytes (x : Port B) : (windowCell x).2.bytes = x.2.bytes :=
  rfl

omit [Params] in
/-- A classical call of the adversary and a call of the honest algorithms on the same fitting input
address the same cell of the analysis domain. -/
theorem windowCell_windowPort (tag : Tag) {b : HashInput} (h : b.length ≤ B) :
    windowCell (windowPort B tag b) = domCell B tag b := by
  rw [windowPort_of_le tag h, domCell_of_le tag (h.trans (le_max_left B 688))]
  rfl

omit [Params] in
/-- The cell of a window port is the cell of its tag and bytes. -/
theorem windowCell_eq_domCell (x : Port B) : windowCell x = domCell B x.1 x.2.bytes := by
  rw [domCell_of_le x.1 (((Address.bytes_length x.2).trans_le
    (Nat.le_of_lt_succ x.2.1.isLt)).trans (le_max_left B 688))]
  exact Prod.ext rfl (Address.bytes_injective (by rw [addressOf_bytes]; rfl))

omit [Params] in
/-- A Keccak-256 input that fits the analysis domain is the cell of its bytes, the cell that a `ver`
call on it reads (`verifyImpl`). -/
theorem keccakPort_eq_some_domCell {b : HashInput} (h : b.length ≤ max B 688) :
    keccakPort B b = some (domCell B .keccak b) := by
  rw [keccakPort, dite_eq_left h, domCell_of_le .keccak h]

omit [Params] in
/-- A Keccak-256 input longer than the analysis domain has no cell. -/
theorem keccakPort_eq_none {b : HashInput} (h : max B 688 < b.length) : keccakPort B b = none :=
  dite_eq_right_iff.mpr fun h' => absurd h' (Nat.not_le.mpr h)

/-- On an input that fits the analysis domain, the Keccak-256 function the verifier sees under an
allowed table is the low part of the reference answer at the cell that a `ver` call on the input
reads. -/
theorem routedAnswers_apply_of_le {s w : ℕ} (v : Visible s w) (h : SlotHistory)
    (f : AllowedTable v B) {b : HashInput} (hb : b.length ≤ max B 688) :
    routedAnswers v h f b = lowAnswer (v.refAnswer h f.1 (domCell B .keccak b)) := by
  simp only [routedAnswers, keccakPort_eq_some_domCell hb]

/-! ## Wide answers -/

/-- The high bits of a full-width answer above its low 256 bits. -/
abbrev WideAncilla := BitVec (shakeOutputBits - hashOutputBits)

/-- A Keccak-256 answer is no wider than a SHAKE256 answer. -/
theorem hashOutputBits_le_shakeOutputBits : hashOutputBits ≤ shakeOutputBits :=
  (Nat.le_add_left _ _).trans Security.SeedModel.keyBits_le

/-- A full-width answer as its low 256 bits and its high bits. -/
def splitAnswer : ShakeOutput ≃ HashOutput × WideAncilla where
  toFun y := (y.setWidth hashOutputBits, BitVec.ofNat _ (y.toNat / 2 ^ hashOutputBits))
  invFun p := BitVec.ofNat shakeOutputBits (p.1.toNat + 2 ^ hashOutputBits * p.2.toNat)
  left_inv y := by
    have hle := hashOutputBits_le_shakeOutputBits
    have hpow : 2 ^ shakeOutputBits = 2 ^ (shakeOutputBits - hashOutputBits) * 2 ^ hashOutputBits :=
      by rw [← pow_add, Nat.sub_add_cancel hle]
    have hdiv : y.toNat / 2 ^ hashOutputBits < 2 ^ (shakeOutputBits - hashOutputBits) :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow]; exact y.isLt)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hdiv,
      Nat.mod_add_div, Nat.mod_eq_of_lt y.isLt]
  right_inv p := by
    have hle := hashOutputBits_le_shakeOutputBits
    have hpow : 2 ^ shakeOutputBits = 2 ^ hashOutputBits * 2 ^ (shakeOutputBits - hashOutputBits) :=
      by rw [← pow_add, Nat.add_sub_cancel' hle]
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    have hlt : p.1.toNat + 2 ^ hashOutputBits * p.2.toNat < 2 ^ shakeOutputBits := by
      rw [hpow]
      calc p.1.toNat + 2 ^ hashOutputBits * p.2.toNat
          < 2 ^ hashOutputBits + 2 ^ hashOutputBits * p.2.toNat := by omega
        _ = 2 ^ hashOutputBits * (p.2.toNat + 1) := by ring
        _ ≤ 2 ^ hashOutputBits * 2 ^ (shakeOutputBits - hashOutputBits) :=
          Nat.mul_le_mul_left _ h2
    refine Prod.ext (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_)
    · simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos hashOutputBits), Nat.div_eq_of_lt h1, zero_add,
        Nat.mod_eq_of_lt h2]

/-- The low part of a full-width answer is its Keccak-256 reading. -/
@[simp]
theorem splitAnswer_fst (y : ShakeOutput) : (splitAnswer y).1 = lowAnswer y :=
  rfl

/-- A low part with zero high bits is the zero-extended Keccak-256 answer. -/
theorem splitAnswer_symm_zero (h : HashOutput) : splitAnswer.symm (h, 0) = pad h := by
  apply BitVec.eq_of_toNat_eq
  have hlt : h.toNat < 2 ^ shakeOutputBits :=
    h.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) hashOutputBits_le_shakeOutputBits)
  simp [splitAnswer, pad, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]

/-! ## The widened adversary -/

variable (B) (E : Type) [Fintype E]

/-- The workspace with each answer split into its low and high parts, the ancilla and the
adversary's memory, in the layout of `Quantum.controlledSwapHiEquiv`. -/
def wideLayout :
    ((Port B × (HashOutput × WideAncilla)) × WideAncilla) × E ≃ Workspace B (E × WideAncilla) where
  toFun z := ((z.1.1.1, splitAnswer.symm z.1.1.2), (z.2, z.1.2))
  invFun z := (((z.1.1, splitAnswer z.1.2), z.2.2), z.2.1)
  left_inv z := by simp
  right_inv z := by simp

/-- The exchange of the high answer bits with the ancilla on Keccak-256 ports. -/
def widenSwap : Equiv.Perm (Workspace B (E × WideAncilla)) :=
  (wideLayout B E).permCongr
    ((controlledSwapHiEquiv (Lo := HashOutput) (Hi := WideAncilla)
      fun x : Port B => decide (x.1 = .keccak)).prodCongr (Equiv.refl E))

/-- The local instrument of `widenSwap`, with one outcome. -/
noncomputable def widenSwapOp [DecidableEq E] :
    SubInstrument (Workspace B (E × WideAncilla)) (Workspace B (E × WideAncilla)) (Fin 1) :=
  (SubInstrument.relabel (widenSwap B E)).map fun _ => 0

variable {B E}

/-- A local instrument of the adversary, framed by the ancilla. -/
noncomputable def frameWide [DecidableEq E] {n : ℕ}
    (op : SubInstrument (Workspace B E) (Workspace B E) (Fin n)) :
    SubInstrument (Workspace B (E × WideAncilla)) (Workspace B (E × WideAncilla)) (Fin n) :=
  (op.frame WideAncilla).reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

/-- The widened program: each coherent call is conjugated by `widenSwapOp`, and each local
instrument is framed by the ancilla. Classical blocks and the forgery are unchanged. -/
noncomputable def _root_.leanSphincs.QuantumGame.Program.widen [DecidableEq E] :
    Program B E → Program B (E × WideAncilla)
  | .finish g => .finish g
  | .block calls fits next => .block calls fits fun z => (next z).widen
  | .hash next => .act (widenSwapOp B E) fun _ => .hash (.act (widenSwapOp B E) fun _ => next.widen)
  | .act op next => .act (frameWide op) fun i => (next i).widen

/-- The widened adversary: the ancilla starts in `|+⟩` beside the initial state, and every program
is widened. -/
noncomputable def _root_.leanSphincs.QuantumGame.Adversary.widen [DecidableEq E]
    (a : Adversary B E) : Adversary B (E × WideAncilla) where
  initial := (SubInstrument.relabel (Equiv.prodAssoc _ _ _)).post
    (a.initial.prod (SubState.plus WideAncilla)) ()
  main pk := (a.main pk).widen

/-! ## States and instruments used by the compiler -/

/-- The zero substate. -/
def nullState (A : Type*) [Fintype A] : SubState A :=
  ⟨0, Matrix.PosSemidef.zero, by simp⟩

open Classical in
/-- A basis state of a register, or the zero substate of an empty one: the state that completed
instruments prepare on loss. -/
noncomputable def restState (A : Type*) [Fintype A] [DecidableEq A] : SubState A :=
  if h : Nonempty A then SubState.basis h.some else nullState A

/-- The preparation of a substate from the trivial register: `ρ ↦ tr ρ • σ`. -/
noncomputable def prepare {A : Type*} [Fintype A] (σ : SubState A) :
    SubInstrument Unit A Unit :=
  SubInstrument.ofMap (MatrixMap.measurePrepare 1 σ.matrix)
    (MatrixMap.isCP_measurePrepare Matrix.PosSemidef.one σ.posSemidef) fun ρ hρ => by
      have h := Complex.nonneg_iff.mp hρ.trace_nonneg
      rw [MatrixMap.measurePrepare_apply, one_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        ← h.2, zero_mul, sub_zero]
      exact mul_le_of_le_one_right h.1 σ.trace_re_le_one

/-! ## Compilation -/

variable (B) {E' : Type} [Fintype E'] [DecidableEq E']

/-- The state of a classical block: the number of signing requests so far, and an early end. -/
abbrev BlockM (W : QReg) := StateT ℕ (ExceptT Outcome (QComp (gameSpec B) W W))

/-- A classical call on the `direct` port at the window port of `b`, returning the answer read
from the answer register. -/
noncomputable def directCall (W : QReg) (tag : Tag) (b : HashInput) :
    QComp (gameSpec B) W W ShakeOutput :=
  QComp.callBasis (spec := gameSpec B) GamePort.direct W ((windowPort B tag b, 0) : Port B × _)
    fun (o : Port B × ShakeOutput) _ => o.2

/-- A signing request: a call of `sign m` returning the reply. -/
noncomputable def signCall (W : QReg) (m : Message) : QComp (gameSpec B) W W SignReply :=
  QComp.callBasis (spec := gameSpec B) (GamePort.sign m) W () fun _ (r : SignReply) => r

/-- The calls of a classical block. Coins are uniform; Keccak-256 and SHAKE256 calls are basis
calls on `direct`, a Keccak-256 call reading the low 256 bits; a signing request is a call of
`sign m`, ending the block with `lost` when `signatureLimit` requests have been made and with
`overflow` on an `overflow` reply. -/
noncomputable def blockImpl (W : QReg) : QueryImpl (HashWorld + SigningSpec) (BlockM B W) :=
  ((QComp.coinImpl (gameSpec B) W).liftTarget (BlockM B W) +
    ((⟨fun b => StateT.lift (ExceptT.lift (lowAnswer <$> directCall B W .keccak b))⟩ :
        QueryImpl HashSpec (BlockM B W)) +
      (⟨fun b => StateT.lift (ExceptT.lift (directCall B W .shake b))⟩ :
        QueryImpl ShakeSpec (BlockM B W)))) +
  (⟨fun m => do
    let n ← get
    if n < signatureLimit then
      match ← StateT.lift (ExceptT.lift (signCall B W m)) with
      | .reply σ =>
          set (n + 1)
          pure σ
      | .overflow => throw .overflow
    else throw .lost⟩ : QueryImpl SigningSpec (BlockM B W))

/-- A Keccak-256 call of the verification: a basis call on `ver` at the analysis-domain cell of the
input, reading the low 256 bits. -/
noncomputable def verifyImpl (W : QReg) : QueryImpl HashSpec (QComp (gameSpec B) W W) :=
  ⟨fun b => QComp.callBasis (spec := gameSpec B) GamePort.ver W
    ((domCell B .keccak b, 0) : AnalysisDom B × _) fun (o : AnalysisDom B × ShakeOutput) _ =>
      lowAnswer o.2⟩

variable {B}

/-- Compile a program against the public key `pk`, with `n` signing requests made so far. -/
noncomputable def compileProgram (pk : PublicKey) :
    Program B E' → ℕ →
      QComp (gameSpec B) (QReg.of (Workspace B E')) (QReg.of (Workspace B E')) Outcome
  | .finish g, _ =>
      Outcome.forgery g <$> (Concrete.verify pk g.message g.signature :
        OracleComp HashSpec Bool).toQuantumAt (verifyImpl B _)
  | .block calls _ next, n => do
      match ← ((simulateQ (blockImpl B _) calls).run n).run with
      | .error o => pure o
      | .ok (z, n') => compileProgram pk (next z) n'
  | .hash next, n =>
      QuantumComp₂.queryBind (L := LocalSig.instruments) GamePort.direct (QReg.of E')
        (Equiv.refl _) fun _ => compileProgram pk next n
  | .act op next, n => do
      match ← QComp.act (op.complete (restState _)) with
      | none => pure .lost
      | some i => compileProgram pk (next i) n

/-- The compiled game against `pk`: prepare the widened adversary's initial state, completed by a
`lost` outcome, and run its widened program from no signing request. -/
noncomputable def compile [DecidableEq E] (a : Adversary B E) (pk : PublicKey) :
    QComp (gameSpec B) (QReg.of Unit) (QReg.of (Workspace B (E × WideAncilla))) Outcome :=
  (QComp.act ((prepare a.widen.initial).complete (restState _))).bind fun (o : Option Unit) =>
    match o with
    | none => QuantumComp₂.pure .lost
    | some _ => compileProgram pk (a.widen.main pk) 0

end leanSphincs.QuantumProof
