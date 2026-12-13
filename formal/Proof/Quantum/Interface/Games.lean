/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Interface.Analysis
public import VCVio.Quantum.Comp.HistoryHybrid
public import VCVio.Quantum.VC.Compressed

/-!
# The games of the hop chain

Every game of the hop chain is a history run (`Quantum.QuantumRuntime.runWithRuntimeHistory`) of
the compiled game `compile a pk` under a `GameRuntime`, summed over the public key `pk`. A runtime
has a private register `D`, an initial substate for each public key (the part of the register's
state on which key generation outputs `pk`), and three steps:

* `direct` and `ver` XOR into the answer register the answer of a table read from `D`
  (`xorPerm`), so `D` acts as a computational-basis control;
* `sign m` is a local instrument on `D` returning a `SignReply`. The honest signers measure their
  reply as a function of `D` (`fiberMeasure`), which keeps the coherence of `D` within each fiber;
  the exchange also permutes `D` first.

The history is the signing log (`SlotHistory`), extended by each signer's answer (`recordReply`).
The mass of an event of the outcome and the final history (`GameRuntime.eventMass`) is the sum of
the traces of the accepted leaves from the trivial input and the initial substate of `D`.

## The games

| Game | Register | `direct` reads | Signer |
|---|---|---|---|
| `P_real` | seed, table | table | honest |
| `P_disc` | seed, labels, base table | base table | honest on the honest view |
| `P_stop` | as `P_disc` | base table | stops a first scan without a landing in `L` cells |
| `P_exch`, `P_cut` | adds the slot bank | base table | exchange with the bank, then stopped |
| `P_plant` | free table, hidden table | planted table | visible signer |

The honest view (`honestTable`) answers the inputs keyed by the master seed or by the PRF key
(`keyedRole`) from a label table indexed by their secret-free part (`Role`), and every other input
from the base table. Its law is that of a uniform table, and the reparametrized real game
(`seededRuntime B false`, `P_reparam`) reads it on `direct` as well. Key generation on a table keeps
the master seed and reads `SK.prf` and the public parameter from the table's answer at the key
derivation (`keygenAt_snd_seed`, `keygenAt_snd_prf`, `keygenAt_fst_parameter`).
-/

@[expose] public section

open OracleComp OracleSpec Quantum Matrix
open scoped ENNReal Kronecker

namespace leanSphincs.QuantumProof

variable [Params]

open QuantumGame

/-! ## Basis permutations and fiber measurements -/

/-- XOR into the answer register the answer `r d x` of the table read from the control `d`. -/
def xorPerm {X D : Type*} (r : D → X → ShakeOutput) : Equiv.Perm ((X × ShakeOutput) × D) :=
  Function.Involutive.toPerm (fun z => ((z.1.1, z.1.2 ^^^ r z.2 z.1.1), z.2)) fun z => by
    simp [BitVec.xor_assoc]

/-- The fiber projector of the value `r` of `g`: the diagonal indicator of `g a = r`. -/
noncomputable def fiberProj {A α : Type*} [DecidableEq A] (g : A → α) (r : α) : Matrix A A ℂ :=
  Matrix.diagonal fun a => by classical exact if g a = r then 1 else 0

open Classical in
/-- Measure the value of `g` on the computational basis. The outcome `r` projects onto the
span of the basis states with `g a = r`, keeping the coherence within the fiber. -/
noncomputable def fiberMeasure {A α : Type*} [Fintype A] [DecidableEq A] (g : A → α) :
    SubInstrument A A α :=
  (SubInstrument.ofKraus (fun r : Set.range g => fiberProj g r.1) (by
    have hproj (r : Set.range g) : (fiberProj g r.1)ᴴ * fiberProj g r.1 = fiberProj g r.1 := by
      rw [fiberProj, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1
      funext a
      by_cases h : g a = r.1 <;> simp [h]
    simp only [hproj]
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single ⟨g a, a, rfl⟩]
      · simp [fiberProj]
      · intro r _ hr
        have hne : g a ≠ r.1 := fun h => hr (Subtype.ext h.symm)
        simp [fiberProj, hne]
      · simp
    · simp [fiberProj, hab])).map Subtype.val

/-- The initial substate of a uniform register on which key generation, read as the function
`pkOf` of the register, outputs `pk`: the branch `pk` of the measurement of `pkOf` on the uniform
superposition. -/
noncomputable def keygenFiber {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (pkOf : A → PublicKey) (pk : PublicKey) : SubState A :=
  (fiberMeasure pkOf).post (uniformState A) pk

/-! ## Game runtimes -/

variable {B : ℕ}

/-- A runtime of the compiled game: a private register, its initial substate on each public key,
the tables that `direct` and `ver` read, and the signer. Every component may depend on the public
key and the signing history. -/
structure GameRuntime (B : ℕ) where
  /-- The private register. -/
  D : QReg
  /-- The initial substate of the register on which key generation outputs the public key. -/
  init : PublicKey → SubState D
  /-- The table of the `direct` port, on the window. -/
  direct : PublicKey → SlotHistory → D → Port B → ShakeOutput
  /-- The table of the `ver` port, on the analysis domain. -/
  ver : PublicKey → SlotHistory → D → AnalysisDom B → ShakeOutput
  /-- The signer. -/
  sign : PublicKey → SlotHistory → Message → SubInstrument D D SignReply

namespace GameRuntime

variable (G : GameRuntime B)

/-- The steps of the runtime: the XOR permutations of the two tables, and the signer on the
trivial register beside `D`. -/
noncomputable def step (pk : PublicKey) (h : SlotHistory) :
    ∀ i : GamePort, SubInstrument ((gameSpec B).In i × G.D) ((gameSpec B).Out i × G.D)
      ((gameSpec B).Result i)
  | .direct => SubInstrument.relabel (xorPerm (G.direct pk h))
  | .sign m => (G.sign pk h m).reindex (Equiv.uniqueProd G.D Unit).symm
      (Equiv.uniqueProd G.D Unit).symm
  | .ver => SubInstrument.relabel (xorPerm (G.ver pk h))

/-- The history run of a compiled program against `pk`, from an empty signing log. -/
noncomputable def run {W : QReg} (pk : PublicKey)
    (x : QComp (gameSpec B) (QReg.of Unit) W Outcome) :=
  QuantumRuntime.runWithRuntimeHistory LocalSig.Interp.instruments (fun _ _ h => h) recordReply
    (G.init pk) (G.step pk) x ⟨[]⟩

/-- The mass of an event of the outcome and the final signing history: the sum over the public
keys of the traces of the accepted leaves of the run of `compile a pk`, from the trivial input and
the initial substate of `D`. -/
noncomputable def eventMass {E : Type} [Fintype E] [DecidableEq E]
    (event : Outcome → SlotHistory → Bool) (a : Adversary B E) : ℝ≥0∞ :=
  ∑' pk, ∑' b, if event b.2.2.2 b.1 then
    ENNReal.ofReal ((G.run pk (compile a pk)).branch b
      ((SubState.basis ()).matrix ⊗ₖ (G.init pk).matrix)).trace.re
  else 0

end GameRuntime

/-! ## Registers -/

/-- Decidable equality of the tables on the analysis domain, as one instance. -/
instance (B : ℕ) : DecidableEq (AnalysisDom B → ShakeOutput) := Fintype.decidablePiFintype

/-- Decidable equality of the hidden tables, as one instance. -/
instance : DecidableEq HiddenTable := Fintype.decidablePiFintype

/-- Decidable equality of the free tables, as one instance. -/
instance (s w B : ℕ) : DecidableEq (FreeCell s w B → ShakeOutput) := Fintype.decidablePiFintype

/-! ## Honest algorithms on a fixed table -/

/-- Keccak-256 and SHAKE256 answered from a table of full-width answers on the analysis domain:
Keccak-256 reads the low 256 bits. -/
def tableImpl (T : AnalysisDom B → ShakeOutput) : QueryImpl HashesSpec Id :=
  (⟨fun b => lowAnswer (T (domCell B .keccak b))⟩ : QueryImpl HashSpec Id) +
    (⟨fun b => T (domCell B .shake b)⟩ : QueryImpl ShakeSpec Id)

/-- Key generation from a master seed on a fixed table. -/
def keygenAt (T : AnalysisDom B → ShakeOutput) (S : MasterSeed) :
    PublicKey × Seeded.SecretKey :=
  Id.run (simulateQ (tableImpl T)
    (Seeded.keygenFromSeed S : OracleComp HashesSpec (PublicKey × Seeded.SecretKey)))

/-- Signing on a fixed table. -/
def signAt (T : AnalysisDom B → ShakeOutput) (sk : Seeded.SecretKey) (m : Message) :
    Option Signature :=
  Id.run (simulateQ (tableImpl T) (Seeded.sign sk m : OracleComp HashesSpec (Option Signature)))

/-- The table's answer at the key derivation `SHAKE256(T ‖ ADRS ‖ S)`, read to its 50 bytes, is the
output of the key derivation on the table. -/
theorem simulateQ_tableImpl_deriveKeys (T : AnalysisDom B → ShakeOutput) (S : MasterSeed) :
    simulateQ (tableImpl T) (deriveKeys S : OracleComp HashesSpec ShakeOutput) =
      pure (shakePrefix .keys (T (domCell B .shake (keygenHashInput keyTag .keys S)))) := by
  change simulateQ (tableImpl T) (shakePrefix _ <$>
    (liftM (HashesSpec.query (.inr (keygenHashInput keyTag .keys S))) :
      OracleComp HashesSpec ShakeOutput)) = _
  rw [simulateQ_map, simulateQ_spec_query]
  rfl

/-- Key generation on a table keeps the master seed in the secret key. -/
theorem keygenAt_snd_seed (T : AnalysisDom B → ShakeOutput) (S : MasterSeed) :
    (keygenAt T S).2.seed = S := by
  simp only [keygenAt, Seeded.keygenFromSeed, simulateQ_bind, simulateQ_tableImpl_deriveKeys,
    pure_bind, simulateQ_pure]
  rfl

/-- Key generation on a table reads `SK.prf` from the table's answer at the key derivation. -/
theorem keygenAt_snd_prf (T : AnalysisDom B → ShakeOutput) (S : MasterSeed) :
    (keygenAt T S).2.prf = keyPrf (T (domCell B .shake (keygenHashInput keyTag .keys S))) := by
  simp only [keygenAt, Seeded.keygenFromSeed, simulateQ_bind, simulateQ_tableImpl_deriveKeys,
    pure_bind, simulateQ_pure]
  exact keyPrf_shakePrefix _

/-- Key generation on a table reads the public parameter of the secret key from the table's
answer at the key derivation. -/
theorem keygenAt_snd_parameter (T : AnalysisDom B → ShakeOutput) (S : MasterSeed) :
    (keygenAt T S).2.parameter =
      keyParameter (T (domCell B .shake (keygenHashInput keyTag .keys S))) := by
  simp only [keygenAt, Seeded.keygenFromSeed, simulateQ_bind, simulateQ_tableImpl_deriveKeys,
    pure_bind, simulateQ_pure]
  exact keyParameter_shakePrefix _

/-- Key generation on a table reads the public parameter of the public key from the table's
answer at the key derivation. -/
theorem keygenAt_fst_parameter (T : AnalysisDom B → ShakeOutput) (S : MasterSeed) :
    (keygenAt T S).1.parameter =
      keyParameter (T (domCell B .shake (keygenHashInput keyTag .keys S))) := by
  simp only [keygenAt, Seeded.keygenFromSeed, simulateQ_bind, simulateQ_tableImpl_deriveKeys,
    pure_bind, simulateQ_pure]
  exact keyParameter_shakePrefix _

/-! ## The real game -/

variable (B) in
/-- The real game: a uniform master seed and a uniform table of full-width answers, read by every
port; the signer runs on the table with the generated secret key. -/
noncomputable def realRuntime : GameRuntime B where
  D := QReg.of (MasterSeed × (AnalysisDom B → ShakeOutput))
  init := keygenFiber fun d : MasterSeed × (AnalysisDom B → ShakeOutput) => (keygenAt d.2 d.1).1
  direct _ _ d x := d.2 (windowCell x)
  ver _ _ d y := d.2 y
  sign _ _ m := (fiberMeasure fun d : MasterSeed × (AnalysisDom B → ShakeOutput) =>
    signAt d.2 (keygenAt d.2 d.1).2 m).map .reply

/-! ## Keyed inputs and the honest view -/

/-- The secret-free part of a keyed input: the 40 bytes before the master seed of a 72-byte
SHAKE256 input, or the 96 bytes after the PRF key of a 128-byte Keccak-256 input. -/
abbrev Role := (Fin 40 → UInt8) ⊕ (Fin 96 → UInt8)

/-- The role of an input keyed by the master seed `S` or by the PRF key `prf`, if it is one. -/
def keyedRole (S : MasterSeed) (prf : HashOutput) : AnalysisDom B → Option Role
  | (.shake, x) =>
      if x.bytes.length = 72 ∧ x.bytes.drop 40 = bytesLE 32 S then
        some (.inl fun i => x.bytes.getD i 0)
      else none
  | (.keccak, x) =>
      if x.bytes.length = 128 ∧ x.bytes.take 32 = bytesLE 32 prf then
        some (.inr fun i => x.bytes.getD (32 + i.val) 0)
      else none

/-- The role of the key derivation `SHAKE256(T ‖ ADRS ‖ S)`. -/
def keysRole : Role := .inl fun i => (keygenHashInput keyTag .keys 0).getD i 0

/-- The role of the randomizer of `m` under the parameter `P`. -/
def randomizerRole (P : PublicParameter) (m : Message) : Role :=
  .inr fun i => (randomizerHashInput 0 P m).getD (32 + i.val) 0

/-- Decidable equality of the label tables, as one instance. -/
instance : DecidableEq (Role → ShakeOutput) := Fintype.decidablePiFintype

/-- The honest view of a seed, a label table and a base table: the label of its role at a keyed
input, the base answer elsewhere. The PRF key is read from the label of the key derivation. -/
def honestTable (S : MasterSeed) (lab : Role → ShakeOutput) (F : AnalysisDom B → ShakeOutput) :
    AnalysisDom B → ShakeOutput := fun y =>
  match keyedRole S (keyPrf (lab keysRole)) y with
  | some r => lab r
  | none => F y

/-- The register of the seeded games: a master seed, a label table and a base table. -/
abbrev SeededReg (B : ℕ) :=
  MasterSeed × (Role → ShakeOutput) × (AnalysisDom B → ShakeOutput)

/-- The honest view of a register of the seeded games. -/
def SeededReg.view (d : SeededReg B) : AnalysisDom B → ShakeOutput :=
  honestTable d.1 d.2.1 d.2.2

/-- The keys of a register of the seeded games: key generation on the honest view. -/
def SeededReg.keys (d : SeededReg B) : PublicKey × Seeded.SecretKey :=
  keygenAt d.view d.1

/-- The honest signer's reply on a register of the seeded games. -/
def SeededReg.reply (d : SeededReg B) (m : Message) : Option Signature :=
  signAt d.view d.keys.2 m

variable (B) in
/-- The seeded games: a uniform master seed, label table and base table. Key generation, the
signer and `ver` read the honest view; `direct` reads the base table when `disconnect` holds (the
game `G1`) and the honest view otherwise (the reparametrized real game). -/
noncomputable def seededRuntime (disconnect : Bool) : GameRuntime B where
  D := QReg.of (SeededReg B)
  init := keygenFiber fun d : SeededReg B => d.keys.1
  direct _ _ d x := if disconnect then d.2.2 (windowCell x) else d.view (windowCell x)
  ver _ _ d y := d.view y
  sign _ _ m := (fiberMeasure fun d : SeededReg B => d.reply m).map .reply

/-! ## The stopped scan -/

/-- The digest cell of the scan of `m` at offset `i` from the start `r`, under the public key. -/
def scanCell (pk : PublicKey) (m : Message) (r : Randomness) (i : ℕ) : AnalysisDom B :=
  domCell B .keccak (messageDigestInput pk.parameter pk.root m (r + BitVec.ofNat digestBits i))

/-- The start `R0` of the scan of `m`: the randomizer read from the label of its role. -/
def scanStart (pk : PublicKey) (lab : Role → ShakeOutput) (m : Message) : Randomness :=
  truncateHashBE (lowAnswer (lab (randomizerRole pk.parameter m)))

/-- Some of the first `L` cells of the scan of `m` in the table `T` has a kept index. -/
def landsWithin (L : ℕ) (T : AnalysisDom B → ShakeOutput) (pk : PublicKey) (m : Message)
    (r : Randomness) : Bool :=
  (List.range L).any fun i => decide (Landed (parseIndex (T (scanCell pk m r i))))

/-- The stopped signer's reply: `overflow` on a first request whose scan has no landing in its
first `L` cells, the honest reply otherwise. -/
def SeededReg.stopReply (L : ℕ) (pk : PublicKey) (h : SlotHistory) (d : SeededReg B)
    (m : Message) : SignReply :=
  if ¬h.Signed m ∧ landsWithin L d.view pk m (scanStart pk d.2.1 m) = false then .overflow
  else .reply (d.reply m)

variable (B) in
/-- The stopped game `G1s`: the disconnected game (`seededRuntime B true`), except that the signer
stops a first scan that does not land within `L` cells. -/
noncomputable def stopRuntime (L : ℕ) : GameRuntime B :=
  { seededRuntime B true with
    sign := fun pk h m => fiberMeasure fun d : SeededReg B => d.stopReply L pk h m }

/-! ## The exchanged scan -/

/-- The slot bank: `L` cells for each signing slot. -/
abbrev Bank (L : ℕ) := Fin signatureLimit × Fin L → ShakeOutput

/-- Decidable equality of the slot banks, as one instance. -/
instance (L : ℕ) : DecidableEq (Bank L) := Fintype.decidablePiFintype

/-- Exchange the base cell `y` with the bank cell `k`. -/
def cellSwap {L : ℕ} (y : AnalysisDom B) (k : Fin signatureLimit × Fin L) :
    Equiv.Perm ((AnalysisDom B → ShakeOutput) × Bank L) :=
  Function.Involutive.toPerm
    (fun z => (Function.update z.1 y (z.2 k), Function.update z.2 k (z.1 y))) fun z => by
      simp

/-- Exchange the base cells `c i` with the bank cells `(j, i)`, `i < L`, one after another. -/
def intervalSwap {L : ℕ} (c : Fin L → AnalysisDom B) (j : Fin signatureLimit) :
    Equiv.Perm ((AnalysisDom B → ShakeOutput) × Bank L) :=
  ((List.finRange L).map fun i => cellSwap (c i) (j, i)).prod

/-- The register of the exchanged games: the seeded register and the slot bank. -/
abbrev ExchangeReg (B L : ℕ) := SeededReg B × Bank L

/-- The exchanged register is finite, as one instance. -/
instance (B L : ℕ) : Fintype (ExchangeReg B L) := instFintypeProd _ _

/-- Decidable equality of the exchanged register, as one instance. -/
instance (B L : ℕ) : DecidableEq (ExchangeReg B L) := instDecidableEqProd

/-- Exchange the scan interval of `m`, from the start read from the labels, with the bank row
`j`. The labels control the exchange and are unchanged. -/
def exchangePerm {L : ℕ} (pk : PublicKey) (m : Message) (j : Fin signatureLimit) :
    Equiv.Perm (ExchangeReg B L) where
  toFun d :=
    let z := intervalSwap (fun i => scanCell pk m (scanStart pk d.1.2.1 m) i.val) j (d.1.2.2, d.2)
    ((d.1.1, d.1.2.1, z.1), z.2)
  invFun d :=
    let z := (intervalSwap (fun i => scanCell pk m (scanStart pk d.1.2.1 m) i.val) j).symm
      (d.1.2.2, d.2)
    ((d.1.1, d.1.2.1, z.1), z.2)
  left_inv d := by simp
  right_inv d := by simp

/-- The exchange made by a request: the interval exchange with the next free bank row on a first
request, nothing on a repeated one. -/
def exchangeAt {L : ℕ} (pk : PublicKey) (h : SlotHistory) (m : Message) :
    Equiv.Perm (ExchangeReg B L) :=
  if hj : ¬h.Signed m ∧ h.messages.length < signatureLimit then
    exchangePerm pk m ⟨h.messages.length, hj.2⟩
  else Equiv.refl _

variable (B) in
/-- The exchanged game `G2s`: the stopped game with a uniform slot bank, whose signer first
exchanges the scan interval of a first request with the next bank row. -/
noncomputable def exchangeRuntime (L : ℕ) : GameRuntime B where
  D := QReg.of (ExchangeReg B L)
  init := keygenFiber fun d : ExchangeReg B L => d.1.keys.1
  direct _ _ d x := d.1.2.2 (windowCell x)
  ver _ _ d y := d.1.view y
  sign pk h m := (SubInstrument.relabel (exchangeAt (B := B) (L := L) pk h m)).bind fun _ =>
    fiberMeasure fun d : ExchangeReg B L => d.1.stopReply L pk h m

/-! ## The planted game -/

/-- The visible signer's reply: `overflow` on a first request whose tape row has no landing, the
visible signature otherwise. -/
noncomputable def plantReply {L : ℕ} (v : Visible signatureLimit L) (h : SlotHistory)
    (m : Message) : SignReply :=
  if hj : ¬h.Signed m ∧ h.slotOf m < signatureLimit then
    if firstLanded (v.tape ⟨h.slotOf m, hj.2⟩) = none then .overflow
    else .reply (v.signVisible h.log m)
  else .reply (v.signVisible h.log m)

variable (B) in
/-- The planted game `G4` for the visible data `v`: uniform free and hidden tables, the hidden
table last; `direct` and `ver` read the planted table, and the signer is the visible signer. Only
the public key of `v` has mass. -/
noncomputable def plantRuntime {L : ℕ} (v : Visible signatureLimit L) : GameRuntime B where
  D := QReg.of ((FreeCell signatureLimit L B → ShakeOutput) × HiddenTable)
  init pk := if pk = v.publicKey then uniformState _ else nullState _
  direct _ h d x := v.answer d.2 h d.1 (windowCell x)
  ver _ h d y := v.answer d.2 h d.1 y
  sign _ h m := SubInstrument.pure (plantReply v h m)

/-! ## The success probabilities -/

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The real game `C`: the win mass of the compiled, truncated and completed game. -/
noncomputable def P_real (a : Adversary B E) : ℝ≥0∞ :=
  (realRuntime B).eventMass Outcome.win a

/-- The reparametrized real game `C'`: the seeded register, every port reading the honest view. -/
noncomputable def P_reparam (a : Adversary B E) : ℝ≥0∞ :=
  (seededRuntime B false).eventMass Outcome.win a

/-- The disconnected game `G1`: `direct` reads the base table. -/
noncomputable def P_disc (a : Adversary B E) : ℝ≥0∞ :=
  (seededRuntime B true).eventMass Outcome.win a

/-- The stopped game `G1s`: the mass of a win or an overflow. -/
noncomputable def P_stop (a : Adversary B E) (L : ℕ) : ℝ≥0∞ :=
  (stopRuntime B L).eventMass Outcome.winOrOverflow a

/-- The exchanged game `G2s`: the mass of a win or an overflow. -/
noncomputable def P_exch (a : Adversary B E) (L : ℕ) : ℝ≥0∞ :=
  (exchangeRuntime B L).eventMass Outcome.winOrOverflow a

/-- The cut game `G3`: the exchanged game, an overflow counted as a loss. -/
noncomputable def P_cut (a : Adversary B E) (L : ℕ) : ℝ≥0∞ :=
  (exchangeRuntime B L).eventMass Outcome.win a

/-- The planted game `G4` on the tape `t`: the win mass of the planted runtime, averaged over the
visible data given `t`. -/
noncomputable def P_plant (a : Adversary B E) (L : ℕ) (t : Tape signatureLimit L) : ℝ≥0∞ :=
  ∑' v, visibleGiven t v * (plantRuntime B v).eventMass Outcome.win a

end leanSphincs.QuantumProof
