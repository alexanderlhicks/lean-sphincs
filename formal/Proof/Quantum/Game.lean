/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Rom.Game
public import QuantumFoundations.SubInstrument.Relabel
public import VCVio.Quantum.Oracle.Classical
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.OracleComp.QueryTracking.RandomOracle.FinMOfFn

/-!
# Strong unforgeability with quantum access to Keccak-256 and SHAKE256

The quantum counterpart of the random-oracle game of `Proof/Rom/Game.lean`. Keccak-256 and
SHAKE256 are independent random functions on byte strings, sampled lazily in one private cache
that key generation, the signer, the adversary's classical calls and the final verification
share.

The adversary is a `Program`: it interleaves classical blocks (uniform coins, classical hash
calls and classical signing requests), coherent hash calls and finite local instruments on a
quantum workspace. A coherent call acts on one port register and one answer register. A port is a
tagged byte string of length at most `B`: the tag selects Keccak-256 or SHAKE256, so a single call
may superpose both functions. The answer register holds a full SHAKE256 answer
(`shakeOutputBits`); a Keccak-256 call XORs its 256-bit answer, zero-extended, into it.

A coherent call reads the window of both functions through the shared cache, then applies the
XOR permutation. Every byte of every answer is retained.
-/

@[expose] public section

open OracleComp OracleSpec Quantum
open scoped ENNReal

namespace leanSphincs.QuantumGame

variable [Params]

/-- Byte strings of length at most `B`, including the empty string. -/
abbrev Address (B : ℕ) := (n : Fin (B + 1)) × (Fin n.val → UInt8)

/-- The byte string of an address. -/
def Address.bytes {B : ℕ} (x : Address B) : HashInput := List.ofFn x.2

omit [Params] in
theorem Address.bytes_length {B : ℕ} (x : Address B) : x.bytes.length = x.1.val := by
  simp [Address.bytes]

omit [Params] in
/-- Every byte string of length at most `B` is an address. -/
theorem Address.exists_bytes {B : ℕ} (s : HashInput) (h : s.length ≤ B) :
    ∃ x : Address B, x.bytes = s :=
  ⟨⟨⟨s.length, Nat.lt_succ_of_le h⟩, s.get⟩, List.ofFn_get _⟩

omit [Params] in
theorem Address.bytes_injective {B : ℕ} : Function.Injective (Address.bytes (B := B)) := by
  rintro ⟨n, a⟩ ⟨m, b⟩ h
  have hn : n = m := Fin.ext (by simpa [Address.bytes] using congrArg List.length h)
  subst m
  exact congrArg (Sigma.mk n) (List.ofFn_injective h)

/-- The function a coherent call addresses. -/
inductive Tag where
  | keccak
  | shake
deriving DecidableEq

instance : Fintype Tag :=
  ⟨{.keccak, .shake}, by intro x; cases x <;> simp⟩

/-- A coherent call's input register: a tag and an address. -/
abbrev Port (B : ℕ) := Tag × Address B

/-- A Keccak-256 answer in the common answer register. -/
def pad (h : HashOutput) : ShakeOutput := h.setWidth shakeOutputBits

/-- The basis permutation of one coherent call: XOR the answer of the addressed function. -/
def queryPerm {B : ℕ} (H : Port B → ShakeOutput) : Equiv.Perm (Port B × ShakeOutput) where
  toFun p := (p.1, p.2 ^^^ H p.1)
  invFun p := (p.1, p.2 ^^^ H p.1)
  left_inv p := Prod.ext rfl (by simp [BitVec.xor_assoc])
  right_inv p := Prod.ext rfl (by simp [BitVec.xor_assoc])

/-- The classical read of one port through the shared oracles. -/
def readPort {B : ℕ} : Port B → OracleComp HashWorld ShakeOutput
  | (.keccak, x) => pad <$> liftM (HashWorld.query (.inr (.inl x.bytes)))
  | (.shake, x) => liftM (HashWorld.query (.inr (.inr x.bytes)))

/-- Read the whole window of both functions through the shared cache. The table stays in the
interpreter. -/
noncomputable def readWindow (B : ℕ) : OracleComp HashWorld (Port B → ShakeOutput) := by
  classical
  let e := Fintype.equivFin (Port B)
  exact (fun t x => t (e x)) <$> Fin.mOfFn _ fun i => readPort (e.symm i)

/-- Every direct hash input of a classical block fits the window. -/
def Fits {α : Type} (B : ℕ) (p : OracleComp (HashWorld + SigningSpec) α) : Prop :=
  AllQueriesSatisfy p fun
    | .inl (.inr (.inl s)) => s.length ≤ B
    | .inl (.inr (.inr s)) => s.length ≤ B
    | _ => True

/-- A classical direct hash call, to either function. -/
def IsHashQuery : (HashWorld + SigningSpec).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

instance : DecidablePred IsHashQuery := fun
  | .inl (.inr _) => isTrue trivial
  | .inl (.inl _) => isFalse id
  | .inr _ => isFalse id

/-- A classical signing request. -/
def IsSignQuery : (HashWorld + SigningSpec).Domain → Prop
  | .inr _ => True
  | _ => False

instance : DecidablePred IsSignQuery := fun
  | .inr _ => isTrue trivial
  | .inl _ => isFalse id

/-- The query registers and the adversary's private memory. -/
abbrev Workspace (B : ℕ) (E : Type) := (Port B × ShakeOutput) × E

/-- An adversary program. A classical block uses uniform coins, both hash functions and the
signing oracle, and leaves the quantum workspace untouched. A coherent call applies the XOR
permutation of the window. A local instrument returns a classical outcome and a correlated
substate. -/
inductive Program (B : ℕ) (E : Type) [Fintype E] : Type 1 where
  | finish (forgery : SignedMessage)
  | block {α : Type} (calls : OracleComp (HashWorld + SigningSpec) α) (fits : Fits B calls)
      (next : α → Program B E)
  | hash (next : Program B E)
  | act {n : ℕ} (op : SubInstrument (Workspace B E) (Workspace B E) (Fin n))
      (next : Fin n → Program B E)

/-- On every syntactic path the program makes at most `q` direct hash calls, classical or
coherent, and at most `s` signing requests. -/
def Program.Within {B : ℕ} {E : Type} [Fintype E] : Program B E → ℕ → ℕ → Prop
  | .finish _, _, _ => True
  | .block calls _ k, q, s => ∃ q' ≤ q, ∃ s' ≤ s,
    IsQueryBoundP calls IsHashQuery q' ∧ IsQueryBoundP calls IsSignQuery s' ∧
    ∀ i, (k i).Within (q - q') (s - s')
  | .hash k, q, s => 0 < q ∧ k.Within (q - 1) s
  | .act _ k, q, s => ∀ i, (k i).Within q s

/-- An adversary: an oracle-independent initial state and an adaptive program. -/
structure Adversary (B : ℕ) (E : Type) [Fintype E] where
  initial : SubState (Workspace B E)
  main : PublicKey → Program B E

/-- The shared lazy table of both functions. -/
abbrev Cache := QueryCache HashesSpec

/-- Uniform coins and the two lazily sampled random functions. -/
noncomputable def impl : QueryImpl HashWorld (StateT Cache ProbComp) :=
  unifFwdImpl HashesSpec + (randomOracle : QueryImpl HashesSpec (StateT Cache ProbComp))

/-- Continue a classical phase from cache `c`, averaging over its coins and fresh cells. -/
noncomputable def observe {α : Type} (c : Cache) (p : OracleComp HashWorld α)
    (f : α → Cache → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z, Pr{let y ← (simulateQ impl p).run c}[y = z] * f z.1 z.2

/-- A classical block with the signer for `sk`, returning its result and the signing log. -/
noncomputable def runBlock {α : Type} (sk : Seeded.SecretKey)
    (calls : OracleComp (HashWorld + SigningSpec) α) :
    OracleComp HashWorld (α × QueryLog SigningSpec) :=
  (simulateQ (QueryImpl.ofLift HashWorld
    (WriterT (QueryLog SigningSpec) (OracleComp HashWorld)) + Game.signingOracle sk) calls).run

/-- Evaluate a program from a cache, a signing log and a substate. The final verification uses
the shared cache. `event` sees the forgery, the complete signing log and the verdict. -/
noncomputable def Program.eval {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (pk : PublicKey) (sk : Seeded.SecretKey)
    (event : SignedMessage → QueryLog SigningSpec → Bool → ℝ≥0∞) :
    Program B E → Cache → QueryLog SigningSpec → SubState (Workspace B E) → ℝ≥0∞
  | .finish g, c, log, ρ =>
    observe c (liftM (Concrete.verify pk g.message g.signature : OracleComp HashSpec Bool))
      fun v _ => ENNReal.ofReal ρ.matrix.trace.re * event g log v
  | .block calls _ next, c, log, ρ =>
    observe c (runBlock sk calls) fun z d => (next z.1).eval pk sk event d (log ++ z.2) ρ
  | .hash next, c, log, ρ =>
    observe c (readWindow B) fun H d =>
      next.eval pk sk event d log (((SubInstrument.relabel (queryPerm H)).frame E).post ρ ())
  | .act op next, c, log, ρ =>
    ∑ i, (next i).eval pk sk event c log (op.post ρ i)

/-- Key generation from a uniform master seed, in the shared world. -/
noncomputable def keygen : OracleComp HashWorld (PublicKey × Seeded.SecretKey) := do
  let seed ← liftM sampleMasterSeed
  liftM (Seeded.keygenFromSeed seed : OracleComp HashesSpec (PublicKey × Seeded.SecretKey))

/-- The expected value of `event` over the whole experiment. -/
noncomputable def experiment {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (adv : Adversary B E) (event : SignedMessage → QueryLog SigningSpec → Bool → ℝ≥0∞) :
    ℝ≥0∞ :=
  observe ∅ keygen fun keys c => (adv.main keys.1).eval keys.1 keys.2 event c [] adv.initial

/-- The adversary wins when the forgery verifies, it made at most `signatureLimit` requests and
no signing answer was the forgery. -/
def wins (g : SignedMessage) (log : QueryLog SigningSpec) (verified : Bool) : ℝ≥0∞ :=
  if (decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log g) && verified) = true
  then 1 else 0

/-- The probability that the adversary wins. -/
noncomputable def advantage {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (adv : Adversary B E) : ℝ≥0∞ :=
  experiment adv wins

end leanSphincs.QuantumGame
