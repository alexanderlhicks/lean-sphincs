module

public import Proof.MultiUser.Unified.Oracle
public import Proof.MultiUser.Infrastructure.Program
public import Proof.Rpm.TwoHashes
public import Proof.Generic.SignedMessage

@[expose] public section

/-!
# The game of `N` keys, with the secret keys behind two queries

A signature needs the secret key twice: for the base randomizer `R0` of its message
(`deriveRandomizer`), and for its tail (the FORS opening and the layers) once the index and the
selection of its digest are known. The scan `R0, R0 + 1, …` for a randomizer whose index is kept
(`signDigestLoop`) and the digest use the public key only (`signDigestLoop_ofPublic`).

`play qH A pk` is the game of `N` keys in this form. The adversary `A` gets the public keys `pk`; its
signing requests are answered through two queries to the keys (`KeySpec`), and its hash calls and
those of the verification of its forgery go to the unified oracle (`UWorld`). The game counts these
hash calls: beyond `qH` of them it answers nothing more and sets the flag `over`. A signing request
that was answered before gets the same answer again; every new request is signed. The number of
distinct requests per user is `GameState.requests`; the bound `r` on them appears only in the
winning condition `Won r`: the forgery's user was asked for at most `r` distinct messages.

`realImpl sk` answers the two queries to the keys with the secret keys `sk`, through `uHash`.
`seededGame qH A seeds` generates the keys of the users from their seeds and plays with `realImpl`.
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

open Concrete

variable [Params]

/-- A selection of FORS leaves, one per tree (the selection type of `Fors.Covers`). -/
abbrev Sel := FTree → FLeaf

/-- The tail of a signature: the FORS opening and the layers, or `none` if the signer fails. -/
abbrev Tail := Option ((FTree → TreeOpening) × ((lay : Layer) → LayerSignature lay))

/-- The queries to the keys: the base randomizer of a message of a user, and the tail of a
signature of a user at an index with a selection. -/
abbrev KeySpec (N : ℕ) := ((Fin N × Message) →ₒ Randomness) + ((Fin N × Index × Sel) →ₒ Tail)

/-- The unified-oracle world with the queries to the keys. -/
abbrev GameSpec (N : ℕ) := UWorld + KeySpec N

/-- The signing oracle of `N` users: a user and a message, answered by a signature or `none`. -/
abbrev SignSpec (N : ℕ) := (Fin N × Message) →ₒ Option Signature

/-- An adversary against `N` users in the unified-oracle world: from the public keys, with the
unified oracle and the signing oracle, a user and a signed message. -/
abbrev Main (N : ℕ) :=
  (Fin N → PublicKey) → OracleComp (UWorld + SignSpec N) (Fin N × SignedMessage)

/-! ## The tail of a signature -/

section Tail

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery ShakeCallSpec m]

/-- The tail of a signature at an index with a selection: the FORS opening of the selection, then
the layers from the top down; `none` if a layer fails. -/
def signTail (sk : Seeded.SecretKey) (index : Index) (sel : Sel) : m Tail := do
  let opening ← Seeded.forsOpen sk.parameter index sel sk.seed
  let some layers ← sequenceLayers (fun lay => Seeded.signLayer sk index lay) | return none
  return some (opening, layers)

/-- **The signer, factored.** `R0`, the scan for a kept index, the digest, then the tail at the
digest's index and leaves. -/
theorem sign_eq_tail [LawfulMonad m] (sk : Seeded.SecretKey) (message : Message) :
    Seeded.sign (m := m) sk message = (do
      let base ← deriveRandomizer sk.prf sk.parameter message
      let some (randomness, _) ← Seeded.signDigestLoop sk message digestAttemptLimit base
        | return none
      let digest ← messageDigest sk.parameter sk.root message randomness
      let tail ← signTail sk (digestIndex digest) (digestLeaves digest)
      return tail.map fun t => ⟨randomness, t.1, t.2⟩) := by
  unfold Seeded.sign signTail
  refine bind_congr fun base => bind_congr fun found => ?_
  rcases found with _ | ⟨randomness, index⟩
  · rfl
  · simp only [bind_assoc]
    refine bind_congr fun digest => bind_congr fun opening => ?_
    refine bind_congr fun layers => ?_
    rcases layers with _ | layers
    · simp
    · simp

/-- The secret key that holds a public key only: the parameter and the root, everything else zero. -/
def SecretKey.ofPublic (pk : PublicKey) : Seeded.SecretKey :=
  { seed := 0, parameter := pk.parameter, root := pk.root, prf := 0, kept := fun _ _ => 0,
    surrogates := fun _ => 0 }

/-- The public key of a secret key: its root and its parameter. -/
def pkOfSecret (sk : Seeded.SecretKey) : PublicKey := ⟨sk.root, sk.parameter⟩

/-- The scan for a kept index reads the parameter and the root only. -/
theorem signDigestLoop_ofPublic (sk : Seeded.SecretKey) (message : Message) (attempts : ℕ)
    (randomness : Randomness) :
    Seeded.signDigestLoop (m := m) (SecretKey.ofPublic (pkOfSecret sk)) message attempts randomness =
      Seeded.signDigestLoop sk message attempts randomness := by
  induction attempts generalizing randomness with
  | zero => rfl
  | succ attempts ih =>
    simp only [Seeded.signDigestLoop]
    refine bind_congr fun found => ?_
    rcases found with _ | index
    · exact ih _
    · rfl

end Tail

/-! ## The game -/

variable {N : ℕ}

/-- The base randomizer of a message of a user. -/
def askWalk (u : Fin N) (message : Message) : OracleComp (GameSpec N) Randomness :=
  liftM ((GameSpec N).query (.inr (.inl (u, message))))

/-- The tail of a signature of a user. -/
def askTail (u : Fin N) (index : Index) (sel : Sel) : OracleComp (GameSpec N) Tail :=
  liftM ((GameSpec N).query (.inr (.inr (u, index, sel))))

/-- A computation of the unified-oracle world, in the game. -/
def liftWorld {α : Type} (x : OracleComp UWorld α) : OracleComp (GameSpec N) α :=
  simulateQ ⟨fun t => liftM ((GameSpec N).query (.inl t))⟩ x

/-- The queries of a computation of the unified-oracle world are answered as queries of the
world. -/
theorem simulateQ_liftWorld {α : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl (GameSpec N) m) (x : OracleComp UWorld α) :
    simulateQ impl (liftWorld x) = simulateQ ⟨fun t => impl (.inl t)⟩ x := by
  unfold liftWorld
  rw [simulateQ_comp]
  exact congrArg (fun h => simulateQ h x) (QueryImpl.ext fun t => simulateQ_spec_query _ _)

/-- A signature of user `u` under the public key `pk`, with two queries to its key: the base
randomizer, the scan for a kept index and the digest under `pk`, and the tail at the digest's index
and leaves. With the signature, the index and the selection of its digest. -/
def signVia (pk : PublicKey) (u : Fin N) (message : Message) :
    OracleComp (GameSpec N) (Option (Signature × Index × Sel)) := do
  let base ← askWalk u message
  let some (randomness, _) ← liftWorld (simulateQ uHash
      (Seeded.signDigestLoop (SecretKey.ofPublic pk) message digestAttemptLimit base :
        OracleComp SchemeHashSpec _)) | return none
  let digest ← liftWorld (simulateQ uHash
    (messageDigest pk.parameter pk.root message randomness : OracleComp SchemeHashSpec _))
  let tail ← askTail u (digestIndex digest) (digestLeaves digest)
  return tail.map fun t => (⟨randomness, t.1, t.2⟩, digestIndex digest, digestLeaves digest)

/-- What the game keeps: the signing requests that it answered with their answers (each request
once), for every signature that it gave the user with the index and the selection of its digest,
the number of hash calls, and whether the hash budget was exceeded. -/
structure GameState (N : ℕ) where
  signed : List ((Fin N × Message) × Option Signature) := []
  opened : List (Fin N × Index × Sel) := []
  hashes : ℕ := 0
  over : Bool := false

/-- The number of signing requests of user `u` that the game answered: distinct messages. -/
def GameState.requests (g : GameState N) (u : Fin N) : ℕ :=
  g.signed.countP fun entry => decide (entry.1.1 = u)

/-- User `u` was asked for more than `r` distinct messages. -/
def GameState.Exhausted (r : ℕ) (g : GameState N) (u : Fin N) : Prop :=
  r < g.requests u

/-- The answer to a signing request, if the game answered it. -/
def GameState.answer (g : GameState N) (request : Fin N × Message) : Option (Option Signature) :=
  (g.signed.find? fun entry => decide (entry.1 = request)).map Prod.snd

/-- The samples and the hash calls of the adversary and of the verification: a hash call is
counted and answered while fewer than `qH` were made; beyond, it is answered by `default` and
`over` is set. -/
def worldHandler (qH : ℕ) : QueryImpl UWorld (StateT (GameState N) (OracleComp (GameSpec N))) := ⟨fun
  | .inl n => StateT.lift (liftM ((GameSpec N).query (.inl (.inl n))))
  | .inr x => StateT.mk fun g =>
    if g.hashes < qH then
      (fun y => (y, { g with hashes := g.hashes + 1 })) <$>
        (liftM ((GameSpec N).query (.inl (.inr x))) : OracleComp (GameSpec N) Rng)
    else pure (default, { g with over := true })⟩

/-- The signing requests: a request answered before gets its answer again; a new request is
signed with `signVia` under the public key of its user, and recorded with its answer (and, if it
is a signature, with the index and the selection of its digest). -/
def signHandler (pk : Fin N → PublicKey) :
    QueryImpl (SignSpec N) (StateT (GameState N) (OracleComp (GameSpec N))) :=
  ⟨fun request => StateT.mk fun g =>
    match g.answer request with
    | some answer => pure (answer, g)
    | none =>
      (fun found => (found.map Prod.fst, { g with
          signed := g.signed ++ [(request, found.map Prod.fst)],
          opened := g.opened ++ (found.map fun s => (request.1, s.2)).toList })) <$>
        signVia (pk request.1) request.1 request.2⟩

/-- The verification of a signed message under a public key: the scheme's verifier
(`Rpm.scheme.verify`), Keccak-256 calls only. -/
def verifyProg (pk : PublicKey) (sm : SignedMessage) : OracleComp SchemeHashSpec Bool :=
  simulateQ Rpm.keccakOnly (Concrete.verify pk sm.message sm.signature : OracleComp HashSpec Bool)

theorem verifyProg_eq (pk : PublicKey) (sm : SignedMessage) :
    Rpm.scheme.verify pk sm = verifyProg pk sm := rfl

/-- What a game returns: the forgery, whether it verifies, and what the game kept. -/
abbrev Outcome (N : ℕ) := ((Fin N × SignedMessage) × Bool) × GameState N

/-- The game of `N` keys with the hash budget `qH`: run the adversary on the public keys, then
verify its forgery; the hash calls of both are counted together. -/
def play (qH : ℕ) (A : Main N) (pk : Fin N → PublicKey) : OracleComp (GameSpec N) (Outcome N) :=
  (do
    let forgery ← simulateQ (worldHandler (N := N) qH + signHandler pk) (A pk)
    let verified ← simulateQ (worldHandler (N := N) qH)
      (simulateQ uHash (verifyProg (pk forgery.1) forgery.2))
    return (forgery, verified) : StateT (GameState N) (OracleComp (GameSpec N)) _).run {}

/-- The game is won with the request bound `r`: the forgery verifies, the hash budget was not
exceeded, its user was asked for at most `r` distinct messages, and the game did not answer its
request with its signature. -/
def Won (r : ℕ) (out : Outcome N) : Prop :=
  out.1.2 = true ∧ out.2.over = false ∧ ¬ out.2.Exhausted r out.1.1.1 ∧
    ¬ ∃ e ∈ out.2.signed, e.1 = (out.1.1.1, out.1.1.2.message) ∧ e.2 = some out.1.1.2.signature

instance (r : ℕ) (out : Outcome N) : Decidable (Won r out) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ¬ (r < out.2.requests out.1.1.1) ∧ ¬ ∃ e ∈ out.2.signed, _ ∧ _))

/-! ## The keys of the real game -/

/-- The queries of the game with secret keys: those of the world are passed on, those to the keys
are answered by the algorithms of the scheme through `uHash`. -/
def realImpl (sk : Fin N → Seeded.SecretKey) : QueryImpl (GameSpec N) (OracleComp UWorld) := ⟨fun
  | .inl t => liftM (UWorld.query t)
  | .inr (.inl (u, message)) =>
    simulateQ uHash
      (deriveRandomizer (sk u).prf (sk u).parameter message : OracleComp SchemeHashSpec _)
  | .inr (.inr (u, index, sel)) =>
    simulateQ uHash (signTail (sk u) index sel : OracleComp SchemeHashSpec _)⟩

/-- With secret keys, a computation of the unified-oracle world stays what it is. -/
theorem simulateQ_realImpl_liftWorld {α : Type} (sk : Fin N → Seeded.SecretKey)
    (x : OracleComp UWorld α) : simulateQ (realImpl sk) (liftWorld x) = x := by
  rw [simulateQ_liftWorld]
  have h : (fun t => realImpl sk (.inl t)) = QueryImpl.id' UWorld :=
    funext fun t => (QueryImpl.id'_apply t).symm
  rw [h]
  exact simulateQ_id' x

theorem simulateQ_realImpl_askWalk (sk : Fin N → Seeded.SecretKey) (u : Fin N)
    (message : Message) :
    simulateQ (realImpl sk) (askWalk u message) =
      simulateQ uHash
        (deriveRandomizer (sk u).prf (sk u).parameter message : OracleComp SchemeHashSpec _) :=
  simulateQ_spec_query _ _

theorem simulateQ_realImpl_askTail (sk : Fin N → Seeded.SecretKey) (u : Fin N) (index : Index)
    (sel : Sel) :
    simulateQ (realImpl sk) (askTail u index sel) =
      simulateQ uHash (signTail (sk u) index sel : OracleComp SchemeHashSpec _) :=
  simulateQ_spec_query _ _

/-- **With secret keys, the two queries make the signature of the scheme.** -/
theorem simulateQ_realImpl_signVia (sk : Fin N → Seeded.SecretKey) (u : Fin N)
    (message : Message) :
    (fun found => found.map Prod.fst) <$>
        simulateQ (realImpl sk) (signVia (pkOfSecret (sk u)) u message) =
      simulateQ uHash (Seeded.sign (sk u) message : OracleComp SchemeHashSpec _) := by
  rw [sign_eq_tail]
  unfold signVia
  simp only [simulateQ_bind, simulateQ_realImpl_askWalk, map_bind]
  refine bind_congr fun base => ?_
  rw [simulateQ_realImpl_liftWorld, signDigestLoop_ofPublic]
  refine bind_congr fun found => ?_
  rcases found with _ | ⟨randomness, index⟩
  · simp
  · simp only [simulateQ_bind, simulateQ_realImpl_liftWorld, simulateQ_realImpl_askTail, map_bind]
    refine bind_congr fun digest => bind_congr fun tail => ?_
    rcases tail with _ | tail <;> simp

/-- The game of `N` keys from their seeds: the keys of every user from its seed under the unified
oracle, then `play` with the secret keys. -/
def seededGame (qH : ℕ) (A : Main N) (seeds : Fin N → MasterSeed) :
    OracleComp UWorld (Outcome N) := do
  let keys ← Fin.mOfFn N fun u =>
    simulateQ uHash (Seeded.keygenFromSeed (seeds u) : OracleComp SchemeHashSpec _)
  simulateQ (realImpl fun u => (keys u).2) (play qH A fun u => (keys u).1)

end leanSphincs.MultiUser.Core

end
