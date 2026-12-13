module

public import Proof.MultiUser.Reduction.Keys
public import Proof.MultiUser.Simulator.Basic

@[expose] public section

/-!
# The keys of a table, by reveals

The two queries to the keys can be answered without secret keys, from the table: the base
randomizer of a message is the first `n` bytes of the answer of its randomizer node, bytes reversed
(`revealWalk`), and the tail of a signature is made of parts of answers (`revealTail`). `keysImpl`
answers them by revealing these parts, and no others: the search of the counter of a layer reveals
the encodings up to the first valid one only (`revealSearch`), and the opening and the layers are
revealed only if the counter of every layer is found.

When the reveals are answered by a table `T`, the answers are those that the table says
(`simulateQ_revealPublicKey`, `simulateQ_revealWalk`, `simulateQ_revealTail`), which are those of the
secret keys of the table under a function that follows it (`Reduction/Keys.lean`).
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden RandomOracleModel

variable [Params]

/-! ## Sequences of computations -/

section Sequence

variable {m : Type → Type} [Monad m] [LawfulMonad m]

omit [Params] in
theorem sequenceFin_pure {α : Type} : ∀ {size : ℕ} (v : Fin size → α),
    sequenceFin (m := m) (fun i => pure (v i)) = pure v
  | 0, v => by
    rw [sequenceFin]
    exact congrArg pure (funext fun i => i.elim0)
  | size + 1, v => by
    rw [sequenceFin, pure_bind, sequenceFin_pure (fun i : Fin size => v i.succ), pure_bind]
    exact congrArg pure (funext fun i => Fin.cases rfl (fun _ => rfl) i)

omit [Params] in
theorem sequenceDep_pure : ∀ {size : ℕ} {α : Fin size → Type} (v : (i : Fin size) → Option (α i)),
    sequenceDep (m := m) (fun i => pure (v i)) = pure (Completeness.allSome v)
  | 0, α, v => by
    rw [sequenceDep]
    refine congrArg pure ?_
    unfold Completeness.allSome
    rw [dite_eq_left (fun i => i.elim0)]
    exact congrArg some (funext fun i => i.elim0)
  | size + 1, α, v => by
    rw [sequenceDep, pure_bind, allSome_succ]
    rcases v 0 with _ | first
    · rfl
    · simp only []
      rw [sequenceDep_pure (α := fun i => α i.succ) (fun i => v i.succ), pure_bind]
      rcases Completeness.allSome (α := fun i => α i.succ) (fun i => v i.succ) with _ | rest <;> rfl

omit [Params] in
theorem simulateQ_sequenceFin {ι : Type} {spec : OracleSpec ι} (impl : QueryImpl spec m)
    {α : Type} : ∀ {size : ℕ} (f : Fin size → OracleComp spec α),
    simulateQ impl (sequenceFin f) = sequenceFin fun i => simulateQ impl (f i)
  | 0, _ => by rw [sequenceFin, sequenceFin, simulateQ_pure]
  | size + 1, f => by
    rw [sequenceFin, sequenceFin, simulateQ_bind]
    refine bind_congr fun first => ?_
    rw [simulateQ_bind, simulateQ_sequenceFin impl (fun i : Fin size => f i.succ)]
    exact bind_congr fun rest => simulateQ_pure _ _

omit [Params] in
theorem simulateQ_sequenceDep {ι : Type} {spec : OracleSpec ι} (impl : QueryImpl spec m) :
    ∀ {size : ℕ} {α : Fin size → Type} (f : (i : Fin size) → OracleComp spec (Option (α i))),
    simulateQ impl (sequenceDep f) = sequenceDep fun i => simulateQ impl (f i)
  | 0, _, _ => by rw [sequenceDep, sequenceDep, simulateQ_pure]
  | size + 1, α, f => by
    rw [sequenceDep, sequenceDep, simulateQ_bind]
    refine bind_congr fun first => ?_
    rcases first with _ | first
    · exact simulateQ_pure _ _
    · simp only []
      rw [simulateQ_bind, simulateQ_sequenceDep impl (α := fun i => α i.succ) fun i => f i.succ]
      refine bind_congr fun rest => ?_
      rcases rest with _ | rest <;> exact simulateQ_pure _ _

end Sequence

/-! ## Reveals -/

/-- The programs with the unified-oracle world and access to the table of `N` users. -/
abbrev KeyProg (N : ℕ) := Prog D Rng (Coord N) (Val (N := N))

variable {N : ℕ}

/-- Reveal a part of the answer of a node, as a hash value (`asDigest`). -/
def revealPart (b : Node N) (t : Tag) : KeyProg N Digest :=
  (fun x : Val (partC b t) => asDigest (w := width b t) x) <$> reveal (partC b t)

/-- Reveal the value of an atom of the key of a user (zero for a constant). -/
def revealAtom (u : Fin N) : Atom Ix → KeyProg N Digest
  | .part i t => revealPart (ixNode u i) t
  | .const _ => pure 0

/-- The public key of a user: its parameter, then its root. -/
def revealPublicKey (u : Fin N) : KeyProg N PublicKey := do
  let parameter ← reveal (paramC u)
  let root ← revealAtom u (spineAtom (layerHeight topLayer - keptHeight topLayer))
  return ⟨root, parameter⟩

/-- The base randomizer of a message of a user: the first `n` bytes of the answer of its randomizer
node, bytes reversed. -/
def revealWalk (u : Fin N) (message : Message) : KeyProg N Randomness :=
  Completeness.reverseBytes <$> revealPart (randNode u message) .lo

/-- The search of the counter of a WOTS+C key: reveal the encodings one by one, up to the first
valid one. -/
def revealSearch (u : Fin N) (key : KeyAt) : ℕ → ℕ → KeyProg N (Option (Counter × Encoding))
  | 0, _ => pure none
  | attempts + 1, counter => do
    let encoding ← revealPart (ixNode u (.inl (.enc key (BitVec.ofNat counterBits counter)))) .lo
    if validLo encoding then pure (some (BitVec.ofNat counterBits counter, digitsOfLo encoding))
    else revealSearch u key attempts (counter + 1)

/-- The signature of layer `lay` on the path of an index, once its counter and digits are found:
reveal the chains at the digits, then the path. -/
def revealLayer (u : Fin N) (index : Index) (lay : Layer) (found : Counter × Encoding) :
    KeyProg N (LayerSignature lay) := do
  let chainValues ← sequenceFin fun i : ChainIndex =>
    revealAtom u (chainAtom (keyOn index lay) i (found.2 i).val)
  let path ← sequenceFin fun level : Fin (layerHeight lay) =>
    revealAtom u (pathAtom index lay level.val)
  return ⟨found.1, chainValues, path⟩

/-- The FORS opening of a selection at an index: per tree, reveal the secret of the selected leaf and
its authentication path. -/
def revealOpening (u : Fin N) (index : Index) (sel : Sel) : KeyProg N (FTree → TreeOpening) :=
  sequenceFin fun κ : FTree => do
    let secret ← revealAtom u (secAtom (.inr (.fsec index κ)) (sel κ).val)
    let path ← sequenceFin fun level : FLevel =>
      revealAtom u (fnodeAtom index κ level.val (Nat.xor ((sel κ).val / 2 ^ level.val) 1))
    return ⟨secret, path⟩

/-- The tail of a signature of a user: first the searches of the counters of all layers; the
opening and the layers only if every counter is found. -/
def revealTail (u : Fin N) (index : Index) (sel : Sel) : KeyProg N Tail := do
  let found ← sequenceFin fun lay : Layer =>
    revealSearch u (keyOn index lay) encodingAttemptLimit 0
  match Completeness.allSome found with
  | none => return none
  | some found => do
    let opening ← revealOpening u index sel
    let layers ← sequenceDep fun lay => some <$> revealLayer u index lay (found lay)
    return layers.map fun layers => (opening, layers)

/-- The queries of the game with the keys of the table: the world is passed on, the queries to the
keys are answered by reveals. -/
def keysImpl : QueryImpl (GameSpec N) (KeyProg N) := ⟨fun
  | .inl (.inl n) => sample n
  | .inl (.inr x) => oracle x
  | .inr (.inl (u, message)) => revealWalk u message
  | .inr (.inr (u, index, sel)) => revealTail u index sel⟩

/-! ## The reveals of a table -/

section Table

variable {m : Type → Type} [Monad m] [LawfulMonad m]
  (impl : QueryImpl (World D Rng + Access (Coord N) (Val (N := N))) m) {T : Table N}
  (himpl : ∀ c, impl (.inr (.inl c)) = pure (T c))

include himpl

/-- A reveal is answered by the table. -/
theorem simulateQ_reveal (c : Coord N) : simulateQ impl (reveal c) = pure (T c) :=
  (simulateQ_spec_query _ _).trans (himpl c)

theorem simulateQ_revealPart (b : Node N) (t : Tag) :
    simulateQ impl (revealPart b t) = pure (part T b t) := by
  rw [revealPart, simulateQ_map, simulateQ_reveal impl himpl, map_pure]
  rfl

theorem simulateQ_revealAtom (u : Fin N) (atom : Atom Ix) :
    simulateQ impl (revealAtom u atom) = pure (atomVal (lab T u) atom) := by
  cases atom with
  | part i t => exact simulateQ_revealPart impl himpl _ _
  | const value => exact simulateQ_pure _ _

theorem simulateQ_revealPublicKey (u : Fin N) :
    simulateQ impl (revealPublicKey u) = pure (tablePublicKey T u) := by
  unfold revealPublicKey
  rw [simulateQ_bind, simulateQ_reveal impl himpl, pure_bind, simulateQ_bind,
    simulateQ_revealAtom impl himpl, pure_bind, simulateQ_pure]
  rfl

theorem simulateQ_revealWalk (u : Fin N) (message : Message) :
    simulateQ impl (revealWalk u message) = pure (tableWalk T u message) := by
  rw [revealWalk, simulateQ_map, simulateQ_revealPart impl himpl, map_pure]
  rfl

theorem simulateQ_revealSearch (u : Fin N) (key : KeyAt) : ∀ attempts counter : ℕ,
    simulateQ impl (revealSearch u key attempts counter) =
      pure (encSearch (lab T u) key attempts counter)
  | 0, _ => simulateQ_pure _ _
  | attempts + 1, counter => by
    rw [revealSearch, simulateQ_bind, simulateQ_revealPart impl himpl, pure_bind, encSearch]
    change simulateQ impl (if validLo (lab T u _ .lo) then _ else _) = _
    split
    · exact simulateQ_pure _ _
    · exact simulateQ_revealSearch u key attempts (counter + 1)

theorem simulateQ_revealLayer (u : Fin N) (index : Index) (lay : Layer)
    (found : Counter × Encoding) :
    simulateQ impl (revealLayer u index lay found) = pure (layerOf (lab T u) index lay found) := by
  unfold revealLayer
  simp only [simulateQ_bind, simulateQ_sequenceFin, simulateQ_revealAtom impl himpl,
    sequenceFin_pure, pure_bind, simulateQ_pure]
  rfl

theorem simulateQ_revealOpening (u : Fin N) (index : Index) (sel : Sel) :
    simulateQ impl (revealOpening u index sel) = pure (openingOf (lab T u) index sel) := by
  unfold revealOpening
  simp only [simulateQ_bind, simulateQ_sequenceFin, simulateQ_revealAtom impl himpl,
    sequenceFin_pure, pure_bind, simulateQ_pure]
  rfl

/-- **The tail by reveals is the tail of the table.** -/
theorem simulateQ_revealTail (u : Fin N) (index : Index) (sel : Sel) :
    simulateQ impl (revealTail u index sel) = pure (tableTail T u index sel) := by
  unfold revealTail tableTail tailOf
  rw [simulateQ_bind, simulateQ_sequenceFin]
  simp only [simulateQ_revealSearch impl himpl]
  rw [sequenceFin_pure, pure_bind]
  rcases Completeness.allSome fun lay : Layer =>
      encSearch (lab T u) (keyOn index lay) encodingAttemptLimit 0 with _ | found
  · exact simulateQ_pure _ _
  · simp only [simulateQ_bind, simulateQ_revealOpening impl himpl, pure_bind,
      simulateQ_sequenceDep, simulateQ_map, simulateQ_revealLayer impl himpl, map_pure,
      sequenceDep_pure, allSome_some, simulateQ_pure, Option.map_some]

end Table

end leanSphincs.MultiUser.Core

end
