module

public import Proof.MultiUser.Reduction.Reveals
public import Proof.MultiUser.Reduction.Event
public import Proof.MultiUser.Infrastructure.Handlers
public import Proof.MultiUser.Reduction.Points

@[expose] public section

/-!
# What the game of a table keeps true

The game with the keys of a table runs under the simulator with the table (`gameSim`). This file
names the state of the two together and what every query keeps true in it (`EInv`):

* the simulator answers as the labelled oracle and reveals public values only, where the public
  set is that of the indices and selections that the game opened (`PubT`);
* the revealed values are those of the table, the label of every answered node is revealed, and
  the parameters are revealed;
* every opened index lands in the kept subtree, and the encodings of the keys on its path are
  revealed up to the counter that the search of each key finds;
* under every function that answers the nodes by their labels and extends the log of the
  simulator (`Compatible`), the answers of the game are the signatures of the scheme, every
  signature opened the index and the selection of its digest, and every opened index and selection
  are those of the digest of a signature.
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden RandomOracleModel

variable [Params] {N : ℕ}

variable (N) in
/-- The state of the simulator for `N` users: its log and its flag, and the state of the table and
of the random oracle. -/
abbrev SimState : Type := State D Rng × HState (Coord N) (Val (N := N)) D Rng

/-- The queries of the game with the keys of a table, answered by the simulator with the table. -/
noncomputable def gameSim (T : Table N) : QueryImpl (GameSpec N) (StateT (SimState N) ProbComp) :=
  ⟨fun t => simulateQ (tableSim (builder N).graph T) (keysImpl t)⟩

variable {T : Table N}

/-- The game with the keys of a table under the simulator is the game under `gameSim`. -/
theorem simulateQ_gameSim {α : Type} (X : OracleComp (GameSpec N) α) :
    simulateQ (tableSim (builder N).graph T) (simulateQ keysImpl X) = simulateQ (gameSim T) X := by
  rw [simulateQ_comp]
  rfl

theorem gameSim_sample (n : ℕ) :
    gameSim T (.inl (.inl n)) = sampleSim (builder N).graph T n :=
  simulateQ_spec_query _ _

theorem gameSim_hash (x : D) : gameSim T (.inl (.inr x)) = hashSim (builder N).graph T x :=
  simulateQ_spec_query _ _

theorem simulateQ_gameSim_askWalk (u : Fin N) (message : Message) :
    simulateQ (gameSim T) (askWalk u message) =
      simulateQ (tableSim (builder N).graph T) (revealWalk u message) :=
  simulateQ_spec_query _ _

theorem simulateQ_gameSim_askTail (u : Fin N) (index : Index) (sel : Sel) :
    simulateQ (gameSim T) (askTail u index sel) =
      simulateQ (tableSim (builder N).graph T) (revealTail u index sel) :=
  simulateQ_spec_query _ _

/-- A function in place of the unified oracle answers the nodes of the table by their labels and
extends the log of the simulator. -/
def Compatible (T : Table N) (s : State D Rng) (H : HashFun) : Prop :=
  (∀ b, H (build T b) = label T b) ∧ ∀ x y, s.log x = some y → H x = y

theorem Compatible.mono {s s' : State D Rng} {H : HashFun} (h : Compatible T s' H)
    (hlog : ∀ x y, s.log x = some y → s'.log x = some y) : Compatible T s H :=
  ⟨h.1, fun x y hxy => h.2 x y (hlog x y hxy)⟩

theorem Compatible.keyLabelled {s : State D Rng} {H : HashFun} (h : Compatible T s H) (u : Fin N) :
    KeyLabelled H T u :=
  fun b => h.1 (u, b)

/-- **What the game of a table keeps true**, in the state of the game and of the simulator. -/
structure EInv (T : Table N) (w : GameState N × SimState N) : Prop where
  /-- The simulator answers as the labelled oracle and reveals public values only. -/
  inv : Inv (builder N).graph T (PubT T w.1.opened) w.2
  /-- The revealed values are those of the table. -/
  knownT : KnownT T w.2.2.known
  /-- The label of every node whose input was answered is revealed. -/
  revealed : Revealed (builder N).graph T w.2.1 w.2.2.known
  /-- The parameters of the users are revealed. -/
  params : ∀ u : Fin N, (w.2.2.known (paramC u)).isSome = true
  /-- Every opened index lands in the kept subtree. -/
  landed : ∀ e ∈ w.1.opened, Landed e.2.1
  /-- The encodings of the keys on the path of an opened index are revealed up to the counter that
  the search of each key finds. -/
  searched : ∀ e ∈ w.1.opened, ∀ (lay : Layer) (c : Counter) (d : Encoding),
    encSearch (lab T e.1) (keyOn e.2.1 lay) encodingAttemptLimit 0 = some (c, d) →
    ∀ k ≤ c.toNat, (w.2.2.known (encC e.1 (keyOn e.2.1 lay) (BitVec.ofNat counterBits k))).isSome = true
  /-- The answers of the game are the signatures of the scheme. -/
  signed : ∀ H, Compatible T w.2.1 H → ∀ entry ∈ w.1.signed,
    entry.2 = evalH H (Seeded.sign (tableSecretKey T entry.1.1) entry.1.2 : OracleComp SchemeHashSpec _)
  /-- The index and the selection of the digest of every signature are opened. -/
  opened_of_signed : ∀ H, Compatible T w.2.1 H → ∀ entry ∈ w.1.signed, ∀ sig, entry.2 = some sig →
    (entry.1.1, digestIndex (digestOf H (tablePublicKey T entry.1.1) entry.1.2 sig.randomness),
      digestLeaves (digestOf H (tablePublicKey T entry.1.1) entry.1.2 sig.randomness)) ∈ w.1.opened
  /-- Every opened index and selection are those of the digest of a signature. -/
  signed_of_opened : ∀ H, Compatible T w.2.1 H → ∀ e ∈ w.1.opened, ∃ entry ∈ w.1.signed,
    entry.1.1 = e.1 ∧ ∃ sig, entry.2 = some sig ∧
      digestIndex (digestOf H (tablePublicKey T e.1) entry.1.2 sig.randomness) = e.2.1 ∧
      digestLeaves (digestOf H (tablePublicKey T e.1) entry.1.2 sig.randomness) = e.2.2

/-- A step that keeps the answers and the opened selections of the game, lets the log and the
revealed values grow, and keeps the simulator sound. -/
theorem EInv.of_step {g g' : GameState N} {z z' : SimState N} (h : EInv T (g, z))
    (hsigned : g'.signed = g.signed) (hopened : g'.opened = g.opened)
    (hinv : Inv (builder N).graph T (PubT T g.opened) z') (hknownT : KnownT T z'.2.known)
    (hrev : Revealed (builder N).graph T z'.1 z'.2.known) (hle : KnownLE z.2.known z'.2.known)
    (hlog : ∀ x y, z.1.log x = some y → z'.1.log x = some y) : EInv T (g', z') where
  inv := by
    change Inv _ T (PubT T g'.opened) z'
    rw [hopened]
    exact hinv
  knownT := hknownT
  revealed := hrev
  params := fun u => hle.isSome (h.params u)
  landed := fun e he => h.landed e (by
    change e ∈ g'.opened at he
    rwa [hopened] at he)
  searched := fun e he lay c d hfound k hk => hle.isSome (h.searched e (by
    change e ∈ g'.opened at he
    rwa [hopened] at he) lay c d hfound k hk)
  signed := fun H hH entry hentry => h.signed H (hH.mono hlog) entry (by
    change entry ∈ g'.signed at hentry
    rwa [hsigned] at hentry)
  opened_of_signed := fun H hH entry hentry sig hsig => by
    change entry ∈ g'.signed at hentry
    rw [hsigned] at hentry
    change _ ∈ g'.opened
    rw [hopened]
    exact h.opened_of_signed H (hH.mono hlog) entry hentry sig hsig
  signed_of_opened := fun H hH e he => by
    change e ∈ g'.opened at he
    rw [hopened] at he
    obtain ⟨entry, hentry, h1⟩ := h.signed_of_opened H (hH.mono hlog) e he
    exact ⟨entry, by change entry ∈ g'.signed; rw [hsigned]; exact hentry, h1⟩

/-- A uniform sample keeps the invariant. -/
theorem EInv.sample {g g' : GameState N} {z : SimState N} (h : EInv T (g, z))
    (hsigned : g'.signed = g.signed) (hopened : g'.opened = g.opened) {n : ℕ}
    {w : Fin (n + 1) × SimState N}
    (hw : w ∈ support ((sampleSim (builder N).graph T n).run z)) : EInv T (g', w.2) := by
  obtain ⟨hlog, hknown⟩ := known_of_mem_sampleSim hw
  refine h.of_step hsigned hopened (inv_of_mem_sampleSim h.inv hw) ?_ ?_ ?_ ?_
  · rw [hknown]
    exact h.knownT
  · rw [hknown, hlog]
    exact h.revealed
  · rw [hknown]
    exact KnownLE.refl _
  · rw [hlog]
    exact fun _ _ hxy => hxy

/-- A hash call keeps the invariant. -/
theorem EInv.hash (hT : Good T) {g g' : GameState N} {z : SimState N} (h : EInv T (g, z))
    (hsigned : g'.signed = g.signed) (hopened : g'.opened = g.opened) {x : D}
    {w : Rng × SimState N} (hw : w ∈ support ((hashSim (builder N).graph T x).run z)) :
    EInv T (g', w.2) := by
  have hinj : Function.Injective ((builder N).graph.input T) := injective_build hT
  obtain ⟨hknownT, hle, hrev⟩ := known_of_mem_hashSim hinj h.knownT h.revealed hw
  exact h.of_step hsigned hopened (inv_of_mem_hashSim hinj (closed_pubT h.landed) h.inv hw)
    hknownT hrev hle (log_of_mem_hashSim hw).2

/-- Reveals of public values keep the invariant. -/
theorem EInv.reveals {g : GameState N} {z : SimState N} (h : EInv T (g, z)) {α : Type}
    {X : KeyProg N α} {a : α} {cs : List (Coord N)} (hx : RevealsT (builder N).graph T X a cs)
    (hcs : ∀ c ∈ cs, PubT T g.opened c) : EInv T (g, (z.1, revealAllT T cs z.2)) :=
  h.of_step rfl rfl (hx.inv hcs h.inv) (knownT_revealAllT h.knownT)
    (h.revealed.mono (knownLE_revealAllT T cs z.2)) (knownLE_revealAllT T cs z.2)
    fun _ _ hxy => hxy

/-! ## Programs with hash calls only -/

/-- A scheme algorithm in the game under the simulator: it keeps the invariant, the log grows, and
it returns its value under every function that extends the log, under which it queries logged
inputs only. -/
theorem EInv.trace (hT : Good T) {g : GameState N} {z : SimState N} (h : EInv T (g, z)) {α : Type}
    (x : OracleComp SchemeHashSpec α) {r : α × SimState N}
    (hr : r ∈ support ((simulateQ (gameSim T) (liftWorld (simulateQ uHash x))).run z)) :
    EInv T (g, r.2) ∧ (∀ x' y', z.1.log x' = some y' → r.2.1.log x' = some y') ∧
      ∀ H : HashFun, (∀ x' y', r.2.1.log x' = some y' → H x' = y') →
        r.1 = evalH H x ∧ ∀ input ∈ logH H x, (r.2.1.log input).isSome = true := by
  rw [simulateQ_liftWorld] at hr
  obtain ⟨hI, hmono, hok⟩ := run_uHash_trace x ⟨fun t => gameSim T (.inl t)⟩
    (fun z' : SimState N => EInv T (g, z')) (fun z' => z'.1.log) (fun _ => True)
    (fun input s hs r hr => by
      have hr' : r ∈ support ((hashSim (builder N).graph T input).run s) := by
        rw [← gameSim_hash (T := T)]
        exact hr
      exact ⟨hs.hash hT rfl rfl hr', (log_of_mem_hashSim hr').2,
        fun _ => ⟨trivial, (log_of_mem_hashSim hr').1⟩⟩) h hr
  exact ⟨hI, hmono, (hok trivial).2⟩

/-! ## A signature -/

/-- The value of a signature, by its base randomizer, its scan, its digest and its tail. -/
theorem evalH_sign_tail (H : HashFun) (sk : Seeded.SecretKey) (message : Message) :
    evalH H (Seeded.sign sk message : OracleComp SchemeHashSpec _) =
      match evalH H (Seeded.signDigestLoop sk message digestAttemptLimit
          (evalH H (deriveRandomizer sk.prf sk.parameter message : OracleComp SchemeHashSpec _)) :
          OracleComp SchemeHashSpec _) with
      | none => none
      | some (randomness, _) =>
        (evalH H (signTail sk
          (digestIndex (evalH H (messageDigest sk.parameter sk.root message randomness :
            OracleComp SchemeHashSpec _)))
          (digestLeaves (evalH H (messageDigest sk.parameter sk.root message randomness :
            OracleComp SchemeHashSpec _))) : OracleComp SchemeHashSpec _)).map
          fun t => (⟨randomness, t.1, t.2⟩ : Signature) := by
  rw [sign_eq_tail, evalH_bind, evalH_bind]
  rcases evalH H (Seeded.signDigestLoop sk message digestAttemptLimit
      (evalH H (deriveRandomizer sk.prf sk.parameter message : OracleComp SchemeHashSpec _)) :
      OracleComp SchemeHashSpec _) with _ | ⟨randomness, index⟩
  · simp
  · simp only [evalH_bind, evalH_pure]

/-- The scan returns a randomizer only if the index of its digest lands. -/
theorem evalH_signDigestLoop_landed (H : HashFun) (sk : Seeded.SecretKey) (message : Message) :
    ∀ (attempts : ℕ) (start : Randomness) {randomness : Randomness} {index : Index},
      evalH H (Seeded.signDigestLoop sk message attempts start : OracleComp SchemeHashSpec _) =
        some (randomness, index) →
      Landed (digestIndex (digestOf H (pkOfSecret sk) message randomness)) := by
  intro attempts
  induction attempts with
  | zero => intro start randomness index h; simp [Seeded.signDigestLoop] at h
  | succ attempts ih =>
    intro start randomness index h
    simp only [Seeded.signDigestLoop, Seeded.signAttempt, evalH_bind] at h
    split at h
    · rename_i found hfound
      split at hfound
      · rename_i hl
        simp only [evalH_pure, Option.some.injEq] at hfound h
        obtain ⟨rfl, -⟩ := Prod.mk.inj h
        have hd := evalH_messageDigest H sk.parameter sk.root message start
        simp only [digestOf, pkOfSecret]
        rw [hd, Concrete.digestIndex_truncate]
        convert hl using 3
        simp only [messageDigestCall, oracleHash_eq_query, evalH_query_bind, evalH_pure]
        rfl
      · simp at hfound
    · exact ih _ h

/-- The game answers a new request: the invariant with the answer and what it opened. -/
theorem EInv.append {g : GameState N} {z z' : SimState N} (h : EInv T (g, z))
    (request : Fin N × Message) (found : Option (Signature × Index × Sel))
    (hinv : Inv (builder N).graph T
      (PubT T (g.opened ++ (found.map fun s => (request.1, s.2)).toList)) z')
    (hknownT : KnownT T z'.2.known) (hrev : Revealed (builder N).graph T z'.1 z'.2.known)
    (hle : KnownLE z.2.known z'.2.known)
    (hlog : ∀ x y, z.1.log x = some y → z'.1.log x = some y)
    (hsig : ∀ H, Compatible T z'.1 H →
      found.map Prod.fst = evalH H (Seeded.sign (tableSecretKey T request.1) request.2 :
        OracleComp SchemeHashSpec _))
    (hfound : ∀ s, found = some s → Landed s.2.1 ∧
      (∀ (lay : Layer) (c : Counter) (d : Encoding),
        encSearch (lab T request.1) (keyOn s.2.1 lay) encodingAttemptLimit 0 = some (c, d) →
        ∀ k ≤ c.toNat,
          (z'.2.known (encC request.1 (keyOn s.2.1 lay) (BitVec.ofNat counterBits k))).isSome = true) ∧
      ∀ H, Compatible T z'.1 H →
        s.2.1 = digestIndex (digestOf H (tablePublicKey T request.1) request.2 s.1.randomness) ∧
        s.2.2 = digestLeaves (digestOf H (tablePublicKey T request.1) request.2 s.1.randomness)) :
    EInv T ({ g with
      signed := g.signed ++ [(request, found.map Prod.fst)],
      opened := g.opened ++ (found.map fun s => (request.1, s.2)).toList }, z') := by
  have hnew : ∀ e ∈ (found.map fun s => (request.1, s.2)).toList,
      ∃ s, found = some s ∧ e = (request.1, s.2) := by
    intro e he
    rw [Option.mem_toList, Option.map_eq_some_iff] at he
    obtain ⟨s, hs, rfl⟩ := he
    exact ⟨s, hs, rfl⟩
  refine ⟨hinv, hknownT, hrev, fun u => hle.isSome (h.params u), ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h.landed e he
    · obtain ⟨s, hs, rfl⟩ := hnew e he
      exact (hfound s hs).1
  · intro e he lay c d hsearch k hk
    rcases List.mem_append.mp he with he | he
    · exact hle.isSome (h.searched e he lay c d hsearch k hk)
    · obtain ⟨s, hs, rfl⟩ := hnew e he
      exact (hfound s hs).2.1 lay c d hsearch k hk
  · intro H hH entry hentry
    rcases List.mem_append.mp hentry with hentry | hentry
    · exact h.signed H (hH.mono hlog) entry hentry
    · rw [List.mem_singleton] at hentry
      subst hentry
      exact hsig H hH
  · intro H hH entry hentry sig hsig'
    rcases List.mem_append.mp hentry with hentry | hentry
    · exact List.mem_append_left _ (h.opened_of_signed H (hH.mono hlog) entry hentry sig hsig')
    · rw [List.mem_singleton] at hentry
      subst hentry
      obtain ⟨s, hs, hs1⟩ := Option.map_eq_some_iff.mp hsig'
      obtain ⟨h1, h2⟩ := (hfound s hs).2.2 H hH
      refine List.mem_append_right _ ?_
      rw [hs]
      simp only [Option.map_some, Option.toList_some, List.mem_singleton]
      rw [← hs1, ← h1, ← h2]
  · intro H hH e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨entry, hentry, h1⟩ := h.signed_of_opened H (hH.mono hlog) e he
      exact ⟨entry, List.mem_append_left _ hentry, h1⟩
    · obtain ⟨s, hs, rfl⟩ := hnew e he
      obtain ⟨h1, h2⟩ := (hfound s hs).2.2 H hH
      refine ⟨(request, found.map Prod.fst), List.mem_append_right _ (List.mem_singleton.mpr rfl),
        rfl, s.1, ?_, h1.symm, h2.symm⟩
      rw [hs]
      rfl

/-- **A signature of the game keeps the invariant**, with its answer and what it opened. -/
theorem EInv.signVia (hT : Good T) {g : GameState N} {z : SimState N} (h : EInv T (g, z))
    (request : Fin N × Message) {r : Option (Signature × Index × Sel) × SimState N}
    (hr : r ∈ support ((simulateQ (gameSim T)
      (signVia (tablePublicKey T request.1) request.1 request.2)).run z)) :
    EInv T ({ g with
      signed := g.signed ++ [(request, r.1.map Prod.fst)],
      opened := g.opened ++ (r.1.map fun s => (request.1, s.2)).toList }, r.2) := by
  obtain ⟨u, message⟩ := request
  unfold Core.signVia at hr
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨r1, hr1, hr⟩ := hr
  rw [simulateQ_gameSim_askWalk, revealsT_revealWalk u message z, support_pure,
    Set.mem_singleton_iff] at hr1
  subst hr1
  have h1 := h.reveals (revealsT_revealWalk u message) (pub_walkCoords u message)
  dsimp only at hr
  -- the scan for a kept index
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨⟨found, z2⟩, hr2, hr⟩ := hr
  obtain ⟨h2, hlog2, hval2⟩ := h1.trace hT _ hr2
  have hscan : ∀ H, Compatible T z2.1 H → found = evalH H (Seeded.signDigestLoop
      (tableSecretKey T u) message digestAttemptLimit
      (evalH H (deriveRandomizer (tableSecretKey T u).prf (tableSecretKey T u).parameter message :
        OracleComp SchemeHashSpec _)) : OracleComp SchemeHashSpec _) := by
    intro H hH
    show found = evalH H (Seeded.signDigestLoop (tableSecretKey T u) message digestAttemptLimit
      (evalH H (deriveRandomizer (prf T u) (param T u) message : OracleComp SchemeHashSpec _)) :
        OracleComp SchemeHashSpec _)
    rw [(reads_deriveRandomizer (hH.keyLabelled u) message).1]
    exact (hval2 H hH.2).1.trans (congrArg (evalH H)
      (signDigestLoop_ofPublic (tableSecretKey T u) message _ _))
  rcases found with _ | ⟨randomness, index⟩
  · dsimp only at hr
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    refine h2.append (u, message) none (by simpa using h2.inv) h2.knownT h2.revealed
      (KnownLE.refl _) (fun _ _ hxy => hxy) (fun H hH => ?_) (fun s hs => absurd hs (by simp))
    rw [evalH_sign_tail, ← hscan H hH]
    rfl
  · dsimp only at hr
    -- the digest
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨digest, z3⟩, hr3, hr⟩ := hr
    obtain ⟨h3, hlog3, hval3⟩ := h2.trace hT _ hr3
    dsimp only at hr
    -- the tail
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨r4, hr4, hr⟩ := hr
    rw [simulateQ_gameSim_askTail, revealsT_revealTail u _ _ z3, support_pure,
      Set.mem_singleton_iff] at hr4
    subst hr4
    dsimp only at hr
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    have hdigest : ∀ H, (∀ x' y', z3.1.log x' = some y' → H x' = y') →
        digest = digestOf H (tablePublicKey T u) message randomness :=
      fun H hH => (hval3 H hH).1
    -- the index of the digest lands
    have hland : Landed (digestIndex digest) := by
      have hext : ∀ x' y', z3.1.log x' = some y' → logFun z3.1.log x' = y' :=
        fun x' y' hxy => logFun_of_some hxy
      have hg := (hval2 (logFun z3.1.log) fun x' y' hxy => hext x' y' (hlog3 x' y' hxy)).1
      rw [hdigest _ hext]
      exact evalH_signDigestLoop_landed (logFun z3.1.log) (SecretKey.ofPublic (tablePublicKey T u))
        message _ _ hg.symm
    dsimp only at h3 hlog3 ⊢
    refine h3.append (z' := (z3.1, revealAllT T (tailCoords T u (digestIndex digest)
        (digestLeaves digest)) z3.2)) (u, message)
      ((tableTail T u (digestIndex digest) (digestLeaves digest)).map
        fun t => (⟨randomness, t.1, t.2⟩, digestIndex digest, digestLeaves digest)) ?_
      (knownT_revealAllT h3.knownT)
      (h3.revealed.mono (knownLE_revealAllT T _ z3.2)) (knownLE_revealAllT T _ z3.2)
      (fun _ _ hxy => hxy) (fun H hH => ?_) (fun s hs => ?_)
    · -- the simulator stays sound
      refine RevealsT.inv (revealsT_revealTail u _ _) (pub_tailCoords fun hsome => ?_)
        (h3.inv.mono fun c hc => PubT.mono (fun e he => List.mem_append_left _ he) c hc)
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
      refine List.mem_append_right _ ?_
      rw [ht]
      simp
    · -- the answer is the signature of the scheme
      have hd : digest = digestOf H (tablePublicKey T u) message randomness :=
        hdigest H hH.2
      rw [evalH_sign_tail, ← hscan H (hH.mono hlog3)]
      dsimp only
      simp only [digestOf] at hd
      change _ = Option.map _ (evalH H (signTail (tableSecretKey T u)
        (digestIndex (evalH H (messageDigest (tablePublicKey T u).parameter
          (tablePublicKey T u).root message randomness : OracleComp SchemeHashSpec _)))
        (digestLeaves (evalH H (messageDigest (tablePublicKey T u).parameter
          (tablePublicKey T u).root message randomness : OracleComp SchemeHashSpec _))) :
          OracleComp SchemeHashSpec _))
      rw [← hd, (reads_signTail (hH.keyLabelled u) (digestIndex digest) (digestLeaves digest)).1,
        Option.map_map]
      rfl
    · -- what it opened
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
      refine ⟨hland, fun lay c d hsearch k hk => ?_, fun H hH => ⟨?_, ?_⟩⟩
      · unfold tableTail tailOf at ht
        obtain ⟨found', hall, -⟩ := Option.map_eq_some_iff.mp ht
        have hc : (found' lay).1 = c :=
          congrArg Prod.fst (Option.some.inj ((allSome_eq_some hall lay).symm.trans hsearch))
        have hmem := mem_tailCoords_enc T u (digestIndex digest) (digestLeaves digest) hall lay
          (k := k) (by rw [hc]; exact hk)
        exact Option.isSome_iff_exists.mpr ⟨_, revealAllT_known_of_mem h3.knownT hmem⟩
      · exact congrArg digestIndex (hdigest H hH.2)
      · exact congrArg digestLeaves (hdigest H hH.2)

/-! ## The queries of the adversary -/

/-- A uniform sample of the adversary keeps the invariant. -/
theorem EInv.worldSample (qH : ℕ) {g : GameState N} {z : SimState N} (h : EInv T (g, z)) (n : ℕ)
    {out : Fin (n + 1) × GameState N × SimState N}
    (hout : out ∈ support ((stack (worldHandler (N := N) qH) (gameSim T) (.inl n)).run (g, z))) :
    EInv T out.2 := by
  change out ∈ support ((fun r : (Fin (n + 1) × GameState N) × SimState N =>
    (r.1.1, (r.1.2, r.2))) <$> (simulateQ (gameSim T)
      ((liftM ((GameSpec N).query (.inl (.inl n))) : OracleComp (GameSpec N) _) >>=
        fun a => pure (a, g))).run z) at hout
  rw [simulateQ_bind, simulateQ_spec_query, gameSim_sample, StateT.run_bind, map_bind,
    mem_support_bind_iff] at hout
  obtain ⟨w, hw, hout⟩ := hout
  rw [simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at hout
  subst hout
  exact h.sample (g' := g) rfl rfl hw

/-- A hash call of the adversary or of the verification: it keeps the invariant, the log grows, and
unless the budget is exceeded its answer is logged. -/
theorem EInv.worldHash (hT : Good T) (qH : ℕ) {g : GameState N} {z : SimState N}
    (h : EInv T (g, z)) (x : D) {out : Rng × GameState N × SimState N}
    (hout : out ∈ support ((stack (worldHandler (N := N) qH) (gameSim T) (.inr x)).run (g, z))) :
    EInv T out.2 ∧ (∀ x' y', z.1.log x' = some y' → out.2.2.1.log x' = some y') ∧
      (out.2.1.over = false → g.over = false ∧ out.2.2.1.log x = some out.1) := by
  change out ∈ support ((fun r : (Rng × GameState N) × SimState N =>
    (r.1.1, (r.1.2, r.2))) <$> (simulateQ (gameSim T)
      (if g.hashes < qH then
        (fun y => (y, { g with hashes := g.hashes + 1 })) <$>
          (liftM ((GameSpec N).query (.inl (.inr x))) : OracleComp (GameSpec N) Rng)
      else pure (default, { g with over := true }))).run z) at hout
  by_cases hlt : g.hashes < qH
  · rw [ite_eq_left hlt, simulateQ_map, simulateQ_spec_query, gameSim_hash, StateT.run_map,
      Functor.map_map, support_map] at hout
    obtain ⟨w, hw, rfl⟩ := hout
    exact ⟨h.hash hT (g' := { g with hashes := g.hashes + 1 }) rfl rfl hw,
      (log_of_mem_hashSim hw).2, fun hover => ⟨hover, (log_of_mem_hashSim hw).1⟩⟩
  · rw [ite_eq_right hlt, simulateQ_pure, StateT.run_pure, map_pure, support_pure,
      Set.mem_singleton_iff] at hout
    subst hout
    exact ⟨h.of_step (g' := { g with over := true }) rfl rfl h.inv h.knownT h.revealed
      (KnownLE.refl _) fun _ _ hxy => hxy, fun _ _ hxy => hxy,
      fun hover => absurd hover (by simp)⟩

/-- A signing request keeps the invariant. -/
theorem EInv.signStep (hT : Good T) {g : GameState N} {z : SimState N} (h : EInv T (g, z))
    (request : Fin N × Message) {out : Option Signature × GameState N × SimState N}
    (hout : out ∈ support ((stack (signHandler fun u => tablePublicKey T u) (gameSim T)
      request).run (g, z))) : EInv T out.2 := by
  change out ∈ support ((fun r : (Option Signature × GameState N) × SimState N =>
    (r.1.1, (r.1.2, r.2))) <$> (simulateQ (gameSim T)
      (match g.answer request with
      | some answer => pure (answer, g)
      | none =>
        (fun found => (found.map Prod.fst, { g with
            signed := g.signed ++ [(request, found.map Prod.fst)],
            opened := g.opened ++ (found.map fun s => (request.1, s.2)).toList })) <$>
          Core.signVia (tablePublicKey T request.1) request.1 request.2)).run z) at hout
  cases hans : g.answer request with
  | some answer =>
    rw [hans] at hout
    dsimp only at hout
    rw [simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    exact h
  | none =>
    rw [hans] at hout
    dsimp only at hout
    rw [simulateQ_map, StateT.run_map, Functor.map_map, support_map] at hout
    obtain ⟨w, hw, rfl⟩ := hout
    exact h.signVia hT request hw

/-- **Every query of the adversary keeps the invariant.** -/
theorem preservesInv_game (hT : Good T) (qH : ℕ) :
    QueryImpl.PreservesInv
      (stack (worldHandler (N := N) qH + signHandler fun u => tablePublicKey T u) (gameSim T))
      (EInv T) := by
  rintro ((n | x) | request) ⟨g, z⟩ h out hout
  · exact h.worldSample qH n hout
  · exact (h.worldHash hT qH x hout).1
  · exact h.signStep hT request hout

end leanSphincs.MultiUser.Core

end
