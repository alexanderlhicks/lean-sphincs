/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Secret.Roles

/-!
# Honest computations that do not read the secret words

Two registers of the seeded games *agree off the secret words* (`Secrets.Agree`) when they have the
same base table, the same label at every role other than the key derivation, and the same public
parameter in the label of the key derivation: they may differ in the master seed and in the PRF
part of the label of the key derivation. Every honest computation has the same run on their honest
views (`Secrets.SameRun`):

* the master seed enters only as the suffix of the derivations `P ‖ ADRS ‖ S`, which the honest
  view answers from the labels of their seed-free roles (`SeededReg.view_keygenHashInput`); the
  derivations of secrets have roles other than `keysRole` (`derivationRole_ne_keysRole`);
* the PRF key enters only as the prefix of the randomizer input `prf ‖ P ‖ M'`, which the honest
  view answers from the label of its key-free role (`SeededReg.view_randomizerHashInput`);
* every other Keccak-256 input has a length the verifier uses, so the honest view answers it from
  the base table (`SeededReg.view_domCell_keccak_of_mem_verifyInputLengths`).

So key generation outputs the same public key (`Secrets.Agree.keys_fst_eq`) and the signer the same
reply to every message (`Secrets.Agree.reply_eq`).

## Main definitions

* `Secrets.Agree d e`: the registers `d` and `e` agree off the secret words.
* `Secrets.SameRun d e x y`: the run of `x` on the honest view of `d` is that of `y` on the honest
  view of `e`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.QuantumProof

open Concrete QuantumGame

variable [Params] {B : ℕ}

/-- Two tables that answer alike every query a computation may make give it the same run. -/
theorem simulateQ_tableImpl_eq_of_allQueriesSatisfy {α : Type} {p : OracleComp HashesSpec α}
    {Q : HashesSpec.Domain → Prop} (hp : AllQueriesSatisfy p Q)
    {T U : AnalysisDom B → ShakeOutput} (he : ∀ i, Q i → tableImpl T i = tableImpl U i) :
    simulateQ (tableImpl T) p = simulateQ (tableImpl U) p := by
  induction p using OracleComp.inductionOn with
  | pure => rw [simulateQ_pure, simulateQ_pure]
  | query_bind i k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hp
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, he i hp.1]
    exact congrArg (fun f => tableImpl U i >>= f) (funext fun r => ih r (hp.2 r))

namespace Secrets

/-- Two seeded registers agree off the secret words: the same base table, the same label at every
role other than the key derivation, and the same public parameter in the label of the key
derivation. -/
structure Agree (d e : SeededReg B) : Prop where
  /-- The base tables are equal. -/
  base : d.2.2 = e.2.2
  /-- The labels agree at every role other than the key derivation. -/
  labels : ∀ r, r ≠ keysRole → d.2.1 r = e.2.1 r
  /-- The labels of the key derivation carry the same public parameter. -/
  parameter : keyParameter (d.2.1 keysRole) = keyParameter (e.2.1 keysRole)

/-- The run of `x` on the honest view of `d` is the run of `y` on the honest view of `e`. -/
def SameRun (d e : SeededReg B) {α : Type} (x y : OracleComp HashesSpec α) : Prop :=
  simulateQ (tableImpl d.view) x = simulateQ (tableImpl e.view) y

/-! ## Sequencing -/

namespace SameRun

variable {d e : SeededReg B}

/-- A returned value has the same run on every view. -/
theorem pure {α : Type} (a : α) : SameRun d e (pure a) (pure a) := by
  rw [SameRun, simulateQ_pure, simulateQ_pure]

/-- Computations with the same runs, followed by continuations with the same runs at every value,
have the same runs. -/
theorem bind {α β : Type} {x y : OracleComp HashesSpec α}
    {k l : α → OracleComp HashesSpec β} (h : SameRun d e x y)
    (hk : ∀ a, SameRun d e (k a) (l a)) : SameRun d e (x >>= k) (y >>= l) := by
  unfold SameRun at *
  rw [simulateQ_bind, simulateQ_bind, h]
  exact congrArg (fun f => simulateQ (tableImpl e.view) y >>= f) (funext hk)

/-- Sequences of computations with the same runs have the same runs. -/
theorem sequenceFin {α : Type} {n : ℕ} {x y : Fin n → OracleComp HashesSpec α}
    (h : ∀ i, SameRun d e (x i) (y i)) :
    SameRun d e (Concrete.sequenceFin x) (Concrete.sequenceFin y) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
    rw [Concrete.sequenceFin, Concrete.sequenceFin]
    exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _

/-- Dependent sequences of optional computations with the same runs have the same runs. -/
theorem sequenceDep : ∀ {n : ℕ} {α : Fin n → Type}
    {x y : (i : Fin n) → OracleComp HashesSpec (Option (α i))},
    (∀ i, SameRun d e (x i) (y i)) →
      SameRun d e (Concrete.sequenceDep x) (Concrete.sequenceDep y)
  | 0, _, _, _, _ => .pure _
  | n + 1, α, x, y, h => by
    rw [Concrete.sequenceDep, Concrete.sequenceDep]
    refine (h 0).bind fun head => ?_
    cases head with
    | none => exact .pure _
    | some head =>
      refine (sequenceDep (α := fun i => α i.succ) (x := fun i => x i.succ)
        (y := fun i => y i.succ) fun i => h i.succ).bind fun tail => ?_
      cases tail <;> exact .pure _

end SameRun

/-! ## The queries that read no secret word -/

/-- The queries that read no secret word: Keccak-256 inputs of the lengths the verifier uses. -/
def PublicQuery : HashesSpec.Domain → Prop :=
  Sum.elim (fun x => x.length ∈ verifyInputLengths) fun _ => False

/-- The Keccak-256 inputs of the lengths the verifier uses are public queries. -/
theorem keccakAdmits_publicQuery : KeccakAdmits HashesSpec PublicQuery verifyInputLengths :=
  keccakAdmits_hashes fun _ h => h

/-! ## Honest computations on registers that agree off the secret words -/

namespace Agree

variable {d e : SeededReg B} (h : Agree d e)
include h

/-- A computation making only public queries has the same run on both honest views. -/
theorem sameRun_of_allQueriesSatisfy {α : Type} {x : OracleComp HashesSpec α}
    (hx : AllQueriesSatisfy x PublicQuery) : SameRun d e x x := by
  refine simulateQ_tableImpl_eq_of_allQueriesSatisfy hx fun i hi => ?_
  rcases i with b | b
  · apply congrArg lowAnswer
    rw [d.view_domCell_keccak_of_mem_verifyInputLengths hi,
      e.view_domCell_keccak_of_mem_verifyInputLengths hi, h.base]
  · exact hi.elim

/-- A derivation other than the key derivation reads the same label from both registers. -/
theorem sameRun_deriveSecrets (read : ShakeRead) (parameter : PublicParameter)
    {domain : KeygenDomain} (hdomain : domain ≠ .keys) :
    SameRun d e (deriveSecrets read parameter domain d.1)
      (deriveSecrets read parameter domain e.1) := by
  have eval (z : SeededReg B) : simulateQ (tableImpl z.view)
      (deriveSecrets read parameter domain z.1 : OracleComp HashesSpec ShakeOutput) =
        pure (shakePrefix read (z.2.1 (derivationRole parameter domain))) := by
    change simulateQ (tableImpl z.view) (shakePrefix read <$>
      (liftM (HashesSpec.query (.inr (keygenHashInput parameter domain z.1))) :
        OracleComp HashesSpec ShakeOutput)) = _
    rw [simulateQ_map, simulateQ_spec_query]
    change shakePrefix read (z.view (domCell B .shake (keygenHashInput parameter domain z.1))) = _
    rw [z.view_keygenHashInput]
    rfl
  rw [SameRun, eval, eval, h.labels _ (derivationRole_ne_keysRole parameter hdomain)]

/-- The chain starts of a one-time key are the same. -/
theorem sameRun_otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) :
    SameRun d e (Seeded.otsSecrets parameter lay tree leaf d.1)
      (Seeded.otsSecrets parameter lay tree leaf e.1) := by
  unfold Seeded.otsSecrets
  exact (h.sameRun_deriveSecrets _ _ (domain := .ots lay tree leaf) (by simp)).bind
    fun _ => .pure _

/-- The surrogate siblings of a layer are the same. -/
theorem sameRun_surrogates (parameter : PublicParameter) (lay : Layer) :
    SameRun d e (Seeded.surrogates parameter d.1 lay) (Seeded.surrogates parameter e.1 lay) := by
  unfold Seeded.surrogates
  split
  · exact (h.sameRun_deriveSecrets _ _ (domain := .surrogates) (by simp)).bind fun _ => .pure _
  · exact .pure _

/-- The secret leaves of a FORS tree are the same. -/
theorem sameRun_forsSecrets (parameter : PublicParameter) (index : Index) (κ : FTree) :
    SameRun d e (Seeded.forsSecrets parameter index κ d.1)
      (Seeded.forsSecrets parameter index κ e.1) := by
  unfold Seeded.forsSecrets
  exact (h.sameRun_deriveSecrets _ _ (domain := .fors index κ) (by simp)).bind fun _ => .pure _

/-- The one-time public keys are the same. -/
theorem sameRun_oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) :
    SameRun d e (Seeded.oneTimePublicKey parameter lay tree leaf d.1)
      (Seeded.oneTimePublicKey parameter lay tree leaf e.1) := by
  unfold Seeded.oneTimePublicKey
  exact (h.sameRun_otsSecrets _ _ _ _).bind fun _ => .sequenceFin fun _ =>
    h.sameRun_of_allQueriesSatisfy (keccakAdmits_publicQuery.chainWalk
      tweakLengths_subset_verifyInputLengths _ _ _ _ _ _ _ _)

/-- The nodes of a hypertree layer are the same. -/
theorem sameRun_treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (k j : ℕ) :
    SameRun d e (Seeded.treeNode parameter lay tree d.1 k j)
      (Seeded.treeNode parameter lay tree e.1 k j) := by
  induction k generalizing j with
  | zero =>
    rw [Seeded.treeNode, Seeded.treeNode]
    exact (h.sameRun_oneTimePublicKey _ _ _ _).bind fun _ =>
      h.sameRun_of_allQueriesSatisfy (keccakAdmits_publicQuery.leafHash
        tweakLengths_subset_verifyInputLengths _ _ _ _ _)
  | succ k ih =>
    rw [Seeded.treeNode, Seeded.treeNode]
    exact (ih _).bind fun _ => (ih _).bind fun _ =>
      h.sameRun_of_allQueriesSatisfy (keccakAdmits_publicQuery.tweakableHash_node
        tweakLengths_subset_verifyInputLengths _ _ _ _)

/-- The node lists of a hypertree layer are the same. -/
theorem sameRun_treeNodes (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (k j : ℕ) :
    SameRun d e (Seeded.treeNodes parameter lay tree d.1 k j)
      (Seeded.treeNodes parameter lay tree e.1 k j) := by
  induction k generalizing j with
  | zero =>
    rw [Seeded.treeNodes, Seeded.treeNodes]
    exact (h.sameRun_oneTimePublicKey _ _ _ _).bind fun _ =>
      (h.sameRun_of_allQueriesSatisfy (keccakAdmits_publicQuery.leafHash
        tweakLengths_subset_verifyInputLengths _ _ _ _ _)).bind fun _ => .pure _
  | succ k ih =>
    rw [Seeded.treeNodes, Seeded.treeNodes]
    exact (ih _).bind fun _ => (ih _).bind fun _ =>
      (h.sameRun_of_allQueriesSatisfy (keccakAdmits_publicQuery.tweakableHash_node
        tweakLengths_subset_verifyInputLengths _ _ _ _)).bind fun _ => .pure _

/-- The roots of a hypertree layer are the same. -/
theorem sameRun_treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) :
    SameRun d e (Seeded.treeRoot parameter lay tree d.1)
      (Seeded.treeRoot parameter lay tree e.1) := by
  unfold Seeded.treeRoot
  exact (h.sameRun_surrogates _ _).bind fun _ => (h.sameRun_treeNode _ _ _ _ _).bind fun _ =>
    h.sameRun_of_allQueriesSatisfy (keccakAdmits_publicQuery.spineNode
      tweakLengths_subset_verifyInputLengths _ _ _ _ _ _)

/-- The authentication paths of a hypertree layer are the same. -/
theorem sameRun_treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) :
    SameRun d e (Seeded.treePath parameter lay tree d.1 leaf)
      (Seeded.treePath parameter lay tree e.1 leaf) := by
  unfold Seeded.treePath
  refine (h.sameRun_surrogates _ _).bind fun _ => .sequenceFin fun level => ?_
  split
  · exact h.sameRun_treeNode _ _ _ _ _
  · exact .pure _

/-- The FORS public keys are the same. -/
theorem sameRun_forsKey (parameter : PublicParameter) (index : Index) :
    SameRun d e (Seeded.forsKey parameter index d.1) (Seeded.forsKey parameter index e.1) := by
  unfold Seeded.forsKey Seeded.forsRoot
  exact (SameRun.sequenceFin fun _ => (h.sameRun_forsSecrets _ _ _).bind fun _ =>
    h.sameRun_of_allQueriesSatisfy (keccakAdmits_publicQuery.forsNode
      tweakLengths_subset_verifyInputLengths _ _ _ _ _ _)).bind fun _ =>
    h.sameRun_of_allQueriesSatisfy (keccakAdmits_publicQuery.forsRootsHash
      tweakLengths_subset_verifyInputLengths _ _ _)

/-- The FORS openings are the same. -/
theorem sameRun_forsOpen (parameter : PublicParameter) (index : Index) (v : FTree → FLeaf) :
    SameRun d e (Seeded.forsOpen parameter index v d.1)
      (Seeded.forsOpen parameter index v e.1) := by
  unfold Seeded.forsOpen Seeded.treeOpen
  exact .sequenceFin fun _ => (h.sameRun_forsSecrets _ _ _).bind fun _ =>
    (SameRun.sequenceFin fun _ => h.sameRun_of_allQueriesSatisfy
      (keccakAdmits_publicQuery.forsNode tweakLengths_subset_verifyInputLengths _ _ _ _ _ _)).bind
      fun _ => .pure _

/-- The encoding searches of a one-time signature are the same. -/
theorem sameRun_otsSignFrom (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (m : HashInput) (hm : m.length = hashBytes) (n c : ℕ) :
    SameRun d e (Seeded.otsSignFrom parameter lay tree leaf d.1 m n c)
      (Seeded.otsSignFrom parameter lay tree leaf e.1 m n c) := by
  induction n generalizing c with
  | zero => exact .pure _
  | succ n ih =>
    rw [Seeded.otsSignFrom, Seeded.otsSignFrom]
    refine (h.sameRun_of_allQueriesSatisfy (keccakAdmits_publicQuery.encode
      tweakLengths_subset_verifyInputLengths _ _ _ _ _ hm _)).bind fun found => ?_
    cases found with
    | none => exact ih _
    | some _ =>
      exact (h.sameRun_otsSecrets _ _ _ _).bind fun _ => (SameRun.sequenceFin fun _ =>
        h.sameRun_of_allQueriesSatisfy (keccakAdmits_publicQuery.chainWalk
          tweakLengths_subset_verifyInputLengths _ _ _ _ _ _ _ _)).bind fun _ => .pure _

/-- Key generation outputs the same public key and the same secret-key fields other than the seed
and the PRF key: the public parameter, the root, the kept subtree and the surrogate siblings. -/
theorem keys_public_eq :
    (d.keys.1, d.keys.2.parameter, d.keys.2.root, d.keys.2.kept, d.keys.2.surrogates) =
      (e.keys.1, e.keys.2.parameter, e.keys.2.root, e.keys.2.kept, e.keys.2.surrogates) := by
  let project := fun k : PublicKey × Seeded.SecretKey =>
    (k.1, k.2.parameter, k.2.root, k.2.kept, k.2.surrogates)
  suffices SameRun d e (Seeded.keygenFromSeed d.1 >>= fun k => pure (project k))
      (Seeded.keygenFromSeed e.1 >>= fun k => pure (project k)) by
    rw [SameRun, simulateQ_bind, simulateQ_bind] at this
    simp only [simulateQ_pure, bind_pure_comp] at this
    exact this
  simp only [Seeded.keygenFromSeed, bind_assoc, pure_bind, project]
  rw [SameRun, simulateQ_bind, simulateQ_bind, simulateQ_tableImpl_deriveKeys,
    simulateQ_tableImpl_deriveKeys, pure_bind, pure_bind, d.view_keygenHashInput,
    e.view_keygenHashInput, derivationRole_keys, keyParameter_shakePrefix,
    keyParameter_shakePrefix, h.parameter]
  exact (h.sameRun_surrogates _ _).bind fun _ => (h.sameRun_treeNodes _ _ _ _ _).bind fun _ =>
    (h.sameRun_of_allQueriesSatisfy (keccakAdmits_publicQuery.spineNode
      tweakLengths_subset_verifyInputLengths _ _ _ _ _ _)).bind fun _ => .pure _

/-- Key generation outputs the same public key. -/
theorem keys_fst_eq : d.keys.1 = e.keys.1 := by
  have he := congrArg Prod.fst h.keys_public_eq
  exact he

/-- The digest searches of the signer are the same. -/
theorem sameRun_signDigestLoop (m : Message) (n : ℕ) (r : Randomness) :
    SameRun d e (Seeded.signDigestLoop d.keys.2 m n r)
      (Seeded.signDigestLoop e.keys.2 m n r) := by
  have hp := congrArg (fun v => v.2.1) h.keys_public_eq
  have hr := congrArg (fun v => v.2.2.1) h.keys_public_eq
  dsimp only at hp hr
  induction n generalizing r with
  | zero => exact .pure _
  | succ n ih =>
    have he : (Seeded.signAttempt d.keys.2 m r : OracleComp HashesSpec (Option Index)) =
        Seeded.signAttempt e.keys.2 m r := by
      rw [Seeded.signAttempt, Seeded.signAttempt, hp, hr]
    rw [Seeded.signDigestLoop, Seeded.signDigestLoop, he]
    refine (h.sameRun_of_allQueriesSatisfy (keccakAdmits_publicQuery.signAttempt
      (Finset.mem_insert_self _ _) _ _ _)).bind fun found => ?_
    cases found
    · exact ih _
    · exact .pure _

/-- The layer signatures of the signer are the same. -/
theorem sameRun_signLayer (index : Index) (lay : Layer) :
    SameRun d e (Seeded.signLayer d.keys.2 index lay) (Seeded.signLayer e.keys.2 index lay) := by
  have hp := congrArg (fun v => v.2.1) h.keys_public_eq
  have hk := congrArg (fun v => v.2.2.2.1) h.keys_public_eq
  have hs := congrArg (fun v => v.2.2.2.2) h.keys_public_eq
  dsimp only at hp hk hs
  let p := e.keys.2.parameter
  let tree := treeIndexAt index lay
  let leaf := leafIndexAt index lay
  have paths : SameRun d e (Seeded.layerPath d.keys.2 lay tree leaf)
      (Seeded.layerPath e.keys.2 lay tree leaf) := by
    unfold Seeded.layerPath
    rw [hp, hk, hs, d.keys_snd_seed, e.keys_snd_seed]
    split
    · exact .pure _
    · exact h.sameRun_treePath _ _ _ _
  let tail (z : SeededReg B) (v : Digest) :
      OracleComp HashesSpec (Option (LayerSignature lay)) := do
    let some (counter, values) ← Seeded.otsSign p lay tree leaf z.1 (rootPayload v) |
      return none
    let path ← Seeded.layerPath z.keys.2 lay tree leaf
    return some ⟨counter, values, path⟩
  have ht (v : Digest) : SameRun d e (tail d v) (tail e v) := by
    unfold tail Seeded.otsSign
    refine (h.sameRun_otsSignFrom _ _ _ _ _ (Cost.rootPayload_length v) _ _).bind
      fun found => ?_
    rcases found with _ | ⟨_, _⟩
    · exact .pure _
    · exact paths.bind fun _ => .pure _
  unfold Seeded.signLayer Seeded.layerMessage Seeded.keyMessage
  rw [hp, d.keys_snd_seed, e.keys_snd_seed]
  split
  · simp only [bind_assoc, pure_bind]
    exact (h.sameRun_treeRoot _ _ _).bind ht
  · simp only [bind_assoc, pure_bind]
    exact (h.sameRun_forsKey _ _).bind ht

/-- The randomizers of the signer are the same: each register reads it from the label of the
randomizer's role under the common public parameter. -/
theorem sameRun_deriveRandomizer (m : Message) :
    SameRun d e (deriveRandomizer d.keys.2.prf d.keys.2.parameter m)
      (deriveRandomizer e.keys.2.prf e.keys.2.parameter m) := by
  have eval (z : SeededReg B) : simulateQ (tableImpl z.view)
      (deriveRandomizer z.keys.2.prf z.keys.2.parameter m : OracleComp HashesSpec Randomness) =
        pure (truncateHashBE (lowAnswer (z.2.1 (randomizerRole z.keys.1.parameter m)))) := by
    unfold deriveRandomizer
    rw [z.keys_snd_prf, z.keys_snd_parameter, ← z.keys_fst_parameter, simulateQ_bind]
    change (pure (truncateHashBE (lowAnswer (z.view (domCell B .keccak
      (randomizerHashInput (keyPrf (z.2.1 keysRole)) z.keys.1.parameter m))))) : Id Randomness) = _
    rw [z.view_randomizerHashInput]
  rw [SameRun, eval, eval, h.keys_fst_eq, h.labels _ (randomizerRole_ne_keysRole _ _)]

/-- **The signer's replies agree.** The signer's reply to each message is the same, including both
kinds of failure. -/
theorem reply_eq (m : Message) : d.reply m = e.reply m := by
  have hp := congrArg (fun v => v.2.1) h.keys_public_eq
  have hr := congrArg (fun v => v.2.2.1) h.keys_public_eq
  dsimp only at hp hr
  change SameRun d e (Seeded.sign d.keys.2 m) (Seeded.sign e.keys.2 m)
  unfold Seeded.sign
  refine (h.sameRun_deriveRandomizer m).bind fun base => ?_
  refine (h.sameRun_signDigestLoop _ _ _).bind fun found => ?_
  rcases found with _ | ⟨r, _⟩
  · exact .pure _
  · dsimp only
    rw [hp, hr, d.keys_snd_seed, e.keys_snd_seed]
    refine (h.sameRun_of_allQueriesSatisfy (keccakAdmits_publicQuery.messageDigest
      (Finset.mem_insert_self _ _) _ _ _ _)).bind fun digest => ?_
    refine (h.sameRun_forsOpen _ _ _).bind fun opening => ?_
    refine (SameRun.sequenceDep (h.sameRun_signLayer _)).bind fun layers => ?_
    cases layers <;> exact .pure _

end Agree

end Secrets

end leanSphincs.QuantumProof
