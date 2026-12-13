/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Own.Verify
public import Proof.Scheme.Domains
public import Proof.Scheme.VerificationCost
public import Proof.Quantum.Game

/-!
# Scheme facts for the QROM proof

Classical facts about the scheme's hash calls that the quantum hops use.

* **Verifier count.** A verification makes at most `Security.verifierHashCalls` Keccak-256 calls on
  every path (`verify_isTotalQueryBound`), 812 at the two keys (`verify_isQueryBound`, under
  `KeyShape`).
* **Verifier input lengths.** Every Keccak-256 input of the verifier has one of the lengths
  `verifyInputLengths`: 58 (chain step, FORS leaf), 62 (encoding), 76 (node), 132 (digest),
  `40 + 18 k` (`T_k`) and 688 (one-time leaf) (`verify_input_lengths`, `verify_input_length`). None
  is 72, the length of a SHAKE256 derivation, or 128, the length of a randomizer input.
* **Honest inputs.** Every SHAKE256 input of key generation and of signing is a derivation from the
  seed: 72 bytes ending in the seed's 32 bytes (`honest_shake_inputs`). Every 128-byte Keccak-256
  input of signing is the randomizer input, which begins with `SK.prf` (`honest_prf_inputs`).
* **Keys.** Key generation keeps the seed in the secret key and reads `SK.prf` and the public
  parameter from one output of the key derivation (`keys_of_mem_support_keygenFromSeed`).
* **Secret incidence.** A coherent port carries at most one seed and at most one `SK.prf`
  (`secret_incidence`), and never both (`disjoint_shakeSecretInputs_keccakPrfInputs`).
* **Counts.** One digest call (`digestCalls_eq_one`) and `2^r` kept instances (`card_kept`).

The input facts are proved once, for any oracle world with Keccak-256 (and SHAKE256) query
capability: `KeccakAdmits` and `ShakeAdmits` say that the primitive calls satisfy a query predicate,
and the scheme's algorithms then satisfy it on every path.
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.QuantumProof

variable [Params]

open Concrete

/-! ## The shape of the two keys -/

/-- The shape that both keys of `Statements/Security.lean` share: 28 index bits in 3 layers and 16
FORS trees of height 10. It fixes the verifier's hash-call count at 812. -/
structure KeyShape : Prop where
  /-- The hypertree has 28 index bits. -/
  totalHeight_eq : totalHeight = 28
  /-- The hypertree has 3 layers. -/
  numLayers_eq : numLayers = 3
  /-- FORS has 16 trees. -/
  forsTrees_eq : forsTrees = 16
  /-- Every FORS tree has height 10. -/
  forsHeight_eq : forsHeight = 10

omit [Params] in
/-- The standard users' key has the shape `KeyShape`. -/
theorem KeyShape.standard : @KeyShape standardUsersKey :=
  @KeyShape.mk standardUsersKey rfl rfl rfl rfl

omit [Params] in
/-- The automated users' key has the shape `KeyShape`. -/
theorem KeyShape.automated : @KeyShape automatedUsersKey :=
  @KeyShape.mk automatedUsersKey rfl rfl rfl rfl

/-! ## The verifier's hash-call count -/

/-- A verification makes at most `Security.verifierHashCalls` Keccak-256 calls on every path,
whatever the oracle answers, rejected signatures included. -/
theorem verify_isTotalQueryBound (pk : PublicKey) (m : Message) (σ : Signature) :
    IsTotalQueryBound (Concrete.verify pk m σ : OracleComp HashSpec Bool)
      Security.verifierHashCalls :=
  Security.verify_hashBound pk m σ

/-- At the two keys a verification makes at most 812 Keccak-256 calls on every path:
`1 + 16 · 11 + 1 + 3 · (1 + 200 + 1) + 28`. -/
theorem verify_isQueryBound (shape : KeyShape) (pk : PublicKey) (m : Message) (σ : Signature) :
    IsTotalQueryBound (Concrete.verify pk m σ : OracleComp HashSpec Bool) 812 := by
  have h := verify_isTotalQueryBound pk m σ
  rwa [Security.verifierHashCalls_h28 shape.totalHeight_eq shape.numLayers_eq shape.forsTrees_eq
    shape.forsHeight_eq] at h

/-! ## Input lengths -/

/-- The byte lengths of the scheme's tweakable inputs `P ‖ ADRS ‖ payload`
(`18 + 22 + payload`): 58 for a chain step or a FORS leaf, 62 for an encoding, 76 for a tree or
FORS node, `40 + 18 k` for `T_k` and 688 for a one-time leaf. -/
def tweakLengths : Finset ℕ := {58, 62, 76, 40 + 18 * forsTrees, 688}

/-- The byte lengths of the verifier's Keccak-256 inputs: the tweakable lengths and the digest's
132. -/
def verifyInputLengths : Finset ℕ := insert 132 tweakLengths

/-- Every tweakable length is a length of a verifier input. -/
theorem tweakLengths_subset_verifyInputLengths : tweakLengths ⊆ verifyInputLengths :=
  Finset.subset_insert _ _

/-- No input of the verifier has the length of a SHAKE256 derivation (72) or of a randomizer input
(128). -/
theorem seed_prf_lengths_notMem_verifyInputLengths :
    72 ∉ verifyInputLengths ∧ 128 ∉ verifyInputLengths := by
  simp only [verifyInputLengths, tweakLengths, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- At the two keys the verifier's input lengths are 58, 62, 76, 132, 328 and 688. -/
theorem verifyInputLengths_eq (hk : forsTrees = 16) :
    verifyInputLengths = ({58, 62, 76, 132, 328, 688} : Finset ℕ) := by
  rw [verifyInputLengths, tweakLengths, hk]
  decide

/-! ## Calls whose inputs satisfy a predicate

`KeccakAdmits spec Q L`: every Keccak-256 call on an input whose length lies in `L` asks only
queries satisfying `Q`. `ShakeAdmits spec Q seed`: every SHAKE256 derivation from `seed` does. The
algorithms of the scheme then ask only queries satisfying `Q`, as soon as `L` holds the lengths of
their inputs. -/

/-- Every Keccak-256 call of `OracleComp spec` on an input whose byte length lies in `L` asks only
queries satisfying `Q`. -/
def KeccakAdmits {ι : Type} (spec : OracleSpec ι) [HasQuery HashSpec (OracleComp spec)]
    (Q : ι → Prop) (L : Finset ℕ) : Prop :=
  ∀ x : HashInput, x.length ∈ L →
    AllQueriesSatisfy (oracleHash x : OracleComp spec HashOutput) Q

/-- Every SHAKE256 derivation from `seed` in `OracleComp spec`, whatever it is read to and whatever
its parameter and domain, asks only queries satisfying `Q`. -/
def ShakeAdmits {ι : Type} (spec : OracleSpec ι) [HasQuery ShakeCallSpec (OracleComp spec)]
    (Q : ι → Prop) (seed : MasterSeed) : Prop :=
  ∀ (read : ShakeRead) (parameter : PublicParameter) (domain : KeygenDomain),
    AllQueriesSatisfy (deriveSecrets read parameter domain seed : OracleComp spec ShakeOutput) Q

section Generic

variable {ι : Type} {spec : OracleSpec ι} {Q : ι → Prop}

omit [Params] in
/-- Running computations in index order asks only the queries that the computations ask. -/
theorem allQueriesSatisfy_sequenceFin {α : Type} {n : ℕ}
    (computation : Fin n → OracleComp spec α) (h : ∀ i, AllQueriesSatisfy (computation i) Q) :
    AllQueriesSatisfy (sequenceFin computation) Q := by
  induction n with
  | zero => exact allQueriesSatisfy_pure _ _
  | succ n ih =>
      rw [sequenceFin]
      exact allQueriesSatisfy_bind (h 0) fun _ =>
        allQueriesSatisfy_bind (ih _ fun i => h i.succ) fun _ => allQueriesSatisfy_pure _ _

omit [Params] in
/-- Running computations in index order up to the first failure asks only the queries that the
computations ask. -/
theorem allQueriesSatisfy_sequenceDep : ∀ {n : ℕ} {α : Fin n → Type}
    (computation : (i : Fin n) → OracleComp spec (Option (α i))),
    (∀ i, AllQueriesSatisfy (computation i) Q) → AllQueriesSatisfy (sequenceDep computation) Q
  | 0, _, _, _ => allQueriesSatisfy_pure _ _
  | n + 1, α, computation, h => by
      rw [sequenceDep]
      refine allQueriesSatisfy_bind (h 0) fun head => ?_
      cases head with
      | none => exact allQueriesSatisfy_pure _ _
      | some head =>
          refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceDep (α := fun i => α i.succ)
            (fun i => computation i.succ) fun i => h i.succ) fun tail => ?_
          cases tail <;> exact allQueriesSatisfy_pure _ _

end Generic

namespace KeccakAdmits

variable {ι : Type} {spec : OracleSpec ι} [HasQuery HashSpec (OracleComp spec)] {Q : ι → Prop}
  {L : Finset ℕ}

/-- A tweakable call on a payload of `ℓ` bytes, an input of `40 + ℓ` bytes. -/
theorem tweakableHash (hK : KeccakAdmits spec Q L) (parameter : PublicParameter)
    (domain : HashDomain) (payload : HashInput) (h : 40 + payload.length ∈ L) :
    AllQueriesSatisfy (Concrete.tweakableHash parameter domain payload :
      OracleComp spec Digest) Q := by
  unfold Concrete.tweakableHash
  refine allQueriesSatisfy_bind (hK _ ?_) fun _ => allQueriesSatisfy_pure _ _
  rw [Security.tweakableHashInput_length', hashBytes_eq]
  exact h

section Tweak

variable (hK : KeccakAdmits spec Q L) (hL : tweakLengths ⊆ L)
include hK hL

/-- A tweakable call on an 18-byte payload: a chain step or a FORS leaf. -/
theorem tweakableHash_digest (parameter : PublicParameter) (domain : HashDomain) (value : Digest) :
    AllQueriesSatisfy (Concrete.tweakableHash parameter domain (bytesLE hashBytes value) :
      OracleComp spec Digest) Q :=
  hK.tweakableHash _ _ _ (hL (by simp [tweakLengths, bytesLE, hashBytes_eq]))

/-- A tweakable call on two children: a tree or FORS node. -/
theorem tweakableHash_node (parameter : PublicParameter) (domain : HashDomain)
    (left right : Digest) :
    AllQueriesSatisfy (Concrete.tweakableHash parameter domain (nodePayload left right) :
      OracleComp spec Digest) Q :=
  hK.tweakableHash _ _ _ (hL (by simp [tweakLengths, nodePayload, bytesLE, hashBytes_eq]))

/-- A walk along a WOTS+C chain: chain steps only. -/
theorem chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start : ℕ) : ∀ steps value,
    AllQueriesSatisfy (Concrete.chainWalk parameter lay tree leaf chainIdx start steps value :
      OracleComp spec Digest) Q
  | 0, _ => allQueriesSatisfy_pure _ _
  | steps + 1, value => by
      rw [Concrete.chainWalk]
      refine allQueriesSatisfy_bind
        (KeccakAdmits.chainWalk parameter lay tree leaf chainIdx start steps value)
        fun previous => ?_
      split
      · exact hK.tweakableHash_digest hL _ _ _
      · exact allQueriesSatisfy_pure _ _

/-- The hash of a WOTS+C public key: one 688-byte input. -/
theorem leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (endpoints : ChainIndex → Digest) :
    AllQueriesSatisfy (Concrete.leafHash parameter lay tree leaf endpoints :
      OracleComp spec Digest) Q :=
  hK.tweakableHash _ _ _ (hL (by
    rw [leafPayload, digest_vector_length, numChains_eq, hashBytes_eq]
    simp [tweakLengths]))

/-- The WOTS+C encoding of an 18-byte message under a counter: one 62-byte input. -/
theorem encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (hmessage : message.length = hashBytes) (counter : Counter) :
    AllQueriesSatisfy (Concrete.encode parameter lay tree leaf message counter :
      OracleComp spec (Option Encoding)) Q := by
  unfold Concrete.encode
  refine allQueriesSatisfy_bind (hK _ (hL ?_)) fun _ => allQueriesSatisfy_pure _ _
  simp [tweakLengths, Security.tweakableHashInput_length', bytesBE, bytesLE, hmessage,
    hashBytes_eq]

/-- The verifier's recovery of a WOTS+C public key from an 18-byte message. -/
theorem otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (hmessage : message.length = hashBytes) (counter : Counter)
    (values : ChainIndex → Digest) :
    AllQueriesSatisfy (Concrete.otsLeaf parameter lay tree leaf message counter values :
      OracleComp spec (Option Digest)) Q := by
  unfold Concrete.otsLeaf
  refine allQueriesSatisfy_bind (hK.encode hL _ _ _ _ _ hmessage _) fun encoding => ?_
  cases encoding with
  | none => exact allQueriesSatisfy_pure _ _
  | some encoding =>
      refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun chainIdx =>
        hK.chainWalk hL _ _ _ _ _ _ _ _) fun endpoints => ?_
      exact allQueriesSatisfy_bind (hK.leafHash hL _ _ _ _ _) fun _ => allQueriesSatisfy_pure _ _

/-- A Merkle fold of a layer's tree: node calls only. -/
theorem treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (path : ℕ → Digest) : ∀ levels value,
    AllQueriesSatisfy (Concrete.treeFold parameter lay tree leaf path levels value :
      OracleComp spec Digest) Q
  | 0, _ => allQueriesSatisfy_pure _ _
  | levels + 1, value => by
      rw [Concrete.treeFold]
      refine allQueriesSatisfy_bind (KeccakAdmits.treeFold parameter lay tree leaf path levels
        value) fun current => ?_
      split <;> exact hK.tweakableHash_node hL _ _ _ _

/-- A Merkle fold of a FORS tree: node calls only. -/
theorem forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) : ∀ levels value,
    AllQueriesSatisfy (Concrete.forsFold parameter index κ leaf path levels value :
      OracleComp spec Digest) Q
  | 0, _ => allQueriesSatisfy_pure _ _
  | levels + 1, value => by
      rw [Concrete.forsFold]
      refine allQueriesSatisfy_bind (KeccakAdmits.forsFold parameter index κ leaf path levels
        value) fun current => ?_
      split
      · split <;> exact hK.tweakableHash_node hL _ _ _ _
      · exact allQueriesSatisfy_pure _ _

/-- `T_k`, the hash of the `k` FORS roots: one `40 + 18 k`-byte input. -/
theorem forsRootsHash (parameter : PublicParameter) (index : Index) (roots : FTree → Digest) :
    AllQueriesSatisfy (Concrete.forsRootsHash parameter index roots : OracleComp spec ForsKey) Q :=
  hK.tweakableHash _ _ _ (hL (by
    simp [tweakLengths, Cost.rootsPayload_length, hashBytes_eq]))

/-- The verifier's recovery of a FORS key from an opening. -/
theorem forsRecover (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (opening : FTree → TreeOpening) :
    AllQueriesSatisfy (Concrete.forsRecover parameter index leaves opening :
      OracleComp spec ForsKey) Q := by
  unfold Concrete.forsRecover Concrete.treeRecover Concrete.forsLeafHash
  exact allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun κ =>
    allQueriesSatisfy_bind (hK.tweakableHash_digest hL _ _ _) fun _ =>
      hK.forsFold hL _ _ _ _ _ _ _) fun _ => hK.forsRootsHash hL _ _ _

/-- The verifier's walk up the layers from an 18-byte message. -/
theorem verifyLayers (parameter : PublicParameter) (index : Index) (signature : Signature) :
    ∀ (n : ℕ) (message : HashInput), message.length = hashBytes →
    AllQueriesSatisfy (Concrete.verifyLayers parameter index signature n message :
      OracleComp spec (Option Digest)) Q
  | 0, _, _ => allQueriesSatisfy_pure _ _
  | n + 1, message, hmessage => by
      rw [Concrete.verifyLayers]
      split
      · refine allQueriesSatisfy_bind (hK.otsLeaf hL _ _ _ _ _ hmessage _ _) fun value => ?_
        cases value with
        | none => exact allQueriesSatisfy_pure _ _
        | some value =>
            refine allQueriesSatisfy_bind (hK.treeFold hL _ _ _ _ _ _ _) fun root => ?_
            split
            · exact allQueriesSatisfy_pure _ _
            · exact KeccakAdmits.verifyLayers parameter index signature n _
                (Cost.rootPayload_length root)
      · exact allQueriesSatisfy_pure _ _

/-- A node of a FORS tree over given secrets: leaf and node calls only. -/
theorem forsNode (parameter : PublicParameter) (index : Index) (κ : FTree)
    (secrets : FLeaf → Digest) : ∀ level node,
    AllQueriesSatisfy (Seeded.forsNode parameter index κ secrets level node :
      OracleComp spec Digest) Q
  | 0, _ => hK.tweakableHash_digest hL _ _ _
  | level + 1, node => by
      rw [Seeded.forsNode]
      refine allQueriesSatisfy_bind (KeccakAdmits.forsNode parameter index κ secrets level
        (2 * node)) fun left => ?_
      refine allQueriesSatisfy_bind (KeccakAdmits.forsNode parameter index κ secrets level
        (2 * node + 1)) fun right => ?_
      split
      · exact hK.tweakableHash_node hL _ _ _ _
      · exact allQueriesSatisfy_pure _ _

/-- The fold of a kept root with surrogates: node calls only. -/
theorem spineNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (sibling : ℕ → Digest) (keptRoot : Digest) : ∀ steps,
    AllQueriesSatisfy (Seeded.spineNode parameter lay tree sibling keptRoot steps :
      OracleComp spec Digest) Q
  | 0 => allQueriesSatisfy_pure _ _
  | steps + 1 => by
      rw [Seeded.spineNode]
      exact allQueriesSatisfy_bind (KeccakAdmits.spineNode parameter lay tree sibling keptRoot
        steps) fun _ => hK.tweakableHash_node hL _ _ _ _

end Tweak

/-- The message digest: one 132-byte input per digest call. -/
theorem messageDigest (hK : KeccakAdmits spec Q L) (h132 : 132 ∈ L) (parameter : PublicParameter)
    (root : Digest) (message : Message) (randomness : Randomness) :
    AllQueriesSatisfy (Concrete.messageDigest parameter root message randomness :
      OracleComp spec MessageDigest) Q := by
  unfold Concrete.messageDigest Concrete.messageDigestCall
  refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun _ => hK _ ?_) fun _ =>
    allQueriesSatisfy_pure _ _
  rw [Security.messageDigestInput_length', hashBytes_eq]
  exact h132

end KeccakAdmits

/-! ## Key generation and signing -/

namespace ShakeAdmits

variable {ι : Type} {spec : OracleSpec ι} [HasQuery ShakeCallSpec (OracleComp spec)]
  {Q : ι → Prop} {seed : MasterSeed} (hS : ShakeAdmits spec Q seed)
include hS

/-- The chain starts of a WOTS+C key: one derivation from the seed. -/
theorem otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) :
    AllQueriesSatisfy (Seeded.otsSecrets parameter lay tree leaf seed :
      OracleComp spec (ChainIndex → Digest)) Q := by
  unfold Seeded.otsSecrets
  exact allQueriesSatisfy_bind (hS _ _ _) fun _ => allQueriesSatisfy_pure _ _

/-- The surrogates of a pruned layer: at most one derivation from the seed. -/
theorem surrogates (parameter : PublicParameter) (lay : Layer) :
    AllQueriesSatisfy (Seeded.surrogates parameter seed lay :
      OracleComp spec (ℕ → Digest)) Q := by
  unfold Seeded.surrogates
  split
  · exact allQueriesSatisfy_bind (hS _ _ _) fun _ => allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

/-- The secrets of a FORS tree: one derivation from the seed. -/
theorem forsSecrets (parameter : PublicParameter) (index : Index) (κ : FTree) :
    AllQueriesSatisfy (Seeded.forsSecrets parameter index κ seed :
      OracleComp spec (FLeaf → Digest)) Q := by
  unfold Seeded.forsSecrets
  exact allQueriesSatisfy_bind (hS _ _ _) fun _ => allQueriesSatisfy_pure _ _

end ShakeAdmits

namespace KeccakAdmits

variable {ι : Type} {spec : OracleSpec ι} [HasQuery HashSpec (OracleComp spec)]
  [HasQuery ShakeCallSpec (OracleComp spec)] {Q : ι → Prop} {L : Finset ℕ} {seed : MasterSeed}
  (hK : KeccakAdmits spec Q L)

section Scan

variable (h132 : 132 ∈ L)
include hK h132

omit [HasQuery ShakeCallSpec (OracleComp spec)] in
/-- One attempt of the randomizer scan: one digest call. -/
theorem signAttempt (sk : Seeded.SecretKey) (m : Message) (randomness : Randomness) :
    AllQueriesSatisfy (Seeded.signAttempt sk m randomness :
      OracleComp spec (Option Index)) Q := by
  unfold Seeded.signAttempt Concrete.messageDigestCall
  refine allQueriesSatisfy_bind (hK _ ?_) fun _ => ?_
  · rw [Security.messageDigestInput_length', hashBytes_eq]
    exact h132
  · split <;> exact allQueriesSatisfy_pure _ _

omit [HasQuery ShakeCallSpec (OracleComp spec)] in
/-- The randomizer scan: digest calls only. -/
theorem signDigestLoop (sk : Seeded.SecretKey) (m : Message) : ∀ attempts randomness,
    AllQueriesSatisfy (Seeded.signDigestLoop sk m attempts randomness :
      OracleComp spec (Option (Randomness × Index))) Q
  | 0, _ => allQueriesSatisfy_pure _ _
  | attempts + 1, randomness => by
      rw [Seeded.signDigestLoop]
      refine allQueriesSatisfy_bind (hK.signAttempt h132 sk m randomness) fun found => ?_
      cases found with
      | none => exact KeccakAdmits.signDigestLoop sk m attempts (randomness + 1)
      | some _ => exact allQueriesSatisfy_pure _ _

end Scan

variable (hL : tweakLengths ⊆ L) (hS : ShakeAdmits spec Q seed)
include hK hL hS

/-- A WOTS+C public key computed from the seed. -/
theorem oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) :
    AllQueriesSatisfy (Seeded.oneTimePublicKey parameter lay tree leaf seed :
      OracleComp spec (ChainIndex → Digest)) Q := by
  unfold Seeded.oneTimePublicKey
  exact allQueriesSatisfy_bind (hS.otsSecrets _ _ _ _) fun _ =>
    allQueriesSatisfy_sequenceFin _ fun _ => hK.chainWalk hL _ _ _ _ _ _ _ _

/-- The WOTS+C signer's counter search on an 18-byte message and its chain openings. -/
theorem otsSignFrom (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmessage : message.length = hashBytes) :
    ∀ attempts counter,
    AllQueriesSatisfy (Seeded.otsSignFrom parameter lay tree leaf seed message attempts counter :
      OracleComp spec (Option (Counter × (ChainIndex → Digest)))) Q
  | 0, _ => allQueriesSatisfy_pure _ _
  | attempts + 1, counter => by
      rw [Seeded.otsSignFrom]
      refine allQueriesSatisfy_bind (hK.encode hL _ _ _ _ _ hmessage _) fun encoding => ?_
      cases encoding with
      | none =>
          exact KeccakAdmits.otsSignFrom parameter lay tree leaf message hmessage attempts
            (counter + 1)
      | some encoding =>
          exact allQueriesSatisfy_bind (hS.otsSecrets _ _ _ _) fun _ =>
            allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun _ =>
              hK.chainWalk hL _ _ _ _ _ _ _ _) fun _ => allQueriesSatisfy_pure _ _

/-- A node of a layer's tree computed from the seed. -/
theorem treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) :
    ∀ level nodeIdx,
    AllQueriesSatisfy (Seeded.treeNode parameter lay tree seed level nodeIdx :
      OracleComp spec Digest) Q
  | 0, _ => by
      rw [Seeded.treeNode]
      exact allQueriesSatisfy_bind (hK.oneTimePublicKey hL hS _ _ _ _) fun _ =>
        hK.leafHash hL _ _ _ _ _
  | level + 1, nodeIdx => by
      rw [Seeded.treeNode]
      exact allQueriesSatisfy_bind (KeccakAdmits.treeNode parameter lay tree level _)
        fun _ => allQueriesSatisfy_bind (KeccakAdmits.treeNode parameter lay tree level _)
          fun _ => hK.tweakableHash_node hL _ _ _ _

/-- A node of a layer's tree with every node under it, computed from the seed. -/
theorem treeNodes (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) :
    ∀ level nodeIdx,
    AllQueriesSatisfy (Seeded.treeNodes parameter lay tree seed level nodeIdx :
      OracleComp spec (Digest × (ℕ → ℕ → Digest))) Q
  | 0, _ => by
      rw [Seeded.treeNodes]
      exact allQueriesSatisfy_bind (hK.oneTimePublicKey hL hS _ _ _ _) fun _ =>
        allQueriesSatisfy_bind (hK.leafHash hL _ _ _ _ _) fun _ => allQueriesSatisfy_pure _ _
  | level + 1, nodeIdx => by
      rw [Seeded.treeNodes]
      exact allQueriesSatisfy_bind (KeccakAdmits.treeNodes parameter lay tree level _)
        fun _ => allQueriesSatisfy_bind (KeccakAdmits.treeNodes parameter lay tree level _)
          fun _ => allQueriesSatisfy_bind (hK.tweakableHash_node hL _ _ _ _) fun _ =>
            allQueriesSatisfy_pure _ _

/-- The root of a layer's tree computed from the seed. -/
theorem treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) :
    AllQueriesSatisfy (Seeded.treeRoot parameter lay tree seed : OracleComp spec Digest) Q := by
  unfold Seeded.treeRoot
  exact allQueriesSatisfy_bind (hS.surrogates _ _) fun _ =>
    allQueriesSatisfy_bind (hK.treeNode hL hS _ _ _ _ _) fun _ => hK.spineNode hL _ _ _ _ _ _

/-- The authentication path of a kept leaf computed from the seed. -/
theorem treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) :
    AllQueriesSatisfy (Seeded.treePath parameter lay tree seed leaf :
      OracleComp spec (Fin (layerHeight lay) → Digest)) Q := by
  unfold Seeded.treePath
  refine allQueriesSatisfy_bind (hS.surrogates _ _) fun _ =>
    allQueriesSatisfy_sequenceFin _ fun level => ?_
  split
  · exact hK.treeNode hL hS _ _ _ _ _
  · exact allQueriesSatisfy_pure _ _

/-- The FORS key of an instance computed from the seed. -/
theorem forsKey (parameter : PublicParameter) (index : Index) :
    AllQueriesSatisfy (Seeded.forsKey parameter index seed : OracleComp spec ForsKey) Q := by
  unfold Seeded.forsKey Seeded.forsRoot
  exact allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun _ =>
    allQueriesSatisfy_bind (hS.forsSecrets _ _ _) fun _ => hK.forsNode hL _ _ _ _ _ _)
    fun _ => hK.forsRootsHash hL _ _ _

/-- The FORS openings of an instance computed from the seed. -/
theorem forsOpen (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf) :
    AllQueriesSatisfy (Seeded.forsOpen parameter index leaves seed :
      OracleComp spec (FTree → TreeOpening)) Q := by
  unfold Seeded.forsOpen Seeded.treeOpen
  exact allQueriesSatisfy_sequenceFin _ fun _ =>
    allQueriesSatisfy_bind (hS.forsSecrets _ _ _) fun _ =>
      allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun _ =>
        hK.forsNode hL _ _ _ _ _ _) fun _ => allQueriesSatisfy_pure _ _

/-- Key generation from `seed` asks only queries satisfying `Q`. -/
theorem keygenFromSeed :
    AllQueriesSatisfy (Seeded.keygenFromSeed seed :
      OracleComp spec (PublicKey × Seeded.SecretKey)) Q := by
  unfold Seeded.keygenFromSeed deriveKeys
  exact allQueriesSatisfy_bind (hS _ _ _) fun _ =>
    allQueriesSatisfy_bind (hS.surrogates _ _) fun _ =>
      allQueriesSatisfy_bind (hK.treeNodes hL hS _ _ _ _ _) fun _ =>
        allQueriesSatisfy_bind (hK.spineNode hL _ _ _ _ _ _) fun _ => allQueriesSatisfy_pure _ _

/-- One layer of a signature: the layer's message, its WOTS+C signature and its path. -/
theorem signLayer (sk : Seeded.SecretKey) (hseed : sk.seed = seed) (index : Index)
    (lay : Layer) :
    AllQueriesSatisfy (Seeded.signLayer sk index lay :
      OracleComp spec (Option (LayerSignature lay))) Q := by
  subst hseed
  have tail : ∀ root : Digest, AllQueriesSatisfy (do
      let some (counter, values) ← Seeded.otsSign sk.parameter lay (treeIndexAt index lay)
          (leafIndexAt index lay) sk.seed (rootPayload root) | return none
      let path ← Seeded.layerPath sk lay (treeIndexAt index lay) (leafIndexAt index lay)
      return some ⟨counter, values, path⟩ :
        OracleComp spec (Option (LayerSignature lay))) Q := by
    intro root
    refine allQueriesSatisfy_bind
      (hK.otsSignFrom hL hS _ _ _ _ _ (Cost.rootPayload_length root) _ _) fun signature => ?_
    rcases signature with _ | ⟨counter, values⟩
    · exact allQueriesSatisfy_pure _ _
    · refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
      unfold Seeded.layerPath
      split
      · exact allQueriesSatisfy_pure _ _
      · exact hK.treePath hL hS _ _ _ _
  unfold Seeded.signLayer Seeded.layerMessage Seeded.keyMessage
  split
  · simp only [bind_assoc, pure_bind]
    exact allQueriesSatisfy_bind (hK.treeRoot hL hS _ _ _) tail
  · simp only [bind_assoc, pure_bind]
    exact allQueriesSatisfy_bind (hK.forsKey hL hS _ _) tail

/-- Signing with a key whose seed is `seed` asks only queries satisfying `Q`, as soon as the digest
calls and the randomizer calls of the key do. -/
theorem sign (sk : Seeded.SecretKey) (hseed : sk.seed = seed) (h132 : 132 ∈ L)
    (hR : ∀ m, AllQueriesSatisfy (oracleHash (randomizerHashInput sk.prf sk.parameter m) :
      OracleComp spec HashOutput) Q) (m : Message) :
    AllQueriesSatisfy (Seeded.sign sk m : OracleComp spec (Option Signature)) Q := by
  subst hseed
  unfold Seeded.sign deriveRandomizer
  refine allQueriesSatisfy_bind
    (allQueriesSatisfy_bind (hR m) fun _ => allQueriesSatisfy_pure _ _) fun base => ?_
  refine allQueriesSatisfy_bind (hK.signDigestLoop h132 sk m _ _) fun found => ?_
  rcases found with _ | ⟨randomness, _⟩
  · exact allQueriesSatisfy_pure _ _
  · refine allQueriesSatisfy_bind (hK.messageDigest h132 _ _ _ _) fun digest => ?_
    refine allQueriesSatisfy_bind (hK.forsOpen hL hS _ _ _) fun _ => ?_
    refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceDep _ fun lay =>
      hK.signLayer hL hS sk rfl _ lay) fun layers => ?_
    cases layers <;> exact allQueriesSatisfy_pure _ _

end KeccakAdmits

/-! ## The verifier's inputs -/

/-- In the verifier's world a Keccak-256 call is its own query. -/
theorem keccakAdmits_verifyInputLengths :
    KeccakAdmits HashSpec (fun x : HashInput => x.length ∈ verifyInputLengths)
      verifyInputLengths :=
  fun x hx => (allQueriesSatisfy_query_iff (spec := HashSpec) x _).2 hx

/-- Every Keccak-256 input of a verification has one of the lengths `verifyInputLengths`, on every
path and whatever the oracle answers. -/
theorem verify_input_lengths (pk : PublicKey) (m : Message) (σ : Signature) :
    AllQueriesSatisfy (Concrete.verify pk m σ : OracleComp HashSpec Bool)
      fun x => x.length ∈ verifyInputLengths := by
  have hK := keccakAdmits_verifyInputLengths
  have hL := tweakLengths_subset_verifyInputLengths
  rw [Security.verify_eq_layers]
  refine allQueriesSatisfy_bind (hK.messageDigest (Finset.mem_insert_self _ _) _ _ _ _)
    fun digest => ?_
  refine allQueriesSatisfy_bind (hK.forsRecover hL _ _ _ _) fun key => ?_
  refine allQueriesSatisfy_bind (hK.verifyLayers hL _ _ _ _ _ (Cost.rootPayload_length key))
    fun root => ?_
  cases root <;> exact allQueriesSatisfy_pure _ _

/-- At 16 FORS trees every Keccak-256 input of a verification has 58, 62, 76, 132, 328 or 688
bytes. -/
theorem verify_input_length (hk : forsTrees = 16) (pk : PublicKey) (m : Message) (σ : Signature) :
    AllQueriesSatisfy (Concrete.verify pk m σ : OracleComp HashSpec Bool)
      fun x => x.length ∈ ({58, 62, 76, 132, 328, 688} : Finset ℕ) := by
  rw [← verifyInputLengths_eq hk]
  exact verify_input_lengths pk m σ

/-! ## The honest parties' inputs -/

/-- A SHAKE256 input that carries the seed `S`: 72 bytes whose last 32 are the bytes of `S`, the
input `P ‖ ADRS ‖ S` of a derivation. -/
def IsSeedInput (S : MasterSeed) (x : HashInput) : Prop :=
  x.length = 72 ∧ x.drop 40 = bytesLE 32 S

/-- Carrying the seed `S` is decidable: a length and a byte comparison. -/
instance (S : MasterSeed) : DecidablePred (IsSeedInput S) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- A Keccak-256 input keyed by `prf`: 128 bytes whose first 32 are the bytes of `prf`, the input
`SK.prf ‖ P ‖ M'` of the randomizer. -/
def IsPrfInput (prf : HashOutput) (x : HashInput) : Prop :=
  x.length = 128 ∧ x.take 32 = bytesLE 32 prf

/-- Being keyed by `prf` is decidable: a length and a byte comparison. -/
instance (prf : HashOutput) : DecidablePred (IsPrfInput prf) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- A derivation's input `P ‖ ADRS ‖ S` carries the seed `S`. -/
theorem isSeedInput_keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : IsSeedInput seed (keygenHashInput parameter domain seed) := by
  refine ⟨by rw [Security.keygenHashInput_length', hashBytes_eq], ?_⟩
  unfold keygenHashInput
  exact List.drop_left' (by simp [bytesLE, fieldBytes_length, hashBytes_eq])

/-- A randomizer input `SK.prf ‖ P ‖ M'` is keyed by `SK.prf`. -/
theorem isPrfInput_randomizerHashInput (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) : IsPrfInput prf (randomizerHashInput prf parameter message) := by
  refine ⟨by rw [Security.randomizerHashInput_length, hashBytes_eq], ?_⟩
  unfold randomizerHashInput
  rw [List.append_assoc]
  exact List.take_left' (by simp [bytesLE])

/-- In the world of both functions a Keccak-256 call is the query `.inl x`. -/
theorem keccakAdmits_hashes {K S : HashInput → Prop} {L : Finset ℕ}
    (h : ∀ x : HashInput, x.length ∈ L → K x) : KeccakAdmits HashesSpec (Sum.elim K S) L :=
  fun x hx => (allQueriesSatisfy_query_iff (spec := HashesSpec) (.inl x) _).2 (h x hx)

/-- In the world of both functions a SHAKE256 derivation is the query `.inr x` of its input. -/
theorem shakeAdmits_hashes {K S : HashInput → Prop} {seed : MasterSeed}
    (h : ∀ parameter domain, S (keygenHashInput parameter domain seed)) :
    ShakeAdmits HashesSpec (Sum.elim K S) seed := fun read parameter domain => by
  change AllQueriesSatisfy (shakePrefix read <$>
    (liftM (HashesSpec.query (.inr (keygenHashInput parameter domain seed))) :
      OracleComp HashesSpec ShakeOutput)) _
  rw [allQueriesSatisfy_map_iff]
  exact (allQueriesSatisfy_query_iff (spec := HashesSpec) (.inr _) _).2 (h parameter domain)

/-- Key generation from `seed` calls Keccak-256 only on tweakable inputs and SHAKE256 only on
derivations from `seed`, on every path. -/
theorem keygenFromSeed_queries (seed : MasterSeed) :
    AllQueriesSatisfy (Seeded.keygenFromSeed seed :
        OracleComp HashesSpec (PublicKey × Seeded.SecretKey))
      (Sum.elim (fun x => x.length ∈ tweakLengths) (IsSeedInput seed)) :=
  KeccakAdmits.keygenFromSeed (keccakAdmits_hashes fun _ h => h) subset_rfl
    (shakeAdmits_hashes (isSeedInput_keygenHashInput · · seed))

/-- Signing calls Keccak-256 only on tweakable and digest inputs and on randomizer inputs keyed by
`SK.prf`, and SHAKE256 only on derivations from the key's seed, on every path. -/
theorem sign_queries (sk : Seeded.SecretKey) (m : Message) :
    AllQueriesSatisfy (Seeded.sign sk m : OracleComp HashesSpec (Option Signature))
      (Sum.elim (fun x => x.length ∈ verifyInputLengths ∨ IsPrfInput sk.prf x)
        (IsSeedInput sk.seed)) :=
  KeccakAdmits.sign (keccakAdmits_hashes fun _ h => Or.inl h)
    tweakLengths_subset_verifyInputLengths
    (shakeAdmits_hashes (isSeedInput_keygenHashInput · · sk.seed)) sk rfl
    (Finset.mem_insert_self _ _)
    (fun m => (allQueriesSatisfy_query_iff (spec := HashesSpec) (.inl _) _).2
      (Or.inr (isPrfInput_randomizerHashInput _ _ m))) m

/-- Every SHAKE256 input of key generation from `seed`, and of signing with a key of seed `seed`,
has 72 bytes and ends in the 32 bytes of `seed`. -/
theorem honest_shake_inputs :
    (∀ seed : MasterSeed,
      AllQueriesSatisfy (Seeded.keygenFromSeed seed :
        OracleComp HashesSpec (PublicKey × Seeded.SecretKey))
        (Sum.elim (fun _ => True) (IsSeedInput seed))) ∧
    ∀ (sk : Seeded.SecretKey) (m : Message),
      AllQueriesSatisfy (Seeded.sign sk m : OracleComp HashesSpec (Option Signature))
        (Sum.elim (fun _ => True) (IsSeedInput sk.seed)) := by
  refine ⟨fun seed => (keygenFromSeed_queries seed).mono ?_,
    fun sk m => (sign_queries sk m).mono ?_⟩
  all_goals
    rintro (_ | _) h
    exacts [trivial, h]

/-- Every 128-byte Keccak-256 input of signing is the randomizer input: it begins with the 32 bytes
of `SK.prf`. -/
theorem honest_prf_inputs (sk : Seeded.SecretKey) (m : Message) :
    AllQueriesSatisfy (Seeded.sign sk m : OracleComp HashesSpec (Option Signature))
      (Sum.elim (fun x => x.length = 128 → IsPrfInput sk.prf x) fun _ => True) := by
  refine (sign_queries sk m).mono ?_
  rintro (x | _) h
  · intro hlen
    rcases h with h | h
    · exact absurd (hlen ▸ h) seed_prf_lengths_notMem_verifyInputLengths.2
    · exact h
  · trivial

/-! ## The keys of key generation -/

/-- Key generation from `seed` keeps `seed` in the secret key, and reads `SK.prf` and the public
parameter of both keys from one output `keys` of the key derivation `deriveKeys seed`. -/
theorem keys_of_mem_support_keygenFromSeed (seed : MasterSeed) {z : PublicKey × Seeded.SecretKey}
    (hz : z ∈ support (Seeded.keygenFromSeed seed :
      OracleComp HashesSpec (PublicKey × Seeded.SecretKey))) :
    z.2.seed = seed ∧ ∃ keys ∈ support (deriveKeys seed : OracleComp HashesSpec ShakeOutput),
      z.2.prf = keyPrf keys ∧ z.2.parameter = keyParameter keys ∧
        z.1.parameter = keyParameter keys := by
  unfold Seeded.keygenFromSeed at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨keys, hkeys, -, -, -, -, -, -, rfl⟩ := hz
  exact ⟨rfl, keys, hkeys, rfl, rfl, rfl⟩

/-! ## Secret incidence on coherent ports -/

/-- The ports that carry the seed `S`: SHAKE256 ports whose bytes are 72 long and end in the 32
bytes of `S` (`IsSeedInput`), whatever their first 40 bytes. Every SHAKE256 input of key
generation from `S` and of signing with seed `S` is one (`honest_shake_inputs`). -/
def shakeSecretInputs {B : ℕ} (S : MasterSeed) : Set (QuantumGame.Port B) :=
  {x | x.1 = .shake ∧ IsSeedInput S x.2.bytes}

/-- The ports keyed by `prf`: Keccak-256 ports whose bytes are 128 long and begin with the 32
bytes of `prf` (`IsPrfInput`), whatever their last 96 bytes. Every 128-byte Keccak-256 input of
signing with the randomizer key `prf` is one (`honest_prf_inputs`). -/
def keccakPrfInputs {B : ℕ} (prf : HashOutput) : Set (QuantumGame.Port B) :=
  {x | x.1 = .keccak ∧ IsPrfInput prf x.2.bytes}

/-- Membership of a port in the ports carrying a seed is decidable. -/
instance {B : ℕ} (S : MasterSeed) (x : QuantumGame.Port B) :
    Decidable (x ∈ shakeSecretInputs S) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Membership of a port in the ports keyed by a randomizer key is decidable. -/
instance {B : ℕ} (prf : HashOutput) (x : QuantumGame.Port B) :
    Decidable (x ∈ keccakPrfInputs prf) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A coherent port carries at most one seed and at most one randomizer key: the seed is the last 32
bytes of a derivation's input, the key the first 32 bytes of a randomizer input. -/
theorem secret_incidence {B : ℕ} (x : QuantumGame.Port B) :
    (Finset.univ.filter fun S : MasterSeed => x ∈ shakeSecretInputs S).card ≤ 1 ∧
    (Finset.univ.filter fun prf : HashOutput => x ∈ keccakPrfInputs prf).card ≤ 1 := by
  refine ⟨Finset.card_le_one.2 fun a ha b hb => ?_, Finset.card_le_one.2 fun a ha b hb => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact bytesLE_injective (n := 32) (ha.2.2.symm.trans hb.2.2)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact bytesLE_injective (n := 32) (ha.2.2.symm.trans hb.2.2)

omit [Params] in
/-- No port carries both a seed and a randomizer key: the first is a SHAKE256 port, the second a
Keccak-256 port. -/
theorem disjoint_shakeSecretInputs_keccakPrfInputs {B : ℕ} (S : MasterSeed) (prf : HashOutput) :
    Disjoint (shakeSecretInputs (B := B) S) (keccakPrfInputs prf) :=
  Set.disjoint_left.2 fun _ hS hprf => by cases hS.1.symm.trans hprf.1

/-! ## Counts -/

/-- The digest is one Keccak-256 call. -/
theorem digestCalls_eq_one : digestCalls = 1 :=
  Security.digestCalls_eq_one

/-- A kept instance is an index below `2^r`. -/
theorem landed_iff (i : Index) : Landed i ↔ i.val < 2 ^ subtreeHeight := by
  unfold Landed
  rw [Nat.div_eq_zero_iff]
  simp

/-- There are `2^r` kept instances, `r = subtreeHeight`. -/
theorem card_kept : Fintype.card {i : Index // Landed i} = 2 ^ subtreeHeight := by
  have hle : 2 ^ subtreeHeight ≤ 2 ^ totalHeight :=
    Nat.pow_le_pow_right (by decide) Params.subtreeHeight_le
  refine (Fintype.card_congr
    { toFun := fun i => ⟨i.1.val, (landed_iff i.1).1 i.2⟩
      invFun := fun j => ⟨⟨j.val, j.isLt.trans_le hle⟩, (landed_iff _).2 j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (Fintype.card_fin _)

end leanSphincs.QuantumProof
