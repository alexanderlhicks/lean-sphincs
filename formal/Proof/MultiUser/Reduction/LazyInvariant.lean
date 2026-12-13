module

public import Proof.MultiUser.Reduction.LazyKeys
public import Proof.MultiUser.Reduction.EncSearch

@[expose] public section

/-!
# What the game with the lazy table keeps true

With the lazy table the revealed values are all there is: the invariant of the game speaks about
them and about the answers of the random oracle, not about a table (`KInv`).

* The random oracle was asked for logged inputs only, so its answer to a new input is fresh.
* The parameters of the users are revealed and are those of the public keys, which differ.
* Under every table that has the revealed values, the revealed coordinates are public (`PubT`).
* Every opened index lands in the kept subtree, and the keys on its path have a first valid
  encoding.
* Every key with a revealed encoding has its search over (`EncOrdered`).

The payload of an encoding is the root of the tree below the key, or the FORS key of the instance
below it at the bottom layer. It is public only once that tree or instance is on the path of an
opened index, so a hash call reveals an encoding only of a key whose search is over
(`KInv.searched_of_ins`).

The invariant of the game (`LInv`) adds that the base randomizer of a request that the game did
not answer is not revealed (`RandHidden`): the key of the randomizers is never public, so no hash
call finds a randomizer node, and a signature reveals the randomizer of its own request only.
Every query of the adversary and of the verification keeps `LInv` (`preservesInv_lazyStack`,
`preservesInv_lazyWorld`); it holds once the public keys are revealed (`linv_start`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Sim

variable {κ : Type} {R : κ → Type} {σ : Type} [DecidableEq κ] (T : ∀ c, R c)

/-- Reveals make no guess. -/
@[simp] theorem revealAllT_cost (cs : List κ) (hs : Hidden.State κ R σ) :
    (revealAllT T cs hs).cost = hs.cost := by
  induction cs generalizing hs with
  | nil => rfl
  | cons c cs ih => rw [revealAllT_cons, ih, revealStepT_cost]

/-- The reveals of a list leave the values at the other coordinates. -/
theorem revealAllT_known_of_not_mem (cs : List κ) (hs : Hidden.State κ R σ) {c : κ}
    (hc : c ∉ cs) : (revealAllT T cs hs).known c = hs.known c := by
  induction cs generalizing hs with
  | nil => rfl
  | cons d cs ih =>
    rw [revealAllT_cons, ih _ fun h => hc (List.mem_cons_of_mem _ h)]
    have hcd : c ≠ d := fun h => hc (h ▸ List.mem_cons_self)
    unfold revealStepT
    split
    · rfl
    · exact Function.update_of_ne hcd _ _

end leanSphincs.MultiUser.Sim

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden RandomOracleModel

variable [Params] {N : ℕ}

/-! ## Keys below a key -/

/-- The trees of the layer below a layer start `heightBelow` levels above the bottom of it. -/
theorem heightBelow_succ (lay : Layer) (h : lay.val + 1 < numLayers) :
    heightBelow ⟨lay.val + 1, h⟩ + layerHeight ⟨lay.val + 1, h⟩ = heightBelow lay := by
  unfold heightBelow layerHeight
  rw [ite_eq_right (by simp)]
  show lowerHeight * (numLayers - 1 - (lay.val + 1)) + lowerHeight =
    lowerHeight * (numLayers - 1 - lay.val)
  rw [← Nat.mul_succ]
  congr 1
  omega

/-- The tree or the FORS instance below the leaf of a key, as a number. -/
theorem childTree_val (key : KeyAt) :
    (Concrete.childTree key.lay key.treeIx key.leafIx).val =
      key.tree.val * 2 ^ layerHeight key.lay + key.leaf.val := by
  show (key.tree.val * 2 ^ layerHeight key.lay + key.leaf.val) % 2 ^ totalHeight = _
  apply Nat.mod_eq_of_lt
  have h1 := key.tree.isLt
  have h2 := key.leaf.isLt
  have hle := heightBelow_add_layerHeight_le key.lay
  calc key.tree.val * 2 ^ layerHeight key.lay + key.leaf.val
      < key.tree.val * 2 ^ layerHeight key.lay + 2 ^ layerHeight key.lay := by omega
    _ = (key.tree.val + 1) * 2 ^ layerHeight key.lay := by ring
    _ ≤ 2 ^ treeBits key.lay * 2 ^ layerHeight key.lay := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (treeBits key.lay + layerHeight key.lay) := (pow_add _ _ _).symm
    _ ≤ 2 ^ totalHeight := Nat.pow_le_pow_right (by norm_num) (by unfold treeBits; omega)

theorem div_mod_of_eq {a P t l : ℕ} (hP : 0 < P) (hl : l < P) (h : a = t * P + l) :
    a / P = t ∧ a % P = l := by
  subst h
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hl, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

/-- **A key above the bottom layer is on the path of every index whose tree in the layer below is
the tree below the key.** -/
theorem keyOn_eq_of_child {key : KeyAt} (h : key.lay.val + 1 < numLayers) {index : Index}
    (htree : (keyOn index ⟨key.lay.val + 1, h⟩).tree.val =
      (Concrete.childTree key.lay key.treeIx key.leafIx).val) :
    keyOn index key.lay = key := by
  have hv : index.val / 2 ^ heightBelow key.lay =
      key.tree.val * 2 ^ layerHeight key.lay + key.leaf.val := by
    rw [← childTree_val, ← htree]
    show _ = index.val / 2 ^ (heightBelow ⟨key.lay.val + 1, h⟩ + layerHeight ⟨key.lay.val + 1, h⟩)
    rw [heightBelow_succ key.lay h]
  obtain ⟨hdiv, hmod⟩ := div_mod_of_eq (Nat.two_pow_pos _) key.leaf.isLt hv
  refine KeyAt.eq_of_val rfl ?_ ?_
  · show index.val / 2 ^ (heightBelow key.lay + layerHeight key.lay) = key.tree.val
    rw [pow_add, ← Nat.div_div_eq_div_mul, hdiv]
  · exact hmod

/-- **A key of the bottom layer is on the path of the index of the FORS instance below it.** -/
theorem keyOn_childTree {key : KeyAt} (h : ¬ key.lay.val + 1 < numLayers) :
    keyOn (Concrete.childTree key.lay key.treeIx key.leafIx) key.lay = key := by
  have hb : heightBelow key.lay = 0 := by
    have := key.lay.isLt
    unfold heightBelow
    rw [show numLayers - 1 - key.lay.val = 0 by omega, Nat.mul_zero]
  obtain ⟨hdiv, hmod⟩ := div_mod_of_eq (Nat.two_pow_pos _) key.leaf.isLt (childTree_val key)
  refine KeyAt.eq_of_val rfl ?_ ?_
  · show (Concrete.childTree key.lay key.treeIx key.leafIx).val /
      2 ^ (heightBelow key.lay + layerHeight key.lay) = key.tree.val
    rw [hb, Nat.zero_add, hdiv]
  · show (Concrete.childTree key.lay key.treeIx key.leafIx).val / 2 ^ heightBelow key.lay %
      2 ^ layerHeight key.lay = key.leaf.val
    rw [hb, pow_zero, Nat.div_one, hmod]

/-! ## Encodings among the coordinates of reveals -/

/-- An atom is the first `n` bytes of an encoding. -/
def Atom.IsEnc (atom : Atom Ix) : Prop :=
  ∃ key c, atom = .part (.inl (.enc key c)) .lo

theorem not_isEnc_loAtom {i : Ix} (hi : ∀ key c, i ≠ .inl (.enc key c)) : ¬ (loAtom i).IsEnc := by
  rintro ⟨key, c, h⟩
  exact hi key c (Atom.part.inj h).1

theorem not_isEnc_noAtom : ¬ noAtom.IsEnc := by
  rintro ⟨key, c, h⟩
  cases h

theorem not_isEnc_secAtom {i : Ix} (hi : ∀ key c, i ≠ .inl (.enc key c)) (n : ℕ) :
    ¬ (secAtom i n).IsEnc := by
  unfold secAtom
  split
  · rintro ⟨key, c, h⟩
    exact hi key c (Atom.part.inj h).1
  · exact not_isEnc_noAtom

theorem not_isEnc_nodeAtom (lay : Layer) (tree height n : ℕ) :
    ¬ (nodeAtom lay tree height n).IsEnc := by
  cases height with
  | zero =>
    simp only [nodeAtom, leafAtom]
    split
    · exact not_isEnc_loAtom fun _ _ h => by cases h
    · exact not_isEnc_noAtom
  | succ z =>
    simp only [nodeAtom]
    split
    · exact not_isEnc_loAtom fun _ _ h => by cases h
    · exact not_isEnc_noAtom

theorem not_isEnc_chainAtom (key : KeyAt) (i : ChainIndex) (pos : ℕ) :
    ¬ (chainAtom key i pos).IsEnc := by
  cases pos with
  | zero => exact not_isEnc_secAtom (fun _ _ h => by cases h) _
  | succ p =>
    simp only [chainAtom]
    split
    · exact not_isEnc_loAtom fun _ _ h => by cases h
    · exact not_isEnc_noAtom

theorem not_isEnc_fnodeAtom (idx : Index) (κ : FTree) (height n : ℕ) :
    ¬ (fnodeAtom idx κ height n).IsEnc := by
  cases height with
  | zero =>
    simp only [fnodeAtom]
    split
    · exact not_isEnc_loAtom fun _ _ h => by cases h
    · exact not_isEnc_noAtom
  | succ lv =>
    simp only [fnodeAtom]
    split
    · exact not_isEnc_loAtom fun _ _ h => by cases h
    · exact not_isEnc_noAtom

theorem not_isEnc_spineAtom (s : ℕ) : ¬ (spineAtom s).IsEnc := by
  cases s with
  | zero => exact not_isEnc_nodeAtom _ _ _ _
  | succ s =>
    simp only [spineAtom]
    split
    · exact not_isEnc_loAtom fun _ _ h => by cases h
    · exact not_isEnc_noAtom

theorem not_isEnc_pathAtom (index : Index) (lay : Layer) (level : ℕ) :
    ¬ (pathAtom index lay level).IsEnc := by
  unfold pathAtom
  split
  · split
    · obtain ⟨z', n', heq, -, -⟩ := keptAtom_eq topLayer 0 (keptHeight topLayer) 0 level
        (Nat.xor ((leafIndexAt index lay).val / 2 ^ level) 1)
      rw [heq]
      exact not_isEnc_nodeAtom _ _ _ _
    · exact not_isEnc_secAtom (fun _ _ h => by cases h) _
  · exact not_isEnc_nodeAtom _ _ _ _

variable {u u' : Fin N}

/-- A coordinate of an atom of the key of a user is a part of a node of the key of the user. -/
theorem mem_atomCoords_ix {atom : Atom Ix} {c : Coord N} (h : c ∈ atomCoords u atom) :
    ∃ i t, c = partC (ixNode u i) t := by
  cases atom with
  | part i t =>
    simp only [atomCoords, List.mem_singleton] at h
    exact ⟨i, t, h⟩
  | const v => simp [atomCoords] at h

/-- An encoding among the coordinates of an atom: the atom is that encoding. -/
theorem isEnc_of_mem_atomCoords {atom : Atom Ix} {key : KeyAt} {c : Counter}
    (h : encC u' key c ∈ atomCoords u atom) : atom.IsEnc := by
  cases atom with
  | part i t =>
    simp only [atomCoords, List.mem_singleton] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj h)
    have hi := Sum.inl.inj (Sum.inr.inj (Prod.mk.inj h1).2)
    exact ⟨key, c, by rw [← hi, ← h2]⟩
  | const v => simp [atomCoords] at h

/-- The search of a counter reveals encodings of its key only. -/
theorem of_mem_searchCoords (T : Table N) (u : Fin N) (key : KeyAt) :
    ∀ (attempts counter : ℕ) (c' : Coord N),
      c' ∈ searchCoords T u key attempts counter →
        ∃ k, c' = encC u key (BitVec.ofNat counterBits k)
  | 0, _, c', h => by simp [searchCoords] at h
  | attempts + 1, counter, c', h => by
    rw [searchCoords, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | h
    · exact ⟨counter, rfl⟩
    · split at h
      · simp at h
      · exact of_mem_searchCoords T u key attempts (counter + 1) c' h

/-- **The encodings that the tail of a signature reveals** are revealed by the searches of the
counters. -/
theorem enc_mem_search_of_mem_tailCoords {T : Table N} {index : Index} {sel : Sel} {key : KeyAt}
    {c : Counter} (h : encC u' key c ∈ tailCoords T u index sel) :
    encC u' key c ∈ (List.ofFn fun lay : Layer =>
      searchCoords T u (keyOn index lay) encodingAttemptLimit 0).flatten := by
  unfold tailCoords at h
  rw [List.mem_append] at h
  rcases h with h | h
  · exact h
  · exfalso
    split at h
    · simp at h
    · rw [List.append_nil, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp h
        obtain ⟨κ, rfl⟩ := List.mem_ofFn.mp hl
        rw [List.append_nil, List.mem_append] at hcl
        rcases hcl with hcl | hcl
        · exact not_isEnc_secAtom (fun _ _ h => by cases h) _ (isEnc_of_mem_atomCoords hcl)
        · obtain ⟨l', hl', hcl'⟩ := List.mem_flatten.mp hcl
          obtain ⟨level, rfl⟩ := List.mem_ofFn.mp hl'
          exact not_isEnc_fnodeAtom _ _ _ _ (isEnc_of_mem_atomCoords hcl')
      · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp h
        obtain ⟨lay, rfl⟩ := List.mem_ofFn.mp hl
        unfold layerCoords at hcl
        rw [List.append_nil, List.mem_append] at hcl
        rcases hcl with hcl | hcl
        · obtain ⟨l', hl', hcl'⟩ := List.mem_flatten.mp hcl
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl'
          exact not_isEnc_chainAtom _ _ _ (isEnc_of_mem_atomCoords hcl')
        · obtain ⟨l', hl', hcl'⟩ := List.mem_flatten.mp hcl
          obtain ⟨level, rfl⟩ := List.mem_ofFn.mp hl'
          exact not_isEnc_pathAtom _ _ _ (isEnc_of_mem_atomCoords hcl')

/-- The encodings that the tail of a signature reveals are those of the keys on the path of its
index. -/
theorem enc_of_mem_tailCoords {T : Table N} {index : Index} {sel : Sel} {key : KeyAt}
    {c : Counter} (h : encC u' key c ∈ tailCoords T u index sel) :
    u' = u ∧ ∃ lay, key = keyOn index lay := by
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp (enc_mem_search_of_mem_tailCoords h)
  obtain ⟨lay, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨k, hk⟩ := of_mem_searchCoords T u _ _ _ _ hcl
  obtain ⟨h1, h2, -⟩ := encC_inj hk
  exact ⟨h1, lay, h2⟩

/-- **The tail of a signature reveals parts of nodes of the key of its user only.** -/
theorem mem_tailCoords_ix {T : Table N} {index : Index} {sel : Sel} {c : Coord N}
    (h : c ∈ tailCoords T u index sel) : ∃ i t, c = partC (ixNode u i) t := by
  unfold tailCoords at h
  rw [List.mem_append] at h
  rcases h with h | h
  · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp h
    obtain ⟨lay, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨k, rfl⟩ := of_mem_searchCoords T u _ _ _ _ hcl
    exact ⟨_, _, rfl⟩
  · split at h
    · simp at h
    · rw [List.append_nil, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp h
        obtain ⟨κ, rfl⟩ := List.mem_ofFn.mp hl
        rw [List.append_nil, List.mem_append] at hcl
        rcases hcl with hcl | hcl
        · exact mem_atomCoords_ix hcl
        · obtain ⟨l', hl', hcl'⟩ := List.mem_flatten.mp hcl
          obtain ⟨level, rfl⟩ := List.mem_ofFn.mp hl'
          exact mem_atomCoords_ix hcl'
      · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp h
        obtain ⟨lay, rfl⟩ := List.mem_ofFn.mp hl
        unfold layerCoords at hcl
        rw [List.append_nil, List.mem_append] at hcl
        rcases hcl with hcl | hcl
        · obtain ⟨l', hl', hcl'⟩ := List.mem_flatten.mp hcl
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl'
          exact mem_atomCoords_ix hcl'
        · obtain ⟨l', hl', hcl'⟩ := List.mem_flatten.mp hcl
          obtain ⟨level, rfl⟩ := List.mem_ofFn.mp hl'
          exact mem_atomCoords_ix hcl'

/-- The public keys reveal no encoding. -/
theorem encC_not_mem_pkCoords (u v : Fin N) (key : KeyAt) (c : Counter) :
    encC u key c ∉ pkCoords (N := N) v := by
  intro h
  unfold pkCoords at h
  rw [List.append_nil, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · exact paramC_ne_encC v u key c h.symm
  · exact not_isEnc_spineAtom _ (isEnc_of_mem_atomCoords h)

/-- The public keys reveal no randomizer. -/
theorem rand_not_mem_pkCoords (u v : Fin N) (m : Message) (t : Tag) :
    partC (randNode u m) t ∉ pkCoords (N := N) v := by
  intro h
  unfold pkCoords at h
  rw [List.append_nil, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · simp [paramC, partC, randNode, keysNode] at h
  · obtain ⟨i, t', h'⟩ := mem_atomCoords_ix h
    simp [partC, randNode, ixNode] at h'

/-! ## The search of a counter -/

/-- A search that finds no counter: no encoding is valid. -/
theorem encSearch_eq_none (lab : Ix → Tag → Digest) (key : KeyAt) :
    ∀ (attempts counter : ℕ), encSearch lab key attempts counter = none →
      ∀ k, counter ≤ k → k < counter + attempts →
        ¬ validLo (lab (.inl (.enc key (BitVec.ofNat counterBits k))) .lo)
  | 0, _, _, k, h1, h2 => by omega
  | attempts + 1, counter, h, k, h1, h2 => by
    rw [encSearch] at h
    split at h
    · simp at h
    · rename_i hv
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hv
      · exact encSearch_eq_none lab key attempts (counter + 1) h k hlt (by omega)

variable {known : ∀ c : Coord N, Option (Val c)} {T : Table N} {key : KeyAt}

/-- The search of the counter of a key, when what it reveals has the values of a table: the
encoding with the counter that it finds is the first valid one. -/
theorem firstValid_of_encSearch {c : Counter} {digit : Encoding}
    (hsearch : encSearch (lab T u) key encodingAttemptLimit 0 = some (c, digit))
    (hknown : ∀ c' ∈ searchCoords T u key encodingAttemptLimit 0, known c' = some (T c')) :
    FirstValid known u key c (encLoT T u key c) := by
  obtain ⟨k0, hk0, hc, hck, hvalid, -, hbelow⟩ := encSearch_toNat hsearch
  have hmem : ∀ k ≤ k0,
      encC u key (BitVec.ofNat counterBits k) ∈ searchCoords T u key encodingAttemptLimit 0 :=
    fun k hk => mem_searchCoords T u key _ 0 k (Nat.zero_le _) (by omega)
      fun k' _ hk' => hbelow k' (by omega)
  subst hc
  refine ⟨hknown _ (hmem k0 le_rfl), ?_, fun k hk => ?_⟩
  · rw [encLoT_eq_lab]
    exact hvalid
  · rw [hck] at hk
    refine ⟨_, hknown _ (hmem k hk.le), ?_⟩
    have h := hbelow k hk
    rwa [← encLoT_eq_lab] at h

/-- When what the search of the counter of a key reveals is revealed, the search is over. -/
theorem searched_of_searchCoords
    (hknown : ∀ c' ∈ searchCoords T u key encodingAttemptLimit 0, known c' = some (T c')) :
    Searched known u key := by
  cases hsearch : encSearch (lab T u) key encodingAttemptLimit 0 with
  | some found =>
    exact Or.inl ⟨found.1, _, firstValid_of_encSearch (digit := found.2) hsearch hknown⟩
  | none =>
    refine Or.inr fun k hk => ?_
    have hnone := encSearch_eq_none _ _ _ _ hsearch
    have hmem : encC u key (BitVec.ofNat counterBits k) ∈
        searchCoords T u key encodingAttemptLimit 0 :=
      mem_searchCoords T u key _ 0 k (Nat.zero_le _) (by rw [encodingAttemptLimit_eq]; omega)
        fun k' _ hk' => hnone k' (Nat.zero_le _) (by rw [encodingAttemptLimit_eq]; omega)
    refine ⟨_, hknown _ hmem, ?_⟩
    have h := hnone k (Nat.zero_le _) (by rw [encodingAttemptLimit_eq]; omega)
    rwa [← encLoT_eq_lab] at h

/-! ## The invariant of the simulator -/

/-- **What the simulator with the lazy table keeps true** when the game opened the indices and
selections `O`. -/
structure KInv (pk : Fin N → PublicKey) (O : List (Fin N × Index × Sel)) (z : SimState N) :
    Prop where
  /-- The random oracle was asked for logged inputs only. -/
  fresh : Fresh z
  /-- The parameters of the users are revealed and are those of the public keys, which differ. -/
  params : KnownParams pk z.2.known
  /-- Under every table that has the revealed values, the revealed coordinates are public. -/
  priv : ∀ T : Table N, KnownT T z.2.known → Private (PubT T O) z.2.known
  /-- Every opened index lands in the kept subtree. -/
  landed : ∀ e ∈ O, Landed e.2.1
  /-- The keys on the path of an opened index have a first valid encoding. -/
  searched : ∀ e ∈ O, ∀ lay : Layer, ∃ c d, FirstValid z.2.known e.1 (keyOn e.2.1 lay) c d
  /-- Every key with a revealed encoding has its search over. -/
  enc : EncOrdered z.2.known

variable {pk : Fin N → PublicKey} {O : List (Fin N × Index × Sel)} {z : SimState N}

/-- **An encoding whose input is made of revealed values belongs to a key whose search is over.**
Its payload is the root of the tree below the key, public only once that tree is on the path of an
opened index, or the FORS key of the instance below it, public only once that instance is
opened. -/
theorem KInv.searched_of_ins (h : KInv pk O z) {T₀ : Table N} {c : Counter}
    (hins : ∀ c' ∈ insOf (ixNode u (.inl (.enc key c))), z.2.known c' = some (T₀ c')) :
    Searched z.2.known u key := by
  obtain ⟨T, hT⟩ := exists_knownT z.2.known
  have hpub := atoms_pub_of_ins (T := T) (O := O) (u := u) (i := .inl (.enc key c))
    (dom := encAddr key) rfl fun c' hc' => h.priv T hT c' (by rw [hins c' hc']; rfl)
  have hmsg := hpub (messageAtom key) (by simp [Ix.atoms])
  unfold messageAtom at hmsg
  split at hmsg
  · rename_i hlt
    have hk : keptHeight ⟨key.lay.val + 1, hlt⟩ = layerHeight ⟨key.lay.val + 1, hlt⟩ :=
      keptHeight_of_ne_top (by simp)
    obtain ⟨-, hused⟩ := (nodeAtom_pub_iff (childTree_lt key hlt) hk.ge (by simp)).mp hmsg
    rcases hused with htop | ⟨index, sel, hO, htree⟩
    · exact absurd (congrArg Fin.val htop) (by simp [topLayer])
    · have hkey := keyOn_eq_of_child hlt (congrArg Fin.val htree)
      obtain ⟨c', d, hfv⟩ := h.searched (u, index, sel) hO key.lay
      rw [hkey] at hfv
      exact Or.inl ⟨c', d, hfv⟩
  · rename_i hlt
    obtain ⟨sel, hO⟩ := hmsg
    obtain ⟨c', d, hfv⟩ := h.searched (u, _, sel) hO key.lay
    rw [keyOn_childTree hlt] at hfv
    exact Or.inl ⟨c', d, hfv⟩

/-- A hash call with the lazy table changes the revealed value of a coordinate only if it reveals
the label of the node that it found. -/
theorem known_eq_or_found {x : D} {w : Rng × SimState N}
    (hw : w ∈ support ((lazyHash (builder N).graph x).run z)) (c : Coord N) :
    w.2.2.known c = z.2.known c ∨
      ∃ b, findL z.2.known ((builder N).graph.claims x) = some b ∧ c ∈ (builder N).graph.outs b := by
  obtain ⟨s, hs⟩ := z
  rw [lazyHash_run] at hw
  rcases hlog : s.log x with _ | y
  · rw [hlog] at hw
    rcases hfind : findL hs.known ((builder N).graph.claims x) with _ | b
    · dsimp only at hw
      rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      exact Or.inl (by simp [hashFreshL])
    · dsimp only at hw
      rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      obtain ⟨-, -, -, -, -, hrest⟩ := of_mem_support_readAll_lazy _ _ _ r hr
      by_cases hmem : c ∈ (builder N).graph.outs b
      · exact Or.inr ⟨b, rfl, hmem⟩
      · refine Or.inl ?_
        have := (hrest c hmem).1
        simpa [hashNodeL] using this
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Or.inl rfl

/-- **A hash call finds no randomizer node**: the key of the randomizers of a user is never
public, so the revealed randomizers stay as they are. -/
theorem KInv.hash_rand (h : KInv pk O z) {x : D} {w : Rng × SimState N}
    (hw : w ∈ support ((lazyHash (builder N).graph x).run z)) (v : Fin N) (m : Message) (t : Tag) :
    w.2.2.known (partC (randNode v m) t) = z.2.known (partC (randNode v m) t) := by
  rcases known_eq_or_found hw (partC (randNode v m) t) with h1 | ⟨b, hfind, hmem⟩
  · exact h1
  · exfalso
    obtain ⟨t', -, he⟩ := List.mem_map.mp hmem
    have hb : b = randNode v m := (congrArg Prod.fst (Sum.inr.inj he))
    subst hb
    obtain ⟨T₀, -, hins⟩ := Builder.build_of_findL _ hfind
    have hprf := hins (prfC v) (by simp [builder, insOf])
    obtain ⟨T, hT⟩ := exists_knownT z.2.known
    have hpub := h.priv T hT (prfC v) (by rw [hprf]; rfl)
    cases hpub

/-- **A hash call keeps the invariant.** It reveals the label of an encoding only when its input is
made of revealed values, so the search of the key of the encoding is over. -/
theorem KInv.hash (h : KInv pk O z) (x : D) {w : Rng × SimState N}
    (hw : w ∈ support ((lazyHash (builder N).graph x).run z)) : KInv pk O w.2 := by
  have hle : KnownLE z.2.known w.2.2.known :=
    knownLE_of_mem_lazySim (builder N).graph (.inl (.inr x)) hw
  refine ⟨fresh_of_mem_lazyHash _ h.fresh hw, h.params.mono hle, fun T hT => ?_, h.landed,
    fun e he lay => ?_, fun u key c hc => ?_⟩
  · exact private_of_mem_lazyHash (closed_pubT h.landed) (h.priv T (hT.of_le hle)) hw
  · obtain ⟨c, d, hfv⟩ := h.searched e he lay
    exact ⟨c, d, hfv.mono hle⟩
  · rcases known_of_mem_lazyHash _ hw hc with hold | ⟨b, hfind, hmem⟩
    · exact (h.enc u key c hold).mono hle
    · obtain ⟨t, -, he⟩ := List.mem_map.mp hmem
      have hb : b = ixNode u (.inl (.enc key c)) := (congrArg Prod.fst (Sum.inr.inj he))
      subst hb
      obtain ⟨T₀, -, hins⟩ := Builder.build_of_findL _ hfind
      exact (h.searched_of_ins (T₀ := T₀) hins).mono hle

/-- A sample keeps the invariant and the revealed values. -/
theorem KInv.sample (h : KInv pk O z) (n : ℕ) {w : Fin (n + 1) × SimState N}
    (hw : w ∈ support ((lazySample (builder N).graph n).run z)) :
    KInv pk O w.2 ∧ w.2.2.known = z.2.known := by
  have hfresh := fresh_of_mem_lazySample _ h.fresh hw
  rw [lazySample_run] at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨r, -, rfl⟩ := hw
  exact ⟨⟨hfresh, h.params, h.priv, h.landed, h.searched, h.enc⟩, rfl⟩

/-- **A scheme algorithm in the game keeps the invariant** and the revealed randomizers, lets the
revealed values and the log grow, and returns its value under every function that extends the
log, under which it queries logged inputs only. -/
theorem KInv.trace (h : KInv pk O z) {α : Type} (x : OracleComp SchemeHashSpec α)
    {r : α × SimState N}
    (hr : r ∈ support ((simulateQ lazyGame (liftWorld (simulateQ uHash x))).run z)) :
    KInv pk O r.2 ∧ KnownLE z.2.known r.2.2.known ∧
      (∀ v m t, r.2.2.known (partC (randNode v m) t) = z.2.known (partC (randNode v m) t)) ∧
      (∀ x' y', z.1.log x' = some y' → r.2.1.log x' = some y') ∧
      ∀ H : HashFun, (∀ x' y', r.2.1.log x' = some y' → H x' = y') →
        r.1 = evalH H x ∧ ∀ input ∈ logH H x, (r.2.1.log input).isSome = true := by
  rw [simulateQ_liftWorld] at hr
  obtain ⟨hI, hmono, hok⟩ := run_uHash_trace x ⟨fun t => lazyGame (N := N) (.inl t)⟩
    (fun s : SimState N => KInv pk O s ∧ KnownLE z.2.known s.2.known ∧
      ∀ v m t, s.2.known (partC (randNode v m) t) = z.2.known (partC (randNode v m) t))
    (fun s => s.1.log) (fun _ => True)
    (fun input s hs r hr => by
      have hr' : r ∈ support ((lazyHash (builder N).graph input).run s) := by
        rw [← lazyGame_hash (N := N)]
        exact hr
      exact ⟨⟨hs.1.hash input hr',
        hs.2.1.trans (knownLE_of_mem_lazySim (builder N).graph (.inl (.inr input)) hr'),
        fun v m t => (hs.1.hash_rand hr' v m t).trans (hs.2.2 v m t)⟩,
        (log_of_mem_lazyHash _ hr').1, fun _ => ⟨trivial, (log_of_mem_lazyHash _ hr').2⟩⟩)
    ⟨h, KnownLE.refl _, fun _ _ _ => rfl⟩ hr
  exact ⟨hI.1, hI.2.1, hI.2.2, hmono, (hok trivial).2⟩

/-! ## The queries to the keys -/

/-- **The base randomizer of a message keeps the invariant**, the log, and the revealed values
other than the randomizer of the message. -/
theorem KInv.walk (h : KInv pk O z) (u : Fin N) (message : Message) {w : Randomness × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph) (revealWalk u message)).run z)) :
    KInv pk O w.2 ∧ w.2.1 = z.1 ∧ w.2.2.base = z.2.base ∧ w.2.2.cost = z.2.cost ∧
      ∀ c, c ≠ partC (randNode u message) .lo → w.2.2.known c = z.2.known c := by
  have hle : KnownLE z.2.known w.2.2.known := knownLE_of_mem_simulateQ_lazySim _ _ hw
  obtain ⟨T₁, hT₁⟩ := exists_knownT w.2.2.known
  have hw₁ := of_mem_lazy_revealWalk hw hT₁
  have hlog : w.2.1 = z.1 := congrArg (fun a => a.2.1) hw₁
  have hst : w.2.2 = revealAllT T₁ (walkCoords u message) z.2 := congrArg (fun a => a.2.2) hw₁
  have hother : ∀ c, c ≠ partC (randNode u message) .lo → w.2.2.known c = z.2.known c := by
    intro c hc
    rw [hst]
    exact revealAllT_known_of_not_mem T₁ _ _ (by simpa [walkCoords] using hc)
  have hbase : w.2.2.base = z.2.base := by rw [hst, revealAllT_base]
  refine ⟨⟨fun x hx => ?_, h.params.mono hle, fun T hT => ?_, h.landed, fun e he lay => ?_,
    fun u' key c hc => ?_⟩, hlog, hbase, by rw [hst, revealAllT_cost], hother⟩
  · rw [hlog] at hx
    rw [hbase]
    exact h.fresh x hx
  · have hstT : w.2.2 = revealAllT T (walkCoords u message) z.2 :=
      congrArg (fun a => a.2.2) (of_mem_lazy_revealWalk hw hT)
    intro c hc
    rw [hstT] at hc
    rcases isSome_known_revealAllT T _ _ c hc with hold | hmem
    · exact h.priv T (hT.of_le hle) c hold
    · exact pub_walkCoords u message c hmem
  · obtain ⟨c, d, hfv⟩ := h.searched e he lay
    exact ⟨c, d, hfv.mono hle⟩
  · have hk : ∀ c', encLo w.2.2.known u' key c' = encLo z.2.known u' key c' :=
      fun c' => hother _ (by simp [encC, partC, randNode, ixNode])
    rw [hk] at hc
    exact (searched_congr hk).mpr (h.enc u' key c hc)

/-- **The tail of a signature keeps the invariant**, with its index opened when the tail is there;
it keeps the log and the revealed values other than parts of the nodes of the key of its user. -/
theorem KInv.tail (h : KInv pk O z) (u : Fin N) (index : Index) (sel : Sel) (hland : Landed index)
    {w : Tail × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph) (revealTail u index sel)).run z)) :
    KInv pk (O ++ (w.1.map fun _ => (u, index, sel)).toList) w.2 ∧ w.2.1 = z.1 ∧
      w.2.2.base = z.2.base ∧ w.2.2.cost = z.2.cost ∧
      ∀ c, (∀ i t, c ≠ partC (ixNode u i) t) → w.2.2.known c = z.2.known c := by
  have hle : KnownLE z.2.known w.2.2.known := knownLE_of_mem_simulateQ_lazySim _ _ hw
  obtain ⟨T₁, hT₁⟩ := exists_knownT w.2.2.known
  have hw₁ := of_mem_lazy_revealTail hw hT₁
  have hlog : w.2.1 = z.1 := congrArg (fun a => a.2.1) hw₁
  have hst : w.2.2 = revealAllT T₁ (tailCoords T₁ u index sel) z.2 :=
    congrArg (fun a => a.2.2) hw₁
  have hval : w.1 = tableTail T₁ u index sel := congrArg Prod.fst hw₁
  have hbase : w.2.2.base = z.2.base := by rw [hst, revealAllT_base]
  have hsub : ∀ e ∈ O, e ∈ O ++ (w.1.map fun _ => (u, index, sel)).toList :=
    fun e he => List.mem_append_left _ he
  have hnew : ∀ e ∈ O ++ (w.1.map fun _ => (u, index, sel)).toList,
      e ∈ O ∨ (e = (u, index, sel) ∧ w.1.isSome = true) := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact Or.inl he
    · cases hw1 : w.1 with
      | none =>
        rw [hw1] at he
        simp at he
      | some t =>
        rw [hw1] at he
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at he
        exact Or.inr ⟨he, rfl⟩
  have hknown : ∀ c ∈ tailCoords T₁ u index sel, w.2.2.known c = some (T₁ c) := by
    intro c hc
    rw [hst]
    exact revealAllT_known_of_mem (hT₁.of_le hle) hc
  have hsearch : ∀ lay, ∀ c ∈ searchCoords T₁ u (keyOn index lay) encodingAttemptLimit 0,
      w.2.2.known c = some (T₁ c) := by
    intro lay c hc
    refine hknown c ?_
    unfold tailCoords
    exact List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨lay, rfl⟩, hc⟩)
  have hother : ∀ c, (∀ i t, c ≠ partC (ixNode u i) t) → w.2.2.known c = z.2.known c := by
    intro c hc
    rw [hst]
    refine revealAllT_known_of_not_mem T₁ _ _ fun hmem => ?_
    obtain ⟨i, t, rfl⟩ := mem_tailCoords_ix hmem
    exact hc i t rfl
  refine ⟨⟨fun x hx => ?_, h.params.mono hle, fun T hT => ?_, fun e he => ?_, fun e he lay => ?_,
    fun u' key c hc => ?_⟩, hlog, hbase, by rw [hst, revealAllT_cost], hother⟩
  · rw [hlog] at hx
    rw [hbase]
    exact h.fresh x hx
  · have hwT := of_mem_lazy_revealTail hw hT
    have hstT : w.2.2 = revealAllT T (tailCoords T u index sel) z.2 := congrArg (fun a => a.2.2) hwT
    have hvalT : w.1 = tableTail T u index sel := congrArg Prod.fst hwT
    intro c hc
    rw [hstT] at hc
    rcases isSome_known_revealAllT T _ _ c hc with hold | hmem
    · exact PubT.mono hsub c (h.priv T (hT.of_le hle) c hold)
    · refine pub_tailCoords (fun hsome => ?_) c hmem
      refine List.mem_append_right _ ?_
      rw [hvalT]
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
      rw [ht]
      simp
  · rcases hnew e he with he | ⟨rfl, -⟩
    · exact h.landed e he
    · exact hland
  · rcases hnew e he with he | ⟨rfl, hsome⟩
    · obtain ⟨c, d, hfv⟩ := h.searched e he lay
      exact ⟨c, d, hfv.mono hle⟩
    · rw [hval] at hsome
      unfold tableTail tailOf at hsome
      cases hall : Completeness.allSome fun lay : Layer =>
          encSearch (lab T₁ u) (keyOn index lay) encodingAttemptLimit 0 with
      | none =>
        rw [hall] at hsome
        simp at hsome
      | some found =>
        exact ⟨(found lay).1, _, firstValid_of_encSearch (T := T₁) (digit := (found lay).2)
          (allSome_eq_some hall lay) (hsearch lay)⟩
  · have hc' := hc
    change (w.2.2.known (encC u' key c)).isSome = true at hc'
    rw [hst] at hc'
    rcases isSome_known_revealAllT T₁ _ _ _ hc' with hold | hmem
    · exact (h.enc u' key c hold).mono hle
    · obtain ⟨rfl, lay, rfl⟩ := enc_of_mem_tailCoords hmem
      exact searched_of_searchCoords (T := T₁) (hsearch lay)

/-- **A signature of the game keeps the invariant**: the index of its digest lands, and it is
opened when the signature is there. It changes the revealed randomizers of its own request
only. -/
theorem KInv.signVia (h : KInv pk O z) (u : Fin N) (message : Message)
    {r : Option (Signature × Index × Sel) × SimState N}
    (hr : r ∈ support ((simulateQ lazyGame (signVia (pk u) u message)).run z)) :
    KInv pk (O ++ (r.1.map fun s => (u, s.2)).toList) r.2 ∧
      ∀ v m t, (v, m) ≠ (u, message) →
        r.2.2.known (partC (randNode v m) t) = z.2.known (partC (randNode v m) t) := by
  unfold Core.signVia at hr
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨r1, hr1, hr⟩ := hr
  rw [simulateQ_lazyGame_askWalk] at hr1
  obtain ⟨h1, -, -, -, hk1⟩ := h.walk u message hr1
  have hk1' : ∀ v m t, (v, m) ≠ (u, message) →
      r1.2.2.known (partC (randNode v m) t) = z.2.known (partC (randNode v m) t) := by
    intro v m t hne
    refine hk1 _ fun heq => hne ?_
    simp only [partC, randNode, Sum.inr.injEq, Prod.mk.injEq] at heq
    rw [heq.1.1, heq.1.2]
  -- the scan for a kept index
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨⟨found, z2⟩, hr2, hr⟩ := hr
  obtain ⟨h2, -, hk2, -, hval2⟩ := h1.trace _ hr2
  rcases found with _ | ⟨randomness, index⟩
  · dsimp only at hr
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨by simpa using h2, fun v m t hne => (hk2 v m t).trans (hk1' v m t hne)⟩
  · dsimp only at hr
    -- the digest
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨digest, z3⟩, hr3, hr⟩ := hr
    obtain ⟨h3, -, hk3, hlog3, hval3⟩ := h2.trace _ hr3
    dsimp only at hr
    -- the tail
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨r4, hr4, hr⟩ := hr
    rw [simulateQ_lazyGame_askTail] at hr4
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    -- the index of the digest lands
    have hland : Landed (digestIndex digest) := by
      have hext : ∀ x' y', z3.1.log x' = some y' → logFun z3.1.log x' = y' :=
        fun x' y' hxy => logFun_of_some hxy
      have hg := (hval2 (logFun z3.1.log) fun x' y' hxy => hext x' y' (hlog3 x' y' hxy)).1
      have hd : digest = digestOf (logFun z3.1.log) (pk u) message randomness :=
        (hval3 (logFun z3.1.log) hext).1
      rw [hd]
      exact evalH_signDigestLoop_landed (logFun z3.1.log) (SecretKey.ofPublic (pk u)) message _ _
        hg.symm
    obtain ⟨h4, -, -, -, hk4⟩ := h3.tail u _ _ hland hr4
    refine ⟨?_, fun v m t hne => ?_⟩
    · dsimp only
      rw [Option.map_map]
      exact h4
    · refine (hk4 _ fun i t' heq => ?_).trans ((hk3 v m t).trans ((hk2 v m t).trans
        (hk1' v m t hne)))
      simp [partC, randNode, ixNode] at heq

/-! ## The invariant of the game -/

/-- The base randomizer of a request that the game did not answer is not revealed. -/
def RandHidden (g : GameState N) (z : SimState N) : Prop :=
  ∀ u m, g.answer (u, m) = none → z.2.known (partC (randNode u m) .lo) = none

/-- **What the game with the lazy table keeps true**: the invariant of the simulator for the
indices that the game opened, and the base randomizers of the requests that it did not answer are
not revealed. -/
def LInv (pk : Fin N → PublicKey) (s : GameState N × SimState N) : Prop :=
  KInv pk s.1.opened s.2 ∧ RandHidden s.1 s.2

/-- The hash calls and the samples of the adversary and of the verification keep the
invariant. -/
theorem preservesInv_lazyWorld (qH : ℕ) :
    QueryImpl.PreservesInv (lazyWorld (N := N) qH) (LInv pk) := by
  rintro (n | x) ⟨g, z⟩ h out hout
  · rw [lazyWorld_sample_run, support_map] at hout
    obtain ⟨w, hw, rfl⟩ := hout
    obtain ⟨hK, hk⟩ := h.1.sample n hw
    exact ⟨hK, fun u m hans => by rw [hk]; exact h.2 u m hans⟩
  · rw [lazyWorld_hash_run] at hout
    split_ifs at hout with hlt
    · rw [support_map] at hout
      obtain ⟨w, hw, rfl⟩ := hout
      exact ⟨h.1.hash x hw, fun u m hans => by rw [h.1.hash_rand hw]; exact h.2 u m hans⟩
    · rw [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact h

/-- **Every query of the adversary keeps the invariant.** -/
theorem preservesInv_lazyStack (qH : ℕ) :
    QueryImpl.PreservesInv (lazyStack (N := N) qH pk) (LInv pk) := by
  rintro (t | request) ⟨g, z⟩ h out hout
  · exact preservesInv_lazyWorld qH t (g, z) h out hout
  · rw [lazyStack_sign_run] at hout
    cases hans : g.answer request with
    | some answer =>
      rw [hans] at hout
      dsimp only at hout
      rw [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact h
    | none =>
      rw [hans] at hout
      dsimp only at hout
      rw [support_map] at hout
      obtain ⟨w, hw, rfl⟩ := hout
      obtain ⟨hK, hk⟩ := h.1.signVia request.1 request.2 hw
      refine ⟨hK, fun v m hans' => ?_⟩
      obtain ⟨hne, hold⟩ := GameState.answer_after_eq_none hans'
      rw [hk v m .lo (Ne.symm hne)]
      exact h.2 v m hold

/-! ## The start -/

/-- **Once the public keys are revealed**: the simulator has logged nothing and the random oracle
gave no answer, no guess was made, and no encoding and no randomizer is revealed. -/
theorem start_of_mem_publicKeys {w : (Fin N → PublicKey) × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph)
      (sequenceFin fun u : Fin N => revealPublicKey u)).run
        ((State.init : State D Rng), Hidden.State.init ∅))) :
    w.2.1 = (State.init : State D Rng) ∧ (∀ x, w.2.2.base x = none) ∧ w.2.2.cost = 0 ∧
      (∀ (u : Fin N) (key : KeyAt) (c : Counter), w.2.2.known (encC u key c) = none) ∧
      ∀ (u : Fin N) (m : Message) (t : Tag), w.2.2.known (partC (randNode u m) t) = none := by
  obtain ⟨T₁, hT₁⟩ := exists_knownT w.2.2.known
  have hw₁ := of_mem_lazy_publicKeys hw hT₁
  have hst : w.2.2 = revealAllT T₁ (List.ofFn fun u : Fin N => pkCoords u).flatten
      (Hidden.State.init ∅) := congrArg (fun a => a.2.2) hw₁
  have hnot : ∀ c : Coord N, (∀ v, c ∉ pkCoords (N := N) v) → w.2.2.known c = none := by
    intro c hc
    rw [hst, revealAllT_known_of_not_mem]
    · rfl
    · intro hmem
      obtain ⟨cs, hcs, hc'⟩ := List.mem_flatten.mp hmem
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hcs
      exact hc v hc'
  refine ⟨congrArg (fun a => a.2.1) hw₁, fun x => ?_, ?_, fun u key c => ?_, fun u m t => ?_⟩
  · rw [hst, revealAllT_base]
    rfl
  · rw [hst, revealAllT_cost]
    rfl
  · exact hnot _ fun v => encC_not_mem_pkCoords u v key c
  · exact hnot _ fun v => rand_not_mem_pkCoords u v m t

/-- **The invariant of the simulator holds once the public keys are revealed**, when they
differ. -/
theorem kinv_start {w : (Fin N → PublicKey) × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph)
      (sequenceFin fun u : Fin N => revealPublicKey u)).run
        ((State.init : State D Rng), Hidden.State.init ∅)))
    (hinj : Function.Injective w.1) : KInv w.1 [] w.2 := by
  obtain ⟨T₁, hT₁⟩ := exists_knownT w.2.2.known
  have hinit : ∀ T : Table N, KnownT T (Hidden.State.init (κ := Coord N) (R := Val (N := N))
      (∅ : Eager.Cache D Rng)).known :=
    fun T c v hcv => absurd hcv (by simp [Hidden.State.init])
  have hw₁ := of_mem_lazy_publicKeys hw hT₁
  have hst : w.2.2 = revealAllT T₁ (List.ofFn fun u : Fin N => pkCoords u).flatten
      (Hidden.State.init ∅) := congrArg (fun a => a.2.2) hw₁
  have hval : w.1 = fun u => tablePublicKey T₁ u := congrArg Prod.fst hw₁
  obtain ⟨hlog, hbase, -, henc, -⟩ := start_of_mem_publicKeys hw
  refine ⟨fun x _ => hbase x, ⟨hinj, fun u => ?_⟩, fun T hT => ?_,
    fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil,
    fun u key c hc => ?_⟩
  · have hmem : paramC u ∈ (List.ofFn fun u : Fin N => pkCoords u).flatten := by
      refine List.mem_flatten.mpr ⟨pkCoords u, List.mem_ofFn.mpr ⟨u, rfl⟩, ?_⟩
      unfold pkCoords
      simp
    rw [hst, revealAllT_known_of_mem (hinit T₁) hmem, hval]
    rfl
  · have hstT : w.2.2 = revealAllT T (List.ofFn fun u : Fin N => pkCoords u).flatten
        (Hidden.State.init ∅) := congrArg (fun a => a.2.2) (of_mem_lazy_publicKeys hw hT)
    intro c hc
    rw [hstT] at hc
    rcases isSome_known_revealAllT T _ _ c hc with hold | hmem
    · exact absurd hold (by simp [Hidden.State.init])
    · obtain ⟨cs, hcs, hc'⟩ := List.mem_flatten.mp hmem
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hcs
      exact pub_pkCoords u c hc'
  · change (w.2.2.known (encC u key c)).isSome = true at hc
    rw [henc] at hc
    exact absurd hc (by simp)

/-- **The invariant of the game holds once the public keys are revealed**, when they differ. -/
theorem linv_start {w : (Fin N → PublicKey) × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph)
      (sequenceFin fun u : Fin N => revealPublicKey u)).run
        ((State.init : State D Rng), Hidden.State.init ∅)))
    (hinj : Function.Injective w.1) : LInv w.1 ({}, w.2) :=
  ⟨kinv_start hw hinj, fun u m _ => (start_of_mem_publicKeys hw).2.2.2.2 u m .lo⟩

end leanSphincs.MultiUser.Core

end
