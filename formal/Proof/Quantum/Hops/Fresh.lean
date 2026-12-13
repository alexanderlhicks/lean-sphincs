/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Reparam
public import Proof.Quantum.Plant.Scan
public import Proof.Scheme.Uniform
public import Proof.Scheme.Code

/-!
# The unopened randomizer label

Changing a randomizer label leaves key generation, disconnected direct calls and
all signing requests for other messages unchanged. The signing statement tracks
the actual randomizer input rather than admitting every PRF input.
-/

@[expose] public section
open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumProof.Deferred
open QuantumGame Concrete
variable [Params] {B L : ℕ}

theorem simulate_eq {α : Type} {p : OracleComp HashesSpec α}
    {Q : HashesSpec.Domain → Prop} (hp : AllQueriesSatisfy p Q)
    (T U : AnalysisDom B → ShakeOutput) (he : ∀ i, Q i → tableImpl T i = tableImpl U i) :
    simulateQ (tableImpl T) p = simulateQ (tableImpl U) p := by
  induction p using OracleComp.inductionOn with
  | pure => rw [simulateQ_pure, simulateQ_pure]
  | query_bind i k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hp
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, he i hp.1]
    exact congrArg (fun f => tableImpl U i >>= f) (funext fun r => ih r (hp.2 r))

theorem sign_queries_at (sk : Seeded.SecretKey) (m : Message) :
    AllQueriesSatisfy (Seeded.sign sk m : OracleComp HashesSpec (Option Signature))
      (Sum.elim (fun x => x.length ∈ verifyInputLengths ∨
        x = randomizerHashInput sk.prf sk.parameter m) (IsSeedInput sk.seed)) := by
  let Q := Sum.elim (fun x : HashInput => x.length ∈ verifyInputLengths ∨
    x = randomizerHashInput sk.prf sk.parameter m) (IsSeedInput sk.seed)
  have hK : KeccakAdmits HashesSpec Q verifyInputLengths := keccakAdmits_hashes fun _ h => Or.inl h
  have hS : ShakeAdmits HashesSpec Q sk.seed :=
    shakeAdmits_hashes (isSeedInput_keygenHashInput · · sk.seed)
  have hR : AllQueriesSatisfy (oracleHash (randomizerHashInput sk.prf sk.parameter m) :
      OracleComp HashesSpec HashOutput) Q :=
    (allQueriesSatisfy_query_iff (spec := HashesSpec) (.inl _) _).2 (Or.inr rfl)
  have h132 : 132 ∈ verifyInputLengths := Finset.mem_insert_self _ _
  have hL := tweakLengths_subset_verifyInputLengths
  unfold Seeded.sign deriveRandomizer
  refine allQueriesSatisfy_bind
    (allQueriesSatisfy_bind hR fun _ => allQueriesSatisfy_pure _ _) fun base => ?_
  refine allQueriesSatisfy_bind (hK.signDigestLoop h132 sk m _ _) fun found => ?_
  rcases found with _ | ⟨randomness, _⟩
  · exact allQueriesSatisfy_pure _ _
  · refine allQueriesSatisfy_bind (hK.messageDigest h132 _ _ _ _) fun digest => ?_
    refine allQueriesSatisfy_bind (hK.forsOpen hL hS _ _ _) fun _ => ?_
    refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceDep _ fun lay =>
      hK.signLayer hL hS sk rfl _ lay) fun layers => ?_
    cases layers <;> exact allQueriesSatisfy_pure _ _

theorem offset (k : HashOutput) (p : PublicParameter) (m : Message) (i : Fin 96) :
    (randomizerHashInput k p m).getD (32 + i.val) 0 =
      (randomizerHashInput 0 p m).getD (32 + i.val) 0 := by
  have e (u : HashOutput) :
      (randomizerHashInput u p m).drop 32 = bytesLE hashBytes p ++ framedMessage m := by
    rw [randomizerHashInput, List.append_assoc, List.drop_left' (bytesLE_length 32 u)]
  have h := congrArg (fun b => b[i.val]?) ((e k).trans (e 0).symm)
  simp only [List.getElem?_drop] at h
  simp only [List.getD_eq_getElem?_getD, h]

theorem randomizer_route (p : PublicParameter) (m : Message) (k : HashOutput) :
    Reparam.keccak k (domCell B .keccak (randomizerHashInput k p m)) =
      some (randomizerRole p m) := by
  have h := isPrfInput_randomizerHashInput k p m
  rw [domCell_of_le .keccak (by have := h.1; omega)]
  simp only [Reparam.keccak, keyedRole, addressOf_bytes, h.1, h.2, and_self, ↓reduceIte,
    randomizerRole, offset]

theorem role_inj {p p' : PublicParameter} {m m' : Message}
    (h : randomizerRole p m = randomizerRole p' m') : m = m' := by
  have he := Reparam.keccak_unique (B := 0) 0 _ _ _ (randomizer_route p m 0)
    ((randomizer_route p' m' 0).trans (congrArg some h.symm))
  have hx := congrArg (fun y : AnalysisDom 0 => y.2.bytes) he
  rw [domCell_of_le .keccak (by rw [(isPrfInput_randomizerHashInput _ _ _).1]; decide),
    domCell_of_le .keccak (by rw [(isPrfInput_randomizerHashInput _ _ _).1]; decide),
    addressOf_bytes, addressOf_bytes] at hx
  exact (Security.randomizerHashInput_injective hx).2.2


def install (p : PublicParameter) (m : Message) (y : ShakeOutput) (d : SeededReg B) :
    SeededReg B :=
  (d.1, Function.update d.2.1 (randomizerRole p m) y, d.2.2)

variable (p : PublicParameter) (m : Message) (y : ShakeOutput) (d : SeededReg B)

theorem view (x : AnalysisDom B)
    (h : keyedRole d.1 (keyPrf (d.2.1 keysRole)) x ≠ some (randomizerRole p m)) :
    (install p m y d).view x = d.view x := by
  have hk : keysRole ≠ randomizerRole p m := by simp [keysRole, randomizerRole]
  simp only [SeededReg.view, honestTable, install, Function.update_of_ne hk]
  split
  · rename_i r hr
    exact Function.update_of_ne (fun e => h (hr.trans (congrArg some e))) _ _
  · rfl

theorem shake (x : HashInput) :
    (install p m y d).view (domCell B .shake x) = d.view (domCell B .shake x) := by
  apply view
  simp only [domCell, keyedRole, randomizerRole]
  split <;> simp

theorem verify (x : HashInput) (hx : x.length ∈ verifyInputLengths) :
    (install p m y d).view (domCell B .keccak x) = d.view (domCell B .keccak x) := by
  have hn : x.length ≠ 128 := fun he =>
    seed_prf_lengths_notMem_verifyInputLengths.2 (he ▸ hx)
  apply view
  by_cases h : x.length ≤ max B 688
  · rw [domCell_of_le .keccak h]
    simp [keyedRole, addressOf_bytes, hn]
  · simp [domCell, h, keyedRole, Address.bytes]

theorem keys : (install p m y d).keys = d.keys := by
  apply simulate_eq (keygenFromSeed_queries d.1)
  rintro (x | x) h
  · exact congrArg lowAnswer (verify p m y d x (tweakLengths_subset_verifyInputLengths h))
  · exact shake p m y d x

theorem other (p' : PublicParameter) (m' : Message) (k : HashOutput) (hn : m' ≠ m) :
    (install p m y d).view (domCell B .keccak (randomizerHashInput k p' m')) =
      d.view (domCell B .keccak (randomizerHashInput k p' m')) := by
  apply view
  intro h
  have hr := isPrfInput_randomizerHashInput k p' m'
  rw [domCell_of_le .keccak (by have := hr.1; omega)] at h
  simp only [keyedRole, addressOf_bytes] at h
  split at h
  · simp only [offset] at h
    exact hn (role_inj (Option.some.inj h))
  · contradiction

theorem reply (m' : Message) (hn : m' ≠ m) :
    (install p m y d).reply m' = d.reply m' := by
  rw [SeededReg.reply, SeededReg.reply, keys]
  refine simulate_eq (sign_queries_at d.keys.2 m') (install p m y d).view d.view ?_
  rintro (x | x) h
  · apply congrArg lowAnswer
    rcases h with hx | hx
    · exact verify p m y d x hx
    · subst x
      exact other p m y d _ _ _ hn
  · exact shake p m y d x


theorem start_other (pk : PublicKey) (m' : Message) (hn : m' ≠ m) :
    scanStart pk (install p m y d).2.1 m' = scanStart pk d.2.1 m' := by
  have ne : randomizerRole pk.parameter m' ≠ randomizerRole p m := fun h => hn (role_inj h)
  simp only [scanStart, install, Function.update_of_ne ne]

theorem stopped (pk : PublicKey) (h : SlotHistory) (m' : Message) (hn : m' ≠ m) :
    (install p m y d).stopReply L pk h m' = d.stopReply L pk h m' := by
  simp only [SeededReg.stopReply, reply p m y d m' hn, start_other p m y d pk m' hn,
    landsWithin, ScanBank.view]
  rfl

def put (p : PublicParameter) (m : Message) (y : ShakeOutput) (z : ExchangeReg B L) :
    ExchangeReg B L := (install p m y z.1, z.2)

variable (z : ExchangeReg B L)

theorem put_exchange (pk : PublicKey) (h : SlotHistory) (m' : Message) (hn : m' ≠ m) :
    exchangeAt pk h m' (put p m y z) = put p m y (exchangeAt pk h m' z) := by
  unfold exchangeAt
  split
  · rename_i he
    have e := start_other p m y z.1 pk m' hn
    simp only [put, exchangePerm, Equiv.coe_fn_mk, e]
    rfl
  · rfl

theorem cut (pk : PublicKey) (h : SlotHistory) (m' : Message) (hn : m' ≠ m) :
    cutReply pk h m' (put p m y z) = cutReply pk h m' z := by
  rw [cutReply, cutReply, put_exchange p m y z pk h m' hn]
  exact stopped p m y _ pk h m' hn

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
open Completeness

theorem uniform_start :
    (uniformOfFintype ShakeOutput).map (fun u => truncateHashBE (lowAnswer u)) =
      uniformOfFintype Randomness := by
  let e := Function.Involutive.toPerm reverseBytes reverseBytes_reverseBytes
  let s := splitHashOutputEquiv digestBits digestBits_le_output
  have f : (fun u => truncateHashBE (lowAnswer u)) =
      e ∘ Prod.fst ∘ s ∘ Prod.fst ∘ splitAnswer := by
    funext u
    exact truncateHashBE_eq _
  rw [f, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp,
    uniformOfFintype_map_equiv, map_fst_uniformOfFintype, uniformOfFintype_map_equiv,
    map_fst_uniformOfFintype, uniformOfFintype_map_equiv]

def tag (m : Message) (z : ExchangeReg B L) := randomizerRole z.1.keys.1.parameter m

def refresh (m : Message) (x : ExchangeReg B L × ShakeOutput) : ExchangeReg B L × ShakeOutput :=
  (put x.1.1.keys.1.parameter m x.2 x.1, x.1.1.2.1 (tag m x.1))

theorem refresh_twice : Function.Involutive (refresh (B := B) (L := L) m) := by
  rintro ⟨z,u⟩
  simp only [refresh, put, tag, keys]
  simp [install]

/-- Any observation invariant under refreshing the label of the next message is
independent of its actual big-endian scan start, including when the public key
determines the label to refresh. -/
theorem joint_law {α : Type} (f : ExchangeReg B L → α)
    (hf : ∀ z y, f (put z.1.keys.1.parameter m y z) = f z) :
    (cutGameClassicalLaw B L).map (fun z => (f z, scanStart z.1.keys.1 z.1.2.1 m)) =
      (cutGameClassicalLaw B L).bind fun z =>
        (uniformOfFintype Randomness).map (fun r => (f z,r)) := by
  classical
  let g := fun z : ExchangeReg B L => (f z, scanStart z.1.keys.1 z.1.2.1 m)
  let e := (refresh_twice (B := B) (L := L) m).toPerm
  have he : (fun x : ExchangeReg B L × ShakeOutput => (f x.1, truncateHashBE (lowAnswer x.2))) =
      g ∘ Prod.fst ∘ e := by
    funext ⟨z,u⟩
    change (f z, truncateHashBE (lowAnswer u)) =
      (f (put z.1.keys.1.parameter m u z), scanStart (install z.1.keys.1.parameter m u z.1).keys.1
        (install z.1.keys.1.parameter m u z.1).2.1 m)
    rw [hf, keys]
    simp [install, scanStart]
  rw [cutGameClassicalLaw, ← uniform_start]
  simp only [PMF.map_comp, Function.comp_def]
  rw [bind_map_uniformOfFintype (g := fun z u => (f z, truncateHashBE (lowAnswer u))),
    he, ← PMF.map_comp, ← PMF.map_comp, uniformOfFintype_map_equiv, map_fst_uniformOfFintype]

theorem replay (pk : PublicKey) (h : SlotHistory) (hn : ¬h.Signed m) :
    exchState pk h (put p m y z) = put p m y (exchState pk h z) := by
  rcases h with ⟨log⟩
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton log e ih =>
    rcases e with ⟨a,σ⟩
    let g := SlotHistory.mk log
    have hm : (SlotHistory.mk (log ++ [⟨a,σ⟩])).messages =
        if g.Signed a then g.messages else g.messages ++ [a] := by
      simp [SlotHistory.messages, SlotHistory.Signed, g, List.foldl_append]
      rfl
    have hboth : ¬g.Signed m ∧ a ≠ m := by
      unfold SlotHistory.Signed at hn
      rw [hm] at hn
      split at hn
      · rename_i ha
        exact ⟨hn,fun e => hn (e ▸ ha : g.Signed m)⟩
      · simp only [List.mem_append, List.mem_singleton, not_or] at hn
        exact ⟨hn.1,Ne.symm hn.2⟩
    rw [exchState_record pk g, exchState_record pk g, ih hboth.1,
      put_exchange _ _ _ _ _ _ _ hboth.2]

theorem labels (pk : PublicKey) (h : SlotHistory) :
    (exchState pk h z).1.2.1 = z.1.2.1 := by
  rcases h with ⟨log⟩
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton log e ih =>
    rcases e with ⟨a,σ⟩
    rw [exchState_record pk ⟨log⟩]
    unfold exchangeAt
    split <;> exact ih

/-- All direct hash tables and other signing replies at all histories before the
first request for `m`. A table fixes the coherent XOR action on any workspace. -/
structure Prefix (B L : ℕ) (m : Message) where
  pk : PublicKey
  direct : {h : SlotHistory // ¬h.Signed m} → AnalysisDom B → ShakeOutput
  otherReply : {h : SlotHistory // ¬h.Signed m} → {a : Message // a ≠ m} → SignReply
  bank : Bank L

def before (m : Message) (z : ExchangeReg B L) : Prefix B L m where
  pk := z.1.keys.1
  direct h := (exchState z.1.keys.1 h.1 z).1.2.2
  otherReply h a := cutReply z.1.keys.1 h.1 a.1 (exchState z.1.keys.1 h.1 z)
  bank := z.2

theorem before_put : before m (put p m y z) = before m z := by
  have hk : (put p m y z).1.keys = z.1.keys := keys p m y z.1
  have hd (h : {h : SlotHistory // ¬h.Signed m}) :
      exchState z.1.keys.1 h.1 (put p m y z) = put p m y (exchState z.1.keys.1 h.1 z) :=
    replay p m y z _ _ h.2
  have hc (h : {h : SlotHistory // ¬h.Signed m}) (a : {a : Message // a ≠ m}) :=
    cut p m y (exchState z.1.keys.1 h.1 z) z.1.keys.1 h.1 a.1 a.2
  simp only [before, hk, hd, hc]
  rfl

/-- Joint distribution with the actual start at the current exchanged register.
The observation may use all the earlier tables and replies together. -/
theorem prefix_law {α : Type} (f : Prefix B L m → α) (h : SlotHistory) :
    (cutGameClassicalLaw B L).map (fun z => (f (before m z),
      scanStart z.1.keys.1 (exchState z.1.keys.1 h z).1.2.1 m)) =
      (cutGameClassicalLaw B L).bind fun z =>
        (uniformOfFintype Randomness).map (fun r => (f (before m z),r)) := by
  simp_rw [labels]
  exact joint_law m (fun z => f (before m z)) (fun d w => congrArg f (before_put _ m w d))

theorem key_label (s : MasterSeed) :
    keyedRole s 0 (domCell B .shake (keygenHashInput keyTag .keys s)) = some keysRole := by
  have h := isSeedInput_keygenHashInput keyTag .keys s
  rw [domCell_of_le .shake (by have := h.1; omega)]
  simp only [keyedRole, addressOf_bytes, h.1, h.2, and_self, ↓reduceIte, keysRole]
  congr 2
  funext i
  have e (a : MasterSeed) :
      (keygenHashInput keyTag .keys a).take 40 =
        bytesLE hashBytes keyTag ++ fieldBytes (keygenDomainFields .keys) := by
    unfold keygenHashInput
    exact List.take_left' (by simp [bytesLE, fieldBytes_length, hashBytes_eq])
  have he := congrArg (fun b => b[i.val]?) ((e s).trans (e 0).symm)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_take, i.isLt] using
    congrArg (fun o => o.getD 0) he

theorem prf : d.keys.2.prf = keyPrf (d.2.1 keysRole) := by
  rw [SeededReg.keys, keygenAt_snd_prf]
  have he : keyedRole d.1 (keyPrf (d.2.1 keysRole))
      (domCell B .shake (keygenHashInput keyTag .keys d.1)) = some keysRole :=
    key_label _
  simp only [SeededReg.view, honestTable, he]

def actualStart (d : SeededReg B) (m : Message) : Randomness :=
  Id.run (simulateQ (tableImpl d.view)
    (deriveRandomizer d.keys.2.prf d.keys.2.parameter m : OracleComp HashesSpec Randomness))

theorem start_eq : actualStart d m = scanStart d.keys.1 d.2.1 m := by
  have hp : d.keys.2.parameter = d.keys.1.parameter :=
    (keygenAt_snd_parameter d.view d.1).trans (keygenAt_fst_parameter d.view d.1).symm
  have he : keyedRole d.1 (keyPrf (d.2.1 keysRole)) (domCell B .keccak
      (randomizerHashInput (keyPrf (d.2.1 keysRole)) d.keys.1.parameter m)) =
        some (randomizerRole d.keys.1.parameter m) := randomizer_route _ _ _
  unfold actualStart deriveRandomizer
  rw [prf, hp, simulateQ_bind]
  change truncateHashBE (lowAnswer (d.view (domCell B .keccak
    (randomizerHashInput (keyPrf (d.2.1 keysRole)) d.keys.1.parameter m)))) = _
  simp only [SeededReg.view, honestTable, he, scanStart]

theorem actualStart_law {α : Type} (f : Prefix B L m → α) :
    (cutGameClassicalLaw B L).map (fun z => (f (before m z), actualStart z.1 m)) =
      (cutGameClassicalLaw B L).bind fun z =>
        (uniformOfFintype Randomness).map (fun r => (f (before m z),r)) := by
  simp_rw [start_eq]
  exact prefix_law m f ⟨[]⟩

end leanSphincs.QuantumProof.Deferred
