module

public import Proof.MultiUser.Unified.Oracle
public import Proof.Rpm.TwoHashes
public import Proof.Classification.Tree

@[expose] public section

/-!
# The unified oracle as a Keccak-256 function and a SHAKE256 table

A function `H : HashFun` in place of the unified oracle is a Keccak-256 answer function
`keccakOf H` (the first component of `H` on Keccak-256 inputs) and a SHAKE256 table `tableOf H`
(the second component of `H` on SHAKE256 inputs). `toTable` answers the scheme's hash calls in
the one-oracle world of the single-user proof (`Scheme/Table.lean`): a SHAKE256 call is a dummy
Keccak-256 query, then the table's answer cut to the bytes the call reads.

* `evalH_eq_evalWithAnswerFn`: for every program, `evalH H oa` is the value of `simulateQ toTable oa`
  under `keccakOf H`, with the table `tableOf H`.
* `tableHom`: `simulateQ toTable` preserves both hash capabilities, so it sends each algorithm of the
  scheme to the same algorithm in the one-oracle world (`SchemeHom.map_*`); `evalH_keygenFromSeed`,
  `evalH_sign`, `evalH_verify` are the instances used by the soundness proof.
* `evalH_verify'`, `logH_verify`: the verifier only makes Keccak-256 calls, and the inputs it
  queries under `H` are those it queries under `keccakOf H`, tagged as Keccak-256 inputs.
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

variable [Params]

open Concrete Security Security.Natural

/-- The Keccak-256 answers of a function of the unified oracle. -/
def keccakOf (H : HashFun) : QueryImpl HashSpec Id := ⟨fun x => (H (.inl x)).1⟩

/-- The SHAKE256 answers of a function of the unified oracle, as a table. -/
abbrev tableOf (H : HashFun) : ShakeTable := ⟨fun x => (H (.inr x)).2⟩

/-- The scheme's hash calls in the one-oracle world: a Keccak-256 call is a query, a SHAKE256 call
is a dummy query of its input and the table's answer cut to the bytes it reads. -/
noncomputable def toTable [ShakeTable] : QueryImpl SchemeHashSpec (OracleComp HashSpec) := ⟨fun
  | .inl x => liftM (HashSpec.query x)
  | .inr call => shakePrefix call.2 <$> tableQuery call.1⟩

/-- The value of a program under `H` is the value of its one-oracle version under the Keccak-256
answers of `H`, with the SHAKE256 table of `H`. -/
theorem evalH_eq_evalWithAnswerFn {α : Type} (H : HashFun) (oa : OracleComp SchemeHashSpec α) :
    evalH H oa =
      letI : ShakeTable := tableOf H
      evalWithAnswerFn (keccakOf H) (simulateQ toTable oa) := by
  let _ : ShakeTable := tableOf H
  show simulateQ (hImpl H) oa = simulateQ (keccakOf H) (simulateQ toTable oa)
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  refine QueryImpl.ext fun call => ?_
  rcases call with x | call
  · show (H (.inl x)).1 = simulateQ (keccakOf H) (liftM (HashSpec.query x))
    rw [simulateQ_spec_query]
    rfl
  · show shakePrefix call.2 (H (.inr call.1)).2 =
      simulateQ (keccakOf H) (shakePrefix call.2 <$> tableQuery call.1)
    simp [tableQuery]
    rfl

/-- `simulateQ toTable` preserves both hash capabilities. -/
noncomputable def tableHom [ShakeTable] :
    SchemeHom (OracleComp SchemeHashSpec) (OracleComp HashSpec) where
  map := fun x => simulateQ toTable x
  map_pure := fun a => simulateQ_pure _ a
  map_bind := fun x f => simulateQ_bind _ x f
  map_hash := fun input => simulateQ_spec_query toTable (.inl input)
  map_shake := fun call => simulateQ_spec_query toTable (.inr call)

/-- The value of an algorithm under `H`, from its one-oracle version: `ob` is what `simulateQ
toTable` makes of `oa` (in practice, an instance of `tableHom.map_*`). -/
theorem evalH_of_table {α : Type} (H : HashFun) (oa : OracleComp SchemeHashSpec α)
    (ob : letI : ShakeTable := tableOf H; OracleComp HashSpec α)
    (h : letI : ShakeTable := tableOf H; simulateQ toTable oa = ob) :
    evalH H oa = evalWithAnswerFn (keccakOf H) ob := by
  rw [evalH_eq_evalWithAnswerFn]
  exact congrArg _ h

theorem evalH_keygenFromSeed (H : HashFun) (seed : MasterSeed) :
    evalH H (Seeded.keygenFromSeed seed) =
      letI : ShakeTable := tableOf H
      evalWithAnswerFn (keccakOf H)
        (Seeded.keygenFromSeed seed : OracleComp HashSpec (PublicKey × Seeded.SecretKey)) := by
  let _ : ShakeTable := tableOf H
  exact evalH_of_table H _ _ (tableHom.map_keygenFromSeed seed)

theorem evalH_sign (H : HashFun) (sk : Seeded.SecretKey) (message : Message) :
    evalH H (Seeded.sign sk message) =
      letI : ShakeTable := tableOf H
      evalWithAnswerFn (keccakOf H) (Seeded.sign sk message : OracleComp HashSpec (Option Signature)) := by
  let _ : ShakeTable := tableOf H
  exact evalH_of_table H _ _ (tableHom.map_sign sk message)

theorem evalH_verify (H : HashFun) (pk : PublicKey) (message : Message) (signature : Signature) :
    evalH H (Concrete.verify pk message signature) =
      evalWithAnswerFn (keccakOf H) (Concrete.verify pk message signature : OracleComp HashSpec Bool) := by
  let _ : ShakeTable := tableOf H
  exact evalH_of_table H _ _ (tableHom.map_verify pk message signature)

/-! ### Keccak-256-only programs -/

/-- A Keccak-256 query as a scheme hash call. -/
def liftKeccak : QueryImpl HashSpec (OracleComp SchemeHashSpec) := ⟨fun x =>
  liftM (SchemeHashSpec.query (.inl x))⟩

/-- A SHAKE256 capability of `OracleComp SchemeHashSpec` that makes a Keccak-256 query of the input
and answers from a fixed table: what `simulateQ liftKeccak` makes of `tableQuery`. -/
abbrev keccakShake (T : HashInput → ShakeOutput) : HasQuery ShakeCallSpec (OracleComp SchemeHashSpec) :=
  ⟨fun call => (fun _ => shakePrefix call.2 (T call.1)) <$> liftKeccak call.1⟩

/-- `simulateQ liftKeccak` preserves the Keccak-256 capability, and sends the one-oracle SHAKE256
calls to `keccakShake`. -/
noncomputable def keccakHom (T : HashInput → ShakeOutput) :
    @SchemeHom _ (OracleComp HashSpec) (OracleComp SchemeHashSpec) _ _ _
      (@shakeTableCall _ ⟨T⟩) inferInstance (keccakShake T) :=
  letI : ShakeTable := ⟨T⟩
  letI : HasQuery ShakeCallSpec (OracleComp SchemeHashSpec) := keccakShake T
  { map := fun x => simulateQ liftKeccak x
    map_pure := fun a => simulateQ_pure _ a
    map_bind := fun x f => simulateQ_bind _ x f
    map_hash := fun input => simulateQ_spec_query liftKeccak input
    map_shake := fun call => by
      show simulateQ liftKeccak (shakePrefix call.2 <$> tableQuery call.1) =
        (fun _ => shakePrefix call.2 (T call.1)) <$> liftKeccak call.1
      simp only [tableQuery, simulateQ_map, simulateQ_bind, simulateQ_pure]
      rw [show simulateQ liftKeccak (liftM (HashSpec.query call.1) : OracleComp HashSpec HashOutput) =
        liftKeccak call.1 from simulateQ_spec_query liftKeccak call.1]
      simp only [bind_pure_comp]
      rfl }

/-- The verifier over the scheme's hash calls is its Keccak-256 version lifted. -/
theorem verify_eq_liftKeccak (pk : PublicKey) (message : Message) (signature : Signature) :
    (Concrete.verify pk message signature : OracleComp SchemeHashSpec Bool) =
      simulateQ liftKeccak (Concrete.verify pk message signature : OracleComp HashSpec Bool) :=
  ((@SchemeHom.map_verify _ _ _ _ _ _ (@shakeTableCall _ ⟨fun _ => 0⟩) inferInstance
    (keccakShake fun _ => 0) (keccakHom fun _ => 0) pk message signature)).symm

theorem logH_query_bind {α : Type} (H : HashFun) (call : SchemeHashSpec.Domain)
    (next : SchemeHashSpec.Range call → OracleComp SchemeHashSpec α) :
    logH H ((liftM (SchemeHashSpec.query call) : OracleComp SchemeHashSpec _) >>= next) =
      callInput call :: logH H (next (hImpl H call)) := by
  simp [logH]
  rfl

theorem evalH_liftKeccak {α : Type} (H : HashFun) (ob : OracleComp HashSpec α) :
    evalH H (simulateQ liftKeccak ob) = evalWithAnswerFn (keccakOf H) ob := by
  induction ob using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind input rest ih =>
      rw [simulateQ_bind, evalWithAnswerFn_bind, evalH, simulateQ_bind]
      rw [show simulateQ liftKeccak (liftM (HashSpec.query input) : OracleComp HashSpec HashOutput) =
        liftKeccak input from simulateQ_spec_query liftKeccak input]
      rw [show evalWithAnswerFn (keccakOf H) (liftM (HashSpec.query input) : OracleComp HashSpec HashOutput) =
        keccakOf H input from simulateQ_spec_query (keccakOf H) input]
      rw [← ih]
      rw [show simulateQ (hImpl H) (liftKeccak input) = keccakOf H input from
        simulateQ_spec_query (hImpl H) (.inl input)]
      rfl

theorem logH_liftKeccak {α : Type} (H : HashFun) (ob : OracleComp HashSpec α) :
    logH H (simulateQ liftKeccak ob) = (queriedInputs (keccakOf H) ob).map Sum.inl := by
  induction ob using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind input rest ih =>
      rw [simulateQ_bind, queriedInputs_query_bind]
      rw [show simulateQ liftKeccak (liftM (HashSpec.query input) : OracleComp HashSpec HashOutput) =
        liftKeccak input from simulateQ_spec_query liftKeccak input]
      rw [List.map_cons, ← ih]
      exact logH_query_bind H (.inl input) _

/-- The verifier's value under `H` is its value under the Keccak-256 answers of `H`. -/
theorem evalH_verify' (H : HashFun) (pk : PublicKey) (message : Message) (signature : Signature) :
    evalH H (Concrete.verify pk message signature) =
      evalWithAnswerFn (keccakOf H) (Concrete.verify pk message signature : OracleComp HashSpec Bool) := by
  rw [verify_eq_liftKeccak, evalH_liftKeccak]

/-- The inputs the verifier queries under `H`: those it queries under the Keccak-256 answers of
`H`, as Keccak-256 inputs. -/
theorem logH_verify (H : HashFun) (pk : PublicKey) (message : Message) (signature : Signature) :
    logH H (Concrete.verify pk message signature) =
      (queriedInputs (keccakOf H)
        (Concrete.verify pk message signature : OracleComp HashSpec Bool)).map Sum.inl := by
  rw [verify_eq_liftKeccak, logH_liftKeccak]

end leanSphincs.MultiUser.Core

end
