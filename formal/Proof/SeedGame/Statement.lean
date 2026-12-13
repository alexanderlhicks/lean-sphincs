module

public import Proof.Rom.Game

@[expose] public section

/-!
# Proof of seed: the statement

A uniform seed `s` gives the public key `pk = Gen(s)`. The adversary gets `pk`, the two random oracles and
a signing oracle for `s`, and outputs a seed `x`; it wins when `Gen(x) = pk`. Every hash call of the game
counts, those of the final `Gen(x)` included.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.SeedGame

variable [Params]

/-- An adversary: from the public key, with its oracles, it outputs a seed. -/
structure Adversary where
  main : PublicKey → OracleComp (HashWorld + SigningSpec) MasterSeed

/-- The adversary's oracles: randomness, the two hash oracles, and signing with `sk`. -/
noncomputable def oracles (sk : Seeded.SecretKey) :
    QueryImpl (HashWorld + SigningSpec) (OracleComp HashWorld) :=
  QueryImpl.ofLift HashWorld (OracleComp HashWorld) +
    (⟨fun message => liftM (Seeded.sign sk message : OracleComp HashesSpec (Option Signature))⟩ :
      QueryImpl SigningSpec (OracleComp HashWorld))

/-- The game: whether the adversary's seed `x` gives the public key. -/
noncomputable def game (adversary : Adversary) : OracleComp HashWorld Bool := do
  let s ← liftM sampleMasterSeed
  let (pk, sk) ← liftM (Seeded.keygenFromSeed s : OracleComp HashesSpec (PublicKey × Seeded.SecretKey))
  let x ← simulateQ (oracles sk) (adversary.main pk)
  let (pk', _) ← liftM (Seeded.keygenFromSeed x : OracleComp HashesSpec (PublicKey × Seeded.SecretKey))
  return decide (pk' = pk)

/-- The game under the two random oracles: the result, and the number of hash queries of all parties. -/
noncomputable def experiment (adversary : Adversary) : ProbComp (Bool × Nat) :=
  (simulateQ Game.countedOracle (game adversary)).run.run' ∅

noncomputable def advantage (adversary : Adversary) : ℝ≥0∞ :=
  Pr{let run ← experiment adversary}[run.1 = true]

/-- Every run makes at most `q` hash queries, to Keccak-256 and SHAKE256 together. -/
def QueryBound (adversary : Adversary) (q : Nat) : Prop :=
  ∀ run ∈ support (experiment adversary), run.2 ≤ q

/-- `bits` bits of security: within `q` hash queries, an adversary wins with probability at most `q / 2^bits`. -/
def SeedSecure (bits : Nat) : Prop :=
  ∀ q adversary, QueryBound adversary q → advantage adversary ≤ q / 2 ^ bits

end leanSphincs.SeedGame
