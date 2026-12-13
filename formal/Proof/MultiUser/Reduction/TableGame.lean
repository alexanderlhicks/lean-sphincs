module

public import Proof.MultiUser.Reduction.Translate
public import Proof.MultiUser.Reduction.BridgeKeys
public import Proof.MultiUser.Simulator.Bound

@[expose] public section

/-!
# The game of a table

`seededGame qH A seeds` (`Reduction/Game.lean`) is the game of `N` keys from their seeds: generate
the keys, play with the secret keys. `tableGame qH A` is the game with the keys of the table: reveal
the public keys, play with the reveals (`keysImpl`). It returns `none` at once when two users have the
same public key.

`labelledImpl T` is the unified-oracle world in which the input of every node is answered by its
label in `T`, every other input lazily. Under a good table (`Good`), the game of the table under the
labelled oracle (`Sim.refImpl`) is the game from the seeds of the table under `labelledImpl T`
(`simulateQ_tableGame`).
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden RandomOracleModel

variable [Params] {N : ℕ}

/-- The game with the keys of the table, with the public keys: `none` when two users have the same
public key. -/
noncomputable def tableGame (qH : ℕ) (A : Main N) :
    KeyProg N (Option ((Fin N → PublicKey) × Outcome N)) := do
  let pk ← sequenceFin fun u : Fin N => revealPublicKey u
  if Function.Injective pk then
    (fun o => some (pk, o)) <$> simulateQ keysImpl (play qH A pk)
  else pure none

/-- The unified-oracle world when the input of every node is answered by its label in the table,
every other input lazily. -/
noncomputable def labelledImpl (T : Table N) :
    QueryImpl UWorld (StateT (Eager.Cache D Rng) ProbComp) := ⟨fun
  | .inl n => Eager.sampleStep n
  | .inr x => @dite _ (∃ b, build T b = x) (Classical.propDecidable _)
    (fun h => pure (label T h.choose)) fun _ => Eager.hashStep x⟩

theorem labelledImpl_build {T : Table N} (hT : Good T) (b : Node N) :
    labelledImpl T (.inr (build T b)) = pure (label T b) := by
  have h : ∃ b', build T b' = build T b := ⟨b, rfl⟩
  change @dite _ (∃ b', build T b' = build T b) (Classical.propDecidable _)
    (fun h => pure (label T h.choose)) (fun _ => Eager.hashStep (build T b)) = _
  rw [dite_eq_left h, injective_build hT h.choose_spec]

/-- The labelled oracle answers the reveals by the table. -/
theorem refImpl_reveal (T : Table N) (c : Coord N) :
    refImpl (builder N).graph T (.inr (.inl c)) = pure (T c) := rfl

/-- **The queries of the game, by reveals and with secret keys.** Under a good table the labelled
oracle answers the queries with the keys of the table as the oracle that answers the nodes by their
labels answers them with the secret keys of the table. -/
theorem simulateQ_keysImpl {T : Table N} (hT : Good T) {α : Type}
    (X : OracleComp (GameSpec N) α) :
    simulateQ (refImpl (builder N).graph T) (simulateQ keysImpl X) =
      simulateQ (labelledImpl T) (simulateQ (realImpl fun u => tableSecretKey T u) X) := by
  rw [simulateQ_comp, simulateQ_comp]
  refine congrArg (fun h => simulateQ h X) (QueryImpl.ext fun t => ?_)
  rcases t with (n | x) | ⟨u, message⟩ | ⟨u, index, sel⟩
  · exact (simulateQ_spec_query _ _).trans
      (simulateQ_spec_query (labelledImpl T) (.inl n)).symm
  · exact (simulateQ_spec_query _ _).trans
      (simulateQ_spec_query (labelledImpl T) (.inr x)).symm
  · exact (simulateQ_revealWalk _ (refImpl_reveal T) u message).trans
      (simulateQ_deriveRandomizer _ hT (labelledImpl_build hT) u message).symm
  · exact (simulateQ_revealTail _ (refImpl_reveal T) u index sel).trans
      (simulateQ_signTail _ hT (labelledImpl_build hT) u index sel).symm

/-- **The game of a table is the game from its seeds.** Under a good table the game with the keys of
the table, under the labelled oracle, is the game from the seeds of the table under the oracle that
answers the nodes by their labels, with the public keys of the table. -/
theorem simulateQ_tableGame {T : Table N} (hT : Good T) (qH : ℕ) (A : Main N) :
    simulateQ (refImpl (builder N).graph T) (tableGame qH A) =
      (fun o => some (fun u => tablePublicKey T u, o)) <$>
        simulateQ (labelledImpl T) (seededGame qH A (seed T)) := by
  have hinj : Function.Injective fun u => tablePublicKey T u := injective_tablePublicKey hT
  unfold tableGame seededGame
  rw [simulateQ_bind, simulateQ_sequenceFin]
  simp only [simulateQ_revealPublicKey _ (refImpl_reveal T)]
  rw [sequenceFin_pure, pure_bind, ite_eq_left hinj, simulateQ_map, simulateQ_keysImpl hT,
    simulateQ_bind, ← sequenceFin_eq_mOfFn, simulateQ_sequenceFin]
  simp only [simulateQ_keygenFromSeed _ hT (labelledImpl_build hT)]
  rw [sequenceFin_pure, pure_bind]

end leanSphincs.MultiUser.Core

end
