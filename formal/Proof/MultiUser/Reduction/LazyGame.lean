module

public import Proof.MultiUser.Reduction.Won
public import Proof.MultiUser.Reduction.SignFrame

@[expose] public section

/-!
# The game with revealed keys, under the lazy table

`tableGame qH A` reveals the public keys and then plays with the reveals (`keysImpl`). Under the
simulator with the lazy table (`lazySim`), every query of the game is answered by `lazyGame`: the
queries of the world are a sample or a hash call of the simulator, the two queries to the keys are
the reveals of `revealWalk` and `revealTail`.

The queries of the adversary and the hash calls of the verification are then steps of one handler
on the state of the game and of the simulator: `lazyStack qH pk` and `lazyWorld qH`, the handlers
`coverStack` and `coverWorld` of `Reduction/SignFrame.lean` for the simulator `lazyGame`.

`expectedValue_lazy_tableGame` rewrites the right side of `average_seededGame_le_event`: the reveal
of the public keys, then (when they are different) the game with these keys under `lazyGame`;
`expectedValue_lazy_tableGame_stack` writes the game as the run of the adversary under `lazyStack`
followed by the verification under `lazyWorld`.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden RandomOracleModel

variable [Params] {N : ℕ}

/-- The queries of the game with revealed keys, answered by the simulator with the lazy table. -/
noncomputable def lazyGame : QueryImpl (GameSpec N) (StateT (SimState N) ProbComp) :=
  ⟨fun t => simulateQ (lazySim (builder N).graph) (keysImpl t)⟩

/-- The game with revealed keys under the simulator is the game under `lazyGame`. -/
theorem simulateQ_lazyGame {α : Type} (X : OracleComp (GameSpec N) α) :
    simulateQ (lazySim (builder N).graph) (simulateQ keysImpl X) = simulateQ lazyGame X := by
  rw [simulateQ_comp]
  rfl

theorem lazyGame_sample (n : ℕ) :
    lazyGame (N := N) (.inl (.inl n)) = lazySample (builder N).graph n :=
  simulateQ_spec_query _ _

theorem lazyGame_hash (x : D) : lazyGame (N := N) (.inl (.inr x)) = lazyHash (builder N).graph x :=
  simulateQ_spec_query _ _

theorem lazyGame_walk (u : Fin N) (message : Message) :
    lazyGame (.inr (.inl (u, message))) =
      simulateQ (lazySim (builder N).graph) (revealWalk u message) := rfl

theorem lazyGame_tail (u : Fin N) (index : Index) (sel : Sel) :
    lazyGame (.inr (.inr (u, index, sel))) =
      simulateQ (lazySim (builder N).graph) (revealTail u index sel) := rfl

theorem simulateQ_lazyGame_askWalk (u : Fin N) (message : Message) :
    simulateQ lazyGame (askWalk u message) =
      simulateQ (lazySim (builder N).graph) (revealWalk u message) :=
  simulateQ_spec_query _ _

theorem simulateQ_lazyGame_askTail (u : Fin N) (index : Index) (sel : Sel) :
    simulateQ lazyGame (askTail u index sel) =
      simulateQ (lazySim (builder N).graph) (revealTail u index sel) :=
  simulateQ_spec_query _ _

/-! ## The handlers of the game -/

/-- The queries of the adversary, answered by the game with revealed keys and the lazy table: a
handler on the state of the game and of the simulator (`coverStack` for `lazyGame`). -/
noncomputable abbrev lazyStack (qH : ℕ) (pk : Fin N → PublicKey) :
    QueryImpl (UWorld + SignSpec N) (StateT (GameState N × SimState N) ProbComp) :=
  coverStack lazyGame qH pk

/-- The hash calls and samples of the verification, answered in the same way (`coverWorld` for
`lazyGame`). -/
noncomputable abbrev lazyWorld (qH : ℕ) :
    QueryImpl UWorld (StateT (GameState N × SimState N) ProbComp) :=
  coverWorld lazyGame qH

/-- A sample of the adversary or of the verification. -/
theorem lazyWorld_sample_run (qH n : ℕ) (g : GameState N) (z : SimState N) :
    (lazyWorld qH (.inl n)).run (g, z) =
      (fun w : Fin (n + 1) × SimState N => (w.1, (g, w.2))) <$>
        (lazySample (builder N).graph n).run z := by
  rw [coverWorld_sample_run, lazyGame_sample]

/-- A hash call of the adversary or of the verification: within the budget, a hash call with the
lazy table. -/
theorem lazyWorld_hash_run (qH : ℕ) (x : D) (g : GameState N) (z : SimState N) :
    (lazyWorld qH (.inr x)).run (g, z) =
      if g.hashes < qH then
        (fun w : Rng × SimState N =>
            (w.1, (({ g with hashes := g.hashes + 1 } : GameState N), w.2))) <$>
          (lazyHash (builder N).graph x).run z
      else pure (default, (({ g with over := true } : GameState N), z)) := by
  rw [coverWorld_hash_run, lazyGame_hash]

/-- A signing request: answered before, the same answer; otherwise a signature through the two
queries to the key, with the lazy table. -/
theorem lazyStack_sign_run (qH : ℕ) (pk : Fin N → PublicKey) (request : Fin N × Message)
    (g : GameState N) (z : SimState N) :
    (lazyStack qH pk (.inr request)).run (g, z) =
      match g.answer request with
      | some answer => pure (answer, (g, z))
      | none =>
        (fun w : Option (Signature × Index × Sel) × SimState N =>
            (w.1.map Prod.fst, (g.after request w.1, w.2))) <$>
          (simulateQ lazyGame (signVia (pk request.1) request.1 request.2)).run z :=
  coverStack_sign_run _ qH pk request g z

/-- **The game with given public keys, step by step**: the run of the adversary under
`lazyStack`, then the verification of its forgery under `lazyWorld`. -/
theorem expectedValue_lazy_play (qH : ℕ) (A : Main N) (pk : Fin N → PublicKey) (z : SimState N)
    (f : Outcome N × SimState N → ℝ≥0∞) :
    expectedValue ((simulateQ lazyGame (play qH A pk)).run z) f =
      expectedValue ((simulateQ (lazyStack qH pk) (A pk)).run ({}, z))
        fun a => expectedValue ((simulateQ (lazyWorld qH)
            (simulateQ uHash (verifyProg (pk a.1.1) a.1.2))).run a.2)
          fun b => f (((a.1, b.1), b.2.1), b.2.2) :=
  expectedValue_play lazyGame qH A pk z f

/-! ## The game with revealed keys -/

/-- **The game with revealed keys, under the lazy table, step by step**: the reveal of the public
keys, then the game with these keys under `lazyGame` if they are different. -/
theorem expectedValue_lazy_tableGame (qH : ℕ) (A : Main N) (z : SimState N)
    (f : Option ((Fin N → PublicKey) × Outcome N) × SimState N → ℝ≥0∞) :
    expectedValue ((simulateQ (lazySim (builder N).graph) (tableGame qH A)).run z) f =
      expectedValue ((simulateQ (lazySim (builder N).graph)
          (sequenceFin fun u : Fin N => revealPublicKey u)).run z)
        fun a => open Classical in
          if Function.Injective a.1 then
            expectedValue ((simulateQ lazyGame (play qH A a.1)).run a.2)
              fun b => f (some (a.1, b.1), b.2)
          else f (none, a.2) := by
  unfold tableGame
  rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]
  refine congrArg (expectedValue _) (funext fun a => ?_)
  by_cases hinj : Function.Injective a.1
  · rw [ite_eq_left hinj, ite_eq_left hinj, simulateQ_map, StateT.run_map, expectedValue_map,
      simulateQ_lazyGame]
  · rw [ite_eq_right hinj, ite_eq_right hinj, simulateQ_pure, StateT.run_pure, expectedValue_pure]

/-- **The game with revealed keys, under the lazy table, as the runs of the handlers**: the reveal
of the public keys; if they are different, the run of the adversary under `lazyStack` from the
initial state of the game, then the verification of its forgery under `lazyWorld`. -/
theorem expectedValue_lazy_tableGame_stack (qH : ℕ) (A : Main N) (z : SimState N)
    (f : Option ((Fin N → PublicKey) × Outcome N) × SimState N → ℝ≥0∞) :
    expectedValue ((simulateQ (lazySim (builder N).graph) (tableGame qH A)).run z) f =
      expectedValue ((simulateQ (lazySim (builder N).graph)
          (sequenceFin fun u : Fin N => revealPublicKey u)).run z)
        fun a => open Classical in
          if Function.Injective a.1 then
            expectedValue ((simulateQ (lazyStack qH a.1) (A a.1)).run ({}, a.2))
              fun b => expectedValue ((simulateQ (lazyWorld qH)
                  (simulateQ uHash (verifyProg (a.1 b.1.1) b.1.2))).run b.2)
                fun c => f (some (a.1, ((b.1, c.1), c.2.1)), c.2.2)
          else f (none, a.2) := by
  rw [expectedValue_lazy_tableGame]
  refine congrArg (expectedValue _) (funext fun a => ?_)
  split_ifs
  · exact expectedValue_lazy_play qH A a.1 a.2 _
  · rfl

end leanSphincs.MultiUser.Core

end
