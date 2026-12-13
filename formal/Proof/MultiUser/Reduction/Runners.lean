module

public import Proof.MultiUser.Reduction.Game
public import Proof.MultiUser.Unified.Bridge
public import Proof.MultiUser.Infrastructure.Coupled
public import Proof.Transfer.AdvBudget

@[expose] public section

/-!
# The game of the model and the game of the reduction, run query by query

The game of the model is the random-oracle game of `N` users of `Rpm.scheme` (`romGame`), its
queries answered through `splitImpl` by the unified lazy oracle. Its adversary phase runs in
`WriterT` (the log of the signing requests, repeats included); `modelRunner` runs it from a log and a
cache. `verifyRunner` runs a computation of the unified world (the verification) from a log and a
cache. `gameRunner sk` runs the game of the reduction (`play`, with the secret keys `sk`) from its
state and a cache.

The adversary of the model asks the queries of `SWorld + SignSpec N`; in the game of the reduction
they become queries of `UWorld + SignSpec N` through `splitAdv` (`uMain`), and are answered by the
handlers of the game (`gameOracles`).

`expectedValue_run_le_of_budget` is the coupling of two runs of one computation that makes queries
of cost at most `b` on every path: a relation indexed by the remaining budget that every query of
cost at most the budget keeps (with the budget decreased by its cost) transfers an inequality of
the final values to the runs.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open leanSphincs.MultiUser RandomOracleModel Transfer Model

variable [Params] {N : ℕ}

/-! ## A coupling under a path-wise budget -/

section Coupling

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {m₁ m₂ : Type → Type} [Monad m₁] [LawfulMonad m₁]
  [Monad m₂] [LawfulMonad m₂] {σ₁ σ₂ α : Type}

/-- **Two runs of one computation under a path-wise budget.** -/
theorem expectedValue_run_le_of_budget (D₁ : Runner m₁ σ₁) (D₂ : Runner m₂ σ₂)
    (h₁ : QueryImpl spec m₁) (h₂ : QueryImpl spec m₂) (cost : ι → ℕ) (R : ℕ → σ₁ → σ₂ → Prop)
    (hstep : ∀ t b s₁ s₂, R b s₁ s₂ → cost t ≤ b →
      ∃ J : ProbComp (spec.Range t × σ₁ × σ₂),
        (∀ f : spec.Range t × σ₁ → ℝ≥0∞,
          expectedValue (D₁.run (h₁ t) s₁) f = expectedValue J fun j => f (j.1, j.2.1)) ∧
        (∀ f : spec.Range t × σ₂ → ℝ≥0∞,
          expectedValue (D₂.run (h₂ t) s₂) f = expectedValue J fun j => f (j.1, j.2.2)) ∧
        ∀ j ∈ support J, R (b - cost t) j.2.1 j.2.2)
    (g₁ : α × σ₁ → ℝ≥0∞) (g₂ : α × σ₂ → ℝ≥0∞)
    (hg : ∀ a b s₁ s₂, R b s₁ s₂ → g₁ (a, s₁) ≤ g₂ (a, s₂))
    (oa : OracleComp spec α) (b : ℕ) (hb : QueryCostAtMost oa cost b) (s₁ : σ₁) (s₂ : σ₂)
    (hR : R b s₁ s₂) :
    expectedValue (D₁.run (simulateQ h₁ oa) s₁) g₁ ≤
      expectedValue (D₂.run (simulateQ h₂ oa) s₂) g₂ := by
  induction oa using OracleComp.inductionOn generalizing b s₁ s₂ with
  | pure x =>
    rw [simulateQ_pure, simulateQ_pure, D₁.run_pure, D₂.run_pure, expectedValue_pure,
      expectedValue_pure]
    exact hg x b s₁ s₂ hR
  | query_bind t oa ih =>
    rw [isWeightBound_query_bind_iff] at hb
    rw [D₁.run_simulateQ_query_bind, D₂.run_simulateQ_query_bind, expectedValue_bind,
      expectedValue_bind]
    obtain ⟨J, hJ₁, hJ₂, hJR⟩ := hstep t b s₁ s₂ hR hb.1
    rw [hJ₁, hJ₂]
    exact expectedValue_mono_of_support fun j hj =>
      ih j.1 (b - cost t) (hb.2 j.1) j.2.1 j.2.2 (hJR j hj)

end Coupling

/-! ## The adversary of the model in the unified world -/

/-- The queries of the adversary of the model: samples, Keccak-256, SHAKE256, signing requests. -/
abbrev ASpec (N : ℕ) := SWorld + SignSpec N

/-- The queries of the adversary of the model as queries of the unified world: a Keccak-256
query reads the first component, a SHAKE256 query the second component of the unified answer;
samples and signing requests as they are. -/
def splitAdv : QueryImpl (ASpec N) (OracleComp (UWorld + SignSpec N)) := ⟨fun
  | .inl (.inl n) => liftM ((UWorld + SignSpec N).query (.inl (.inl n)))
  | .inl (.inr (.inl x)) =>
    Prod.fst <$> (liftM ((UWorld + SignSpec N).query (.inl (.inr (.inl x)))) :
      OracleComp (UWorld + SignSpec N) Rng)
  | .inl (.inr (.inr x)) =>
    Prod.snd <$> (liftM ((UWorld + SignSpec N).query (.inl (.inr (.inr x)))) :
      OracleComp (UWorld + SignSpec N) Rng)
  | .inr request => liftM ((UWorld + SignSpec N).query (.inr request))⟩

/-- The adversary of the model as an adversary of the unified world. -/
def uMain (main : (Fin N → PublicKey) → OracleComp (ASpec N) (Fin N × SignedMessage)) : Main N :=
  fun pk => simulateQ splitAdv (main pk)

/-! ## The runners -/

/-- The log of the signing requests of the model, and the state of the model: the log and the
cache of the unified oracle. -/
abbrev ModelLog (N : ℕ) := QueryLog (SignSpec N)

abbrev ModelState (N : ℕ) := ModelLog N × Eager.Cache D Rng

/-- The state of a run of the game of the reduction: its state and the cache of the unified
oracle. -/
abbrev GState (N : ℕ) := GameState N × Eager.Cache D Rng

/-- The adversary phase of the model, run from a log and a cache through `splitImpl`. -/
noncomputable def modelRunner :
    Runner (WriterT (ModelLog N) (OracleComp SWorld)) (ModelState N) where
  run x s := (fun w => (w.1.1, (s.1 ++ w.1.2, w.2))) <$>
    (simulateQ (impl D Rng) (simulateQ splitImpl x.run)).run s.2
  run_pure a s := by
    simp
  run_bind x f s := by
    simp only [WriterT.run_bind', simulateQ_bind, StateT.run_bind, map_bind, bind_map_left,
      simulateQ_map, StateT.run_map, Functor.map_map]
    refine bind_congr fun w => ?_
    simp [List.append_assoc]

/-- A computation of the unified world, run from a log and a cache; the log stays. -/
noncomputable def verifyRunner : Runner (OracleComp UWorld) (ModelState N) where
  run x s := (fun w => (w.1, (s.1, w.2))) <$> (simulateQ (impl D Rng) x).run s.2
  run_pure a s := by
    simp
  run_bind x f s := by
    simp only [simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]

/-- The game of the reduction with secret keys, run from its state and a cache. -/
noncomputable def gameRunner (sk : Fin N → Seeded.SecretKey) :
    Runner (StateT (GameState N) (OracleComp (GameSpec N))) (GState N) where
  run x s := (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ (impl D Rng) (simulateQ (realImpl sk) (x.run s.1))).run s.2
  run_pure a s := by
    simp
  run_bind x f s := by
    simp only [StateT.run_bind, simulateQ_bind, map_bind, bind_map_left]

/-! ## The handlers -/

/-- The oracles of the adversary in the model: the world passed on, the signing requests signed
with the secret keys and logged (as in `romGame`). -/
noncomputable def modelOracles (sk : Fin N → Seeded.SecretKey) :
    QueryImpl (ASpec N) (WriterT (ModelLog N) (OracleComp SWorld)) :=
  QueryImpl.ofLift SWorld (WriterT (ModelLog N) (OracleComp SWorld)) +
    signingOracle shakePrefix (Rpm.scheme.users N) sk

/-- The oracles of the adversary in the game of the reduction: its queries through `splitAdv`,
answered by the handlers of `play`. -/
def gameOracles (qH : ℕ) (pk : Fin N → PublicKey) :
    QueryImpl (ASpec N) (StateT (GameState N) (OracleComp (GameSpec N))) :=
  ⟨fun t => simulateQ (worldHandler (N := N) qH + signHandler pk) (splitAdv t)⟩

theorem simulateQ_gameOracles {α : Type} (qH : ℕ) (pk : Fin N → PublicKey)
    (oa : OracleComp (ASpec N) α) :
    simulateQ (worldHandler (N := N) qH + signHandler pk) (simulateQ splitAdv oa) =
      simulateQ (gameOracles qH pk) oa :=
  simulateQ_comp _ _ _

/-! ## One query in the model -/

/-- A query of the world in the model: answered through `splitImpl`, the log stays. -/
theorem modelRunner_run_world (sk : Fin N → Seeded.SecretKey) (t : SWorld.Domain)
    (s : ModelState N) :
    modelRunner.run (modelOracles sk (.inl t)) s =
      (fun w => (w.1, (s.1, w.2))) <$> (simulateQ (impl D Rng) (splitImpl t)).run s.2 := by
  change modelRunner.run (liftM (liftM (SWorld.query t) : OracleComp SWorld _) :
    WriterT (ModelLog N) (OracleComp SWorld) _) s = _
  simp [modelRunner]

/-- A signing request in the model: the signer signs under the unified oracle, and the request
is logged with its answer. -/
theorem modelRunner_run_sign (sk : Fin N → Seeded.SecretKey) (request : Fin N × Message)
    (s : ModelState N) :
    modelRunner.run (modelOracles sk (.inr request)) s =
      (fun w => (w.1, (s.1 ++ [⟨request, w.1⟩], w.2))) <$>
        (simulateQ (impl D Rng) (simulateQ uHash
          (Seeded.sign (sk request.1) request.2 : OracleComp SchemeHashSpec _))).run s.2 := by
  change modelRunner.run (signingOracle shakePrefix (Rpm.scheme.users N) sk request) s = _
  simp only [modelRunner, signingOracle, QueryImpl.withLogging_apply, WriterT.run_bind',
    WriterT.run_monadLift', simulateQ_bind, StateT.run_bind,
    map_bind, bind_map_left, WriterT.run_tell, WriterT.run_pure', simulateQ_pure,
    StateT.run_pure, pure_bind, map_pure, simulateQ_splitImpl_hashW]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun a => ?_
  have h : ∀ l : ModelLog N, (∅ : ModelLog N) ++ l = l := fun l => List.nil_append l
  simp only [Prod.map, id, h, Function.comp]
  rfl

/-- A query of the unified world in the verification of the model: answered, the log stays. -/
theorem verifyRunner_run (t : UWorld.Domain) (s : ModelState N) :
    verifyRunner.run (QueryImpl.id' UWorld t) s =
      (fun w => (w.1, (s.1, w.2))) <$> (impl D Rng t).run s.2 := by
  simp [verifyRunner]

/-! ## One query in the game of the reduction -/

theorem simulateQ_realImpl_query (sk : Fin N → Seeded.SecretKey) (t : UWorld.Domain) :
    simulateQ (realImpl sk) (liftM ((GameSpec N).query (.inl t))) = liftM (UWorld.query t) :=
  simulateQ_spec_query _ _

/-- A sample of the adversary in the game: answered, the state stays. -/
theorem gameRunner_run_sample (sk : Fin N → Seeded.SecretKey) (qH : ℕ) (pk : Fin N → PublicKey)
    (n : ℕ) (s : GState N) :
    (gameRunner sk).run (gameOracles qH pk (.inl (.inl n))) s =
      (fun w => (w.1, (s.1, w.2))) <$> (simulateQ (impl D Rng) (splitImpl (.inl n))).run s.2 := by
  simp [gameRunner, gameOracles, splitAdv, worldHandler, splitImpl, realImpl]

/-- A hash call of the adversary in the game, within the budget: counted and answered. -/
theorem gameRunner_run_hash (sk : Fin N → Seeded.SecretKey) (qH : ℕ) (pk : Fin N → PublicKey)
    (x : HashInput ⊕ HashInput) (s : GState N) (h : s.1.hashes < qH) :
    (gameRunner sk).run (gameOracles qH pk (.inl (.inr x))) s =
      (fun w => (w.1, ({ s.1 with hashes := s.1.hashes + 1 }, w.2))) <$>
        (simulateQ (impl D Rng) (splitImpl (.inr x))).run s.2 := by
  rcases x with x | x <;>
    simp [gameRunner, gameOracles, splitAdv, worldHandler, splitImpl, realImpl, h]

/-- A sample of the verification in the game: answered, the state stays. -/
theorem gameRunner_run_worldHandler_inl (sk : Fin N → Seeded.SecretKey) (qH n : ℕ)
    (s : GState N) :
    (gameRunner sk).run (worldHandler (N := N) qH (.inl n)) s =
      (fun w => (w.1, (s.1, w.2))) <$> (impl D Rng (.inl n)).run s.2 := by
  simp [gameRunner, worldHandler, realImpl]

/-- A hash call of the verification in the game, within the budget: counted and answered. -/
theorem gameRunner_run_worldHandler_inr (sk : Fin N → Seeded.SecretKey) (qH : ℕ) (x : D)
    (s : GState N) (h : s.1.hashes < qH) :
    (gameRunner sk).run (worldHandler (N := N) qH (.inr x)) s =
      (fun w => (w.1, ({ s.1 with hashes := s.1.hashes + 1 }, w.2))) <$>
        (impl D Rng (.inr x)).run s.2 := by
  simp [gameRunner, worldHandler, realImpl, h]

/-- A signing request in the game: answered from memory, or signed with `signVia` and recorded. -/
theorem gameRunner_run_sign (sk : Fin N → Seeded.SecretKey) (qH : ℕ) (pk : Fin N → PublicKey)
    (request : Fin N × Message) (s : GState N) :
    (gameRunner sk).run (gameOracles qH pk (.inr request)) s =
      match s.1.answer request with
      | some answer => pure (answer, s)
      | none =>
        (fun w => (w.1.map Prod.fst, ({ s.1 with
            signed := s.1.signed ++ [(request, w.1.map Prod.fst)],
            opened := s.1.opened ++ (w.1.map fun x => (request.1, x.2)).toList }, w.2))) <$>
          (simulateQ (impl D Rng) (simulateQ (realImpl sk)
            (signVia (pk request.1) request.1 request.2))).run s.2 := by
  rcases ha : s.1.answer request with _ | answer
  · simp [gameRunner, gameOracles, splitAdv, signHandler, ha]
  · simp [gameRunner, gameOracles, splitAdv, signHandler, ha]

end leanSphincs.MultiUser.Core

end
