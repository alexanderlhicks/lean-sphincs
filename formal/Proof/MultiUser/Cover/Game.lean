module

public import Proof.MultiUser.Cover.Potential
public import Proof.MultiUser.Infrastructure.Potential

@[expose] public section

/-!
# The cover game for `N` users

The adversary asks for signatures and tries digests, against users of its choice and in any
order. A signature of user `u` is a fresh uniform signature digest; a try against `u` is a fresh
uniform digest. Every user signs at most `r` times and the adversary has `q` tries. It wins when a
try is covered by the signatures of its user.

The adversary wins with probability at most `q · E[max_u Y_u]`, where `Y_u` is the covered
fraction of user `u` after `r` signatures. An adversary that first asks for every signature and
then tries against the user with the largest covered fraction wins with probability
`E[1 - (1 - max_u Y_u) ^ q]`, which is close to the bound while `q · max_u Y_u` is small. Only the
upper bound is proved here.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Cover

variable {N : ℕ} {SigD D : Type} [Fintype SigD] [Fintype D]

/-- The requests of the cover game. -/
inductive Request (N : ℕ) where
  /-- A signature of a user. -/
  | sign (user : Fin N)
  /-- A try against a user. -/
  | attempt (user : Fin N)

/-- A signature request returns the digest of the signature, a try its digest; `none` when the
user has signed `r` times or no try is left. -/
def spec (N : ℕ) (SigD D : Type) : OracleSpec (Request N)
  | .sign _ => Option SigD
  | .attempt _ => Option D

variable [SampleableType SigD] [SampleableType D]

/-- The oracles of the cover game. -/
noncomputable def gameImpl (r : ℕ) :
    QueryImpl (spec N SigD D) (StateT (State N SigD D) ProbComp) := ⟨fun
  | .sign u => StateT.mk fun s =>
      if (s.signed u).length < r then
        (fun digest => (some digest, s.sign u digest)) <$> ($ᵗ SigD)
      else pure (none, s)
  | .attempt u => StateT.mk fun s =>
      if 0 < s.budget then (fun digest => (some digest, s.attempt u digest)) <$> ($ᵗ D)
      else pure (none, s)⟩

/-- The adversary's own randomness leaves the state alone. -/
noncomputable def randomnessImpl : QueryImpl unifSpec (StateT (State N SigD D) ProbComp) :=
  ⟨fun t => StateT.mk fun s => (fun x => (x, s)) <$> (query (spec := unifSpec) t : ProbComp _)⟩

/-- The oracles of the adversary: its randomness and the cover game. -/
noncomputable def adversaryImpl (r : ℕ) :
    QueryImpl (unifSpec + spec N SigD D) (StateT (State N SigD D) ProbComp) :=
  (randomnessImpl : QueryImpl unifSpec (StateT (State N SigD D) ProbComp)) +
    gameImpl (N := N) (SigD := SigD) (D := D) r

/-- A try is covered by the signatures of its user. -/
def Won (covered : List D → D → Prop) (embed : Fin N → SigD → D) (s : State N SigD D) : Prop :=
  ∃ a ∈ s.attempts, covered ((s.signed a.1).map (embed a.1)) a.2

variable (covered : List D → D → Prop) (embed : Fin N → SigD → D)

/-- **The cover game.** With `q` tries and at most `r` signatures per user, the adversary wins
with probability at most `q · E[max_u Y_u]`. -/
theorem probEvent_won_le [Nonempty SigD]
    (hmono : ∀ L L' d, L ⊆ L' → covered L d → covered L' d) {α : Type} (q r : ℕ)
    (adversary : OracleComp (unifSpec + spec N SigD D) α) :
    Pr{let z ← (simulateQ (adversaryImpl r) adversary).run ⟨fun _ => [], [], q⟩}[
        Won covered embed z.2] ≤
      q * average (fun tape : Fin N × Fin r → SigD =>
        maxFraction covered fun u => (List.ofFn fun n : Fin r => tape (u, n)).map (embed u)) := by
  rw [← potential_init covered embed q]
  refine leanSphincs.MultiUser.probEvent_simulateQ_le_potential _ (potential covered embed r) ?_ _
    (fun z hz => one_le_potential covered embed hmono z.2 hz) adversary _
  rintro (t | t | u) s
  · simp only [adversaryImpl, QueryImpl.add_apply_inl, randomnessImpl, StateT.run_mk,
      expectedValue_map]
    exact expectedValue_le_of_le _ fun _ => le_rfl
  · simp only [adversaryImpl, QueryImpl.add_apply_inr, gameImpl, StateT.run_mk]
    split_ifs with h
    · rw [expectedValue_map, expectedValue_uniformSample]
      exact (average_potential_sign covered embed s t h).le
    · simp
  · simp only [adversaryImpl, QueryImpl.add_apply_inr, gameImpl, StateT.run_mk]
    split_ifs with h
    · rw [expectedValue_map, expectedValue_uniformSample]
      exact average_potential_attempt_le covered embed s u h
    · simp

end leanSphincs.MultiUser.Cover

end
