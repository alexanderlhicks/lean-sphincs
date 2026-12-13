module

public import Proof.MultiUser.Reduction.TableGame
public import Proof.MultiUser.Infrastructure.Product

@[expose] public section

/-!
# Uniform labels in place of hashes, for `N` users

With uniform seeds and a random oracle, the answers to the nodes of `N` users are uniform and
independent, unless two nodes hash the same input. So a game from uniform seeds under the random
oracle is, up to the tables that are not good (`Good`: two users share a seed, or share a parameter
and the key of the randomizers or a part of `sep`), the game under a uniform table and the oracle
that answers the nodes by their labels (`average_seeds_le`).

For the game of `N` keys this gives the bound of the simulator: the tables that are not good or lack
a further property `Extra`, and what the game with revealed keys does under the lazy table
(`average_seededGame_le`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open leanSphincs.MultiUser leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden
  leanSphincs.MultiUser.Cover RandomOracleModel

variable [Params] {N : ℕ}

/-! ## A table is its seeds and its labels -/

/-- The table with these seeds and these answers of the nodes. -/
noncomputable def mkTable (seeds : Fin N → MasterSeed) (labels : Node N → Rng) : Table N :=
  tableEquiv.symm (seeds, labels)

@[simp] theorem seed_mkTable (seeds : Fin N → MasterSeed) (labels : Node N → Rng) :
    seed (mkTable seeds labels) = seeds :=
  congrArg Prod.fst (tableEquiv.apply_symm_apply (seeds, labels))

@[simp] theorem label_mkTable (seeds : Fin N → MasterSeed) (labels : Node N → Rng) (b : Node N) :
    label (mkTable seeds labels) b = labels b :=
  congrFun (congrArg Prod.snd (tableEquiv.apply_symm_apply (seeds, labels))) b

theorem mkTable_seed_label (T : Table N) : mkTable (seed T) (label T) = T :=
  tableEquiv.symm_apply_apply T

variable (N) in
/-- The hash structure of `N` users with fixed seeds: the input of a node is made of answers of
nodes of smaller rank. -/
noncomputable def labelling (seeds : Fin N → MasterSeed) : Labelling (Node N) D Rng where
  input labels b := build (mkTable seeds labels) b
  rank := nodeRank
  input_congr labels labels' b h := by
    refine build_congr _ _ b fun c hc => ?_
    rcases c with u | ⟨b', t⟩
    · rfl
    · change (partsEquiv b').symm (labels b') t = (partsEquiv b').symm (labels' b') t
      rw [h b' (nodeRank_ins hc)]

variable {α : Type}

/-- The random oracle with the nodes answered by labels is the oracle that follows the table. -/
theorem simulateQ_impl_wrap (seeds : Fin N → MasterSeed) (labels : Node N → Rng)
    (Y : OracleComp UWorld α) :
    simulateQ (impl D Rng) (simulateQ ((labelling N seeds).wrap labels) Y) =
      simulateQ (labelledImpl (mkTable seeds labels)) Y := by
  rw [simulateQ_comp]
  refine congrArg (fun h => simulateQ h Y) (QueryImpl.ext fun t => ?_)
  rcases t with n | x
  · exact simulateQ_spec_query _ _
  · change simulateQ _ ((labelling N seeds).wrapHash labels x) =
      @dite _ (∃ b, build (mkTable seeds labels) b = x) (Classical.propDecidable _)
        (fun h => pure (label (mkTable seeds labels) h.choose)) fun _ => Eager.hashStep x
    unfold Labelling.wrapHash
    by_cases h : ∃ b, build (mkTable seeds labels) b = x
    · have h' : ∃ b, (labelling N seeds).input labels b = x := h
      rw [dite_eq_left h', dite_eq_left h, simulateQ_pure, label_mkTable]
      rfl
    · have h' : ¬∃ b, (labelling N seeds).input labels b = x := h
      rw [dite_eq_right h', dite_eq_right h]
      exact simulateQ_spec_query _ _

/-- **Uniform labels in place of hashes.** A value of a game from uniform seeds under the random
oracle is at most its value under a uniform table and the oracle that follows it, the tables that
are not good counting as `1`. -/
theorem average_seeds_le (f : α → ℝ≥0∞) (hf : ∀ a, f a ≤ 1)
    (Y : (Fin N → MasterSeed) → OracleComp UWorld α) :
    average (fun seeds : Fin N → MasterSeed =>
        expectedValue ((simulateQ (impl D Rng) (Y seeds)).run ∅) fun z => f z.1) ≤
      average fun T : Table N =>
        if Good T then
          expectedValue ((simulateQ (labelledImpl T) (Y (seed T))).run ∅) fun z => f z.1
        else 1 := by
  classical
  have hstep : ∀ seeds : Fin N → MasterSeed,
      expectedValue ((simulateQ (impl D Rng) (Y seeds)).run ∅) (fun z => f z.1) ≤
        average fun labels : Node N → Rng =>
          if Good (mkTable seeds labels) then
            expectedValue ((simulateQ (labelledImpl (mkTable seeds labels)) (Y seeds)).run ∅)
              fun z => f z.1
          else 1 := by
    intro seeds
    refine ((labelling N seeds).expectedValue_run_le_average_wrap f hf (Y seeds)).trans
      (average_mono fun labels => ?_)
    by_cases hgood : Good (mkTable seeds labels)
    · have hinj : (labelling N seeds).Good labels := injective_build hgood
      rw [ite_eq_left hinj, ite_eq_left hgood, simulateQ_impl_wrap]
    · rw [ite_eq_right hgood]
      split
      · exact expectedValue_le_of_le _ fun z => hf z.1
      · exact le_rfl
  refine (average_mono hstep).trans (le_of_eq ?_)
  let G : (Fin N → MasterSeed) → (Node N → Rng) → ℝ≥0∞ := fun seeds labels =>
    if Good (mkTable seeds labels) then
      expectedValue ((simulateQ (labelledImpl (mkTable seeds labels)) (Y seeds)).run ∅)
        fun z => f z.1
    else 1
  have h1 : average (fun seeds => average fun labels => G seeds labels) =
      average (fun sl : (Fin N → MasterSeed) × (Node N → Rng) => G sl.1 sl.2) :=
    (average_prod fun sl : (Fin N → MasterSeed) × (Node N → Rng) => G sl.1 sl.2).symm
  have h2 : average (fun T : Table N => G (seed T) (label T)) =
      average (fun sl : (Fin N → MasterSeed) × (Node N → Rng) => G sl.1 sl.2) :=
    average_equiv tableEquiv fun sl : (Fin N → MasterSeed) × (Node N → Rng) => G sl.1 sl.2
  refine (h1.trans h2.symm).trans (congrArg average (funext fun T => ?_))
  change (if Good (mkTable (seed T) (label T)) then
    expectedValue ((simulateQ (labelledImpl (mkTable (seed T) (label T))) (Y (seed T))).run ∅)
      (fun z => f z.1) else 1) = _
  rw [mkTable_seed_label]

/-! ## The game of `N` keys -/

/-- The game with the keys of the table returned an outcome that is won with the request bound
`r`. -/
def TableWon (r : ℕ) (out : Option ((Fin N → PublicKey) × Outcome N)) : Prop :=
  ∃ o, out = some o ∧ Won r o.2

instance (r : ℕ) (out : Option ((Fin N → PublicKey) × Outcome N)) : Decidable (TableWon r out) :=
  match out with
  | none => isFalse fun ⟨_, h, _⟩ => by simp at h
  | some o => decidable_of_iff (Won r o.2) ⟨fun h => ⟨o, rfl, h⟩, fun ⟨_, h, hw⟩ => by
      rw [Option.some.inj h]
      exact hw⟩

/-- **The game of `N` keys, by the simulator.** From uniform seeds and under the random oracle, the
game is won with the request bound `r` at most as often as: a uniform table is not good or lacks
`Extra`; or the game with revealed keys, under the lazy table, ends in `P` or pays for its guesses.
Here `P` is any event that a won game implies, under every good table with `Extra`, unless a guess at
a hidden value was right. -/
theorem average_seededGame_le (qH r : ℕ) (A : Main N) (Extra : Table N → Prop)
    [DecidablePred Extra]
    (P : (Option ((Fin N → PublicKey) × Outcome N) × State D Rng) ×
      HState (Coord N) (Val (N := N)) D Rng → Prop) [DecidablePred P]
    (hWP : ∀ T, Good T → Extra T →
      ∀ w ∈ support ((simulateQ (tableSim (builder N).graph T) (tableGame qH A)).run
        (State.init, Hidden.State.init ∅)),
      TableWon r w.1 → w.2.2.hit = true ∨ P ((w.1, w.2.1), w.2.2)) :
    average (fun seeds : Fin N → MasterSeed =>
        Pr{let z ← (simulateQ (impl D Rng) (seededGame qH A seeds)).run ∅}[Won r z.1]) ≤
      average (fun T : Table N => if Good T ∧ Extra T then (0 : ℝ≥0∞) else 1) +
        expectedValue ((simulateQ (lazySim (builder N).graph) (tableGame qH A)).run
            (State.init, Hidden.State.init ∅))
          (fun w => (if P ((w.1, w.2.1), w.2.2) then 1 else 0) + w.2.2.cost) := by
  classical
  have hle := average_seeds_le (N := N)
    (fun o : Outcome N => if Won r o then (1 : ℝ≥0∞) else 0) (fun o => by split <;> simp)
    (seededGame qH A)
  simp only [expectedValue_ite_one] at hle
  refine hle.trans ((average_mono fun T => ?_).trans
    (average_refImpl_le (builder N).graph (fun T => Good T ∧ Extra T)
      (fun T hT => injective_build hT.1) (tableGame qH A)
      (fun w => TableWon r w.1) P fun T hT => hWP T hT.1 hT.2))
  by_cases hT : Good T
  swap
  · rw [ite_eq_right hT, ite_eq_right (show ¬(Good T ∧ Extra T) from fun h => hT h.1)]
  by_cases hE : Extra T
  swap
  · rw [ite_eq_left hT, ite_eq_right (show ¬(Good T ∧ Extra T) from fun h => hE h.2)]
    exact prEvent_le_one _
  · rw [ite_eq_left hT, ite_eq_left (show Good T ∧ Extra T from ⟨hT, hE⟩), simulateQ_tableGame hT]
    refine le_of_eq ?_
    rw [show (((fun o => some (fun u => tablePublicKey T u, o)) <$>
        simulateQ (labelledImpl T) (seededGame qH A (seed T)) :
          StateT (Eager.Cache D Rng) ProbComp (Option ((Fin N → PublicKey) × Outcome N))).run ∅) =
        (fun z : Outcome N × Eager.Cache D Rng =>
          (some (fun u => tablePublicKey T u, z.1), z.2)) <$>
          (simulateQ (labelledImpl T) (seededGame qH A (seed T))).run ∅ from StateT.run_map _ _ _,
      prEvent_map]
    refine congrArg (fun p => Pr{let x ← (simulateQ (labelledImpl T)
      (seededGame qH A (seed T))).run ∅}[p x]) (funext fun z => ?_)
    exact propext ⟨fun h => ⟨_, rfl, h⟩, fun ⟨o, ho, hw⟩ => by
      rw [← Option.some.inj ho] at hw
      exact hw⟩

end leanSphincs.MultiUser.Core

end
