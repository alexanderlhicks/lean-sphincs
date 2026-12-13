module

public import Proof.SeedGame.Eliminate
public import Proof.SeedGame.Collision
public import Proof.Classification.Win

@[expose] public section

/-!
# Proof of seed: a seed must be touched, and each touched seed is fresh

A win of the seed-free run touches the derivations of the candidate (`win_touches`). Touching the
derivations of a seed does not depend on the SHAKE256 answers there; with these resampled, the seed gives
the public key with probability `2^-D` (`D = digestBits`) times that of uniform secrets giving the root.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.SeedGame.Wald

variable [Params]

open Security Det Stop HiddenCost GraphView Reduce SeedModel Graph Assembly Eager Concrete
  Completeness _root_.leanSphincs.SeedGame.Tree Resample Collision Short HiddenBridge Absorb Agree

attribute [local instance] Classical.propDecidable
set_option maxRecDepth 10000

/-! ### Runs under a fixed answer function -/

section Runs

variable (f : HashInput → HashOutput) (table : HiddenGraph.Table)

theorem costRun_bind_support {α β : Type} (oa : OracleComp CostSpec α)
    (k : α → OracleComp CostSpec β) (result : β × List (Entry HashInput))
    (hresult : result ∈ support (costRun f table (oa >>= k))) :
    ∃ first ∈ support (costRun f table oa), ∃ second ∈ support (costRun f table (k first.1)),
      result = (second.1, first.2 ++ second.2) := by
  induction oa using OracleComp.inductionOn generalizing result with
  | pure value =>
      refine ⟨(value, []), by rw [costRun_pure]; simp, result, ?_, by simp⟩
      simpa only [pure_bind] using hresult
  | query_bind input next ih =>
      rw [bind_assoc, costRun_query_bind, mem_support_bind_iff] at hresult
      obtain ⟨answer, hanswer, hresult⟩ := hresult
      rw [support_map] at hresult
      obtain ⟨inner, hinner, rfl⟩ := hresult
      obtain ⟨first, hfirst, second, hsecond, rfl⟩ := ih answer inner hinner
      refine ⟨(first.1, recorded input ++ first.2), ?_, second, hsecond, ?_⟩
      · rw [costRun_query_bind, mem_support_bind_iff]
        exact ⟨answer, hanswer, by rw [support_map]; exact ⟨first, hfirst, rfl⟩⟩
      · simp only [List.append_assoc]

theorem costRun_liftHash_support {α : Type} (oa : OracleComp HashSpec α)
    (result : α × List (Entry HashInput))
    (hresult : result ∈ support (costRun f table (liftM oa : OracleComp CostSpec α))) :
    result = (evalWithAnswerFn ⟨f⟩ oa, (queriedInputs ⟨f⟩ oa).map Sum.inl) := by
  induction oa using OracleComp.inductionOn generalizing result with
  | pure value =>
      rw [liftM_pure, costRun_pure, support_pure, Set.mem_singleton_iff] at hresult
      rw [hresult]
      simp
  | query_bind input next ih =>
      rw [liftM_bind] at hresult
      change result ∈ support (costRun f table
        (liftM (CostSpec.query (.inl (.inr (.inl input)))) >>= fun answer =>
          (liftM (next answer) : OracleComp CostSpec α))) at hresult
      rw [costRun_query_bind, mem_support_bind_iff] at hresult
      obtain ⟨answer, hanswer, hresult⟩ := hresult
      have hanswer' : answer = f input := by
        simp [fixedCostP] at hanswer
        exact hanswer
      subst answer
      rw [support_map] at hresult
      obtain ⟨inner, hinner, rfl⟩ := hresult
      rw [ih _ inner hinner]
      simp only [recorded, queriedInputs_query_bind, List.map_cons, List.singleton_append]
      rfl

theorem costRun_cap_support {α : Type} (computation : OracleComp CostSpec α) (budget : Nat)
    (value : α) (entries : List (Entry HashInput))
    (hresult : (some value, entries) ∈ support (costRun f table (cap computation budget))) :
    (value, entries) ∈ support (costRun f table computation) := by
  induction computation using OracleComp.inductionOn generalizing budget entries with
  | pure value' =>
      rw [cap_pure', costRun_pure, support_pure, Set.mem_singleton_iff] at hresult
      simp only [Prod.mk.injEq, Option.some.injEq] at hresult
      obtain ⟨rfl, rfl⟩ := hresult
      rw [costRun_pure]
      simp
  | query_bind input next ih =>
      rw [cap_query_bind'] at hresult
      split at hresult
      · rw [costRun_query_bind, mem_support_bind_iff] at hresult
        obtain ⟨answer, hanswer, hresult⟩ := hresult
        rw [support_map] at hresult
        obtain ⟨tail, htail, heq⟩ := hresult
        obtain ⟨tail1, tail2⟩ := tail
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        rw [costRun_query_bind, mem_support_bind_iff]
        exact ⟨answer, hanswer, by rw [support_map]; exact ⟨(value, tail2), ih answer _ tail2 htail, rfl⟩⟩
      · rw [costRun_pure, support_pure, Set.mem_singleton_iff] at hresult
        simp at hresult

theorem probEvent_hits_congr (f' : HashInput → HashOutput) (marked : HashInput → Prop)
    (hagree : ∀ input, ¬marked input → f input = f' input) {α : Type}
    (computation : OracleComp CostSpec α) :
    Pr{let result ← costRun f table computation}[Hits marked result.2] =
      Pr{let result ← costRun f' table computation}[Hits marked result.2] := by
  induction computation using OracleComp.inductionOn with
  | pure value => rw [costRun_pure, costRun_pure]
  | query_bind input next ih =>
      by_cases hmarked : ∃ bytes, input = .inl (.inr (.inl bytes)) ∧ marked bytes
      · obtain ⟨bytes, rfl, hbytes⟩ := hmarked
        have hone : ∀ g : HashInput → HashOutput, Pr{let result ← (costRun g table
            (liftM (CostSpec.query (.inl (.inr (.inl bytes)))) >>= next))}[Hits marked result.2] = 1 := by
          intro g
          refine OracleComp.prEvent_eq_one_of_forall_mem_support _ _ fun result hresult => ?_
          rw [costRun_query_bind, mem_support_bind_iff] at hresult
          obtain ⟨answer, _, hmap⟩ := hresult
          rw [support_map] at hmap
          obtain ⟨tail, _, rfl⟩ := hmap
          exact ⟨bytes, by simp [recorded], hbytes⟩
        rw [hone f, hone f']
      · have hsame : fixedCostP f table input = fixedCostP f' table input := by
          rcases input with (draw | (bytes | coordinate)) | amount
          · rfl
          · simp only [fixedCostP]
            rw [hagree bytes (fun h => hmarked ⟨bytes, rfl, h⟩)]
          · rfl
          · rfl
        have hnot : ∀ bytes, input = .inl (.inr (.inl bytes)) → ¬marked bytes :=
          fun bytes heq h => hmarked ⟨bytes, heq, h⟩
        rw [costRun_query_bind, costRun_query_bind, hsame]
        simp only [OracleComp.prEvent_bind_eq_tsum, prEvent_map]
        refine tsum_congr fun answer => ?_
        congr 1
        have hhit : ∀ entries, Hits marked (recorded input ++ entries) ↔ Hits marked entries :=
          fun entries => hits_append_recorded marked input entries hnot
        simp only [hhit]
        exact ih answer

end Runs

/-! ### A win touches the candidate -/

/-- The inputs that name the seed `y` for the parameter `P`: `T ‖ ADRS ‖ y` and `P ‖ ADRS ‖ y`. -/
def SeedSet (parameter : PublicParameter) (seed : MasterSeed) (input : HashInput) : Prop :=
  input = keygenHashInput keyTag .keys seed ∨ ∃ domain, input = keygenHashInput parameter domain seed

/-- The seed gives the public key under `g` and the table of SHAKE256 answers `gs`. -/
def Good (g : QueryImpl HashSpec Id) (gs : STab) (pk : PublicKey) (seed : MasterSeed) : Prop :=
  (evalWithAnswerFn g (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
    (@shakeTableCall _ (tableOf gs)) seed)).1 = pk

theorem queriedInputs_keygen [ShakeTable] (g : QueryImpl HashSpec Id) (seed : MasterSeed) :
    keygenHashInput keyTag .keys seed ∈ queriedInputs g (Seeded.keygenFromSeed seed :
      OracleComp HashSpec (PublicKey × Seeded.SecretKey)) := by
  have h : (Seeded.keygenFromSeed seed : OracleComp HashSpec (PublicKey × Seeded.SecretKey)) =
      (deriveKeys seed : OracleComp HashSpec ShakeOutput) >>= fun keys => do
        let sibling ← Seeded.surrogates (keyParameter keys) seed topLayer
        let nodes ← Seeded.treeNodes (keyParameter keys) topLayer rootTree seed (keptHeight topLayer) 0
        let root ← Seeded.spineNode (keyParameter keys) topLayer rootTree sibling nodes.1
          (layerHeight topLayer - keptHeight topLayer)
        return (⟨root, keyParameter keys⟩,
          ⟨seed, keyParameter keys, root, keyPrf keys, nodes.2, sibling⟩) := rfl
  rw [h, queriedInputs_bind]
  have hp : queriedInputs g (deriveKeys seed : OracleComp HashSpec ShakeOutput) =
      [keygenHashInput keyTag .keys seed] := by
    change queriedInputs g (shakePrefix .keys <$>
      (liftM (HashSpec.query (keygenHashInput keyTag .keys seed)) >>=
        fun _ => pure (ShakeTable.fn (keygenHashInput keyTag .keys seed)))) = _
    rw [map_eq_bind_pure_comp, bind_assoc, queriedInputs_query_bind]
    simp only [pure_bind, Function.comp_apply, queriedInputs_pure]
  rw [hp]
  simp

/-- A winning seed-free run touches the derivations of a seed whose key is the public key. -/
theorem win_touches (adversary : Adversary) (gs : STab) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable)
    (result : Option Bool × List (Entry HashInput))
    (hresult : result ∈ support (seedRun adversary gs q material answers table rnd))
    (hwin : Win result) :
    ∃ seed, Hits (SeedSet (SeedModel.parameter material) seed) result.2 ∧
      Good ⟨graphFn material answers table⟩ gs
        ⟨(publicData (labelsOf material answers)).root, SeedModel.parameter material⟩
        seed := by
  let : ShakeTable := tableOf gs
  obtain ⟨value, hvalue, rfl⟩ := hwin
  obtain ⟨out, entries⟩ := result
  simp only at hvalue
  subst hvalue
  unfold seedRun seedGameAt at hresult
  have hrun := costRun_cap_support _ _ _ _ _ _ hresult
  unfold seedCostGame at hrun
  obtain ⟨_, _, second, hsecond, heq⟩ := costRun_bind_support _ _ _ _ _ hrun
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hsecond1, rfl⟩ := heq
  unfold seedCostRest at hsecond
  obtain ⟨inter, _, third, hthird, heq3⟩ := costRun_bind_support _ _ _ _ _ hsecond
  obtain ⟨⟨candidate, log⟩, interEntries⟩ := inter
  dsimp only at hthird
  obtain ⟨keysR, hkeysR, fourth, hfourth, heq4⟩ := costRun_bind_support _ _ _ _ _ hthird
  obtain rfl := costRun_liftHash_support _ _ _ _ hkeysR
  rw [costRun_pure, support_pure, Set.mem_singleton_iff] at hfourth
  subst hfourth
  refine ⟨candidate, ?_, ?_⟩
  · refine ⟨keygenHashInput keyTag .keys candidate, ?_, Or.inl rfl⟩
    rw [heq3, heq4]
    simp only [List.mem_append, List.mem_map]
    exact Or.inr (Or.inr (Or.inl ⟨_, queriedInputs_keygen _ candidate, rfl⟩))
  · have h1 : third.1 = true := by
      rw [heq3] at hsecond1
      exact hsecond1.symm
    rw [heq4] at h1
    simpa [Good] using h1

/-! ### Resampling a seed's derivations -/

theorem probEvent_exists_le_tsum {α ι : Type} (mx : ProbComp α) (event : ι → α → Prop) :
    Pr{let x ← mx}[∃ i, event i x] ≤ ∑' i, Pr{let x ← mx}[(event i) x] := by
  have hite : ∀ i, Pr{let x ← mx}[(event i) x] = ∑' x, if event i x then Pr{let y ← mx}[y = x] else 0 :=
    fun i => OracleComp.prEvent_eq_tsum_ite mx (event i)
  rw [OracleComp.prEvent_eq_tsum_ite mx (fun x => ∃ i, event i x)]
  simp only [hite]
  rw [tsum_comm]
  refine tsum_le_tsum fun x => ?_
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    exact le_trans (le_of_eq (by simp [hi])) (le_tsum _ i)
  · exact zero_le

section Seed

variable (material : Material) (answers : CanonicalGraphLabels) (parameter : PublicParameter)
  (seed : MasterSeed) (table : Eager.Table)

theorem good_swap (root : Digest) (gs : STab) (v : Outputs) (keys : ShakeOutput) :
    Good ⟨graphFn material answers table⟩
        (Absorb.setKeys seed (Absorb.swapOut seed parameter gs v) keys) ⟨root, parameter⟩ seed ↔
      keyParameter keys = parameter ∧
        rootVal ⟨graphFn material answers table⟩ parameter (secretsOfOutputs v) = root := by
  let : ShakeTable := tableOf (Absorb.setKeys seed (Absorb.swapOut seed parameter gs v) keys)
  set g := graphFn material answers table
  have hd : ShakeTable.fn (keygenHashInput keyTag .keys seed) = keys :=
    Absorb.fn_keysInput_setKeys seed _ keys
  have htrunc : ∀ position, truncateHash (secretsOf ShakeTable.fn parameter seed position) =
      truncateHash (secretsOfOutputs v position) := by
    rintro (⟨lay, tree, leaf, chain⟩ | ⟨index, κ, leaf⟩ | level)
    · rw [secretsOf, truncateHash_widen]
      exact Absorb.secretOf_setKeys_swapOut seed parameter gs v keys (.inl (lay, tree, leaf, chain))
    · rw [secretsOf, truncateHash_widen]
      exact Absorb.secretOf_setKeys_swapOut seed parameter gs v keys (.inr (.inl (index, κ, leaf)))
    · rw [secretsOf, truncateHash_widen]
      exact Absorb.secretOf_setKeys_swapOut seed parameter gs v keys (.inr (.inr level))
  unfold Good
  rw [eval_keygenFromSeed, hd]
  constructor
  · intro h
    obtain ⟨hroot, hparam⟩ := PublicKey.mk.inj h
    refine ⟨hparam, ?_⟩
    rw [hparam] at hroot
    rw [← hroot, rootVal_congr_truncate _ _ htrunc]
  · rintro ⟨hparam, hroot⟩
    rw [hparam]
    simp only [PublicKey.mk.injEq, and_true]
    rw [rootVal_congr_truncate _ _ htrunc, ← hroot]

end Seed

theorem tsum_swapOut (seed : MasterSeed) (parameter : PublicParameter) (Φ : STab → ℝ≥0∞) :
    ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] * Φ gs =
      ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
        ∑' v, Pr{let x ← ($ᵗ Outputs : ProbComp Outputs)}[x = v] * Φ (Absorb.swapOut seed parameter gs v) := by
  have h := Absorb.evalDist_swapOut seed parameter
  calc _ = ∑' gs, Pr{let x ← (do
          let g ← ($ᵗ STab : ProbComp STab)
          let v ← ($ᵗ Outputs : ProbComp Outputs)
          pure (Absorb.swapOut seed parameter g v))}[x = gs] * Φ gs :=
            tsum_congr fun gs => by rw [h.prEvent_eq]
    _ = _ := by
      rw [OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun gs => ?_
      congr 1
      rw [OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun v => ?_
      rw [OracleComp.tsum_prEvent_pure_mul]

theorem evalDist_setKeys (seed : MasterSeed) :
    (do
      let gs ← ($ᵗ STab : ProbComp STab)
      let k ← ($ᵗ ShakeOutput : ProbComp ShakeOutput)
      pure (Absorb.setKeys seed gs k)) =ᵈ ($ᵗ STab : ProbComp STab) := by
  have h := SeedCoupling.evalDist_update_uniform (Absorb.keysShort seed)
    (fun g : STab => (pure g : ProbComp STab))
  rw [bind_pure] at h
  exact h.symm

theorem tsum_setKeys (seed : MasterSeed) (Φ : STab → ℝ≥0∞) :
    ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] * Φ gs =
      ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
        ∑' k, Pr{let x ← ($ᵗ ShakeOutput : ProbComp ShakeOutput)}[x = k] * Φ (Absorb.setKeys seed gs k) := by
  have h := evalDist_setKeys seed
  calc _ = ∑' gs, Pr{let x ← (do
          let g ← ($ᵗ STab : ProbComp STab)
          let k ← ($ᵗ ShakeOutput : ProbComp ShakeOutput)
          pure (Absorb.setKeys seed g k))}[x = gs] * Φ gs :=
            tsum_congr fun gs => by rw [h.prEvent_eq]
    _ = _ := by
      rw [OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun gs => ?_
      congr 1
      rw [OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun k => ?_
      rw [OracleComp.tsum_prEvent_pure_mul]

theorem probEvent_keyParameter_eq (parameter : PublicParameter) :
    Pr{let k ← ($ᵗ ShakeOutput : ProbComp ShakeOutput)}[keyParameter k = parameter] = eps := by
  have hk : ∀ m1 prf rest, decide (keyParameter (keysAnswer (truncateHash m1) prf rest) = parameter) =
      decide (truncateHash m1 = parameter) := fun m1 prf rest => by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact Iff.of_eq (congrArg (· = parameter) (keyParameter_keysAnswer _ _ _))
  have h2 : ((fun k => decide (keyParameter k = parameter)) <$>
        ($ᵗ ShakeOutput : ProbComp ShakeOutput)) =ᵈ
      ((fun m => decide (truncateHash m = parameter)) <$> ($ᵗ HashOutput : ProbComp HashOutput)) := by
    refine (evalDist_keysAnswer.symm.map _).trans ?_
    simp only [map_bind, map_pure, hk]
    rw [map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun m1 => ?_
    refine (EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_const _ _).trans ?_
    exact OracleComp.EvalDistEq.bind_const _ _
  have h1 := h2.prEvent_eq (· = true)
  rw [prEvent_map, prEvent_map] at h1
  simp only [decide_eq_true_eq] at h1
  rw [h1]
  exact probEvent_truncate_eq parameter

/-- The probability that uniform secrets give the root `root` under `g`. -/
noncomputable def rootProb (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (root : Digest) : ℝ≥0∞ :=
  Pr{let v ←
    ($ᵗ Outputs : ProbComp Outputs)}[rootVal g parameter (secretsOfOutputs v) = root]

theorem tsum_indicator {β : Type} (mx : ProbComp β) (event : β → Prop) [DecidablePred event] :
    ∑' u, Pr{let x ← mx}[x = u] * (if event u then 1 else 0) = Pr{let x ← mx}[event x] := by
  rw [OracleComp.prEvent_eq_tsum_ite]
  refine tsum_congr fun u => ?_
  by_cases h : event u <;> simp [h]

/-- Weighting a quantity that does not see a seed's derivations by whether the seed gives the public
key is weighting it by `2^-D` times the root probability, over uniform secrets. -/
theorem touched_good_eq (material : Material) (answers : CanonicalGraphLabels)
    (parameter : PublicParameter) (root : Digest) (seed : MasterSeed)
    (H : Eager.Table → STab → ℝ≥0∞)
    (hH : ∀ table gs v k,
      H table (Absorb.setKeys seed (Absorb.swapOut seed parameter gs v) k) = H table gs) :
    ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
      ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
        (H table gs * (if Good ⟨graphFn material answers table⟩ gs ⟨root, parameter⟩ seed then 1 else 0)) =
      ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
        ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
          (H table gs * (eps * rootProb ⟨graphFn material answers table⟩ parameter root)) := by
  refine tsum_congr fun table => ?_
  congr 1
  set R := rootProb ⟨graphFn material answers table⟩ parameter root with hR
  rw [tsum_setKeys seed, tsum_swapOut seed parameter]
  have hk : ∀ gs v, ∑' k, Pr{let x ← ($ᵗ ShakeOutput : ProbComp ShakeOutput)}[x = k] *
      (H table (Absorb.setKeys seed (Absorb.swapOut seed parameter gs v) k) *
        (if Good ⟨graphFn material answers table⟩
          (Absorb.setKeys seed (Absorb.swapOut seed parameter gs v) k)
          ⟨root, parameter⟩ seed then 1 else 0)) =
      eps * H table gs *
        (if rootVal ⟨graphFn material answers table⟩ parameter (secretsOfOutputs v) = root
          then 1 else 0) := by
    intro gs v
    calc _ = ∑' k, H table gs *
          (if rootVal ⟨graphFn material answers table⟩ parameter (secretsOfOutputs v) = root
            then 1 else 0) *
          (Pr{let x ← ($ᵗ ShakeOutput : ProbComp ShakeOutput)}[x = k] *
            (if keyParameter k = parameter then 1 else 0)) :=
          tsum_congr fun k => by
            rw [hH, good_swap]
            by_cases ha : keyParameter k = parameter <;>
              by_cases hb : rootVal ⟨graphFn material answers table⟩ parameter
                (secretsOfOutputs v) = root <;>
              simp [ha, hb, mul_comm]
      _ = _ := by
          rw [ENNReal.tsum_mul_left, tsum_indicator, probEvent_keyParameter_eq]
          ring
  simp only [hk]
  have hv : ∀ gs, ∑' v, Pr{let x ← ($ᵗ Outputs : ProbComp Outputs)}[x = v] *
      (eps * H table gs *
        (if rootVal ⟨graphFn material answers table⟩ parameter (secretsOfOutputs v) = root
          then 1 else 0)) = eps * R * H table gs := by
    intro gs
    calc _ = ∑' v, eps * H table gs * (Pr{let x ← ($ᵗ Outputs : ProbComp Outputs)}[x = v] *
          (if rootVal ⟨graphFn material answers table⟩ parameter (secretsOfOutputs v) = root
            then 1 else 0)) := tsum_congr fun v => by ring
      _ = _ := by
          rw [ENNReal.tsum_mul_left, tsum_indicator, hR, rootProb]
          ring
  simp only [hv]
  exact tsum_congr fun gs => by ring

theorem tsum_hits_le (parameter : PublicParameter) (q : Nat) (entries : List (Entry HashInput))
    (hcost : traceCost entries ≤ q) :
    ∑' seed : MasterSeed, (if Hits (SeedSet parameter seed) entries then 1 else 0 : ℝ≥0∞) ≤ q := by
  let ordinary : List HashInput := entries.filterMap fun entry => match entry with
    | .inl input => some input
    | .inr _ => none
  have hsub : (Finset.univ.filter fun seed : MasterSeed => Hits (SeedSet parameter seed) entries) ⊆
      (ordinary.filterMap SeedGuess.parseSeed).toFinset := by
    intro seed hseed
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hseed
    obtain ⟨input, hmem, hset⟩ := hseed
    have hhit : SeedGuess.SeedHit input seed := by
      rcases hset with h | ⟨domain, h⟩
      · exact ⟨keyTag, .keys, h.symm⟩
      · exact ⟨parameter, domain, h.symm⟩
    simp only [List.mem_toFinset, List.mem_filterMap]
    refine ⟨input, ?_, (SeedGuess.parseSeed_eq_some_iff input seed).mpr hhit⟩
    simp only [ordinary, List.mem_filterMap]
    exact ⟨.inl input, hmem, rfl⟩
  have hcard := (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans
    ((List.length_filterMap_le _ _).trans ((ordinary_length_le_cost entries).trans hcost)))
  rw [tsum_fintype, Finset.sum_boole]
  exact_mod_cast hcard

theorem tsum_probEvent_hits_le (adversary : Adversary) (gs : STab) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    ∑' seed, Pr{let result ← seedRun adversary gs q material answers table rnd}[Hits (SeedSet (SeedModel.parameter material) seed) result.2] ≤ q := by
  have hite : ∀ seed, Pr{let result ← seedRun adversary gs q material answers table rnd}[
      Hits (SeedSet (SeedModel.parameter material) seed) result.2] =
        ∑' result, if Hits (SeedSet (SeedModel.parameter material) seed) result.2 then
          Pr{let x ← seedRun adversary gs q material answers table rnd}[x = result] else 0 :=
    fun seed => OracleComp.prEvent_eq_tsum_ite _ _
  simp only [hite]
  rw [tsum_comm]
  calc _ ≤ ∑' result, Pr{let x ← seedRun adversary gs q material answers table rnd}[x = result] *
        (q : ℝ≥0∞) := by
        refine tsum_le_tsum fun result => ?_
        by_cases hres : result ∈ support (seedRun adversary gs q material answers table rnd)
        · have hcost := costRun_cap_cost_le _ _ _ q result hres
          calc _ = ∑' seed, Pr{let x ← seedRun adversary gs q material answers table rnd}[x = result] *
                (if Hits (SeedSet (SeedModel.parameter material) seed) result.2 then 1 else 0) :=
                tsum_congr fun seed => by split <;> simp
            _ = _ * ∑' seed, (if Hits (SeedSet (SeedModel.parameter material) seed) result.2
                then 1 else 0) := ENNReal.tsum_mul_left
            _ ≤ _ := mul_le_mul' le_rfl (tsum_hits_le _ q result.2 hcost)
        · rw [prEvent_eq_zero_of_not_mem_support _ hres]
          simp
    _ ≤ q := by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_of_le_one_left bot_le (OracleComp.tsum_prEvent_le_one _)

theorem hits_swap (adversary : Adversary) (gs : STab) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) (seed : MasterSeed)
    (v : Outputs) (k : ShakeOutput) :
    Pr{let result ← (seedRun adversary
        (Absorb.setKeys seed (Absorb.swapOut seed (SeedModel.parameter material) gs v) k) q material answers
        table rnd)}[Hits (SeedSet (SeedModel.parameter material) seed) result.2] =
    Pr{let result ← seedRun adversary gs q material answers table rnd}[Hits (SeedSet (SeedModel.parameter material) seed) result.2] := by
  unfold seedRun
  exact probEvent_hits_eq₂ _ _ _ _
    (fun input _ => rfl)
    (seedGameAt_agree (SeedSet (SeedModel.parameter material) seed) adversary _ gs
      (fun input hnot => by
        rw [Absorb.setKeys_other seed _ _ (fun h => hnot (Or.inl (congrArg Subtype.val h)))]
        exact Absorb.swapOut_off seed _ gs v input fun domain h => hnot (Or.inr ⟨domain, h⟩))
      _ _ rnd q)

/-- For fixed material, labels and randomizers, a seed-free win has probability at most `q · 2^-D`
times the probability that uniform secrets give the public root. -/
theorem probEvent_win_le (adversary : Adversary) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (rnd : RTable) :
    Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
        ($ᵗ STab : ProbComp STab) >>= fun gs => seedRun adversary gs q material answers table rnd}[Win x] ≤
      q * eps * Pr{let x ←
        (do
          let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
          let v ← ($ᵗ Outputs : ProbComp Outputs)
          pure (table, v))}[rootVal ⟨graphFn material answers x.1⟩ (SeedModel.parameter material)
            (secretsOfOutputs x.2) = (publicData (labelsOf material answers)).root] := by
  set parameter := SeedModel.parameter material
  set root := (publicData (labelsOf material answers)).root
  let hits : MasterSeed → Eager.Table → STab → ℝ≥0∞ := fun seed table gs =>
    Pr{let result ← seedRun adversary gs q material answers table rnd}[Hits (SeedSet parameter seed) result.2]
  have hper : ∀ table gs, Pr{let x ← seedRun adversary gs q material answers table rnd}[Win x] ≤
      ∑' seed, hits seed table gs *
        (if Good ⟨graphFn material answers table⟩ gs ⟨root, parameter⟩ seed then 1 else 0) := by
    intro table gs
    calc _ ≤ Pr{let result ← seedRun adversary gs q material answers table rnd}[∃ seed, Hits (SeedSet parameter seed) result.2 ∧
          Good ⟨graphFn material answers table⟩ gs ⟨root, parameter⟩ seed] :=
          prEvent_mono_of_support _ _ _ fun result hres hwin =>
            win_touches adversary gs q material answers table rnd result hres hwin
      _ ≤ _ := probEvent_exists_le_tsum _ _
      _ = _ := tsum_congr fun seed => by
          by_cases hgood : Good ⟨graphFn material answers table⟩ gs ⟨root, parameter⟩ seed
          · simp only [hgood, and_true, ite_true, mul_one]
            rfl
          · simp [hgood]
  have hinv : ∀ seed table gs v k,
      hits seed table
          (Absorb.setKeys seed (Absorb.swapOut seed parameter gs v) k) =
        hits seed table gs :=
    fun seed table gs v k => hits_swap adversary gs q material answers table rnd seed v k
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc _ ≤ ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
        ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
        ∑' seed, hits seed table gs *
          (if Good ⟨graphFn material answers table⟩ gs ⟨root, parameter⟩ seed then 1 else 0) := by
        refine tsum_le_tsum fun table => mul_le_mul' le_rfl ?_
        rw [OracleComp.prEvent_bind_eq_tsum]
        exact tsum_le_tsum fun gs => mul_le_mul' le_rfl (hper table gs)
    _ = ∑' seed : MasterSeed, ∑' table : Eager.Table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
          ∑' gs : STab, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] * (hits seed table gs *
            (if Good ⟨graphFn material answers table⟩ gs ⟨root, parameter⟩ seed then 1 else 0)) := by
        simp only [← ENNReal.tsum_mul_left]
        calc _ = ∑' table : Eager.Table, ∑' seed : MasterSeed, ∑' gs : STab,
              Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
                (Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] * (hits seed table gs *
                  (if Good ⟨graphFn material answers table⟩ gs ⟨root, parameter⟩ seed then 1 else 0))) :=
              tsum_congr fun table => tsum_comm
          _ = _ := tsum_comm
    _ = ∑' seed : MasterSeed, ∑' table : Eager.Table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
          ∑' gs : STab, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
            (hits seed table gs * (eps * rootProb ⟨graphFn material answers table⟩ parameter root)) :=
        tsum_congr fun seed => touched_good_eq material answers parameter root seed (hits seed)
          (hinv seed)
    _ = ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
          ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
            (eps * rootProb ⟨graphFn material answers table⟩ parameter root *
              ∑' seed, hits seed table gs) := by
        simp only [← ENNReal.tsum_mul_left]
        calc _ = ∑' table : Eager.Table, ∑' seed : MasterSeed, ∑' gs : STab,
              Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
                (Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
                  (hits seed table gs * (eps * rootProb ⟨graphFn material answers table⟩ parameter root))) :=
              tsum_comm
          _ = ∑' table : Eager.Table, ∑' gs : STab, ∑' seed : MasterSeed,
              Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
                (Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
                  (hits seed table gs * (eps * rootProb ⟨graphFn material answers table⟩ parameter root))) :=
              tsum_congr fun table => tsum_comm
          _ = _ := tsum_congr fun table => tsum_congr fun gs => tsum_congr fun seed => by ring
    _ ≤ ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
          ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
            (eps * rootProb ⟨graphFn material answers table⟩ parameter root * q) :=
        tsum_le_tsum fun table => mul_le_mul' le_rfl (tsum_le_tsum fun gs =>
          mul_le_mul' le_rfl (mul_le_mul' le_rfl
            (tsum_probEvent_hits_le adversary gs q material answers table rnd)))
    _ ≤ ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
          (eps * rootProb ⟨graphFn material answers table⟩ parameter root * q) :=
        tsum_le_tsum fun table => mul_le_mul' le_rfl (DetValue.tsum_prob_mul_le _ _)
    _ = q * eps * ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
          rootProb ⟨graphFn material answers table⟩ parameter root := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun table => ?_
        ring
    _ = _ := by
        congr 1
        rw [OracleComp.prEvent_bind_eq_tsum]
        refine tsum_congr fun table => ?_
        congr 1
        rw [rootProb, show (($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
            (pure (table, v) : ProbComp (Eager.Table × Outputs))) =
            (fun v => (table, v)) <$> ($ᵗ Outputs : ProbComp Outputs) by rw [bind_pure_comp],
          prEvent_map]

end leanSphincs.SeedGame.Wald
