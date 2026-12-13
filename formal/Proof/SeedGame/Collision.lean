module

public import Proof.SeedGame.Tree
public import Proof.SeedGame.Resample
public import Proof.Reduction.EagerOracle

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-!
# Proof of seed: two independent keys rarely share a root

Under a uniform table of short inputs and one `P`, two independent uniform tables of secrets give the
same root of the top layer with probability at most `(h_top + w + 1) / 2^D` (`probEvent_root_collision`):
`h_top` is the height of the top layer, `w` the length of a chain and `D = 8 n` the bits of a hash value.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.SeedGame.Collision

variable [Params]

open Concrete Completeness _root_.leanSphincs.SeedGame.Tree Resample Security Eager Short

attribute [local instance] Classical.propDecidable
set_option maxRecDepth 10000

/-- One 256-bit value per secret; the first `n` bytes of each are the secret. -/
abbrev Outputs := SeedModel.SecretOutputs

noncomputable instance : SampleableType Outputs := SeedModel.secretOutputsSampleableType

noncomputable instance unitOutputSampleable : SampleableType (Unit → HashOutput) :=
  SampleableType.ofFintype _

def secretsOfOutputs (outputs : Outputs) : Secrets := outputs

/-- The answers of a uniform table of short inputs. -/
noncomputable def answersOf (table : Eager.Table) : QueryImpl HashSpec Id := ⟨extend ∅ table⟩

theorem answersOf_short (table : Eager.Table) {input : HashInput} (h : IsShort input) :
    answersOf table input = table ⟨input, h⟩ := by
  simp [answersOf, extend, h]

theorem answersOf_long (table : Eager.Table) {input : HashInput} (h : ¬IsShort input) :
    answersOf table input = 0 := by
  simp [answersOf, extend, h]
  rfl

/-- The sample: two independent tables of outputs, then the table of short inputs. -/
noncomputable def sample : ProbComp (Eager.Table × Outputs × Outputs) := do
  let v ← ($ᵗ Outputs : ProbComp Outputs)
  let w ← ($ᵗ Outputs : ProbComp Outputs)
  let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
  pure (table, v, w)

/-! ### Reading the table off one address -/

/-- A short input at the address of `domain` under `P`. -/
def AtDomain (parameter : PublicParameter) (domain : HashDomain) (input : ShortIn) : Prop :=
  ∃ payload, input.val = tweakableHashInput parameter domain payload

/-- `g` and `g'` agree on every tweakable input under `P` at an address other than `fields`. -/
def AgreeOff (parameter : PublicParameter) (fields : TweakFields) (g g' : QueryImpl HashSpec Id) :
    Prop :=
  ∀ domain payload, hashDomainFields domain ≠ fields →
    g (tweakableHashInput parameter domain payload) = g' (tweakableHashInput parameter domain payload)

theorem agreeOff_of_tables (parameter : PublicParameter) (domain : HashDomain)
    (table table' : Eager.Table)
    (h : ∀ input, ¬AtDomain parameter domain input → table input = table' input) :
    AgreeOff parameter (hashDomainFields domain) (answersOf table) (answersOf table') := by
  intro domain' payload hne
  by_cases hshort : IsShort (tweakableHashInput parameter domain' payload)
  · rw [answersOf_short _ hshort, answersOf_short _ hshort]
    apply h
    rintro ⟨payload', heq⟩
    exact hne (tweakableInput_injective heq).1
  · rw [answersOf_long _ hshort, answersOf_long _ hshort]

theorem th_eq_split {g : QueryImpl HashSpec Id} {parameter : PublicParameter} {domain : HashDomain}
    {payload payload' : HashInput}
    (h : th g parameter domain payload = th g parameter domain payload') :
    (tweakableHashInput parameter domain payload ≠ tweakableHashInput parameter domain payload' ∧
      truncateHash (g (tweakableHashInput parameter domain payload)) =
        truncateHash (g (tweakableHashInput parameter domain payload'))) ∨ payload = payload' := by
  by_cases heq : tweakableHashInput parameter domain payload =
      tweakableHashInput parameter domain payload'
  · exact Or.inr (tweakableInput_injective heq).2.2
  · exact Or.inl ⟨heq, h⟩

theorem probEvent_fresh (parameter : PublicParameter) (domain : HashDomain)
    (left right : Eager.Table → Outputs → Outputs → HashInput)
    (hleft : ∀ table v w, (left table v w).length ≤ hashBytes * numChains)
    (hright : ∀ table v w, (right table v w).length ≤ hashBytes * numChains)
    (hleftDep : ∀ v w table table', (∀ input, ¬AtDomain parameter domain input →
      table input = table' input) → left table v w = left table' v w)
    (hrightDep : ∀ v w table table', (∀ input, ¬AtDomain parameter domain input →
      table input = table' input) → right table v w = right table' v w) :
    Pr{let x ← sample}[tweakableHashInput parameter domain (left x.1 x.2.1 x.2.2) ≠
          tweakableHashInput parameter domain (right x.1 x.2.1 x.2.2) ∧
        truncateHash (answersOf x.1 (tweakableHashInput parameter domain (left x.1 x.2.1 x.2.2))) =
          truncateHash (answersOf x.1
            (tweakableHashInput parameter domain (right x.1 x.2.1 x.2.2)))] ≤
      (2 ^ digestBits : ℝ≥0∞)⁻¹ := by
  have hshort : ∀ payload : HashInput, payload.length ≤ hashBytes * numChains →
      IsShort (tweakableHashInput parameter domain payload) := by
    intro payload hlen
    simp only [IsShort, bound, tweakableHashInput_length]
    omega
  unfold sample
  refine probEvent_bind_le _ _ _ _ fun v => probEvent_bind_le _ _ _ _ fun w => ?_
  rw [show (($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
      (pure (table, v, w) : ProbComp (Eager.Table × Outputs × Outputs))) =
      (fun table => (table, v, w)) <$> ($ᵗ Eager.Table : ProbComp Eager.Table) by
    rw [bind_pure_comp], prEvent_map]
  let X : Eager.Table → ShortIn := fun table =>
    ⟨tweakableHashInput parameter domain (left table v w), hshort _ (hleft table v w)⟩
  let Y : Eager.Table → ShortIn := fun table =>
    ⟨tweakableHashInput parameter domain (right table v w), hshort _ (hright table v w)⟩
  refine le_trans (prEvent_mono_of_support _ _ _ fun table _ hevent => ?_)
    (probEvent_fresh_pair (D := ShortIn) (AtDomain parameter domain) X Y
      (fun table => ⟨_, rfl⟩) (fun table => ⟨_, rfl⟩)
      (fun table table' h => Subtype.ext (by
        simp only [X]
        rw [hleftDep v w table table' h]))
      (fun table table' h => Subtype.ext (by
        simp only [Y]
        rw [hrightDep v w table table' h])))
  simp only at hevent
  refine ⟨fun heq => hevent.1 (congrArg Subtype.val heq), ?_⟩
  have h := hevent.2
  rw [answersOf_short _ (hshort _ (hleft table v w)),
    answersOf_short _ (hshort _ (hright table v w))] at h
  exact h

theorem probEvent_baseWith (half : HashOutput → Digest)
    (hhalf : ∀ c, Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[half u = c] =
      (2 ^ digestBits : ℝ≥0∞)⁻¹) (domain : SeedModel.SecretPosition) :
    Pr{let x ← sample}[half (x.2.1 domain) = half (x.2.2 domain)] ≤
      (2 ^ digestBits : ℝ≥0∞)⁻¹ := by
  unfold sample
  refine probEvent_bind_le _ _ _ _ fun v => ?_
  rw [OracleComp.prEvent_bind_eq_tsum]
  have hinner : ∀ w : Outputs,
      Pr{let x ←
        ($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
          (pure (table, v, w) : ProbComp _)}[half (x.2.1 domain) = half (x.2.2 domain)] =
        if half (v domain) = half (w domain) then 1 else 0 := by
    intro w
    rw [show (($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
        (pure (table, v, w) : ProbComp (Eager.Table × Outputs × Outputs))) =
        (fun table => (table, v, w)) <$> ($ᵗ Eager.Table : ProbComp Eager.Table) by
      rw [bind_pure_comp], prEvent_map]
    split
    · rename_i h
      rw [OracleComp.prEvent_eq_one_iff]
      exact fun _ _ => h
    · rename_i h
      rw [OracleComp.prEvent_eq_zero_iff]
      exact fun _ _ => h
  simp only [hinner]
  have hpoint := probEvent_point (D := SeedModel.SecretPosition) (R := HashOutput) domain
    (fun u => half u = half (v domain))
  rw [hhalf] at hpoint
  rw [← hpoint, OracleComp.prEvent_eq_tsum_ite]
  refine le_of_eq (tsum_congr fun w => ?_)
  by_cases h : half (v domain) = half (w domain)
  · simp [h]
  · have h' : ¬half (w domain) = half (v domain) := fun h'' => h h''.symm
    simp [h, h']

theorem probEvent_base (domain : SeedModel.SecretPosition) :
    Pr{let x ← sample}[truncateHash (x.2.1 domain) = truncateHash (x.2.2 domain)] ≤
      (2 ^ digestBits : ℝ≥0∞)⁻¹ :=
  probEvent_baseWith truncateHash probEvent_truncate_eq domain

theorem nodePayload_inj {a b a' b' : Digest} (h : nodePayload a b = nodePayload a' b') :
    a = a' ∧ b = b' := by
  unfold nodePayload at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [bytesLE_length])
  exact ⟨bytesLE_injective h1, bytesLE_injective h2⟩

theorem leafPayload_head {e e' : ChainIndex → Digest} (h : leafPayload e = leafPayload e') :
    e ⟨0, numChains_pos⟩ = e' ⟨0, numChains_pos⟩ :=
  congrFun (flatMap_ofFn_injective (bytesLE hashBytes) hashBytes (bytesLE_length hashBytes)
    (fun _ _ => bytesLE_injective) h) _

/-! ### What a value reads -/

theorem fields_type (type : Nat) (lay : Layer) (tree : TreeIndex) (keypair word2 word3 : Nat) :
    (treeFields type lay tree keypair word2 word3).type = BitVec.ofNat 8 type := rfl

theorem fields_word2 (type : Nat) (lay : Layer) (tree : TreeIndex) (keypair word2 word3 : Nat) :
    (treeFields type lay tree keypair word2 word3).word2 = BitVec.ofNat 32 word2 := rfl

theorem fields_word3 (type : Nat) (lay : Layer) (tree : TreeIndex) (keypair word2 word3 : Nat) :
    (treeFields type lay tree keypair word2 word3).word3 = BitVec.ofNat 32 word3 := rfl

theorem chain_ne_leaf (lay lay' : Layer) (tree tree' : TreeIndex) (leaf leaf' : LeafIndex)
    (chainIdx : ChainIndex) (step : ChainStep) :
    hashDomainFields (.chain lay tree leaf chainIdx step) ≠ hashDomainFields (.leaf lay' tree' leaf') := by
  intro h
  have := congrArg TweakFields.type h
  simp only [hashDomainFields, fields_type] at this
  exact absurd this (by decide)

theorem chain_ne_node (lay lay' : Layer) (tree tree' : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) (step : ChainStep) (level nodeIdx : Nat) :
    hashDomainFields (.chain lay tree leaf chainIdx step) ≠
      hashDomainFields (.node lay' tree' level nodeIdx) := by
  intro h
  have := congrArg TweakFields.type h
  simp only [hashDomainFields, fields_type] at this
  exact absurd this (by decide)

theorem leaf_ne_node (lay lay' : Layer) (tree tree' : TreeIndex) (leaf : LeafIndex)
    (level nodeIdx : Nat) :
    hashDomainFields (.leaf lay tree leaf) ≠ hashDomainFields (.node lay' tree' level nodeIdx) := by
  intro h
  have := congrArg TweakFields.type h
  simp only [hashDomainFields, fields_type] at this
  exact absurd this (by decide)

theorem chain_ne_chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex)
    (step step' : ChainStep) (h : step ≠ step') :
    hashDomainFields (.chain lay tree leaf chainIdx step) ≠
      hashDomainFields (.chain lay tree leaf chainIdx step') := by
  intro heq
  have := congrArg TweakFields.word3 heq
  simp only [hashDomainFields, fields_word3] at this
  have hs : step.val < chainLength - 1 := step.isLt
  have hs' : step'.val < chainLength - 1 := step'.isLt
  have hlen : chainLength - 1 < 2 ^ 32 := by have := chainLength_le; omega
  exact h (Fin.ext (ofNat_inj_of_lt' (by omega) (by omega) this))

theorem node_ne_node (lay lay' : Layer) (tree tree' : TreeIndex) (level level' nodeIdx nodeIdx' : Nat)
    (hlevel : level ≠ level') (hl : level < 2 ^ 32) (hl' : level' < 2 ^ 32) :
    hashDomainFields (.node lay tree level nodeIdx) ≠
      hashDomainFields (.node lay' tree' level' nodeIdx') := by
  intro heq
  have := congrArg TweakFields.word2 heq
  simp only [hashDomainFields, fields_word2] at this
  exact hlevel (ofNat_inj_of_lt' hl hl' this)

theorem chainVal_congr_below {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex) (steps : Nat)
    (h : ∀ step : ChainStep, step.val < steps → ∀ payload,
      g (tweakableHashInput parameter (.chain lay tree leaf chainIdx step) payload) =
        g' (tweakableHashInput parameter (.chain lay tree leaf chainIdx step) payload))
    (value : Digest) :
    chainVal g parameter lay tree leaf chainIdx 0 steps value =
      chainVal g' parameter lay tree leaf chainIdx 0 steps value := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [chainVal, chainVal, ih (fun step hstep => h step (by omega))]
      split
      · rename_i hs
        simp only [th]
        rw [h ⟨0 + steps, hs⟩ (by simp)]
      · rfl

/-- Agreement at every chain step, every leaf and every node of level at most `L`. -/
def AgreeLevel (parameter : PublicParameter) (L : Nat) (g g' : QueryImpl HashSpec Id) : Prop :=
  (∀ lay tree leaf chainIdx step payload,
    g (tweakableHashInput parameter (.chain lay tree leaf chainIdx step) payload) =
      g' (tweakableHashInput parameter (.chain lay tree leaf chainIdx step) payload)) ∧
  (∀ lay tree leaf payload,
    g (tweakableHashInput parameter (.leaf lay tree leaf) payload) =
      g' (tweakableHashInput parameter (.leaf lay tree leaf) payload)) ∧
  (∀ lay tree level nodeIdx payload, level ≤ L →
    g (tweakableHashInput parameter (.node lay tree level nodeIdx) payload) =
      g' (tweakableHashInput parameter (.node lay tree level nodeIdx) payload))

theorem leafVal_congr_level {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter} {L : Nat}
    (h : AgreeLevel parameter L g g') (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (secrets : Secrets) :
    leafVal g parameter lay tree leaf secrets = leafVal g' parameter lay tree leaf secrets := by
  have hc : ∀ chainIdx, chainVal g parameter lay tree leaf chainIdx 0 (chainLength - 1)
      (truncateHash (secrets (.inl (lay, tree, leaf, chainIdx)))) = chainVal g' parameter lay tree leaf chainIdx 0
        (chainLength - 1) (truncateHash (secrets (.inl (lay, tree, leaf, chainIdx)))) :=
    fun chainIdx => chainVal_congr_below lay tree leaf chainIdx _
      (fun step _ payload => h.1 lay tree leaf chainIdx step payload) _
  rw [leafVal, leafVal, funext hc]
  simp only [th, h.2.1]

theorem nodeVal_congr_level {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter} {L : Nat}
    (h : AgreeLevel parameter L g g') (lay : Layer) (tree : TreeIndex) (secrets : Secrets)
    (level nodeIdx : Nat) (hlevel : level ≤ L) :
    nodeVal g parameter lay tree secrets level nodeIdx =
      nodeVal g' parameter lay tree secrets level nodeIdx := by
  induction level generalizing nodeIdx with
  | zero => exact leafVal_congr_level h _ _ _ _
  | succ level ih =>
      rw [nodeVal, nodeVal, ih _ (by omega), ih _ (by omega)]
      simp only [th]
      rw [h.2.2 lay tree (level + 1) nodeIdx _ hlevel]

theorem spineVal_congr_level {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (lay : Layer) (tree : TreeIndex) (secrets : Secrets) (steps : Nat)
    (h : AgreeLevel parameter (keptHeight lay + steps) g g') :
    spineVal g parameter lay tree secrets steps =
      spineVal g' parameter lay tree secrets steps := by
  induction steps with
  | zero => exact nodeVal_congr_level h _ _ _ _ _ (by omega)
  | succ steps ih =>
      have h' : AgreeLevel parameter (keptHeight lay + steps) g g' :=
        ⟨h.1, h.2.1, fun lay tree level nodeIdx payload hl => h.2.2 lay tree level nodeIdx payload
          (by omega)⟩
      rw [spineVal, spineVal, ih h']
      simp only [th]
      rw [h.2.2 lay tree _ _ _ (by omega)]

theorem agreeLevel_of_off {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    {lay : Layer} {tree : TreeIndex} {L nodeIdx : Nat} (hL : L + 1 < 2 ^ 32)
    (h : AgreeOff parameter (hashDomainFields (.node lay tree (L + 1) nodeIdx)) g g') :
    AgreeLevel parameter L g g' :=
  ⟨fun lay' tree' leaf chainIdx step payload => h _ payload (chain_ne_node _ _ _ _ _ _ _ _ _),
    fun lay' tree' leaf payload => h _ payload (leaf_ne_node _ _ _ _ _ _ _),
    fun lay' tree' level idx payload hl => h _ payload
      (node_ne_node _ _ _ _ _ _ _ _ (by omega) (by omega) hL)⟩

/-! ### The path -/

noncomputable abbrev eps : ℝ≥0∞ := (2 ^ digestBits : ℝ≥0∞)⁻¹

theorem union_le (event left right : Eager.Table × Outputs × Outputs → Prop)
    (h : ∀ x, event x → left x ∨ right x) :
    Pr{let x ← sample}[event x] ≤ Pr{let x ← sample}[left x] + Pr{let x ← sample}[right x] :=
  le_trans (prEvent_mono_of_support _ _ _ fun x _ hx => h x hx) (prEvent_or_le _ _ _)

theorem probEvent_chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex)
    (parameter : PublicParameter) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    Pr{let x ← sample}[chainVal (answersOf x.1) parameter lay tree leaf chainIdx 0 steps
            (truncateHash (secretsOfOutputs x.2.1 (.inl (lay, tree, leaf, chainIdx)))) =
          chainVal (answersOf x.1) parameter lay tree leaf chainIdx 0 steps
            (truncateHash (secretsOfOutputs x.2.2 (.inl (lay, tree, leaf, chainIdx))))] ≤
      ((steps + 1 : ℕ) : ℝ≥0∞) * eps := by
  induction steps with
  | zero =>
      simpa [chainVal, secretsOfOutputs] using probEvent_base (.inl (lay, tree, leaf, chainIdx))
  | succ steps ih =>
      have hs : steps < chainLength - 1 := by omega
      let step : ChainStep := ⟨steps, hs⟩
      let value : Eager.Table → Outputs → HashInput := fun table v =>
        bytesLE hashBytes (chainVal (answersOf table) parameter lay tree leaf chainIdx 0 steps
          (truncateHash (secretsOfOutputs v (.inl (lay, tree, leaf, chainIdx)))))
      have hdep : ∀ (v : Outputs) table table', (∀ input,
          ¬AtDomain parameter (.chain lay tree leaf chainIdx step) input →
            table input = table' input) → value table v = value table' v := by
        intro v table table' h
        have hoff := agreeOff_of_tables parameter _ table table' h
        simp only [value]
        rw [chainVal_congr_below lay tree leaf chainIdx steps (fun step' hstep' payload =>
          hoff _ payload (chain_ne_chain _ _ _ _ _ _ (fun heq => by
            rw [heq] at hstep'; exact absurd hstep' (lt_irrefl _))))]
      refine le_trans (union_le _
        (fun x => tweakableHashInput parameter (.chain lay tree leaf chainIdx step)
            (value x.1 x.2.1) ≠ tweakableHashInput parameter (.chain lay tree leaf chainIdx step)
              (value x.1 x.2.2) ∧
          truncateHash (answersOf x.1 (tweakableHashInput parameter
            (.chain lay tree leaf chainIdx step) (value x.1 x.2.1))) =
          truncateHash (answersOf x.1 (tweakableHashInput parameter
            (.chain lay tree leaf chainIdx step) (value x.1 x.2.2))))
        (fun x => chainVal (answersOf x.1) parameter lay tree leaf chainIdx 0 steps
            (truncateHash (secretsOfOutputs x.2.1 (.inl (lay, tree, leaf, chainIdx)))) =
          chainVal (answersOf x.1) parameter lay tree leaf chainIdx 0 steps
            (truncateHash (secretsOfOutputs x.2.2 (.inl (lay, tree, leaf, chainIdx)))))
        (fun x hx => ?_)) ?_
      · rw [chainVal, chainVal, Nat.zero_add, dite_eq_left hs, dite_eq_left hs] at hx
        rcases th_eq_split hx with hfresh | hpayload
        · exact Or.inl hfresh
        · exact Or.inr (bytesLE_injective hpayload)
      · refine le_trans (add_le_add (probEvent_fresh parameter _ (fun table v _ => value table v)
          (fun table _ w => value table w)
          (fun _ _ _ => by simp only [value, bytesLE_length]; exact hashBytes_le_mul)
          (fun _ _ _ => by simp only [value, bytesLE_length]; exact hashBytes_le_mul)
          (fun v _ table table' h => hdep v table table' h)
          (fun _ w table table' h => hdep w table table' h)) (ih (by omega))) (le_of_eq ?_)
        push_cast
        ring

theorem probEvent_leaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (parameter : PublicParameter) :
    Pr{let x ← sample}[leafVal (answersOf x.1) parameter lay tree leaf (secretsOfOutputs x.2.1) =
          leafVal (answersOf x.1) parameter lay tree leaf (secretsOfOutputs x.2.2)] ≤
      ((chainLength + 1 : ℕ) : ℝ≥0∞) * eps := by
  let chainIdx : ChainIndex := ⟨0, numChains_pos⟩
  let ends : Eager.Table → Outputs → ChainIndex → Digest := fun table v c =>
    chainVal (answersOf table) parameter lay tree leaf c 0 (chainLength - 1)
      (truncateHash (secretsOfOutputs v (.inl (lay, tree, leaf, c))))
  have hdep : ∀ (v : Outputs) table table', (∀ input,
      ¬AtDomain parameter (.leaf lay tree leaf) input → table input = table' input) →
      leafPayload (ends table v) = leafPayload (ends table' v) := by
    intro v table table' h
    have hoff := agreeOff_of_tables parameter _ table table' h
    exact congrArg leafPayload (funext fun c => chainVal_congr_below lay tree leaf c _
      (fun step _ payload => hoff _ payload (chain_ne_leaf _ _ _ _ _ _ _ _)) _)
  refine le_trans (union_le _
    (fun x => tweakableHashInput parameter (.leaf lay tree leaf) (leafPayload (ends x.1 x.2.1)) ≠
        tweakableHashInput parameter (.leaf lay tree leaf) (leafPayload (ends x.1 x.2.2)) ∧
      truncateHash (answersOf x.1 (tweakableHashInput parameter (.leaf lay tree leaf)
        (leafPayload (ends x.1 x.2.1)))) =
      truncateHash (answersOf x.1 (tweakableHashInput parameter (.leaf lay tree leaf)
        (leafPayload (ends x.1 x.2.2)))))
    (fun x => ends x.1 x.2.1 chainIdx = ends x.1 x.2.2 chainIdx) (fun x hx => ?_)) ?_
  · rw [leafVal, leafVal] at hx
    rcases th_eq_split hx with hfresh | hpayload
    · exact Or.inl hfresh
    · exact Or.inr (leafPayload_head hpayload)
  · refine le_trans (add_le_add (probEvent_fresh parameter _ (fun table v _ => leafPayload (ends table v))
      (fun table _ w => leafPayload (ends table w)) (fun _ _ _ => by rw [leafPayload_length])
      (fun _ _ _ => by rw [leafPayload_length])
      (fun v _ table table' h => hdep v table table' h)
      (fun _ w table table' h => hdep w table table' h))
      (probEvent_chain lay tree leaf chainIdx parameter (chainLength - 1) le_rfl)) (le_of_eq ?_)
    have hlength : chainLength - 1 + 1 = chainLength := by have := two_le_chainLength; omega
    rw [hlength]
    push_cast
    ring

theorem probEvent_node (lay : Layer) (tree : TreeIndex) (parameter : PublicParameter)
    (level : Nat) (hlevel : level < 2 ^ 32) (nodeIdx : Nat) :
    Pr{let x ←
        sample}[nodeVal (answersOf x.1) parameter lay tree (secretsOfOutputs x.2.1) level nodeIdx =
          nodeVal (answersOf x.1) parameter lay tree (secretsOfOutputs x.2.2) level nodeIdx] ≤ ((level + chainLength + 1 : ℕ) : ℝ≥0∞) * eps := by
  induction level generalizing nodeIdx with
  | zero => simpa [nodeVal] using probEvent_leaf lay tree (leafOfNat nodeIdx) parameter
  | succ level ih =>
      let child : Eager.Table → Outputs → Nat → Digest := fun table v j =>
        nodeVal (answersOf table) parameter lay tree (secretsOfOutputs v) level j
      let payload : Eager.Table → Outputs → HashInput := fun table v =>
        nodePayload (child table v (2 * nodeIdx)) (child table v (2 * nodeIdx + 1))
      have hdep : ∀ (v : Outputs) table table', (∀ input,
          ¬AtDomain parameter (.node lay tree (level + 1) nodeIdx) input →
            table input = table' input) → payload table v = payload table' v := by
        intro v table table' h
        have hlev := agreeLevel_of_off (L := level) hlevel
          (agreeOff_of_tables parameter _ table table' h)
        simp only [payload, child]
        rw [nodeVal_congr_level hlev _ _ _ _ _ le_rfl, nodeVal_congr_level hlev _ _ _ _ _ le_rfl]
      refine le_trans (union_le _
        (fun x => tweakableHashInput parameter (.node lay tree (level + 1) nodeIdx)
            (payload x.1 x.2.1) ≠ tweakableHashInput parameter (.node lay tree (level + 1) nodeIdx)
              (payload x.1 x.2.2) ∧
          truncateHash (answersOf x.1 (tweakableHashInput parameter
            (.node lay tree (level + 1) nodeIdx) (payload x.1 x.2.1))) =
          truncateHash (answersOf x.1 (tweakableHashInput parameter
            (.node lay tree (level + 1) nodeIdx) (payload x.1 x.2.2))))
        (fun x => child x.1 x.2.1 (2 * nodeIdx) = child x.1 x.2.2 (2 * nodeIdx))
        (fun x hx => ?_)) ?_
      · rw [nodeVal, nodeVal] at hx
        rcases th_eq_split hx with hfresh | hpayload
        · exact Or.inl hfresh
        · exact Or.inr (nodePayload_inj hpayload).1
      · refine le_trans (add_le_add (probEvent_fresh parameter _ (fun table v _ => payload table v)
          (fun table _ w => payload table w)
          (fun _ _ _ => by simp only [payload, nodePayload_length]; exact two_hashBytes_le)
          (fun _ _ _ => by simp only [payload, nodePayload_length]; exact two_hashBytes_le)
          (fun v _ table table' h => hdep v table table' h)
          (fun _ w table table' h => hdep w table table' h))
          (ih (by omega) (2 * nodeIdx))) (le_of_eq ?_)
        push_cast
        ring

theorem layerHeight_top : layerHeight topLayer = maxLayerHeight := by
  simp [layerHeight, topLayer]

theorem keptHeight_top_le : keptHeight topLayer ≤ maxLayerHeight := by
  have h1 := Params.subtreeHeight_le
  have h2 := Params.below_le
  simp only [keptHeight, topLayer, heightBelow, maxLayerHeight, ite_eq_left, Nat.sub_zero]
  omega

theorem maxLayerHeight_lt : maxLayerHeight < 2 ^ 31 := by
  have := maxLayerHeight_le
  have := totalHeight_le_34
  omega

theorem probEvent_base_against (domain : SeedModel.SecretPosition)
    (value : Eager.Table → Outputs → Digest) :
    Pr{let x ← sample}[truncateHash (x.2.1 domain) = value x.1 x.2.2] ≤ eps := by
  have hswap : sample =ᵈ (do
      let w ← ($ᵗ Outputs : ProbComp Outputs)
      let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
      let v ← ($ᵗ Outputs : ProbComp Outputs)
      pure (table, v, w)) := by
    unfold sample
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun w => ?_
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [hswap.prEvent_eq]
  refine probEvent_bind_le _ _ _ _ fun w => probEvent_bind_le _ _ _ _ fun table => ?_
  rw [show (($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
      (pure (table, v, w) : ProbComp (Eager.Table × Outputs × Outputs))) =
      (fun v => (table, v, w)) <$> ($ᵗ Outputs : ProbComp Outputs) by rw [bind_pure_comp],
    prEvent_map]
  have hpoint := probEvent_point (D := SeedModel.SecretPosition) (R := HashOutput) domain
    (fun u => truncateHash u = value table w)
  rw [probEvent_truncate_eq] at hpoint
  exact le_of_eq hpoint

/-- Two independent keys share the root of the top layer with probability at most `(h_top + w + 1) / 2^D`. -/
theorem probEvent_root_collision (parameter : PublicParameter) :
    Pr{let x ← sample}[rootVal (answersOf x.1) parameter (secretsOfOutputs x.2.1) =
          rootVal (answersOf x.1) parameter (secretsOfOutputs x.2.2)] ≤
      ((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * eps := by
  have hkept := keptHeight_top_le
  have hmax := maxLayerHeight_lt
  unfold rootVal
  rw [layerHeight_top]
  rcases hsteps : maxLayerHeight - keptHeight topLayer with _ | steps
  · -- a full or a layered key: the root is the node of the kept height, at position `0`
    refine le_trans (prEvent_mono_of_support _ _ _ fun x _ hx => ?_)
      (le_trans (probEvent_node topLayer rootTree parameter (keptHeight topLayer) (by omega) 0) ?_)
    · simpa [spineVal] using hx
    · exact mul_le_mul' (by exact_mod_cast (by omega)) le_rfl
  · -- a pruned key: the root's sibling is a surrogate
    have hlevel : keptHeight topLayer + steps < maxLayerHeight := by omega
    let below : Eager.Table → Outputs → Digest := fun table v =>
      spineVal (answersOf table) parameter topLayer rootTree (secretsOfOutputs v) steps
    let sur : Outputs → Digest := fun v => truncateHash (v (.inr (.inr ⟨_, hlevel⟩)))
    let domain : HashDomain := .node topLayer rootTree (keptHeight topLayer + steps + 1) 0
    let payload : Eager.Table → Outputs → HashInput := fun table v => nodePayload (below table v) (sur v)
    have hsurrogate : ∀ v : Outputs, surVal (secretsOfOutputs v) (keptHeight topLayer + steps) = sur v := by
      intro v
      simp [surVal, hlevel, secretsOfOutputs, sur]
    have hroot : ∀ table v, spineVal (answersOf table) parameter topLayer rootTree
        (secretsOfOutputs v) (steps + 1) = th (answersOf table) parameter domain (payload table v) := by
      intro table v
      simp only [spineVal, payload, domain, below, hsurrogate]
    have hdep : ∀ (v : Outputs) table table', (∀ input,
        ¬AtDomain parameter domain input → table input = table' input) →
        payload table v = payload table' v := by
      intro v table table' h
      have hlev := agreeLevel_of_off (L := keptHeight topLayer + steps) (by omega)
        (agreeOff_of_tables parameter _ table table' h)
      simp only [payload, below]
      rw [spineVal_congr_level _ _ _ _ hlev]
    -- the payloads are equal: the two keys' surrogates are equal
    let second : Eager.Table × Outputs × Outputs → Prop := fun x => sur x.2.1 = sur x.2.2
    refine le_trans (union_le _
      (fun x => tweakableHashInput parameter domain (payload x.1 x.2.1) ≠
          tweakableHashInput parameter domain (payload x.1 x.2.2) ∧
        truncateHash (answersOf x.1 (tweakableHashInput parameter domain (payload x.1 x.2.1))) =
          truncateHash (answersOf x.1 (tweakableHashInput parameter domain (payload x.1 x.2.2))))
      second (fun x hx => ?_)) ?_
    · rw [hroot, hroot] at hx
      rcases th_eq_split hx with hfresh | hpayload
      · exact Or.inl hfresh
      · exact Or.inr (nodePayload_inj hpayload).2
    · have hsecond : Pr{let x ← sample}[second x] ≤ eps := by
        simp only [second]
        exact probEvent_base _
      refine le_trans (add_le_add (probEvent_fresh parameter _ (fun table v _ => payload table v)
        (fun table _ w => payload table w)
        (fun _ _ _ => by simp only [payload]; rw [nodePayload_length]; exact two_hashBytes_le)
        (fun _ _ _ => by simp only [payload]; rw [nodePayload_length]; exact two_hashBytes_le)
        (fun v _ table table' h => hdep v table table' h)
        (fun _ w table table' h => hdep w table table' h)) hsecond) ?_
      rw [← two_mul]
      exact mul_le_mul' (by exact_mod_cast (by omega)) le_rfl

end leanSphincs.SeedGame.Collision
