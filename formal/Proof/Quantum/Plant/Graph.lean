/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Core
public import Proof.Reduction.Natural

/-!
# Honest graph evaluation on the cut register

The full answer is kept for the planted oracle. The low bits suffice for the
classical graph equations. To use correctness for a graph containing every
FORS instance, we complete the unused instances without changing any planted row.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.PlantGraph
open Security Security.Graph Security.PrunedGraph Security.GraphCorrectness Concrete QuantumGame
variable [Params] {B : ℕ} (d : SeededReg B)

def hash : QueryImpl HashSpec Id := ⟨fun b => lowAnswer (d.view (domCell B .keccak b))⟩

abbrev shake : ShakeTable := ⟨fun b => d.view (domCell B .shake b)⟩

theorem run_eq {α : Type} (p : OracleComp HashesSpec α) : letI := shake d;
    d.runView p = evalWithAnswerFn (hash d) (Natural.tableHom.map p) := by
  let _ := shake d
  change evalWithAnswerFn (tableImpl d.view) p =
    evalWithAnswerFn (hash d) (simulateQ Natural.tableImpl p)
  induction p using OracleComp.inductionOn with
  | pure => rw [simulateQ_pure, evalWithAnswerFn_pure, evalWithAnswerFn_pure]
  | query_bind i k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
      show evalWithAnswerFn (tableImpl d.view) (liftM (HashesSpec.query i)) = _ from
        simulateQ_spec_query (tableImpl d.view) i]
    have e : tableImpl d.view i = evalWithAnswerFn (hash d) (Natural.tableImpl i) := by
      cases i with
      | inl b => exact (simulateQ_spec_query (hash d) b).symm
      | inr b =>
        change _ = evalWithAnswerFn (hash d) (tableQuery b)
        rw [tableQuery, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        rfl
    rw [e]
    exact ih _

theorem starts : letI := shake d; d.chainStarts = otsSecrets (hash d) d.parameter d.1 := by
  let _ := shake d
  funext lay tree leaf
  rw [SeededReg.chainStarts, run_eq, Natural.tableHom.map_otsSecrets]
  exact Completeness.eval_otsSecrets _ _ _ _ _ _

theorem secrets : letI := shake d; d.forsSecrets = ftsSecrets (hash d) d.parameter d.1 := by
  let _ := shake d
  funext index κ
  rw [SeededReg.forsSecrets, run_eq, Natural.tableHom.map_forsSecrets]
  exact Completeness.eval_forsSecrets _ _ _ _ _

theorem surrogate (sp : SurrogatePosition) : letI := shake d;
    d.surrogateValues sp.1.val = surrogates d.parameter d.1 sp.1 := by
  let _ := shake d
  rw [SeededReg.surrogateValues, run_eq, Natural.tableHom.map_surrogates]
  exact Completeness.surrogateTable_apply (hash d) _ _ _ sp.2
    (by rw [Completeness.layerHeight_top]; exact sp.1.isLt)

theorem keys : letI := shake d;
    d.keys = evalWithAnswerFn (hash d) (Seeded.keygenFromSeed d.1) := by
  let _ := shake d
  change d.runView (Seeded.keygenFromSeed d.1) = _
  rw [run_eq, Natural.tableHom.map_keygenFromSeed]

abbrev Labels := Position → ShakeOutput

def answer (lab : Labels) (p : Position) : ShakeOutput :=
  d.view (domCell B .keccak (canonicalGraphInput d.parameter d.chainStarts d.forsSecrets
    p fun q => lowAnswer (lab q)))

def write (lab : Labels) (p : Position) : Labels :=
  Function.update lab p (answer d lab p)

theorem outside (ps : List Position) (lab : Labels) (p : Position) (hp : p ∉ ps) :
    ps.foldl (write d) lab p = lab p := by
  induction ps generalizing lab with
  | nil => rfl
  | cons q ps ih =>
    rw [List.mem_cons, not_or] at hp
    rw [List.foldl_cons, ih _ hp.2, write, Function.update_of_ne hp.1]

theorem agree (lab lab' : Labels) (p : Position)
    (he : ∀ q ∈ p.children, lab q = lab' q) :
    answer d lab p = answer d lab' p := by
  unfold answer
  rw [canonicalGraphInput_congr d.parameter d.chainStarts d.forsSecrets p
    (fun q => lowAnswer (lab q)) (fun q => lowAnswer (lab' q)) (fun q h => by rw [he q h])]

theorem filled (ps : List Position) (lab : Labels)
    (hs : ps.Pairwise (fun p q => p.depth ≤ q.depth)) (hn : ps.Nodup)
    (p : Position) (hp : p ∈ ps) :
    ps.foldl (write d) lab p = answer d (ps.foldl (write d) lab) p := by
  induction ps generalizing lab with
  | nil => simp at hp
  | cons q ps ih =>
    rw [List.pairwise_cons] at hs
    rw [List.nodup_cons] at hn
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [outside _ _ _ _ hn.1, write, Function.update_self]
      apply agree
      intro u hu
      have hlt := Position.depth_lt_of_mem_children hu
      rw [outside _ _ _ _ (fun h => (hs.1 u h).not_gt hlt),
        Function.update_of_ne (fun e => (ne_of_lt hlt) (congrArg Position.depth e))]
    · exact ih _ hs.2 hn.2 hp

theorem wide (p : Position) (hp : Planted p) :
    d.wideLabels p = answer d d.wideLabels p :=
  filled d _ _ (graphOrder_sorted Planted) (graphOrder_nodup Planted) p
    ((mem_graphOrder _ _).mpr hp)

def extra (p : Position) : Prop := active p ∧ ¬ Planted p

theorem child {p q : Position} (hp : Planted p) (hq : q ∈ p.children) : ¬ extra q := by
  cases p <;> simp only [Position.children] at hq
  all_goals
    (try split_ifs at hq) <;> simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn] at hq
  all_goals
    first | subst q | (rcases hq with rfl | rfl) | obtain ⟨i, rfl⟩ := hq
  all_goals simp [extra, active, Planted, Position.froot] at hp ⊢
  all_goals exact hp

noncomputable def full : Labels :=
  (graphOrder extra).foldl (write d) d.wideLabels

theorem keep (p : Position) (h : ¬ extra p) : full d p = d.wideLabels p :=
  outside d _ _ _ (fun hm => h ((mem_graphOrder extra p).mp hm))

theorem fixed (p : Position) (hp : active p) :
    full d p = answer d (full d) p := by
  by_cases h : Planted p
  · rw [keep d p (fun he => he.2 h), wide d p h]
    exact agree d _ _ _ (fun q hq => (keep d q (child h hq)).symm)
  exact filled d _ _ (graphOrder_sorted extra) (graphOrder_nodup extra) p
    ((mem_graphOrder extra _).mpr ⟨hp,h⟩)

noncomputable def labels : CanonicalGraphLabels := fun p => lowAnswer (full d p)

theorem consistent : letI := shake d; Consistent (hash d) d.parameter d.1 (labels d) := by
  let _ := shake d
  intro p hp
  have he := fixed d p hp
  rw [answer, starts, secrets] at he
  exact congrArg lowAnswer he

theorem boundary_eq (f : Fin maxLayerHeight → Digest) (p : Position) :
    boundary f p = (surrogateAt p).map (fun s => f s.1) := by
  cases p <;> simp only [boundary, surrogateAt] <;> (try split_ifs) <;> rfl

theorem correct_boundary : letI := shake d; BoundaryCorrect d.parameter d.1 (labels d) := by
  let _ := shake d
  intro p v hb
  have hi := boundary_inactive _ _ _ hb
  have hnp : ¬Planted p := by
    cases p <;> simp [active, Planted] at hi ⊢ <;> exact hi
  rw [labels, keep d p (fun he => hi he.1),
    show d.wideLabels p = d.initialLabels p from outside d (graphOrder Planted) _ _
      (fun h => hnp ((mem_graphOrder _ _).mp h))]
  apply Eq.trans _ (initialLabels_boundary _ _ _ hb)
  rw [boundary_eq] at hb
  obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [SeededReg.initialLabels, hsp, initialLabels, boundary_eq, hsp]
  simp only [Option.map_some, lowAnswer, BitVec.setWidth_setWidth_of_le _
    hashOutputBits_le_shakeOutputBits, surrogate d]

theorem correct : letI := shake d;
    GraphView.DataCorrect (hash d) d.parameter d.1 (GraphView.publicData (labels d)) := by
  let _ := shake d
  exact GraphView.publicData_correct _ _ _ _ (consistent d) (correct_boundary d)

theorem key_material : letI := shake d;
    d.keys = (⟨evalWithAnswerFn (hash d) (Seeded.treeRoot d.parameter topLayer rootTree d.1),
      d.parameter⟩, Completeness.honestKey (hash d) d.1 d.parameter d.keys.1.root
        (keyPrf (evalWithAnswerFn (hash d) (deriveKeys d.1)))) := by
  let _ := shake d
  have he := (keys d).trans
    (Completeness.eval_keygenFromSeed_honestKey (hash d) d.1 _ rfl _ rfl)
  unfold SeededReg.parameter
  rw [he]

theorem tree_label (pad : Labels) (l : Layer) (t : TreeIndex)
    (n : ℕ) (hn : n ≤ maxLayerHeight) (i : LeafIndex)
    (ha : active (treePosition l t n hn i)) :
    lowAnswer (plantedLabels d pad (treePosition l t n hn i)) =
      labels d (treePosition l t n hn i) := by
  have hp : Planted (treePosition l t n hn i) := by cases n <;> exact ha
  rw [labels, keep d _ (fun he => he.2 hp)]
  cases n <;> simp only [treePosition] at hp ⊢ <;> simp [plantedLabels, hp]

theorem root (pad : Labels) :
    (GraphView.publicData (fun p => lowAnswer (plantedLabels d pad p))).root = d.keys.1.root := by
  let _ := shake d
  have ha := spinePosition_active _ (Completeness.keptHeight_le topLayer)
    (layerHeight_le topLayer)
  simp only [spineIndex, Nat.zero_div] at ha
  refine Eq.trans (congrArg truncateHash (tree_label d pad _ _ _ _ _ ha)) ?_
  exact (correct d).root.trans (congrArg (fun k => k.1.root) (key_material d)).symm

theorem publicKey {L : ℕ} (hfin : SlotHistory) (z : ExchangeReg B L × PlantAux signatureLimit L B) :
    (plantedOf hfin z).1.publicKey = z.1.1.keys.1 := by
  exact congrArg (fun r => PublicKey.mk r z.1.1.keys.1.parameter) (root z.1.1 z.2.labels)

end leanSphincs.QuantumProof.PlantGraph
