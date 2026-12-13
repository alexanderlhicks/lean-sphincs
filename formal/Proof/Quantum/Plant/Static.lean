/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Rows
public import Proof.Quantum.Hops.Secret.Roles

/-!
# Agreement off the message digest rows

Planted graph answers and stopped encoding trials recover the base table at
their canonical inputs. At other inputs the free cell carries the original
answer. All three cases apply to the entire analysis domain.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.PlantGraph
open Security Security.Graph Security.PrunedGraph Concrete QuantumGame
variable [Params] {B L s w : ℕ}

def RowValid (v : Visible s w) (a : AnalysisDom B) : Row → Prop
  | .visible p => a.1 = .keccak ∧ Planted p ∧ v.hiddenEdge p = none
  | .hidden p _ => a.1 = .keccak ∧ Planted p
  | .encoding _ => a.1 = .keccak
  | .digest m r => a.1 = .keccak ∧
      messageDigestInput v.publicKey.parameter v.publicKey.root m r = a.2.bytes
  | _ => True

attribute [local irreducible] TargetAssignment.parseFields Graph.positionAt encodingKeyAt
  Visible.hiddenEdge surrogateAt Visible.digestCell

theorem valid (v : Visible s w) (a : AnalysisDom B) : RowValid v a (v.row a) := by
  obtain ⟨tag,a⟩ := a
  cases tag with
  | shake => exact True.intro
  | keccak =>
    unfold Visible.row
    dsimp only
    split
    · rename_i mr h
      unfold Visible.digestCell at h
      split at h
      · rename_i he
        cases h
        exact ⟨rfl,he.choose_spec⟩
      · contradiction
    split
    · exact True.intro
    split
    · split
      · rename_i hp
        split
        · exact ⟨rfl,hp⟩
        · exact ⟨rfl,hp,by assumption⟩
      · split <;> exact True.intro
    · split
      · rfl
      · exact True.intro

theorem base (d : SeededReg B) (a : AnalysisDom B) (ht : a.1 = .keccak)
    (hn : a.2.bytes.length ≠ 128) : d.view a = d.2.2 a := by
  obtain ⟨tag,a⟩ := a
  change tag = .keccak at ht
  subst tag
  have h : a.bytes.length ≠ 128 := hn
  simp [SeededReg.view, honestTable, keyedRole, h]

variable (hfin : SlotHistory) (z : ExchangeReg B L × PlantAux signatureLimit L B)

theorem unplanted (a : AnalysisDom B)
    (hn : ¬plantedCell (vis hfin z) (hidden hfin z) a) :
    free hfin z (.inl a) = z.1.1.2.2 a := by
  classical
  change (if plantedCell (vis hfin z) (hidden hfin z) a then z.2.free a else z.1.1.2.2 a) = _
  exact ite_eq_right hn

theorem graph_cell (a : AnalysisDom B) (ht : a.1 = .keccak)
    (p : Position) (hp : Planted p) (he : a.2.bytes = (vis hfin z).input (hidden hfin z) p) :
    (vis hfin z).labelAt (hidden hfin z) p = z.1.1.2.2 a := by
  have hc := cell_eq_domCell a
  rw [ht, he] at hc
  rw [edge _ _ _ hp, ← hc]
  exact base _ _ ht (he.symm ▸ (input_len _ _ _).1)

theorem trial_cell (a : AnalysisDom B) (ht : a.1 = .keccak) (k : ActiveKey) (o : ShakeOutput)
    (he : (vis hfin z).trialAnswer k a.2.bytes = some o) : o = z.1.1.2.2 a := by
  have hc := cell_eq_domCell a
  rw [ht] at hc
  obtain ⟨ho,hl⟩ := trial hfin z he
  rw [ho, ← hc]
  exact base _ _ ht (by omega)

variable (v : Visible s w) in
theorem read_static (d : SeededReg B) (f : FreeCell s w B → ShakeOutput)
    (x : HiddenTable)
    (hu : ∀ a, ¬ plantedCell v x a → f (.inl a) = d.2.2 a)
    (hg : ∀ a : AnalysisDom B, a.1 = .keccak → ∀ p, Planted p → a.2.bytes = v.input x p →
      v.labelAt x p = d.2.2 a)
    (ht : ∀ a : AnalysisDom B, a.1 = .keccak → ∀ k o, v.trialAnswer k a.2.bytes = some o →
      o = d.2.2 a) (h : SlotHistory) (a : AnalysisDom B)
    (hn : ∀ m r, v.row a ≠ .digest m r) :
    v.answer x h f a = d.2.2 a := by
  have hv := valid v a
  rw [Visible.answer]
  cases he : v.row a with
  | digest m r => exact absurd he (hn _ _)
  | hidden p k =>
    rw [he] at hv
    change a.1 = .keccak ∧ Planted p at hv
    dsimp only
    split
    · exact hg a hv.1 p hv.2 (by assumption)
    · rename_i ne
      simp only [Visible.refAnswer, Visible.route, he]
      exact hu _ (by simp [plantedCell, he, ne])
  | visible p =>
    rw [he] at hv
    change a.1 = .keccak ∧ Planted p ∧ v.hiddenEdge p = none at hv
    by_cases hyes : a.2.bytes = v.input v.revealed p
    · simp only [Visible.refAnswer, Visible.route, he, hyes, ↓reduceIte]
      rw [visible_output _ _ x p hv.2.1 hv.2.2]
      exact hg a hv.1 p hv.2.1
        (hyes.trans (visible_input _ _ _ p hv.2.1 hv.2.2))
    · simp only [Visible.refAnswer, Visible.route, he, hyes, ↓reduceIte]
      exact hu _ (by simp [plantedCell, he, Visible.route, hyes])
  | encoding k =>
    rw [he] at hv
    cases hno : v.trialAnswer k a.2.bytes with
    | some o =>
      simp only [Visible.refAnswer, Visible.route, he, hno]
      exact ht _ hv k _ hno
    | none =>
      simp only [Visible.refAnswer, Visible.route, he, hno]
      exact hu _ (by simp [plantedCell, he, Visible.route, hno])
  | none | surrogate =>
    simp only [Visible.refAnswer, Visible.route, he]
    exact hu _ (by simp [plantedCell, he, Visible.route])

theorem off_digest (h : SlotHistory) (a : AnalysisDom B)
    (hn : ∀ m r, (vis hfin z).row a ≠ .digest m r) :
    (vis hfin z).answer (hidden hfin z) h (free hfin z) a = z.1.1.2.2 a :=
  read_static (vis hfin z) z.1.1 (free hfin z) (hidden hfin z) (unplanted hfin z)
    (graph_cell hfin z) (trial_cell hfin z) h a hn

theorem digest_bytes {a : AnalysisDom B} {m : Message} {r : Randomness}
    (he : (vis hfin z).row a = .digest m r) :
    a.1 = .keccak ∧
      messageDigestInput z.1.1.keys.1.parameter z.1.1.keys.1.root m r = a.2.bytes := by
  have hv := valid (vis hfin z) a
  rw [he, RowValid, show (vis hfin z).publicKey = _ from publicKey hfin z] at hv
  exact hv

end leanSphincs.QuantumProof.PlantGraph
