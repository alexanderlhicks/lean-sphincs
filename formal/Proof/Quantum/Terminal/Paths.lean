/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Terminal.Path

/-!
# The verifier’s two families of Merkle paths

The graph orders children by the same bit as the concrete verifier. The
payload of an internal node is independent of all secret inputs.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.Terminal
open Security Concrete Completeness QuantumGame ScanBank
variable [Params] {B L : ℕ}
variable (v : Visible signatureLimit L) (h : SlotHistory) (f : AllowedTable v B)

open GraphCorrectness

noncomputable def labels : Graph.CanonicalGraphLabels :=
  fun p => lowAnswer (v.labelAt v.revealed p)

variable (l : Layer) (t : TreeIndex) (a : LeafIndex)

def treeAt (n : ℕ) (hn : n ≤ layerHeight l) :=
  treePosition l t n (hn.trans (layerHeight_le _)) (ancestor a n)

def treeSibling (n : ℕ) (hn : n < layerHeight l) :=
  treePosition l t n (hn.le.trans (layerHeight_le _))
    ⟨(ancestor a n).val ^^^ 1, Nat.xor_lt_two_pow (ancestor a n).isLt one_lt_leaf_capacity⟩

theorem tree_slots (n : ℕ) (hn : n < layerHeight l) :
    (slots v (treeAt l t a (n+1) hn)).flatMap (bytesLE hashBytes) =
      orderedPayload (a.val.testBit n) (label v (treeAt l t a n hn.le))
        (label v (treeSibling l t a n hn)) := by
  let _ : ShakeTable := ⟨fun _ => 0⟩
  have he := tree_input_ordered ⟨fun _ => 0⟩ v.publicKey.parameter 0 (labels v) l t n
    (Nat.le_trans hn (layerHeight_le _)) (ancestor a n)
  rw [ancestor_bit] at he
  unfold treeAt
  rw [ancestor_succ]
  exact (tweakableInput_injective he).2.2

noncomputable def treePath : Path v (layerHeight l) (fun n j => .node l t n j) a.val where
  pos := treeAt l t a
  sibling := treeSibling l t a
  domain _ _ := rfl
  visible _ _ := rfl
  children n hn hp := by
    refine PlantGraph.node_child l t ⟨n,hn.trans_le (layerHeight_le _)⟩ (ancestor a (n+1))
      (ancestor a n) hp ?_
    rw [ancestor_succ]
    dsimp only
    omega
  payload := tree_slots v l t a

variable (i : Kept) (tr : FTree) (u : FLeaf)

def forsAt (n : ℕ) (hn : n ≤ forsHeight) := forsPosition i.1 tr n hn (ancestor u n)

def forsSibling (n : ℕ) (hn : n < forsHeight) :=
  forsPosition i.1 tr n hn.le (sib (ancestor u n))

theorem fors_slots (n : ℕ) (hn : n < forsHeight) :
    (slots v (forsAt i tr u (n+1) hn)).flatMap (bytesLE hashBytes) =
      orderedPayload (u.val.testBit n) (label v (forsAt i tr u n hn.le))
        (label v (forsSibling i tr u n hn)) := by
  let _ : ShakeTable := ⟨fun _ => 0⟩
  have he := fors_input_ordered ⟨fun _ => 0⟩ v.publicKey.parameter 0 (labels v) i.1 tr n
    hn (ancestor u n) (quotient_range _ n _ hn.le u.isLt)
  rw [ancestor_bit] at he
  unfold forsAt
  rw [ancestor_succ]
  exact (tweakableInput_injective he).2.2

theorem fors_active (n : ℕ) (hn : n ≤ forsHeight) : Planted (forsAt i tr u n hn) := by
  cases n <;> exact i.2

noncomputable def forsPath : Path v forsHeight (Fors.forsDomain i.1 tr) u.val where
  pos := forsAt i tr u
  sibling := forsSibling i tr u
  domain := fors_path_domain i.1 tr u
  visible _ _ := rfl
  children n hn _ := Or.inl (fors_active i tr u n hn.le)
  payload := fors_slots v i tr u

theorem fors_last : forsAt i tr u forsHeight le_rfl = Position.froot i.1 tr := by
  have ha := Params.forsHeight_ge
  suffices ∀ n (hn : n = forsHeight), forsAt i tr u n hn.le = Position.froot i.1 tr from
    this _ rfl
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have he : u.val / 2 ^ (n+1) = 0 := Nat.div_eq_of_lt (by rw [hn]; exact u.isLt)
    have h : n = forsHeight - 1 := by omega
    subst n
    simp [forsAt, forsPosition, ancestor, he, Position.froot, rootLevel]

end leanSphincs.QuantumProof.Terminal
