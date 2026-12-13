/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Structural
public import Proof.Quantum.Hops.Lift

/-!
# The reference and routed oracles of a visible seed

Direct queries first enter the analysis domain through the adversary's
window. Verification uses that domain directly. The answer group on
both ports is XOR. The reference uses the allowed-table embedding and
leaves the hidden register untouched.
-/

@[expose] public section
open Quantum Matrix
namespace leanSphincs.QuantumProof.Routed
open QuantumGame Hybrid _root_.AllowedTable
variable [Params] {B L : ℕ} {X : Type}

abbrev Y := XorWord shakeOutputBits
abbrev Cell (B L : ℕ) := FreeCell signatureLimit L B
abbrev Table (B L : ℕ) := Cell B L → Y
local instance (B L : ℕ) : DecidableEq (Table B L) := Fintype.decidablePiFintype
abbrev Free (B L : ℕ) := QReg.of (Table B L)
variable (v : Visible signatureLimit L)

noncomputable def allowed (c : Cell B L) : Finset Y :=
  (forbiddenCell v c : Finset ShakeOutput)ᶜ

noncomputable def route (h : History) (x : AnalysisDom B) : Cell B L ⊕ Y :=
  match v.route h.1 x with
  | .const z => .inr z
  | .cell c => .inl c

noncomputable def hit (g : HiddenTable) (x : AnalysisDom B) : Bool :=
  (hiddenCanonical v g x).isSome

noncomputable def output (g : HiddenTable) (x : AnalysisDom B) : Y :=
  match v.row x with
  | .hidden p _ => v.edgeOutput g p
  | _ => 0

theorem read (h : History) (f : Table B L) (x : AnalysisDom B) :
    routedRead (route v h) f x = v.refAnswer h.1 f x := by
  unfold routedRead route Visible.refAnswer
  cases v.route h.1 x <;> rfl

theorem override (h : History) (g : HiddenTable) (f : Table B L) (x : AnalysisDom B) :
    overrideRead (route v h) (hit v) (output v) g f x = v.answer g h.1 f x := by
  rw [overrideRead, read]
  unfold hit hiddenCanonical output Visible.answer
  cases v.row x <;> try rfl
  rename_i p i
  by_cases he : x.2.bytes = v.input g p <;> simp [he] <;> rfl

variable [Fintype X] [DecidableEq X]

noncomputable def gate (h : History) (port : X → AnalysisDom B) :=
  beside HiddenTable (refQuery (route v h ∘ port) (allowed v))

theorem gate_unitary (h : History) (port : X → AnalysisDom B) :
    (gate v h port)ᴴ * gate v h port = 1 := beside_isometry (G := HiddenTable) (refQuery_unitary (route v h ∘ port) (allowed v))

noncomputable def sourceGate (h : History) (port : X → AnalysisDom B) :=
  routedQuery (route v h ∘ port)

theorem source_unitary (h : History) (port : X → AnalysisDom B) :
    (sourceGate v h port)ᴴ * sourceGate v h port = 1 := conjTranspose_routedQuery_mul_self _

variable (B)

noncomputable def refStep : Step B (Reg B L)
  | h, .direct => SubInstrument.ofIsometry (gate v h windowCell) (gate_unitary v h windowCell)
  | h, .ver => SubInstrument.ofIsometry (gate v h id) (gate_unitary v h id)
  | h, .sign m => (planted B v).step h (.sign m)

noncomputable def refOp : Op B (Reg B L)
  | h, .direct, _ => gate v h windowCell
  | h, .ver, _ => gate v h id
  | h, .sign m, r => (planted B v).op h (.sign m) r

noncomputable def reference : Oracle B (Reg B L) where
  step := refStep B v
  op := refOp B v
  branch h i r := by
    cases i with
    | direct | ver => rfl
    | sign m => exact (planted B v).branch h (.sign m) r
  lossless h i := by
    cases i with
    | direct => exact SubInstrument.lossless_ofIsometry _ (gate_unitary v h windowCell)
    | ver => exact SubInstrument.lossless_ofIsometry _ (gate_unitary v h id)
    | sign m => exact (planted B v).lossless h (.sign m)

theorem common : Common (reference B v) (planted B v) := by
  intro h i r hi
  cases i with
  | direct | ver => contradiction
  | sign => rfl

noncomputable def source : Step B (Free B L)
  | h, .direct => SubInstrument.ofIsometry (sourceGate v h windowCell) (source_unitary v h windowCell)
  | h, .ver => SubInstrument.ofIsometry (sourceGate v h id) (source_unitary v h id)
  | h, .sign m => SubInstrument.pure (plantReply v h.1 m)

noncomputable def liftTable : MatrixMap (Free B L) (Reg B L) :=
  encoded (allowed v) (Quantum.uniformState HiddenTable).matrix

open Classical in
theorem intertwine (h : History) (i : GamePort) (r : (gameSpec B).Result i) :
    ((reference B v).step h i).branch r ∘ₗ (liftTable B v).amplifyLeft ((gameSpec B).In i) =
      (liftTable B v).amplifyLeft ((gameSpec B).Out i) ∘ₗ (source B v h i).branch r := by
  cases i with
  | direct => exact simulate (route v h ∘ (windowCell (B := B))) (allowed v) _
  | ver => exact simulate (route v h ∘ (id : AnalysisDom B → AnalysisDom B)) (allowed v) _
  | sign m =>
    rw [(reference B v).branch]
    change SignReply at r
    change MatrixMap.conj (if r = plantReply v h.1 m then
      (1 : Matrix (Unit × Reg B L) (Unit × Reg B L) ℂ) else 0) ∘ₗ _ =
      _ ∘ₗ (SubInstrument.pure (plantReply v h.1 m) :
        SubInstrument (Unit × Free B L) (Unit × Free B L) SignReply).branch r
    refine LinearMap.ext fun ρ => ?_
    erw [LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases hr : r = plantReply v h.1 m
    · subst r
      simp [MatrixMap.conj_one]
    · simp [hr,MatrixMap.conj_zero]
      exact (map_zero ((liftTable B v).amplifyLeft Unit)).symm

end leanSphincs.QuantumProof.Routed
