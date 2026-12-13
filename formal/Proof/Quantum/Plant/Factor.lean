/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Starts

/-!
# Separating the signing tape from the graph law

After refreshing all starts, the tape and the discarded answers are
independent uniforms. Splitting the secret slots into hidden and revealed
parts is a permutation for each tape. The residual distribution to verify
concerns the graph, the stopped encodings and the unused base answers.
-/

@[expose] public section
namespace leanSphincs.QuantumProof.PlantLaw
open QuantumGame Classical
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)

theorem conditional {I X Y : Type} [Fintype I] [Nonempty I] [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (f : I → X → Y)
    (h : ∀ i, (uniformOfFintype X).map (f i) = uniformOfFintype Y) :
    (uniformOfFintype (I × X)).map (fun z => (z.1, f z.1 z.2)) = uniformOfFintype (I × Y) := by
  rw [← bind_map_uniformOfFintype (fun i x => (i,f i x))]
  have he (i : I) : (uniformOfFintype X).map (fun x => (i,f i x)) =
      (uniformOfFintype Y).map (Prod.mk i) := by rw [← h i, PMF.map_comp]; rfl
  simp_rw [he]
  rw [bind_map_uniformOfFintype Prod.mk]
  exact PMF.map_id _

set_option synthInstance.maxSize 512
variable [Params] {B L : ℕ}

abbrev Scan (L : ℕ) := Tape signatureLimit L × Bank L
abbrev Source (B : ℕ) := SeededReg B × Pads B
abbrev Output (B : ℕ) := VisibleSeed × Base B × HiddenTable
abbrev Coords (B L : ℕ) := Tape signatureLimit L × VisibleSeed × PlantReg signatureLimit L B

def rows (b : Bank L) (a : Fin signatureLimit → LandedAnswer) (r : Starts) :
    Tape signatureLimit L := fun j => ⟨r j, fun i => b (j,i), a j⟩

def reorder (B L : ℕ) : (Input B L × Starts) ≃ (Scan L × Source B) × Starts where
  toFun
    | (((d,b),a),r) => (((rows b a.fillers r, a.repl),d,pads a),a.starts)
  invFun
    | (((t,k),d,l,u,s,h,f),r) =>
      (((d,fun ij => (t ij.1).answers ij.2),⟨r,fun i => (t i).filler,k,l,u,s,h,f⟩),fun i => (t i).start)
  left_inv _ := rfl
  right_inv _ := rfl

def splitInput (B L : ℕ) : (Input B L × Starts) ≃ (Scan L × Source B) × Starts :=
  (reorder B L).trans (Equiv.prodCongr
    (Equiv.prodCongr (tapeSpliceEquiv signatureLimit L) (Equiv.refl _)) (Equiv.refl _))

def merge (B L : ℕ) : Scan L × Output B ≃ Coords B L where
  toFun
    | ((t,k),s,f,x) => (t,s,Sum.elim f k,x)
  invFun
    | (t,s,f,x) => ((t,fun i => f (.inr i)),s,(fun y => f (.inl y)),x)
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨t,s,f,x⟩
    exact congrArg (fun g => (t,s,g,x))
      (funext fun i => by cases i <;> rfl)

noncomputable def divide (t : Tape signatureLimit L) (s : VisibleSeed) (x : HiddenTable) :
    VisibleSeed × HiddenTable :=
  let h := (visibleOf t s).isHidden
  ((s.1,s.2.1,s.2.2.1,fun i => if h i then x i else s.2.2.2 i),
    fun i => if h i then s.2.2.2 i else x i)

noncomputable def separate (t : Tape signatureLimit L) (o : Output B) : Output B :=
  ((divide t o.1 o.2.2).1,o.2.1,(divide t o.1 o.2.2).2)

theorem separate_twice (t : Tape signatureLimit L) :
    Function.Involutive (separate (B := B) t) := by
  rintro ⟨s,f,x⟩
  have h : (visibleOf t (divide t s x).1).isHidden = (visibleOf t s).isHidden := rfl
  have he : divide t (divide t s x).1 (divide t s x).2 = (s,x) := by
    rw [divide, h]
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) ?_
    all_goals funext i; simp only [divide]; split <;> rfl
  change ((divide t (divide t s x).1 (divide t s x).2).1,f,
    (divide t (divide t s x).1 (divide t s x).2).2) = _
  rw [he]

open Classical in
noncomputable def extract (t : Tape signatureLimit L) (a : Material B) : Output B :=
  let pair := divide t a.1 a.2.2.1
  let v := visibleOf t pair.1
  (a.1,fun y => if plantedCell v pair.2 y then a.2.2.2 y else a.2.1 y,a.2.2.1)

noncomputable def project (t : Tape signatureLimit L) (z : Source B) : Output B :=
  extract t (material z.1 z.2)

/-- The finite graph law with a fixed tape. No adversary or signing history occurs here. -/
def GraphLaw (B L : ℕ) : Prop := ∀ t : Tape signatureLimit L,
  (uniformOfFintype (Source B)).map (project t) = uniformOfFintype (Output B)

noncomputable def readout (z : Rest B L × Starts) : Coords B L :=
  let a := z.1
  let s := tapeSpliceEquiv signatureLimit L (rows a.2.1 a.2.2.1 z.2, a.2.2.2)
  merge B L (s,separate s.1 (extract s.1 a.1))

attribute [local irreducible] encodingAttemptLimit stopTrials tapeSpliceEquiv
set_option maxRecDepth 5000 in
theorem independent (g : SlotHistory) :
    (uniformOfFintype (Input B L)).map (plantCoords g) =
      (uniformOfFintype (Scan L × Source B)).map
        (fun z => merge B L (z.1,separate z.1.1 (project z.1.1 z.2))) := by
  classical
  let f := fun z : Scan L × Source B => merge B L (z.1,separate z.1.1 (project z.1.1 z.2))
  have h := congrArg (PMF.map (readout (B := B) (L := L))) (show _ = _ from starts (B := B) (L := L) g)
  rw [PMF.map_comp, PMF.map_bind] at h
  simp only [PMF.map_comp] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply congrArg (PMF.map · (uniformOfFintype (Input B L)))
    funext z
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    apply Prod.ext
    · funext c
      cases c <;> rfl
    · rfl
  rw [bind_map_uniformOfFintype]
  change (uniformOfFintype (Input B L × Starts)).map (f ∘ Prod.fst ∘ splitInput B L) = _
  rw [← PMF.map_comp, ← PMF.map_comp, uniformOfFintype_map_equiv, map_fst_uniformOfFintype]

theorem uniformCoords (h : GraphLaw B L) : UniformCoords B L := by
  intro g
  rw [independent]
  have he (s : Scan L) : (uniformOfFintype (Source B)).map (separate s.1 ∘ project s.1) =
      uniformOfFintype (Output B) := by
    rw [← PMF.map_comp, h s.1]
    exact uniformOfFintype_map_equiv (separate_twice s.1).toPerm
  have hm := congrArg (PMF.map (merge B L)) (conditional _ he)
  rw [PMF.map_comp, uniformOfFintype_map_equiv] at hm
  exact hm

end leanSphincs.QuantumProof.PlantLaw
