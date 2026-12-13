/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Padding

/-!
# A uniform supply of full-width labels

The initial register holds fresh padding at positions that will later be
written by graph or encoding calls. It retains the unmodified free table.
-/

@[expose] public section
namespace leanSphincs.QuantumProof.PlantLaw
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv uniformOfFintype_apply)
open QuantumGame Security Concrete
open OracleComp OracleSpec
set_option synthInstance.maxSize 512
open SeedModel
variable [Params] {B L : ℕ}

abbrev Trials := ActiveKey → Counter → ShakeOutput
abbrev Bulk (B : ℕ) := Base B × Pads B
abbrev Extra (B : ℕ) := PublicParameter × Base B × Trials × HiddenTable × Base B
abbrev Big (B : ℕ) := Output B × Base B

def splitSource (B : ℕ) : Source B ≃ MasterSeed × Roles × Bulk B where
  toFun z := (z.1.1,z.1.2.1,z.1.2.2,z.2)
  invFun z := ((z.1,z.2.1,z.2.2.1),z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def splitPads (B : ℕ) : (PublicParameter × Values) × Bulk B ≃ Extra B × Wide × Values where
  toFun
    | ((p,s),b,l,u,x,w,r) => ((p,b,u,x,r),Sum.elim l w,s)
  invFun
    | ((p,b,u,x,r),w,s) => ((p,s),b,w ∘ Sum.inl,u,x,w ∘ Sum.inr,r)
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨a,w,s⟩
    exact congrArg (fun g => (a,g,s)) (funext fun i => by cases i <;> rfl)

def arrange (B : ℕ) : Extra B × Wide ≃ Big B where
  toFun
    | ((p,b,u,x,r),w) => (((p,w ∘ Sum.inl,u,w ∘ Sum.inr),b,x),r)
  invFun
    | (((p,l,u,y),b,x),r) => ((p,b,u,x,r),Sum.elim l y)
  left_inv z := by
    rcases z with ⟨a,w⟩
    exact congrArg (fun g => (a,g)) (funext fun i => by cases i <;> rfl)
  right_inv _ := rfl

noncomputable def supply (z : Source B) : Wide :=
  fill (Sum.elim z.2.1 z.2.2.2.2.1) (derived z.1.2.1)

noncomputable def initial (z : Source B) : Big B :=
  (((z.1.parameter,supply z ∘ Sum.inl,z.2.2.1,supply z ∘ Sum.inr),z.1.2.2,z.2.2.2.1),z.2.2.2.2.2)

theorem initial_uniform (B : ℕ) :
    (uniformOfFintype (Source B)).map initial = uniformOfFintype (Big B) := by
  classical
  have h₁ := chain (uniformOfFintype_map_equiv (splitSource B))
    (uniform_snd (X := MasterSeed) (Y := Roles × Bulk B))
  have h₂ := chain h₁ (attach derived_law (Bulk B))
  have h₃ := chain h₂ (uniformOfFintype_map_equiv (splitPads B))
  have h₄ : (uniformOfFintype (Wide × Values)).map (fun p => fill p.1 p.2) =
      uniformOfFintype Wide :=
    chain (uniformOfFintype_map_equiv padSwap_twice.toPerm) map_fst_uniformOfFintype
  have h₅ := chain h₃ (conditional (fun _ : Extra B => fun p : Wide × Values => fill p.1 p.2)
    (fun _ => h₄))
  have h₆ := chain h₅ (uniformOfFintype_map_equiv (arrange B))
  have he (z : Source B) : z.1.parameter = keyParameter (z.1.2.1 keysRole) :=
    z.1.keys_fst_parameter
  refine Eq.trans ?_ h₆
  apply congrArg (fun f => (uniformOfFintype (Source B)).map f)
  funext z
  rw [initial,he]
  rfl

end leanSphincs.QuantumProof.PlantLaw
