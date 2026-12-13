/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Tape

/-!
# Resampling a family of uniform coordinates

Each coordinate has its own reversible refresh, which may use a larger
alphabet. The refresh preserves a specified observation and all other
coordinates. Thus the entire vector is uniform independently of that
observation, even if the refreshes depend on the sampled point.
-/

@[expose] public section
namespace leanSphincs.QuantumProof.Resample
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
variable {X I Y Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

open Classical in
theorem refresh {A : Type} [Fintype A] [Nonempty A]
    (p : X × A → X × A) (hp : Function.Involutive p)
    (a : A → Y) (ha : (uniformOfFintype A).map a = uniformOfFintype Y)
    (f : X → Z) (g : X → Y → Z)
    (he : ∀ x u, f (p (x,u)).1 = g x (a u)) :
    (uniformOfFintype X).map f =
      (uniformOfFintype X).bind fun x => (uniformOfFintype Y).map (g x) := by
  have h : (fun z : X × A => (g z.1 ∘ a) z.2) = f ∘ Prod.fst ∘ hp.toPerm :=
    funext fun ⟨x,u⟩ => (he x u).symm
  rw [← ha]
  simp only [PMF.map_comp]
  rw [bind_map_uniformOfFintype (g := fun x => g x ∘ a), h, ← PMF.map_comp,
    ← PMF.map_comp, uniformOfFintype_map_equiv, map_fst_uniformOfFintype]

variable [DecidableEq I] [Fintype I]

def swap (i : I) (p : (I → Y) × Y) : (I → Y) × Y :=
  (Function.update p.1 i p.2, p.1 i)

omit [Fintype Y] [Nonempty Y] [Fintype I] in
theorem twice (i : I) : Function.Involutive (swap (Y := Y) i) := by
  rintro ⟨r,u⟩
  simp [swap]

/-- An observation and one output coordinate whose joint law factors. -/
def Fresh (f : X → Z) (g : X → Y) : Prop :=
  (uniformOfFintype X).map (fun x => (f x,g x)) =
    (uniformOfFintype X).bind fun x => (uniformOfFintype Y).map (fun y => (f x,y))

theorem family (f : X → Z) (g : X → I → Y)
    (h : ∀ i, Fresh (fun x => (f x, fun j : {j // j ≠ i} => g x j.1)) (fun x => g x i)) :
    Fresh f g := by
  classical
  let mix (s : Finset I) (x : X) (r : I → Y) (i : I) := if i ∈ s then r i else g x i
  let plot (s : Finset I) (p : X × (I → Y)) := (f p.1, mix s p.1 p.2)
  have step (s : Finset I) (i : I) (hi : i ∉ s) :
      (uniformOfFintype (X × (I → Y))).map (plot s) =
        (uniformOfFintype (X × (I → Y))).map (plot (insert i s)) := by
    let draw (p : X × (I → Y)) (y : Y) := (f p.1, Function.update (mix s p.1 p.2) i y)
    have left (r : I → Y) : (uniformOfFintype X).map (fun x => plot s (x,r)) =
        (uniformOfFintype X).bind fun x => (uniformOfFintype Y).map (draw (x,r)) := by
      let k (z : (Z × ({j // j ≠ i} → Y)) × Y) :=
        (z.1.1, fun j : I => if e : j = i then z.2 else if j ∈ s then r j else z.1.2 ⟨j,e⟩)
      have e := congrArg (PMF.map k) (show _ = _ from h i)
      simp only [PMF.map_comp, PMF.map_bind, Function.comp_def] at e
      convert e using 2
      · funext x
        refine Prod.ext rfl (funext fun j => ?_)
        by_cases hj : j = i <;> simp [plot, mix, k, hj, hi]
      · funext x
        congr 1
        funext y
        refine Prod.ext rfl (funext fun j => ?_)
        by_cases hj : j = i <;> simp [draw, mix, k, hj]
    have right (x : X) : (uniformOfFintype (I → Y)).map (fun r => plot (insert i s) (x,r)) =
        (uniformOfFintype (I → Y)).bind fun r => (uniformOfFintype Y).map (draw (x,r)) := by
      refine refresh (swap i) (twice i) id (PMF.map_id _) _ _ ?_
      intro r u
      refine Prod.ext rfl (funext fun j => ?_)
      by_cases hj : j = i <;> simp [plot, draw, mix, swap, hj]
    rw [← bind_map_uniformOfFintype (fun x r => plot s (x,r)),
      ← bind_map_uniformOfFintype (fun x r => plot (insert i s) (x,r))]
    simp_rw [right]
    rw [PMF.bind_comm (f := fun x r => (uniformOfFintype Y).map (draw (x,r)))]
    simp_rw [← left]
    simp only [PMF.map]
    exact PMF.bind_comm _ _ (fun x r => PMF.pure (plot s (x,r)))
  have all (s : Finset I) : (uniformOfFintype (X × (I → Y))).map (plot s) =
      (uniformOfFintype (X × (I → Y))).map (plot ∅) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => exact (step s i hi).symm.trans ih
  unfold Fresh
  rw [bind_map_uniformOfFintype (fun x r => (f x,r))]
  have he : plot ∅ = (fun x => (f x,g x)) ∘ Prod.fst := by
    funext p
    simp [plot, mix]
  have hu : plot Finset.univ = (fun p => (f p.1,p.2)) := by
    funext p
    simp [plot, mix]
  rw [← hu, all, he, ← PMF.map_comp, map_fst_uniformOfFintype]

end leanSphincs.QuantumProof.Resample
