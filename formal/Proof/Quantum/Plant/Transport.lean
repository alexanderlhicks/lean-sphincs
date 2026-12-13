/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Factor
public import Proof.Seed.Model

/-!
# Preserving uniformity by recovering the source coordinates

An observation with the same finite range size as a uniform variable is
uniform if it determines that variable. This criterion applies even when
the underlying sample space has additional unused random coins.
-/

@[expose] public section
namespace leanSphincs.QuantumProof.PlantLaw
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv uniformOfFintype_apply)
open QuantumGame Security Concrete
open OracleComp OracleSpec
set_option synthInstance.maxSize 512

section
variable {D X Y Z : Type} [Fintype D] [Nonempty D] [Fintype X] [Nonempty X]
  [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]

theorem recover_uniform {u : D → X} (hu : (uniformOfFintype D).map u = uniformOfFintype X)
    (w : D → Y) (hc : Fintype.card Y = Fintype.card X)
    (hr : ∀ d e, w d = w e → u d = u e) :
    (uniformOfFintype D).map w = uniformOfFintype Y := by
  classical
  have h : Function.Surjective u := by
    intro x
    have hx : x ∈ ((uniformOfFintype D).map u).support := by
      rw [hu, PMF.mem_support_iff, uniformOfFintype_apply]
      simp
    obtain ⟨d,_,hd⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact ⟨d,hd⟩
  let k := u ∘ Function.invFun w
  have he : k ∘ w = u := funext fun d =>
    hr _ _ (Function.invFun_eq ⟨d,rfl⟩)
  have hs : Function.Surjective k := by
    intro x
    obtain ⟨d,rfl⟩ := h x
    exact ⟨w d, congrFun he d⟩
  let e := Equiv.ofBijective k ((Fintype.bijective_iff_surjective_and_card k).mpr ⟨hs,hc⟩)
  have hwe : w = e.symm ∘ u := funext fun d => (e.eq_symm_apply.mpr (congrFun he d))
  rw [hwe, ← PMF.map_comp, hu, uniformOfFintype_map_equiv]

theorem attach {u : D → X} (hu : (uniformOfFintype D).map u = uniformOfFintype X)
    (Y : Type) [Fintype Y] [Nonempty Y] :
    (uniformOfFintype (D × Y)).map (fun z => (u z.1,z.2)) = uniformOfFintype (X × Y) := by
  rw [← bind_map_uniformOfFintype (fun d y => (u d,y))]
  have e : (uniformOfFintype X).bind (fun x => (uniformOfFintype Y).map (Prod.mk x)) =
      uniformOfFintype (X × Y) := by
    rw [bind_map_uniformOfFintype Prod.mk]
    exact PMF.map_id _
  rw [← hu, PMF.bind_map] at e
  exact e

theorem chain {u : D → X} (hu : (uniformOfFintype D).map u = uniformOfFintype X)
    {g : X → Y} (hg : (uniformOfFintype X).map g = uniformOfFintype Y) :
    (uniformOfFintype D).map (g ∘ u) = uniformOfFintype Y := by
  rw [← PMF.map_comp, hu, hg]

theorem uniform_snd :
    (uniformOfFintype (X × Y)).map Prod.snd = uniformOfFintype Y := by
  classical
  exact chain (uniformOfFintype_map_equiv (Equiv.prodComm X Y)) map_fst_uniformOfFintype

end

end leanSphincs.QuantumProof.PlantLaw
