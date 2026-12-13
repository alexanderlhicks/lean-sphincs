/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Clean

/-!
# Joint distribution of the starts on a fixed signing log

For distinct messages we refresh distinct labels. A slot beyond the log
uses its own auxiliary randomizer. The retained data includes the encoding
trials, the unrevealed secrets, the full base oracle, and both scan tables.
-/

@[expose] public section
namespace leanSphincs.QuantumProof.PlantLaw
open QuantumGame
open Cslib.Probability.PMF (uniformOfFintype)
variable [Params] {B L : ℕ}

theorem nodup (g : SlotHistory) : g.messages.Nodup := by
  rcases g with ⟨log⟩
  induction log using List.reverseRecOn with
  | nil => exact List.nodup_nil
  | append_singleton log e ih =>
    rcases e with ⟨m,σ⟩
    change (ScanBank.record ⟨log⟩ m σ).messages.Nodup
    rw [ScanBank.messages_record ⟨log⟩ m σ]
    split
    · exact ih
    rename_i hn
    exact List.nodup_append.mpr ⟨ih, by simp, by
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      exact fun e => hn ((e.trans hb) ▸ ha)⟩

abbrev Input (B L : ℕ) := ExchangeReg B L × PlantAux signatureLimit L B
abbrev Material (B : ℕ) := VisibleSeed × Base B × HiddenTable × Base B
abbrev Rest (B L : ℕ) := Material B × Bank L × (Fin signatureLimit → LandedAnswer) × Bank L

noncomputable def material (d : SeededReg B) (a : Pads B) : Material B :=
  (seed d a, d.2.2, a.2.2.1, a.2.2.2.2)

noncomputable def retained (z : Input B L) : Rest B L :=
  (material z.1.1 (pads z.2), z.1.2, z.2.fillers, z.2.repl)

abbrev Starts := Fin signatureLimit → Randomness

def vector (g : SlotHistory) (z : Input B L) : Starts :=
  fun j => (rawTape g z.1 z.2 j).start

def renew (m : Message) (p : Input B L × ShakeOutput) : Input B L × ShakeOutput :=
  let q := Deferred.refresh m (p.1.1,p.2)
  ((q.1,p.1.2),q.2)

theorem renew_twice (m : Message) : Function.Involutive (renew (B := B) (L := L) m) := by
  rintro ⟨⟨d,a⟩,u⟩
  exact congrArg (fun q => ((q.1,a),q.2)) (Deferred.refresh_twice m (d,u))

def extra (j : Fin signatureLimit) (p : Input B L × Randomness) : Input B L × Randomness :=
  ((p.1.1,{p.1.2 with starts := Function.update p.1.2.starts j p.2}),p.1.2.starts j)

theorem extra_twice (j : Fin signatureLimit) : Function.Involutive (extra (B := B) (L := L) j) := by
  rintro ⟨⟨d,a⟩,u⟩
  simp [extra]

theorem starts (g : SlotHistory) : Resample.Fresh (retained (B := B) (L := L)) (vector g) := by
  apply Resample.family
  intro j
  by_cases hj : j.val < g.messages.length
  · let m := g.messages.get ⟨j.val,hj⟩
    refine Resample.refresh (renew m) (renew_twice m) _ Deferred.uniform_start _ _ ?_
    rintro ⟨d,a⟩ y
    have eh : retained (renew m ((d,a),y)).1 = retained (d,a) := by
      unfold retained material
      simp only [renew, Deferred.refresh, Deferred.put, seed_eq]
      rfl
    refine Prod.ext (Prod.ext eh (funext fun ⟨i,hi⟩ => ?_)) ?_
    · change (rawTape g (Deferred.put d.1.keys.1.parameter m y d) a i).start = _
      by_cases h : i.val < g.messages.length
      · have hn : g.messages.get ⟨i.val,h⟩ ≠ m := fun he =>
          hi (Fin.ext (congrArg (@Fin.val g.messages.length) ((nodup g).get_inj_iff.mp he)))
        simp only [vector, rawTape, h, ↓reduceDIte, Deferred.put, Deferred.keys]
        exact Deferred.start_other _ _ _ _ _ _ hn
      simp [vector, rawTape, h]
    · simp only [vector, rawTape, hj, ↓reduceDIte, renew, Deferred.refresh, Deferred.put,
        Deferred.keys]
      simp [scanStart, Deferred.install, m]
  refine Resample.refresh (extra j) (extra_twice j) id (PMF.map_id _) _ _ ?_
  rintro ⟨d,a⟩ y
  refine Prod.ext (Prod.ext rfl (funext fun ⟨i,hi⟩ => ?_)) ?_
  · simp [vector, rawTape, extra, hi]
  simp [vector, rawTape, extra, hj]

end leanSphincs.QuantumProof.PlantLaw
