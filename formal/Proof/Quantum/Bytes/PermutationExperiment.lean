/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Bytes.Experiment

/-!
# Parallel access to one shared ideal Keccak permutation

The direction bit, input and XOR accumulator may all be coherent. Every
honest invocation uses the sampled permutation through the byte sponge.
-/

@[expose] public section
open Quantum OracleComp OracleSpec
open scoped ENNReal
namespace leanSphincs.QuantumBytes
open Model ByteQrom

abbrev Lane := (Bool × KeccakState) × KeccakState

def image (σ : Equiv.Perm KeccakState) (x : Bool × KeccakState) : KeccakState :=
  if x.1 then σ.symm x.2 else σ x.2

def accumulate (a y : KeccakState) : KeccakState := Vector.ofFn fun i => a[i] ^^^ y[i]

theorem accumulate_twice (a y : KeccakState) : accumulate (accumulate a y) y = a := by
  ext i hi
  simp [accumulate, UInt64.xor_assoc]

def permutationGate (σ : Equiv.Perm KeccakState) : Equiv.Perm Lane where
  toFun z := (z.1, accumulate z.2 (image σ z.1))
  invFun z := (z.1, accumulate z.2 (image σ z.1))
  left_inv _ := Prod.ext rfl (accumulate_twice _ _)
  right_inv _ := Prod.ext rfl (accumulate_twice _ _)

/-- The direct call and the byte algorithms use the same permutation handler. -/
theorem gate_answer (σ : Equiv.Perm KeccakState) (d : Bool) (x : KeccakState) :
    permutationImpl σ (.inr (if d then .inverse x else .forward x)) =
      pure (image σ (d, x)) := by
  cases d <;> rfl

/-- All three algorithms of the byte scheme on a fixed permutation, including failed replies. -/
theorem signer_scheme (p : Spec.Profile) (σ : Equiv.Perm KeccakState)
    (s : Vector UInt8 32) :
    let h := signer p (Spec.hashesOf σ) s.toList
    ∃ sk : Spec.SecretKey,
      simulateQ (permutationImpl σ) ((Spec.scheme p).generateKeys s) = pure (h.pk, sk) ∧
      (∀ m, simulateQ (permutationImpl σ) ((Spec.scheme p).sign sk m) = pure (h.sign m)) ∧
      (∀ g : Candidate, simulateQ (permutationImpl σ)
        ((Spec.scheme p).verify h.pk g.1 g.2) = pure (h.verify g)) := by
  refine ⟨(Id.run (Spec.Gen.keygen (Spec.hashesOf σ) s.toList p.b)).2, ?_, ?_, ?_⟩
  all_goals simp only [signer, Spec.scheme, Spec.simulateQ_keygen, Spec.simulateQ_sign,
    Spec.simulateQ_verify, Prod.mk.eta, implies_true]

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def permutationWorld (p : Spec.Profile)
    (d : (I → Vector UInt8 32) × Equiv.Perm KeccakState) :
    (I → Signer) × Equiv.Perm Lane :=
  (fun i => signer p (Spec.hashesOf d.2) (d.1 i).toList, permutationGate d.2)

/-- Independent 32-byte seeds, one uniform permutation shared across all users. -/
noncomputable def permutationAdvantage (p : Spec.Profile)
    (a : Adversary I Lane A) (b : Budget) : ℝ≥0∞ :=
  experiment p (permutationWorld p) a b (fun _ => True)

theorem permutation_partition (p : Spec.Profile) (a : Adversary I Lane A) (b : Budget) :
    permutationAdvantage p a b =
      ∑ i, experiment p (permutationWorld p) a b (· = i) :=
  (experiment_partition _ _ _ _).symm

open QuantumProof

theorem parallel_involution {W F : Type} {k : ℕ} (g : Equiv.Perm W)
    (hg : Function.Involutive g) (l : A ≃ (Fin k → W) × F) :
    (parallel l g).trans (parallel l g) = Equiv.refl A := by
  ext x : 1
  apply l.injective
  simp [parallel]
  apply Prod.ext
  · funext i
    exact hg _
  · rfl

theorem parallel_twice {F : Type} {k : ℕ} (σ : Equiv.Perm KeccakState)
    (l : A ≃ (Fin k → Lane) × F) (ρ : SubState A) :
    let op := SubInstrument.relabel (parallel l (permutationGate σ))
    op.post (op.post ρ ()) () = ρ := by
  have he := parallel_involution (permutationGate σ) (fun z =>
    (permutationGate σ).left_inv z) l
  dsimp only
  rw [post_relabel_post_relabel, he]
  apply SubState.ext
  ext i j
  rw [matrix_post_relabel_apply]
  rfl

/-- Repeat a mixed-direction batch around a classical signing request. The second
call restores even entangled workspace. Both batches and the reply are charged. -/
theorem revisit {k : ℕ} {F : QReg} (p : Spec.Profile) (σ : Equiv.Perm KeccakState)
    (seeds : I → Vector UInt8 32) (l : A ≃ (Fin k → Lane) × F) (i : I) (m : Request)
    (next : Reply → Program I Lane A) (b : Budget) (logs : I → Log) (ρ : SubState A)
    (h₁ : b.permits k) (hs : 0 < (b.spend k).requests)
    (h₂ : (b.spend k).request.permits k) :
    let S := (permutationWorld p (seeds, σ)).1
    let z := (S i).sign m
    (Program.batch l (.sign i m fun r => .batch l (next r))).eval p S (permutationGate σ)
      (fun _ => True) b logs ρ =
    (next z).eval p S (permutationGate σ) (fun _ => True) ((b.spend k).request.spend k)
      (Function.update logs i (logs i ++ [(m.toList, z)])) ρ := by
  simp only [Program.eval, ite_eq_left h₁, ite_eq_left hs, ite_eq_left h₂]
  have h := parallel_twice σ l ρ
  dsimp only at h
  rw [h]

end leanSphincs.QuantumBytes
