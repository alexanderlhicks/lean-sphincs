/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Arrivals
public import Proof.Quantum.Generic.Curvature

/-!
# The combined direct and verification budget

Only the final verification may use the verification port. Its worst-case
cost combines with the adversary's direct budget on every execution path.
-/

@[expose] public section
open OracleComp OracleSpec Quantum
namespace leanSphincs.QuantumProof.Hybrid
open QuantumGame
variable [Params] {B : ℕ} {A W : QReg} {α : Type}

def charge (i : GamePort) : ℕ := if ranked i then 1 else 0

theorem combine {Z : QReg → Type} (x : QuantumComp LocalSig.instruments (gameSpec B) Z A)
    {q r : ℕ} (hq : x.IsQueryChargeBound directCharge q)
    (hr : x.IsQueryChargeBound Secrets.verCharge r) : x.IsQueryChargeBound charge (q+r) := by
  induction x using QuantumComp.inductionOn generalizing q r with
  | pure => exact QuantumComp.isQueryChargeBound_pure _ _ _
  | primBind _ _ _ ih =>
    rw [QuantumComp.isQueryChargeBound_primBind_iff] at hq hr ⊢
    exact fun i => ih i (hq i) (hr i)
  | queryBind _ i _ _ _ ih =>
    rw [QuantumComp.isQueryChargeBound_queryBind_iff] at hq hr ⊢
    have hi : charge i = directCharge i + Secrets.verCharge i := by cases i <;> rfl
    have := hq.1
    have := hr.1
    exact ⟨by omega,fun j => (ih j (hq.2 j) (hr.2 j)).mono (by omega)⟩

theorem read {x : OracleComp HashSpec α} {n : ℕ} (h : x.IsTotalQueryBound n) :
    (x.toQuantumAt (verifyImpl B W)).IsQueryChargeBound Secrets.verCharge n := by
  induction x using OracleComp.inductionOn generalizing n with
  | pure => exact QuantumComp.isQueryChargeBound_pure _ _ _
  | query_bind b k ih =>
    rw [OracleComp.toQuantumAt_query_bind]
    rw [isTotalQueryBound_query_bind_iff] at h
    refine (QuantumComp₂.isQueryChargeBound_bind
      (QComp.isQueryChargeBound_callBasis (spec := gameSpec B) .ver W _ _ _)
      (fun r => ih r (h.2 r))).mono ?_
    change 1 + (n-1) ≤ n
    omega

variable {E : Type} [Fintype E] [DecidableEq E]

theorem verify (shape : KeyShape) (pk : PublicKey) (p : Program B E) (n : ℕ) :
    (compileProgram pk p n).IsQueryChargeBound Secrets.verCharge 812 := by
  induction p generalizing n with
  | finish g =>
    rw [compileProgram]
    exact QuantumComp₂.isQueryChargeBound_map _ (read (verify_isQueryBound shape pk _ _))
  | block calls fits next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq, ← Nat.zero_add 812]
    refine QuantumComp₂.isQueryChargeBound_bind (Secrets.simulate_noVer calls n) ?_
    rintro (_ | ⟨v,n'⟩)
    · exact QuantumComp.isQueryChargeBound_pure _ _ _
    · exact ih v n'
  | hash next ih =>
    rw [compileProgram]
    exact (QuantumComp.isQueryChargeBound_queryBind_iff _ _ _ _ _ _).mpr
      ⟨Nat.zero_le _, fun _ => ih n⟩
  | act op next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq, QComp.isQueryChargeBound_act_bind_iff]
    rintro (_ | i)
    · exact QuantumComp.isQueryChargeBound_pure _ _ _
    · exact ih i n

theorem budget (shape : KeyShape) {a : Adversary B E} {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (pk : PublicKey) :
    (compile a pk).IsQueryChargeBound charge (q + 812) := by
  rw [compile, QComp.isQueryChargeBound_act_bind_iff]
  rintro (_ | _)
  · exact QuantumComp.isQueryChargeBound_pure _ _ _
  · exact combine _ (compileProgram_directCharge pk (cap pk).widen 0) (verify shape pk _ _)

end leanSphincs.QuantumProof.Hybrid
