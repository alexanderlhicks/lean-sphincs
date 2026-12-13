/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Compile
public import Proof.Quantum.Hops.Secret.Roles
public import Proof.Quantum.Hops.Secret.View

/-!
# Direct queries in the compiled program

The reparametrized game and the disconnected game differ only at the `direct` port
(`kraus_seededView_of_isDirect_eq_false`). A program within `q` direct hash calls compiles to a
program that calls `direct` at most `q` times (`compile_isQueryBoundAt_direct`).

## Main definitions

* `isDirect`: the selector of the `direct` port.
* `directCharge`: the charge of one per call of `direct`.
-/

@[expose] public section

open OracleComp OracleSpec Quantum Matrix
open scoped ENNReal Kronecker

namespace leanSphincs.QuantumProof

variable [Params]

open QuantumGame

variable {B : ℕ}

/-! ## The `direct` port -/

/-- The selector of the `direct` port. -/
def isDirect : GamePort → Bool
  | .direct => true
  | _ => false

omit [Params] in
/-- The selector of `direct` selects exactly `direct`. -/
theorem isDirect_iff (i : GamePort) : isDirect i = true ↔ i = .direct := by
  cases i <;> simp [isDirect]

/-- The steps of the reparametrized and the disconnected games have the same Kraus operators at
every port other than `direct`. -/
theorem kraus_seededView_of_isDirect_eq_false (d : SeededReg B) (i : GamePort)
    (r : (gameSpec B).Result i) (hi : isDirect i = false) :
    (seededView true d).kraus i r = (seededView false d).kraus i r := by
  cases i with
  | direct => cases hi
  | sign m => rfl
  | ver => rfl

/-! ## The number of calls of `direct` -/

/-- The charge of one per call of `direct`. -/
def directCharge : GamePort → ℕ
  | .direct => 1
  | _ => 0

section block

variable {W : QReg}

/-- An answer of `blockImpl` spends the charge of `direct` on a hash call and nothing otherwise,
for a charge that is free on signing requests. -/
theorem blockImpl_charge_of_sign (c : GamePort → ℕ) (hc : ∀ m, c (.sign m) = 0)
    (t : (HashWorld + SigningSpec).Domain) (n : ℕ) :
    (((blockImpl B W t).run n).run).IsQueryChargeBound c
      (if IsHashQuery t then c .direct else 0) := by
  rcases t with (m | b | b) | m
  · exact blockM_run_lift_charge (QComp.isQueryChargeBound_act _ _ _) n
  · exact blockM_run_lift_charge (QuantumComp₂.isQueryChargeBound_map _
      (QComp.isQueryChargeBound_callBasis (spec := gameSpec B) GamePort.direct W _ _ _)) n
  · exact blockM_run_lift_charge
      (QComp.isQueryChargeBound_callBasis (spec := gameSpec B) GamePort.direct W _ _ _) n
  · refine QuantumComp.IsQueryChargeBound.mono (n := 0 + 0) ?_ (Nat.zero_le _)
    refine blockM_run_bind_charge (fun _ => QuantumComp.isQueryChargeBound_pure _ _ _)
      (fun k n' => ?_) n
    split_ifs
    · rw [← Nat.zero_add 0]
      refine blockM_run_bind_charge (blockM_run_lift_charge
        ((QComp.isQueryChargeBound_callBasis (spec := gameSpec B) (GamePort.sign m) W _ _
          _).mono (hc m).le)) (fun r n'' => ?_) n'
      rcases r with σ | _
      · rw [← Nat.zero_add 0]
        exact blockM_run_bind_charge (fun _ => QuantumComp.isQueryChargeBound_pure _ _ _)
          (fun _ _ => QuantumComp.isQueryChargeBound_pure _ _ _) n''
      · exact QuantumComp.isQueryChargeBound_pure _ _ _
    · exact QuantumComp.isQueryChargeBound_pure _ _ _

/-- An answer of `blockImpl` calls `direct` once on a hash call and never otherwise. -/
theorem blockImpl_directCharge (t : (HashWorld + SigningSpec).Domain) (n : ℕ) :
    (((blockImpl B W t).run n).run).IsQueryChargeBound directCharge
      (if IsHashQuery t then 1 else 0) :=
  blockImpl_charge_of_sign directCharge (fun _ => rfl) t n

/-- A classical block making at most `k` hash calls calls `direct` at most `k` times. -/
theorem blockImpl_simulate_directCharge {α : Type}
    {calls : OracleComp (HashWorld + SigningSpec) α} {k : ℕ} (h : IsQueryBoundP calls IsHashQuery k)
    (n : ℕ) :
    (((simulateQ (blockImpl B W) calls).run n).run).IsQueryChargeBound directCharge k := by
  induction calls using OracleComp.inductionOn generalizing k n with
  | pure a => exact blockM_run_pure_charge a _ _ n
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query]
    refine (blockM_run_bind_charge (blockImpl_directCharge t) (fun u n' => ih u (h.2 u) n')
      n).mono ?_
    by_cases ht : IsHashQuery t
    · simp only [ht, ite_true]
      have := h.1.resolve_left (not_not.mpr ht)
      omega
    · simp [ht]

end block

/-- A classical algorithm whose every query is answered without calling `direct` runs without
calling `direct`. -/
theorem isQueryChargeBound_toQuantumAt_directCharge {W : QReg} {ι : Type} {ospec : OracleSpec ι}
    {α : Type} {impl : QueryImpl ospec (QComp (gameSpec B) W W)}
    (h : ∀ t, (impl t).IsQueryChargeBound directCharge 0) (oa : OracleComp ospec α) :
    (oa.toQuantumAt impl).IsQueryChargeBound directCharge 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact QuantumComp.isQueryChargeBound_pure _ _ _
  | query_bind t k ih =>
    rw [OracleComp.toQuantumAt_query_bind, ← Nat.add_zero 0]
    exact QuantumComp₂.isQueryChargeBound_bind (h t) ih

variable {E' : Type} [Fintype E'] [DecidableEq E']

/-- A compiled program making at most `q` direct hash calls calls `direct` at most `q` times. -/
theorem compileProgram_directCharge (pk : PublicKey) {p : Program B E'} {q s : ℕ}
    (h : p.Within q s) (n : ℕ) :
    (compileProgram pk p n).IsQueryChargeBound directCharge q := by
  induction p generalizing q s n with
  | finish g =>
    rw [compileProgram]
    refine (QuantumComp₂.isQueryChargeBound_map _ ?_).mono (Nat.zero_le q)
    exact isQueryChargeBound_toQuantumAt_directCharge (fun b =>
      QComp.isQueryChargeBound_callBasis (spec := gameSpec B) GamePort.ver _ _ _ _) _
  | block calls fits next ih =>
    obtain ⟨q', hq', s', hs', hq, -, hk⟩ := h
    rw [compileProgram, QuantumComp₂.bind_eq]
    refine (QuantumComp₂.isQueryChargeBound_bind (blockImpl_simulate_directCharge hq n)
      (m := q - q') fun r => ?_).mono (by omega)
    rcases r with o | ⟨z, n'⟩
    · exact QuantumComp.isQueryChargeBound_pure _ _ _
    · exact ih z (hk z) n'
  | hash next ih =>
    rw [compileProgram]
    refine (QuantumComp.isQueryChargeBound_queryBind_iff _ _ _ _ _ _).mpr
      ⟨show 1 ≤ q from h.1, fun _ => (ih h.2 n).mono le_rfl⟩
  | act op next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq, QComp.isQueryChargeBound_act_bind_iff]
    rintro (_ | i)
    · exact QuantumComp.isQueryChargeBound_pure _ _ _
    · exact ih i (h i) n

variable {E : Type} [Fintype E] [DecidableEq E]

/-- **The `direct` budget.** If every program of `a` makes at most `q` direct hash calls, every
path of the compiled game calls `direct` at most `q` times. -/
theorem compile_isQueryBoundAt_direct {a : Adversary B E} {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (pk : PublicKey) :
    (compile a pk).IsQueryBoundAt GamePort.direct q := by
  classical
  have hcharge : (compile a pk).IsQueryChargeBound directCharge q := by
    rw [compile, QComp.isQueryChargeBound_act_bind_iff]
    rintro (_ | _)
    · exact QuantumComp.isQueryChargeBound_pure _ _ _
    · exact compileProgram_directCharge pk (cap pk).widen 0
  have hc : directCharge = fun j : GamePort => if j = GamePort.direct then 1 else 0 := by
    funext j
    cases j <;> simp [directCharge]
  rw [hc] at hcharge
  exact (QuantumComp.isQueryChargeBound_ite_iff _ _ _).1 hcharge

end leanSphincs.QuantumProof
