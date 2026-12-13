/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Secret.Agree
public import Proof.Quantum.Hops.Secret.Budget

/-!
# The arrivals at `direct` do not read the secret words

In the disconnected game `G1` on a fixed register value `z`, the arrival instrument at the `n`-th
call of `direct` (`Secrets.arrival z x h n`, VCVio's `rankPrefix`) runs the program up to that call
and keeps every register. It is the same for two registers that agree off the secret words
(`Secrets.Agree.arrival_compile`):

* before verification the compiled program calls only `direct`, which reads the base table in
  `G1`, and the signer, whose replies agree (`Secrets.Agree.reply_eq`);
* verification calls `ver`, which reads the honest view and may tell the two registers apart, but
  it makes no later call of `direct`, so every arrival past its start is empty.

## Main definitions

* `Secrets.verCharge`: the charge of one per call of `ver`.
* `Secrets.arrival z x h n`: the arrival instrument at the `n`-th call of `direct` in the
  disconnected game on the register value `z`.
* `Secrets.ArrivalsAgree d e x`: the arrival instruments of `x` agree on `d` and `e`.
-/

@[expose] public section

open OracleComp OracleSpec Quantum

namespace leanSphincs.QuantumProof.Secrets

open QuantumGame

variable [Params] {B : ℕ} {A W V : QReg} {α β : Type} {d e : SeededReg B}

/-! ## Calls of `ver` -/

/-- The charge of one per call of `ver`. -/
def verCharge : GamePort → ℕ
  | .ver => 1
  | _ => 0

/-- An answer of `blockImpl` never calls `ver`. -/
theorem blockImpl_verCharge (t : (HashWorld + SigningSpec).Domain) (n : ℕ) :
    (((blockImpl B W t).run n).run).IsQueryChargeBound verCharge 0 :=
  (blockImpl_charge_of_sign verCharge (fun _ => rfl) t n).mono (by split_ifs <;> rfl)

/-- A classical block never calls `ver`. -/
theorem simulate_noVer (calls : OracleComp (HashWorld + SigningSpec) α) (n : ℕ) :
    (((simulateQ (blockImpl B W) calls).run n).run).IsQueryChargeBound verCharge 0 := by
  induction calls using OracleComp.inductionOn generalizing n with
  | pure a => exact blockM_run_pure_charge a _ _ n
  | query_bind t mx ih =>
    rw [simulateQ_bind, simulateQ_spec_query, ← Nat.zero_add 0]
    exact blockM_run_bind_charge (blockImpl_verCharge t) (fun u n' => ih u n') n

/-! ## Arrivals at `direct` -/

/-- The runtime of the disconnected game's fixed steps on the register value `z`. -/
noncomputable def discRuntime (z : SeededReg B) : QuantumRuntime (gameSpec B) :=
  QuantumRuntime.mk (QReg.of Unit) (SubState.basis ()) (seededView true z).step

/-- The arrival instrument at the `n`-th call of `direct` of `x`, from the history `h`, in the
disconnected game on the register value `z`: the run of `x` up to that call, keeping every
register. -/
noncomputable def arrival (z : SeededReg B) (x : QComp (gameSpec B) A W α) :=
  QuantumComp.rankPrefix (QReg.of Unit) isDirect (fun _ _ h => h) recordReply
    (fun o _ => (LocalSig.Interp.instruments o).frame (QReg.of Unit))
    (fun i E f _ => (discRuntime z).queryStep i E f) x

/-- The arrival instruments of `x` at every call of `direct`, from every history, agree on the
register values `d` and `e`. -/
def ArrivalsAgree (d e : SeededReg B) (x : QComp (gameSpec B) A W α) : Prop :=
  ∀ h n, arrival d x h n = arrival e x h n

/-- A program that never calls `direct` has no arrivals. -/
theorem arrivalsAgree_of_directCharge (x : QComp (gameSpec B) A W α)
    (hx : x.IsQueryChargeBound directCharge 0) :
    ArrivalsAgree d e x := by
  classical
  have hc : directCharge = fun j : GamePort => if j = GamePort.direct then 1 else 0 := by
    funext j
    cases j <;> simp [directCharge]
  rw [hc] at hx
  have hx' := (QuantumComp.isQueryChargeBound_ite_iff x GamePort.direct 0).mp hx
  intro h n
  have hf (z : SeededReg B) : arrival z x h n = DSubInstrument.fail :=
    QuantumComp.rankPrefix_eq_fail_of_queryBoundAt (spec := gameSpec B)
      (QReg.of Unit) isDirect (fun _ _ h => h) recordReply
      (fun o _ => (LocalSig.Interp.instruments o).frame (QReg.of Unit))
      (fun i E f _ => (discRuntime z).queryStep i E f) GamePort.direct isDirect_iff
      x h hx' (Nat.zero_le n)
  exact (hf d).trans (hf e).symm

/-- Arrivals agree after a local instrument when they agree after each of its outcomes. -/
theorem ArrivalsAgree.primBind (o : LocalSig.instruments.Op A)
    {k : ∀ b, QComp (gameSpec B) (LocalSig.instruments.next o b) W α}
    (hk : ∀ b, ArrivalsAgree d e (k b)) :
    ArrivalsAgree d e (QuantumComp₂.primBind o k) := by
  intro h n
  have eq (z : SeededReg B) : arrival z (QuantumComp₂.primBind o k) h n =
      ((LocalSig.Interp.instruments o).frame (QReg.of Unit)).bind
        (fun b => arrival z (k b) h n) :=
    QuantumComp.rankPrefix_primBind (spec := gameSpec B) (QReg.of Unit) isDirect (fun _ _ h => h)
      recordReply
      (fun o _ => (LocalSig.Interp.instruments o).frame (QReg.of Unit))
      (fun i E f _ => (discRuntime z).queryStep i E f) o k h n
  rw [eq, eq]
  exact congrArg _ (funext fun b => hk b h n)

/-- Off `ver`, the fixed steps of the disconnected game agree on registers that agree off the
secret words: `direct` reads the base table and the signer's replies agree. -/
theorem Agree.step_eq (ha : Agree d e) (i : GamePort) (hi : verCharge i ≤ 0) :
    (seededView true d).step i = (seededView true e).step i := by
  cases i with
  | direct => simp [ClassicalView.step, seededView, ha.base]; rfl
  | sign m => simp [ClassicalView.step, seededView, ha.reply_eq m]
  | ver => exact absurd hi (by decide)

/-- Arrivals agree after a call other than `ver` when they agree after each of its results. -/
theorem Agree.arrivalsAgree_queryBind (ha : Agree d e) (i : GamePort) (E : QReg)
    (f : A ≃ (gameSpec B).In i × E)
    {k : (gameSpec B).Result i → QComp (gameSpec B) (QReg.of ((gameSpec B).Out i × E)) W α}
    (hi : verCharge i ≤ 0) (hk : ∀ r, ArrivalsAgree d e (k r)) :
    ArrivalsAgree d e (QuantumComp₂.queryBind i E f k) := by
  intro h n
  have eq (z : SeededReg B) : arrival z (QuantumComp₂.queryBind i E f k) h n =
      if isDirect i && n == 0 then
        DSubInstrument.ret (fun a : QueryArrival (gameSpec B) SlotHistory =>
          a.input × (QReg.of Unit)) ⟨h,A,i,E,f⟩
      else DSubInstrument.bind ((discRuntime z).queryStep i E f) fun r =>
        arrival z (k r) (recordReply i r h) (n - (isDirect i).toNat) :=
    QuantumComp.rankPrefix_queryBind (spec := gameSpec B) (QReg.of Unit) isDirect (fun _ _ h => h)
      recordReply
      (fun o _ => (LocalSig.Interp.instruments o).frame (QReg.of Unit))
      (fun i E f _ => (discRuntime z).queryStep i E f) i E f k h n
  have hs : (discRuntime d).queryStep i E f = (discRuntime e).queryStep i E f := by
    simp only [QuantumRuntime.queryStep, discRuntime, ha.step_eq i hi]
    rfl
  rw [eq, eq, hs]
  split
  · rfl
  · exact congrArg _ (funext fun r => hk r _ _)

/-- Arrivals agree after a program that never calls `ver` when they agree after each of its
values. -/
theorem Agree.arrivalsAgree_bind (ha : Agree d e) {x : QComp (gameSpec B) A W α}
    {g : α → QComp (gameSpec B) W V β} (hx : x.IsQueryChargeBound verCharge 0)
    (hg : ∀ b, ArrivalsAgree d e (g b)) : ArrivalsAgree d e (QuantumComp₂.bind x g) := by
  induction x using QuantumComp₂.inductionOn with
  | pure A a => rw [QuantumComp₂.pure_bind]; exact hg a
  | primBind A W o k ih =>
    rw [QuantumComp₂.primBind_bind]
    have ho := (QuantumComp.isQueryChargeBound_primBind_iff o k _ _).mp hx
    exact ArrivalsAgree.primBind o fun b => ih b (ho b) hg
  | queryBind A W i E f k ih =>
    rw [QuantumComp₂.queryBind_bind]
    have ho := (QuantumComp.isQueryChargeBound_queryBind_iff i E f k _ _).mp hx
    exact ha.arrivalsAgree_queryBind i E f ho.1 fun r => ih r (by simpa using ho.2 r) hg

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The arrivals of a compiled program agree: before its verification it calls no `ver`, and
verification makes no call of `direct`. -/
theorem Agree.arrivalsAgree_compileProgram (ha : Agree d e) (pk : PublicKey) (p : Program B E)
    (n : ℕ) :
    ArrivalsAgree d e (compileProgram pk p n) := by
  induction p generalizing n with
  | finish g =>
    rw [compileProgram]
    refine arrivalsAgree_of_directCharge _ (QuantumComp₂.isQueryChargeBound_map _ ?_)
    exact isQueryChargeBound_toQuantumAt_directCharge (fun b =>
      QComp.isQueryChargeBound_callBasis (spec := gameSpec B) GamePort.ver _ _ _ _) _
  | block calls fits next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq]
    refine ha.arrivalsAgree_bind (simulate_noVer _ _) fun r => ?_
    rcases r with o | ⟨z, n'⟩
    · exact arrivalsAgree_of_directCharge _ (QuantumComp.isQueryChargeBound_pure _ _ _)
    · exact ih z n'
  | hash next ih =>
    rw [compileProgram]
    exact ha.arrivalsAgree_queryBind .direct _ _ (by decide) fun _ => ih n
  | act op next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq]
    refine ha.arrivalsAgree_bind (QComp.isQueryChargeBound_act _ _ _) ?_
    rintro (_ | i)
    · exact arrivalsAgree_of_directCharge _ (QuantumComp.isQueryChargeBound_pure _ _ _)
    · exact ih i n

/-- **The arrivals do not read the secret words.** The arrival instruments of the compiled game at
every call of `direct`, from every history, agree on registers that agree off the secret words. -/
theorem Agree.arrival_compile (ha : Agree d e) (a : Adversary B E) (h : SlotHistory) (n : ℕ) :
    arrival d (compile a d.keys.1) h n = arrival e (compile a e.keys.1) h n := by
  rw [ha.keys_fst_eq]
  suffices ArrivalsAgree d e (compile a e.keys.1) from this h n
  rw [compile]
  refine ha.arrivalsAgree_bind (QComp.isQueryChargeBound_act _ _ _) ?_
  rintro (_ | _)
  · exact arrivalsAgree_of_directCharge _ (QuantumComp.isQueryChargeBound_pure _ _ _)
  · exact ha.arrivalsAgree_compileProgram _ _ _

end leanSphincs.QuantumProof.Secrets
