/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Overflow

/-!
# Support of the exchanged run

Starting at one basis value of the exchanged register, each branch remains on
the register obtained by replaying the exchanges along its signing history.
-/

@[expose] public section
open OracleComp OracleSpec Quantum
open scoped ENNReal Kronecker
namespace leanSphincs.QuantumProof.Overflow
open QuantumGame

variable {A W C : QReg} {D : Type} [Fintype D]

def On {X : Type} (d : D) (ρ : Matrix (X × D) (X × D) ℂ) : Prop :=
  ∀ x y, x.2 ≠ d → ρ x y = 0

theorem On.frame {α : Type} (p : SubInstrument A W α) (i : α)
    {d : D} {ρ : SubState (A × D)} (h : On d ρ.matrix) :
    On d ((p.frame D).post ρ i).matrix := by
  intro x y hx
  have e : ρ.matrix.submatrix (·, x.2) (·, y.2) = 0 :=
    Matrix.ext fun _ _ => h _ _ hx
  rw [DSubInstrument.matrix_post, DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply,
    e, map_zero, Matrix.zero_apply]

theorem on_query {spec : QuantumOracleSpec} (R : QuantumRuntime spec) (i : spec.Port)
    (E : QReg) (e : A ≃ spec.In i × E) (r : spec.Result i) (d : R.D)
    {ρ : SubState (A × R.D)} (h : On d ρ.matrix)
    (P : (spec.Out i × R.D) → Prop)
    (hs : ∀ M, On d M → ∀ x y, P x → (R.step i).branch r M x y = 0) :
    ∀ x y, P (x.1.1,x.2) → ((R.queryStep i E e).post ρ r).matrix x y = 0 := by
  intro x y hx
  rw [DSubInstrument.matrix_post, QuantumRuntime.queryStep_branch_apply,
    SubInstrument.relabel_branch_apply, Matrix.submatrix_apply, DSubInstrument.branch_frame_apply,
    MatrixMap.amplify_apply, SubInstrument.relabel_branch_apply]
  exact hs _ (fun a b ha => h _ _ ha) _ _ hx

theorem measure_off {spec : QuantumOracleSpec} (i : spec.Port) (W : QReg)
    (r b : spec.Result i) (hne : b ≠ r) :
    (QComp.callBasisMeasure (spec := spec) i W (fun _ v => v) r).branch b = 0 := by
  unfold QComp.callBasisMeasure
  have h0 : (DSubInstrument.classical (B := fun _ : spec.Result i => Unit)
      (fun _ : spec.Out i => r) (fun _ => ())).branch b = 0 := by
    refine LinearMap.ext fun ρ => ?_
    have : IsEmpty ((fun _ : spec.Out i => r) ⁻¹' {b}) := ⟨fun x => hne (Eq.symm x.2)⟩
    rw [DSubInstrument.classical, DSubInstrument.branch_map_apply, tsum_empty, LinearMap.zero_apply]
  erw [DSubInstrument.branch_bind_bind_unit_ret, DSubInstrument.branch_frame_apply, h0]
  ext M x y
  simp

variable [Params] {B L : ℕ}

theorem on_xor {X : Type} [Fintype X] [DecidableEq X] [DecidableEq D] (f : D → X → ShakeOutput)
    (r : Unit) (d : D) (M : Matrix ((X × ShakeOutput) × D) ((X × ShakeOutput) × D) ℂ)
    (hm : On d M) : On d ((SubInstrument.relabel (xorPerm f)).branch r M) := by
  intro x y hx
  rw [SubInstrument.relabel_branch_apply, Matrix.submatrix_apply]
  exact hm _ _ hx

omit [Params] in
theorem on_sign {α : Type} [DecidableEq D] (e : Equiv.Perm D) (f : D → α) (r : α)
    (d : D) (M : Matrix (Unit × D) (Unit × D) ℂ) (hm : On d M) (x y : Unit × D)
    (hx : x.2 ≠ e d ∨ r ≠ f (e d)) :
    (((SubInstrument.relabel e).bind fun _ => fiberMeasure f).reindex
      (Equiv.uniqueProd D Unit).symm (Equiv.uniqueProd D Unit).symm).branch r M x y = 0 := by
  classical
  simp only [SubInstrument.branch_reindex_apply, DSubInstrument.branch_bind_unit,
    LinearMap.comp_apply, branch_fiberMeasure, SubInstrument.relabel_branch_apply,
    MatrixMap.conj_apply, Matrix.submatrix_apply]
  by_cases he : x.2 = e d
  · have hn := Ne.symm (hx.resolve_left (not_not.mpr he))
    simp [fiberProj, Matrix.mul_apply, Matrix.diagonal_apply, he, hn]
  · have ho := hm ((),e.symm x.2) ((),e.symm y.2)
      (fun h => he ((e.symm_apply_eq.mp h)))
    simp [fiberProj, Matrix.mul_apply, Matrix.diagonal_apply, ho]


structure Live (B L : ℕ) where
  d : ExchangeReg B L
  good : d ∉ possible B L
  pk : PublicKey

variable (c : Live B L)

def Safe (n : ℕ) (x : QComp (gameSpec B) A C Outcome) : Prop :=
  ∀ (h : SlotHistory) (ρ : SubState (A × (exchangeRuntime B L).D)), h.messages.length ≤ n →
    On (exchState c.pk h c.d) ρ.matrix →
    leafMass recordReply (SubState.basis c.d) ((exchangeRuntime B L).step c.pk) x h ρ
        (Stop.score true) =
      leafMass recordReply (SubState.basis c.d) ((exchangeRuntime B L).step c.pk) x h ρ
        (Stop.score false)

variable {n : ℕ}

theorem ret (o : Outcome) (ho : o ≠ .overflow) :
    Safe c n (QuantumComp₂.pure o : QComp (gameSpec B) W W Outcome) := by
  intro h ρ _ _
  rw [leafMass_pure, leafMass_pure]
  cases o <;> simp_all [Stop.score, Outcome.winOrOverflow]

theorem act {α : Type} (op : SubInstrument A W α)
    (k : α → QComp (gameSpec B) W C Outcome) (hk : ∀ i, Safe c n (k i)) :
    Safe c n ((QComp.act op).bind k) := by
  intro h ρ hn hρ
  rw [leafMass_act_bind, leafMass_act_bind]
  exact tsum_congr fun i => hk i h _ hn (On.frame op i hρ)

theorem query (i : GamePort) (hi : i = .direct ∨ i = .ver)
    (E : QReg) (e : A ≃ (gameSpec B).In i × E)
    (k : (gameSpec B).Result i → QComp (gameSpec B) (QReg.of ((gameSpec B).Out i × E)) C Outcome)
    (hk : ∀ r, Safe c n (k r)) :
    Safe c n (QuantumComp₂.queryBind i E e k) := by
  intro h ρ hn hρ
  rw [leafMass_queryBind, leafMass_queryBind]
  refine tsum_congr fun r => ?_
  rcases hi with rfl | rfl
  · refine hk r _ _ hn ?_
    exact on_query (spec := gameSpec B) (QuantumRuntime.mk (exchangeRuntime B L).D
      (SubState.basis c.d) ((exchangeRuntime B L).step c.pk h)) .direct _ e r _ hρ (fun x => x.2 ≠ exchState c.pk h c.d)
      (fun M hM => on_xor ((exchangeRuntime B L).direct c.pk h) r _ M hM)
  · refine hk r _ _ hn ?_
    exact on_query (spec := gameSpec B) (QuantumRuntime.mk (exchangeRuntime B L).D
      (SubState.basis c.d) ((exchangeRuntime B L).step c.pk h)) .ver _ e r _ hρ (fun x => x.2 ≠ exchState c.pk h c.d)
      (fun M hM => on_xor ((exchangeRuntime B L).ver c.pk h) r _ M hM)

theorem basis {α : Type} (i : GamePort) (hi : i = .direct ∨ i = .ver)
    (a : (gameSpec B).In i) (read : (gameSpec B).Out i → (gameSpec B).Result i → α)
    (k : α → QComp (gameSpec B) W C Outcome) (hk : ∀ r, Safe c n (k r)) :
    Safe c n ((QComp.callBasis i W a read).bind k) := by
  rw [QComp.callBasis, QuantumComp₂.bind_assoc]
  refine act c _ _ fun _ => ?_
  rw [QuantumComp₂.query_bind, QuantumComp₂.queryBind_bind]
  exact query c i hi _ _ _ fun _ => act c _ k hk

theorem sign (m : Message) (k : SignReply → QComp (gameSpec B) W W Outcome)
    (hn : n < signatureLimit) (hk : ∀ σ, Safe c (n+1) (k (.reply σ))) :
    Safe c n ((signCall B W m).bind k) := by
  unfold signCall QComp.callBasis
  rw [QuantumComp₂.bind_assoc]
  refine act c _ _ fun _ => ?_
  rw [QuantumComp₂.query_bind, QuantumComp₂.queryBind_bind]
  intro h ρ hlen hρ
  rw [leafMass_queryBind, leafMass_queryBind]
  refine tsum_congr fun r => ?_
  let v := exchState c.pk h c.d
  let u := exchangeAt c.pk h m v
  let R : QuantumRuntime (gameSpec B) := QuantumRuntime.mk (exchangeRuntime B L).D (SubState.basis c.d)
    ((exchangeRuntime B L).step c.pk h)
  have hu := on_query (A := QReg.of ((gameSpec B).In (.sign m) × W)) R (.sign m)
    W (Equiv.refl _) r v hρ (fun x => x.2 ≠ u ∨ r ≠ cutReply c.pk h m v)
    (on_sign (exchangeAt c.pk h m) (fun d : ExchangeReg B L => d.1.stopReply L c.pk h m) r v)
  by_cases hr : r = cutReply c.pk h m v
  · have hne : r ≠ SignReply.overflow := fun e =>
      c.good ⟨c.pk,h,m,hlen.trans_lt hn,hr.symm.trans e⟩
    rw [leafMass_act_bind, leafMass_act_bind]
    refine tsum_congr fun b => ?_
    by_cases hb : b = r
    · subst b
      cases r with
      | overflow => exact (hne rfl).elim
      | reply σ =>
        refine hk σ _ _ ?_ (On.frame _ _ ?_)
        · change (SlotHistory.mk (h.log ++ [⟨m,σ⟩])).messages.length ≤ n + 1
          simp only [SlotHistory.messages, List.map_append, List.foldl_append, List.map_cons,
            List.map_nil, List.foldl_cons, List.foldl_nil]
          unfold SlotHistory.messages at hlen
          split
          · exact hlen.trans (Nat.le_succ _)
          · rw [List.length_append, List.length_singleton]
            exact Nat.succ_le_succ hlen
        · change On (exchState c.pk ⟨h.log ++ [⟨m,σ⟩]⟩ c.d) _
          rw [exchState_record]
          exact fun x y hx => hu x y (Or.inl hx)
    · have he := measure_off (spec := gameSpec B) (.sign m) W r b hb
      have hz (ρ' : SubState (((gameSpec B).Out (.sign m) × W) × (exchangeRuntime B L).D)) :
          (((QComp.callBasisMeasure (spec := gameSpec B) (.sign m) W (fun _ v => v) r).frame
          (exchangeRuntime B L).D).post ρ' b).matrix = 0 := by
        erw [DSubInstrument.matrix_post, DSubInstrument.branch_frame_apply, he]
        simp
      exact (leafMass_of_matrix_eq_zero _ _ _ _ _ (hz _) _).trans
        (leafMass_of_matrix_eq_zero _ _ _ _ _ (hz _) _).symm
  · have hz := Matrix.ext fun x y => hu x y (Or.inr hr)
    exact (leafMass_of_matrix_eq_zero _ _ _ _ _ hz _).trans
      (leafMass_of_matrix_eq_zero _ _ _ _ _ hz _).symm

variable {α β : Type}

def Good (x : BlockM B W α) : Prop :=
  ∀ n (k : Except Outcome (α × ℕ) → QComp (gameSpec B) W W Outcome),
    (∀ o, k (.error o) = QuantumComp₂.pure o) → (∀ a j, Safe c j (k (.ok (a,j)))) →
    Safe c n (((x.run n).run).bind k)

theorem seq {x : BlockM B W α} {f : α → BlockM B W β} (hx : Good c x)
    (hf : ∀ i, Good c (f i)) : Good c (x >>= f) := by
  intro n k he hk
  rw [StateT.run_bind, ExceptT.run_bind, QuantumComp₂.bind_eq, QuantumComp₂.bind_assoc]
  refine hx n _ (fun o => ?_) (fun a j => ?_)
  · exact (QuantumComp₂.pure_bind _ k).trans (he o)
  · exact hf a j k he hk

theorem liftRun {x : QComp (gameSpec B) W W α}
    (hx : ∀ n, ∀ k : α → QComp (gameSpec B) W W Outcome, (∀ i, Safe c n (k i)) → Safe c n (x.bind k)) :
    Good c (StateT.lift (ExceptT.lift x) : BlockM B W α) := by
  intro n k _ hk
  rw [StateT.run_lift, ExceptT.run_bind_lift, QuantumComp₂.bind_eq, QuantumComp₂.bind_assoc]
  refine hx n _ fun i => ?_
  simp only [ExceptT.run_pure, QuantumComp₂.pure_eq, QuantumComp₂.pure_bind]
  exact hk _ _

theorem request (m : Message) : Good c (blockImpl B W (.inr m)) := by
  intro n k he hk
  rw [blockImpl_run_sign]
  split_ifs with hn
  · rw [QuantumComp₂.bind_assoc]
    refine sign c m _ hn (fun σ => ?_)
    rw [QuantumComp₂.pure_bind]
    exact hk σ (n+1)
  · rw [QuantumComp₂.pure_bind, he]
    exact ret c .lost (by simp)

theorem call (t : (HashWorld + SigningSpec).Domain) : Good c (blockImpl B W t) := by
  rcases t with (m | b | b) | m
  · refine liftRun c fun n k hk => ?_
    exact act c _ _ hk
  · refine liftRun c fun n k hk => ?_
    rw [QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure, QuantumComp₂.bind_assoc]
    exact basis c .direct (.inl rfl) _ _ _ fun r => by
      rw [QuantumComp₂.pure_bind]
      exact hk _
  · refine liftRun c fun n k hk => ?_
    exact basis c .direct (.inl rfl) _ _ _ hk
  · exact request c m

theorem block (x : OracleComp (HashWorld + SigningSpec) α) :
    Good c (simulateQ (blockImpl B W) x) := by
  induction x using OracleComp.inductionOn with
  | pure a =>
    rw [simulateQ_pure]
    intro n k _ hk
    simp only [StateT.run_pure, ExceptT.run_pure, QuantumComp₂.pure_eq, QuantumComp₂.pure_bind]
    exact hk a n
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact seq c (call c t) ih

theorem verify (x : OracleComp HashSpec α) (k : α → QComp (gameSpec B) W W Outcome)
    (hk : ∀ i, Safe c n (k i)) : Safe c n ((x.toQuantumAt (verifyImpl B W)).bind k) := by
  induction x using OracleComp.inductionOn with
  | pure a =>
    rw [OracleComp.toQuantumAt_pure, QuantumComp₂.pure_bind]
    exact hk a
  | query_bind b _ ih =>
    rw [OracleComp.toQuantumAt_query_bind, QuantumComp₂.bind_assoc]
    exact basis c .ver (.inr rfl) _ _ _ ih

variable {E : Type} [Fintype E] [DecidableEq E]

theorem program (pk : PublicKey) (p : Program B E) (n : ℕ) :
    Safe c n (compileProgram pk p n) := by
  induction p generalizing n with
  | finish g =>
    rw [compileProgram, QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure]
    exact verify c _ _ fun _ => ret c _ (by simp)
  | block calls fits next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq]
    exact block c calls n _ (fun _ => rfl) (fun z j => ih z j)
  | hash next ih =>
    rw [compileProgram]
    exact query c .direct (.inl rfl) _ _ _ fun _ => ih n
  | act op next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq]
    refine act c _ _ ?_
    rintro (_ | i)
    · exact ret c .lost (by simp)
    · exact ih i n

theorem compiled (a : Adversary B E) : Safe c 0 (compile a c.pk) := by
  rw [compile]
  refine act c _ _ ?_
  rintro (_ | i)
  · exact ret c .lost (by simp)
  · exact program c _ _ _

theorem fixed (a : Adversary B E) (stop : Bool) :
    basisMass a (if stop then Outcome.winOrOverflow else Outcome.win) c.pk c.d =
      leafMass recordReply (SubState.basis c.d) ((exchangeRuntime B L).step c.pk)
        (compile a c.pk) ⟨[]⟩ ((SubState.basis ()).prod (SubState.basis c.d))
        (Stop.score stop) := by
  unfold basisMass leafMass outcomeMass
  refine tsum_congr fun b => ?_
  rw [SubState.matrix_prod]
  cases stop <;> simp only [Stop.score, Bool.false_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero]
    <;> rfl

omit [Params] in
theorem on_basis [DecidableEq D] (d : D) :
    On d (((SubState.basis ()).prod (SubState.basis d)).matrix) := by
  intro x y hx
  rw [SubState.matrix_prod, Matrix.kroneckerMap_apply]
  simp [SubState.basis, Ne.symm hx]

theorem agree (a : Adversary B E) :
    basisMass a Outcome.winOrOverflow c.pk c.d = basisMass a Outcome.win c.pk c.d := by
  refine (fixed c a true).trans ((compiled c a ⟨[]⟩ _ le_rfl ?_).trans (fixed c a false).symm)
  exact on_basis c.d

/-- Counting an overflow as a win costs at most the union bound over the initial bank rows. -/
theorem exch_le_cut (a : Adversary B E) (hh : totalHeight = 28) (hL : L ≤ 2 ^ digestBits) :
    P_exch a L ≤ P_cut a L + ENNReal.ofReal
      (signatureLimit * (1 - (2 : ℝ) ^ subtreeHeight / 2 ^ 28) ^ L) :=
  bound_of_basis a hh hL fun d hd => agree ⟨d,hd,d.1.keys.1⟩ a

end leanSphincs.QuantumProof.Overflow
