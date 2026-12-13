/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Compile
public import Proof.Quantum.Hops.HistoryMass

/-!
# Stopping a signing scan

On a fixed seeded table, the first overflowing request replaces its entire continuation
by a win. The continuation's mass is at most the trace even with arbitrary spectator
memory. This comparison keeps a common signing log until the stopping time.
-/

@[expose] public section
open OracleComp OracleSpec Quantum
open scoped ENNReal Kronecker

namespace leanSphincs.QuantumProof.Stop
open QuantumGame
noncomputable section

theorem mass_le {X ι : Type*} [Fintype X] {Bf : ι → Type*} [∀ i, Fintype (Bf i)]
    (p : DSubInstrument X ι Bf) (ρ : SubState X) (g : ι → ℝ≥0∞) (hg : ∀ i, g i ≤ 1) :
    outcomeMass p ρ g ≤ ENNReal.ofReal ρ.matrix.trace.re := by
  rw [outcomeMass, tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  refine le_trans (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right
    (by exact bot_le) (hg i))) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.trace_re_branch_apply_nonneg i ρ.posSemidef)]
  exact ENNReal.ofReal_le_ofReal (p.sum_trace_re_le s ρ.posSemidef)

variable [Params] {B : ℕ} {A W C : QReg}

structure Context (B : ℕ) where
  d : SeededReg B
  pk : PublicKey
  width : ℕ

variable (c : Context B)

def reply (stop : Bool) (h : SlotHistory) (m : Message) : SignReply :=
  if stop then c.d.stopReply c.width c.pk h m else .reply (c.d.reply m)

def step (stop : Bool) (h : SlotHistory) :
    ∀ i : GamePort, SubInstrument ((gameSpec B).In i × QReg.of Unit)
      ((gameSpec B).Out i × QReg.of Unit) ((gameSpec B).Result i)
  | .direct => SubInstrument.relabel (xorPerm fun (_ : Unit) x => c.d.2.2 (windowCell x))
  | .ver => SubInstrument.relabel (xorPerm fun (_ : Unit) y => c.d.view y)
  | .sign m => (SubInstrument.pure (reply c stop h m) :
      SubInstrument Unit Unit SignReply).reindex (Equiv.uniqueProd Unit Unit).symm
        (Equiv.uniqueProd Unit Unit).symm

def score (stop : Bool) (h : SlotHistory) (o : Outcome) : ℝ≥0∞ :=
  if (if stop then o.winOrOverflow h else o.win h) then 1 else 0

def Safe (x : QComp (gameSpec B) A C Outcome) : Prop :=
  ∀ (h : SlotHistory) (ρ : SubState (A × QReg.of Unit)),
    leafMass recordReply (SubState.basis ()) (step c false) x h ρ (score false) ≤
    leafMass recordReply (SubState.basis ()) (step c true) x h ρ (score true)

theorem ret (o : Outcome) : Safe c (QuantumComp₂.pure o : QComp (gameSpec B) W W Outcome) := by
  intro h ρ
  rw [leafMass_pure, leafMass_pure]
  apply mul_le_mul_right
  cases o <;> simp [score, Outcome.winOrOverflow, Outcome.win]

theorem act {α : Type} (op : SubInstrument A W α)
    (k : α → QComp (gameSpec B) W C Outcome) (hk : ∀ i, Safe c (k i)) :
    Safe c ((QComp.act op).bind k) := by
  intro h ρ
  rw [leafMass_act_bind, leafMass_act_bind]
  exact tsum_le_tsum fun i => hk i h _

theorem query (i : GamePort) (hi : ∀ h, step c false h i = step c true h i)
    (E : QReg) (e : A ≃ (gameSpec B).In i × E)
    (k : (gameSpec B).Result i → QComp (gameSpec B) (QReg.of ((gameSpec B).Out i × E)) C Outcome)
    (hk : ∀ r, Safe c (k r)) :
    Safe c (QuantumComp₂.queryBind i E e k) := by
  intro h ρ
  rw [leafMass_queryBind, leafMass_queryBind]
  apply tsum_le_tsum
  intro r
  simp only [QuantumRuntime.queryStep, hi h]
  exact hk r _ _

theorem basis {α : Type} (i : GamePort) (hi : ∀ h, step c false h i = step c true h i)
    (a : (gameSpec B).In i) (read : (gameSpec B).Out i → (gameSpec B).Result i → α)
    (k : α → QComp (gameSpec B) W C Outcome) (hk : ∀ r, Safe c (k r)) :
    Safe c ((QComp.callBasis i W a read).bind k) := by
  rw [QComp.callBasis, QuantumComp₂.bind_assoc]
  refine act c _ _ fun _ => ?_
  rw [QuantumComp₂.query_bind, QuantumComp₂.queryBind_bind]
  exact query c i hi _ _ _ fun _ => act c _ k hk

omit [Params] in
theorem sign_unit {α : Type} (u : α) :
    (SubInstrument.pure u : SubInstrument Unit Unit α).reindex
      (Equiv.uniqueProd Unit Unit).symm (Equiv.uniqueProd Unit Unit).symm =
      (SubInstrument.relabel ((Equiv.refl Unit).prodCongr (Equiv.refl Unit))).bind
        fun _ => SubInstrument.pure u := by
  change _ = (SubInstrument.relabel (Equiv.refl (Unit × Unit))).bind _
  rw [SubInstrument.relabel_refl, SubInstrument.pure_bind]
  refine DSubInstrument.ext <| funext fun r => LinearMap.ext fun ρ => ?_
  ext x y
  rw [SubInstrument.branch_reindex_apply, Matrix.submatrix_apply]
  by_cases hr : r = u
  · subst r
    rw [SubInstrument.branch_pure_self, SubInstrument.branch_pure_self]
    rfl
  · rw [SubInstrument.branch_pure_of_ne hr, SubInstrument.branch_pure_of_ne hr]
    rfl

theorem sign_mass (stop : Bool) (m : Message) (k : SignReply → QComp (gameSpec B) W W Outcome)
    (h : SlotHistory) (ρ : SubState (W × QReg.of Unit)) :
    leafMass recordReply (SubState.basis ()) (step c stop) ((signCall B W m).bind k) h ρ
        (score stop) =
      leafMass recordReply (SubState.basis ()) (step c stop) (k (reply c stop h m))
        (recordReply (.sign m) (reply c stop h m) h) ρ (score stop) :=
  leafMass_callBasis_bind (spec := gameSpec B) recordReply (SubState.basis ()) (step c stop)
    (.sign m) W () (fun _ (r : SignReply) => r) k h ρ (score stop) (Equiv.refl Unit)
    (reply c stop h m) (sign_unit _)

theorem sign (m : Message) (k : SignReply → QComp (gameSpec B) W W Outcome)
    (hk : ∀ σ, Safe c (k (.reply σ))) (ho : k .overflow = QuantumComp₂.pure .overflow) :
    Safe c ((signCall B W m).bind k) := by
  intro h ρ
  rw [sign_mass, sign_mass]
  simp only [reply, Bool.false_eq_true, ↓reduceIte, SeededReg.stopReply]
  split
  · rw [ho, leafMass_pure]
    simp only [score, Outcome.winOrOverflow, ↓reduceIte, mul_one]
    exact mass_le _ ρ _ fun _ => by
      simp only [score, Bool.false_eq_true, ↓reduceIte]
      split <;> simp
  · exact hk _ _ _

variable {α β : Type}

def Good (x : BlockM B W α) : Prop :=
  ∀ n (k : Except Outcome (α × ℕ) → QComp (gameSpec B) W W Outcome),
    (∀ o, k (.error o) = QuantumComp₂.pure o) → (∀ a j, Safe c (k (.ok (a,j)))) →
    Safe c (((x.run n).run).bind k)

theorem seq {x : BlockM B W α} {f : α → BlockM B W β} (hx : Good c x)
    (hf : ∀ i, Good c (f i)) : Good c (x >>= f) := by
  intro n k he hk
  rw [StateT.run_bind, ExceptT.run_bind, QuantumComp₂.bind_eq, QuantumComp₂.bind_assoc]
  refine hx n _ (fun o => ?_) (fun a j => ?_)
  · exact (QuantumComp₂.pure_bind _ k).trans (he o)
  · exact hf a j k he hk

theorem trivRun {x : BlockM B W α} (r : ℕ → Except Outcome (α × ℕ))
    (h : ∀ n, (x.run n).run = QuantumComp₂.pure (r n)) : Good c x := by
  intro n k he hk
  rw [h, QuantumComp₂.pure_bind]
  rcases r n with o | ⟨a,j⟩
  · rw [he]
    exact ret c o
  · exact hk a j

theorem liftRun {x : QComp (gameSpec B) W W α}
    (hx : ∀ k : α → QComp (gameSpec B) W W Outcome, (∀ i, Safe c (k i)) → Safe c (x.bind k)) :
    Good c (StateT.lift (ExceptT.lift x) : BlockM B W α) := by
  intro n k _ hk
  rw [StateT.run_lift, ExceptT.run_bind_lift, QuantumComp₂.bind_eq, QuantumComp₂.bind_assoc]
  refine hx _ fun i => ?_
  simp only [ExceptT.run_pure, QuantumComp₂.pure_eq, QuantumComp₂.pure_bind]
  exact hk _ _

theorem request (m : Message) : Good c (blockImpl B W (.inr m)) := by
  refine seq c (trivRun c (fun n => .ok (n,n)) (fun _ => rfl)) (fun n => ?_)
  split_ifs
  · intro j k he hk
    rw [StateT.run_bind, ExceptT.run_bind, QuantumComp₂.bind_eq, QuantumComp₂.bind_assoc,
      StateT.run_lift, ExceptT.run_bind_lift, QuantumComp₂.bind_eq, QuantumComp₂.bind_assoc]
    refine sign c m _ (fun σ => ?_) ?_
    · simp only [ExceptT.run_pure, QuantumComp₂.pure_eq, QuantumComp₂.pure_bind]
      exact hk σ (n+1)
    · simp only [ExceptT.run_pure, QuantumComp₂.pure_eq, QuantumComp₂.pure_bind]
      exact he _
  · exact trivRun c (fun _ => .error .lost) (fun _ => rfl)

theorem call (t : (HashWorld + SigningSpec).Domain) : Good c (blockImpl B W t) := by
  rcases t with (m | b | b) | m
  · refine liftRun c fun k hk => ?_
    exact act c _ _ hk
  · refine liftRun c fun k hk => ?_
    rw [QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure, QuantumComp₂.bind_assoc]
    exact basis c .direct (fun _ => rfl) _ _ _ fun r => by
      rw [QuantumComp₂.pure_bind]
      exact hk _
  · refine liftRun c fun k hk => ?_
    exact basis c .direct (fun _ => rfl) _ _ _ hk
  · exact request c m

theorem block (x : OracleComp (HashWorld + SigningSpec) α) :
    Good c (simulateQ (blockImpl B W) x) := by
  induction x using OracleComp.inductionOn with
  | pure a =>
    rw [simulateQ_pure]
    exact trivRun c (fun n => .ok (a,n)) (fun _ => rfl)
  | query_bind t _ ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact seq c (call c t) ih

theorem verify (x : OracleComp HashSpec α) (k : α → QComp (gameSpec B) W W Outcome)
    (hk : ∀ i, Safe c (k i)) : Safe c ((x.toQuantumAt (verifyImpl B W)).bind k) := by
  induction x using OracleComp.inductionOn with
  | pure a =>
    rw [OracleComp.toQuantumAt_pure, QuantumComp₂.pure_bind]
    exact hk a
  | query_bind b _ ih =>
    rw [OracleComp.toQuantumAt_query_bind, QuantumComp₂.bind_assoc]
    exact basis c .ver (fun _ => rfl) _ _ _ ih

variable {E : Type} [Fintype E] [DecidableEq E]

theorem program (pk : PublicKey) (p : Program B E) (n : ℕ) :
    Safe c (compileProgram pk p n) := by
  induction p generalizing n with
  | finish g =>
    rw [compileProgram, QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure]
    exact verify c _ _ fun _ => ret c _
  | block calls fits next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq]
    exact block c calls n _ (fun _ => rfl) (fun z j => ih z j)
  | hash next ih =>
    rw [compileProgram]
    exact query c .direct (fun _ => rfl) _ _ _ fun _ => ih n
  | act op next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq]
    refine act c _ _ ?_
    rintro (_ | i)
    · exact ret c .lost
    · exact ih i n

theorem compiled (a : Adversary B E) : Safe c (compile a c.pk) := by
  rw [compile]
  refine act c _ _ ?_
  rintro (_ | i)
  · exact ret c .lost
  · exact program c _ _ _

theorem disc_step (h : SlotHistory) (i : GamePort) (r : (gameSpec B).Result i) :
    (step c false h i).branch r ∘ₗ (readAt (SeededReg B) c.d).amplifyLeft _ =
      (readAt (SeededReg B) c.d).amplifyLeft _ ∘ₗ
        ((seededRuntime B true).step c.pk h i).branch r := by
  cases i with
  | direct =>
    exact readAt_intertwines_xorPerm (fun d : SeededReg B => fun x : Port B =>
      d.2.2 (windowCell x)) c.d r
  | ver => exact readAt_intertwines_xorPerm (fun d : SeededReg B => d.view) c.d r
  | sign m =>
    exact readAt_intertwines_fiberMeasure (fun d : SeededReg B => d.reply m)
      (g := SignReply.reply) (fun _ _ e => SignReply.reply.inj e) c.d r

theorem stop_step (h : SlotHistory) (i : GamePort) (r : (gameSpec B).Result i) :
    (step c true h i).branch r ∘ₗ (readAt (SeededReg B) c.d).amplifyLeft _ =
      (readAt (SeededReg B) c.d).amplifyLeft _ ∘ₗ
        ((stopRuntime B c.width).step c.pk h i).branch r := by
  cases i with
  | direct => exact disc_step c h .direct r
  | ver => exact disc_step c h .ver r
  | sign m =>
    have he := readAt_intertwines_fiberMeasure
      (fun d : SeededReg B => d.stopReply c.width c.pk h m) Function.injective_id c.d r
    simp only [SubInstrument.map_eq_bind_pure, id_eq, SubInstrument.bind_pure] at he
    exact he

def fixed (stop : Bool) (a : Adversary B E) : ℝ≥0∞ :=
  ∑' b, if (if stop then Outcome.winOrOverflow else Outcome.win) b.2.2.2 b.1 then
    ENNReal.ofReal ((QuantumRuntime.runWithRuntimeHistory LocalSig.Interp.instruments
      (fun _ _ h => h) recordReply (SubState.basis ()) (step c stop) (compile a c.pk) ⟨[]⟩).branch b
        ((SubState.basis ()).matrix ⊗ₖ (SubState.basis ()).matrix)).trace.re
  else 0

theorem fixed_eq (stop : Bool) (a : Adversary B E) :
    fixed c stop a =
      leafMass recordReply (SubState.basis ()) (step c stop) (compile a c.pk) ⟨[]⟩
        ((SubState.basis ()).prod (SubState.basis ())) (score stop) := by
  unfold fixed leafMass outcomeMass
  refine tsum_congr fun b => ?_
  rw [SubState.matrix_prod]
  cases stop <;> simp only [score, Bool.false_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero]
    <;> rfl

theorem fixed_le (a : Adversary B E) : fixed c false a ≤ fixed c true a := by
  rw [fixed_eq, fixed_eq]
  exact compiled c a _ _

/-- The disconnected game is bounded by the game counting a stopped scan as a win. -/
theorem disc_le_stop (a : Adversary B E) (L : ℕ) : P_disc a ≤ P_stop a L := by
  unfold P_disc P_stop GameRuntime.eventMass
  apply tsum_le_tsum
  intro pk
  have h₀ := QuantumRuntime.eventMass_eq_sum_fixed
    (I := LocalSig.Interp.instruments) (localHistory := fun _ _ h => h)
    (queryHistory := recordReply) (fun b => Outcome.win b.2.2.2 b.1)
    ((seededRuntime B true).step pk) (fun d => step ⟨d,pk,L⟩ false)
    (fun d => disc_step ⟨d,pk,L⟩) ((seededRuntime B true).init pk)
    (compile a pk) ⟨[]⟩ (SubState.basis ()).posSemidef
  have h₁ := QuantumRuntime.eventMass_eq_sum_fixed
    (I := LocalSig.Interp.instruments) (localHistory := fun _ _ h => h)
    (queryHistory := recordReply) (fun b => Outcome.winOrOverflow b.2.2.2 b.1)
    ((stopRuntime B L).step pk) (fun d => step ⟨d,pk,L⟩ true)
    (fun d => stop_step ⟨d,pk,L⟩) ((stopRuntime B L).init pk)
    (compile a pk) ⟨[]⟩ (SubState.basis ()).posSemidef
  refine h₀.le.trans (le_trans ?_ h₁.ge)
  exact Finset.sum_le_sum fun d _ => mul_le_mul_right (fixed_le ⟨d,pk,L⟩ a) _

end
end leanSphincs.QuantumProof.Stop
