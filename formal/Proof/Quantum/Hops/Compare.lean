/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Telescope
public import Proof.Quantum.Hops.Support

/-!
# Exchange comparison for the compiled program

Only actual signing calls can incur an exchange cost. An overflow returns
immediately, and the verifier uses only its own oracle port.
-/

@[expose] public section
open OracleComp OracleSpec Quantum Matrix
open scoped ENNReal Kronecker ComplexOrder
namespace leanSphincs.QuantumProof.Swaps
open QuantumGame ScanLayout
noncomputable section
variable [Params] {B L : ℕ} {A W C : QReg} (c : Context B L) {n : ℕ}

theorem basis {α : Type} (a : (gameSpec B).In .direct)
    (read : (gameSpec B).Out .direct → (gameSpec B).Result .direct → α)
    (k : α → QComp (gameSpec B) W C Outcome) (hk : ∀ r, Safe c n (k r)) :
    Safe c n ((QComp.callBasis GamePort.direct W a read).bind k) := by
  rw [QComp.callBasis, QuantumComp₂.bind_assoc]
  refine act c _ _ fun _ => ?_
  rw [QuantumComp₂.query_bind, QuantumComp₂.queryBind_bind]
  exact direct c _ _ _ fun _ => act c _ k hk

theorem ver_query (E : QReg) (f : A ≃ (gameSpec B).In .ver × E)
    (k : (gameSpec B).Result .ver →
      QComp (gameSpec B) (QReg.of ((gameSpec B).Out .ver × E)) C Outcome)
    (hk : ∀ u, Same c (k u)) : Same c (QuantumComp₂.queryBind GamePort.ver E f k) := by
  intro h ρ
  rw [mass_call, mass_call]
  exact tsum_congr fun r => hk r _ (post c .ver E f h ρ r)

theorem ver {α : Type} (a : (gameSpec B).In .ver)
    (read : (gameSpec B).Out .ver → (gameSpec B).Result .ver → α)
    (k : α → QComp (gameSpec B) W C Outcome) (hk : ∀ r, Same c (k r)) :
    Same c ((QComp.callBasis GamePort.ver W a read).bind k) := by
  rw [QComp.callBasis, QuantumComp₂.bind_assoc]
  refine act_same c _ _ fun _ => ?_
  rw [QuantumComp₂.query_bind, QuantumComp₂.queryBind_bind]
  exact ver_query c _ _ _ fun _ => act_same c _ k hk

theorem sign (m : Message) (k : SignReply → QComp (gameSpec B) W W Outcome)
    (hn : n < signatureLimit) (hk : ∀ σ, Safe c (n+1) (k (.reply σ)))
    (ho : k .overflow = QuantumComp₂.pure .overflow) : Safe c n ((signCall B W m).bind k) := by
  unfold signCall QComp.callBasis
  rw [QuantumComp₂.bind_assoc]
  refine act c _ _ fun _ => ?_
  rw [QuantumComp₂.query_bind, QuantumComp₂.queryBind_bind]
  refine sign_query c m _ _ _ hn (fun _ => act c _ k ?_) ?_
  · rintro (σ|_)
    · exact hk σ
    · rw [ho]
      exact of_same c (pure_same c _)
  · intro h ρ
    rw [mass_act, mass_act]
    refine tsum_congr fun u => ?_
    by_cases hu : u = SignReply.overflow
    · subst u
      rw [ho]
      exact pure_same c _ _ _
    · have he := Overflow.measure_off (spec := gameSpec B) (.sign m) W SignReply.overflow u hu
      have hz : (((QComp.callBasisMeasure (spec := gameSpec B) (.sign m) W
          (fun _ v => v) SignReply.overflow).frame (ExchangeReg B L)).post ρ u).matrix = 0 := by
        erw [DSubInstrument.matrix_post, DSubInstrument.branch_frame_apply, he]
        simp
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
    refine sign c m _ hn (fun σ => ?_) ?_
    · rw [QuantumComp₂.pure_bind]
      exact hk σ (n+1)
    · rw [QuantumComp₂.pure_bind, he]
  · rw [QuantumComp₂.pure_bind, he]
    exact of_same c (pure_same c .lost)

theorem call (t : (HashWorld + SigningSpec).Domain) : Good c (blockImpl B W t) := by
  rcases t with (m | b | b) | m
  · refine liftRun c fun n k hk => ?_
    exact act c _ _ hk
  · refine liftRun c fun n k hk => ?_
    rw [QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure, QuantumComp₂.bind_assoc]
    exact basis c _ _ _ fun r => by
      rw [QuantumComp₂.pure_bind]
      exact hk _
  · refine liftRun c fun n k hk => ?_
    exact basis c _ _ _ hk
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
    (hk : ∀ i, Same c (k i)) : Same c ((x.toQuantumAt (verifyImpl B W)).bind k) := by
  induction x using OracleComp.inductionOn with
  | pure a =>
    rw [OracleComp.toQuantumAt_pure, QuantumComp₂.pure_bind]
    exact hk a
  | query_bind b _ ih =>
    rw [OracleComp.toQuantumAt_query_bind, QuantumComp₂.bind_assoc]
    exact ver c _ _ _ ih

variable {E : Type} [Fintype E] [DecidableEq E]

theorem program (pk : PublicKey) (p : Program B E) (n : ℕ) :
    Safe c n (compileProgram pk p n) := by
  induction p generalizing n with
  | finish g =>
    rw [compileProgram, QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure]
    exact of_same c (verify c _ _ fun _ => pure_same c _)
  | block calls fits next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq]
    exact block c calls n _ (fun _ => rfl) (fun z j => ih z j)
  | hash next ih =>
    rw [compileProgram]
    exact direct c _ _ _ fun _ => ih n
  | act op next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq]
    refine act c _ _ ?_
    rintro (_ | i)
    · exact of_same c (pure_same c .lost)
    · exact ih i n

theorem compiled (a : Adversary B E) : Safe c 0 (compile a c.pk) := by
  rw [compile]
  refine act c _ _ ?_
  rintro (_ | i)
  · exact of_same c (pure_same c .lost)
  · exact program c _ _ _


def seed (B L : ℕ) (pk : PublicKey) : SubState (Unit × ExchangeReg B L) :=
  (SubState.basis ()).prod ((exchangeRuntime B L).init pk)

theorem seed_le (B L : ℕ) :
    ∑' pk, ENNReal.ofReal (seed B L pk).matrix.trace.re ≤ 1 := by
  let p := fiberMeasure fun z : ExchangeReg B L => z.1.keys.1
  let u := uniformState (ExchangeReg B L)
  have hh : ∑' pk, ENNReal.ofReal (p.post u pk).matrix.trace.re ≤ 1 := by
    simp only [DSubInstrument.matrix_post]
    exact (p.isCPTNIFamily.tsum_ofReal_trace_re_le u.posSemidef).trans
      (ENNReal.ofReal_le_one.mpr u.trace_re_le_one)
  refine le_trans (le_of_eq (tsum_congr fun pk => ?_)) hh
  change ENNReal.ofReal ((SubState.basis ()).prod (p.post u pk)).matrix.trace.re = _
  rw [SubState.matrix_prod, trace_kronecker, SubState.matrix_basis,
    Matrix.trace_single_eq_same, one_mul]

variable (a : Adversary B E) (t : ℝ) (ht : 0 ≤ t) (hL : L ≤ 2 ^ digestBits)
include ht hL

theorem total_mass (sw : Bool) :
    (∑' pk, mass (B := B) (L := L) ⟨pk,t,ht,hL⟩ sw (compile a pk) ⟨[]⟩ (seed B L pk)) =
      if sw then P_exch a L else P_stop a L := by
  rw [← bank_eq]
  cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte, P_exch, GameRuntime.eventMass, mass,
    leafMass, outcomeMass, Stop.score, mul_ite, mul_one, mul_zero] <;> rfl

theorem weighted {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) :
    ENNReal.ofReal (4*t) * P_stop a L ≤ ENNReal.ofReal (4*t) * P_exch a L +
      (ENNReal.ofReal (4*t^2) * signatureLimit + coeff L * q) := by
  have hc (pk : PublicKey) :=
    compiled (B := B) (L := L) ⟨pk,t,ht,hL⟩ a ⟨[]⟩ (seed B L pk)
      (Reach.init (A := QReg.of Unit) (SubState.basis ()).matrix)
  have hs := sum_step (α := PublicKey)
    (P := fun pk => mass (B := B) (L := L) ⟨pk,t,ht,hL⟩ false (compile a pk) ⟨[]⟩ (seed B L pk))
    (Q := fun pk => mass (B := B) (L := L) ⟨pk,t,ht,hL⟩ true (compile a pk) ⟨[]⟩ (seed B L pk))
    (T := fun pk => ENNReal.ofReal (seed B L pk).matrix.trace.re)
    (D := spent L a) (u := ENNReal.ofReal (4*t)) (v := ENNReal.ofReal (4*t^2) * signatureLimit)
    (w := coeff L) (fun pk => (hc pk).1) (seed_le B L)
  rw [total_mass a t ht hL, total_mass a t ht hL, mul_one] at hs
  exact hs.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right
    (total_spent_le L a cap) _)))

omit ht in
/-- The amortized cost uses the full signing lifetime even if the syntactic
budget permits extra unsuccessful signing calls. -/
theorem stop_le_exch {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (hq : 0 < q) (hs : 0 < signatureLimit) (hw : 0 < L) :
    P_stop a L ≤ P_exch a L + ENNReal.ofReal (Real.sqrt (2 * signatureLimit * q * L / 2 ^ 144)) := by
  let x := 2 * (signatureLimit : ℝ) * q * L / 2 ^ 144
  have hx : 0 < x := by unfold x; positivity
  let b := Real.sqrt x / (2 * signatureLimit)
  have hb : 0 < b := by unfold b; positivity
  have he : 4*b^2 * signatureLimit + (2 * L / (2 : ℝ)^144) * q = 4*b * Real.sqrt x := by
    have hs' : (signatureLimit : ℝ) ≠ 0 := by positivity
    unfold b
    field_simp
    rw [Real.sq_sqrt hx.le]
    unfold x
    ring
  have hn : ENNReal.ofReal (4*b) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine (ENNReal.mul_le_mul_iff_right hn ENNReal.ofReal_ne_top).mp ?_
  rw [mul_add]
  refine (weighted a b hb.le hL cap).trans_eq ?_
  congr 1
  rw [coeff, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), he, ENNReal.ofReal_mul (by positivity)]


omit ht in
/-- Exchange loss in square-root success for the full adaptive signing run. -/
theorem root_stop_le_exch {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) :
    P_stop a L ^ (2⁻¹ : ℝ) ≤ P_exch a L ^ (2⁻¹ : ℝ) +
      ENNReal.ofReal (Real.sqrt (2 * signatureLimit * q * L / 2 ^ 144)) := by
  have hc (pk : PublicKey) :=
    compiled (B := B) (L := L) ⟨pk,0,le_rfl,hL⟩ a ⟨[]⟩ (seed B L pk)
      (Reach.init (A := QReg.of Unit) (SubState.basis ()).matrix)
  have hs := sum_root (α := PublicKey)
    (P := fun pk => mass (B := B) (L := L) ⟨pk,0,le_rfl,hL⟩ false (compile a pk) ⟨[]⟩ (seed B L pk))
    (Q := fun pk => mass (B := B) (L := L) ⟨pk,0,le_rfl,hL⟩ true (compile a pk) ⟨[]⟩ (seed B L pk))
    (D := spent L a) (u := signatureLimit) (w := coeff L) (fun pk => (hc pk).2)
  rw [total_mass a 0 le_rfl hL, total_mass a 0 le_rfl hL] at hs
  refine hs.trans (add_le_add le_rfl ?_)
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right (mul_le_mul_right
    (total_spent_le L a cap) _) _) (by norm_num)).trans_eq ?_
  rw [coeff, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_inv_two]
  congr 2
  ring

end
end leanSphincs.QuantumProof.Swaps
