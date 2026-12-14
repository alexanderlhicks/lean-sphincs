/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Bank
public import Proof.Quantum.Hops.Root

/-!
# Comparing the stopped and exchanged continuations

The potential is always evaluated on the exchanged prefix. The event estimate
combines a weighted probability estimate with a root estimate. The latter
sums the squared error over disjoint retired cells before paying for depth.
-/

@[expose] public section
open OracleComp OracleSpec Quantum Matrix QuantumRuntime
open scoped ENNReal Kronecker ComplexOrder
namespace leanSphincs.QuantumProof.Swaps
open QuantumGame ScanLayout
noncomputable section
variable [Params] {B L : ℕ} {A W C : QReg}

structure Context (B L : ℕ) where
  pk : PublicKey
  a : ℝ
  ha : 0 ≤ a
  width : L ≤ 2 ^ digestBits

variable (c : Context B L)

def scale := ENNReal.ofReal (4*c.a)
def rate := ENNReal.ofReal (4*c.a^2)
def coeff (L : ℕ) := ENNReal.ofReal (2 * L / (2 : ℝ)^144)

def mass (sw : Bool) (x : QComp (gameSpec B) A C Outcome) (h : SlotHistory)
    (ρ : SubState (A × ExchangeReg B L)) : ℝ≥0∞ :=
  leafMass (spec := gameSpec B) (D := QReg.of (ExchangeReg B L)) recordReply
    ((exchangeRuntime B L).init c.pk)
    (if sw then (exchangeRuntime B L).step c.pk else (bank B L).step c.pk)
    x h ρ (Stop.score true)

def cost (x : QComp (gameSpec B) A C Outcome) (h : Record)
    (ρ : SubState (A × ExchangeReg B L)) : ℝ≥0∞ :=
  historyArrivalWeight (spec := gameSpec B) (D := QReg.of (ExchangeReg B L))
    LocalSig.Interp.instruments (fun _ _ g => g) track
    ((exchangeRuntime B L).init c.pk) (steps B L c.pk)
    (fun g i M => potential (occ (counted c.pk g ∩ retire c.pk g i)) M) x h ρ.matrix

def post (i : GamePort) (E : QReg) (f : A ≃ (gameSpec B).In i × E) (h : SlotHistory)
    (ρ : SubState (A × ExchangeReg B L)) (u : i.Result) :=
  ((runtime B L c.pk h).queryStep i E f).post ρ u

theorem cost_act {α : Type} (p : SubInstrument A W α) (k : α → QComp (gameSpec B) W C Outcome)
    (h : Record) (ρ : SubState (A × ExchangeReg B L)) :
    cost c ((QComp.act p).bind k) h ρ =
      ∑' r, cost c (k r) h ((p.frame (ExchangeReg B L)).post ρ r) :=
  historyArrivalWeight_primBind (spec := gameSpec B) (D := QReg.of (ExchangeReg B L))
    LocalSig.Interp.instruments (fun _ _ g => g) track
    ((exchangeRuntime B L).init c.pk) (steps B L c.pk)
    (fun g i M => potential (occ (counted c.pk g ∩ retire c.pk g i)) M)
    ⟨α, fun _ => W, p⟩ k h ρ.matrix

theorem cost_call (i : GamePort) (E : QReg) (f : A ≃ (gameSpec B).In i × E)
    (k : i.Result → QComp (gameSpec B) (QReg.of ((gameSpec B).Out i × E)) C Outcome)
    (h : SlotHistory) (ρ : SubState (A × ExchangeReg B L)) :
    cost c (QuantumComp₂.queryBind i E f k) (h,true) ρ =
      potential (occ (live c.pk h ∩ retire c.pk (h,true) i)) ρ.matrix +
        ∑' r, cost c (k r) (track i r (h,true)) (post c i E f h ρ r) := by
  have he := historyArrivalWeight_queryBind (spec := gameSpec B) (D := QReg.of (ExchangeReg B L))
    LocalSig.Interp.instruments (fun _ _ g => g) track
    ((exchangeRuntime B L).init c.pk) (steps B L c.pk)
    (fun g j M => potential (occ (counted c.pk g ∩ retire c.pk g j)) M)
    i E f k (h,true) ρ.matrix
  rw [potential_callInput] at he
  exact he

theorem mass_act {α : Type} (sw : Bool) (p : SubInstrument A W α)
    (k : α → QComp (gameSpec B) W C Outcome) (h : SlotHistory)
    (ρ : SubState (A × ExchangeReg B L)) :
    mass c sw ((QComp.act p).bind k) h ρ =
      ∑' r, mass c sw (k r) h ((p.frame (ExchangeReg B L)).post ρ r) :=
  leafMass_act_bind _ _ _ _ _ _ _ _

theorem mass_call (sw : Bool) (i : GamePort) (E : QReg) (f : A ≃ (gameSpec B).In i × E)
    (k : i.Result → QComp (gameSpec B) (QReg.of ((gameSpec B).Out i × E)) C Outcome)
    (h : SlotHistory) (ρ : SubState (A × ExchangeReg B L)) :
    mass c sw (QuantumComp₂.queryBind i E f k) h ρ =
      ∑' r, mass c sw (k r) (recordReply i r h)
        (if sw then post c i E f h ρ r else
          ((unchanged B L c.pk h).queryStep i E f).post ρ r) := by
  cases sw <;> exact leafMass_queryBind _ _ _ _ _ _ _ _ _ _

def Same (x : QComp (gameSpec B) A C Outcome) : Prop :=
  ∀ h ρ, mass c false x h ρ = mass c true x h ρ

def Safe (n : ℕ) (x : QComp (gameSpec B) A C Outcome) : Prop :=
  ∀ h ρ, Reach (B := B) (L := L) c.pk (A := A) h ρ.matrix →
    scale c * mass c false x h ρ ≤ scale c * mass c true x h ρ +
      (rate c * (signatureLimit - n : ℕ) * ENNReal.ofReal ρ.matrix.trace.re +
        coeff L * cost c x (h,true) ρ) ∧
    mass c false x h ρ ^ (2⁻¹ : ℝ) ≤ mass c true x h ρ ^ (2⁻¹ : ℝ) +
      (((signatureLimit - n : ℕ) : ℝ≥0∞) * (coeff L * cost c x (h,true) ρ)) ^ (2⁻¹ : ℝ)

variable {n : ℕ}

theorem of_same {x : QComp (gameSpec B) A C Outcome} (hx : Same c x) : Safe c n x := by
  intro h ρ _
  rw [hx]
  exact ⟨le_self_add, le_self_add⟩

theorem pure_same (o : Outcome) :
    Same c (QuantumComp₂.pure o : QComp (gameSpec B) W W Outcome) := by
  intro h ρ
  have he (sw : Bool) :
      mass c sw (QuantumComp₂.pure o : QComp (gameSpec B) W W Outcome) h ρ =
        ENNReal.ofReal ρ.matrix.trace.re * Stop.score true h o :=
    leafMass_pure _ _ _ _ _ _ _
  exact (he false).trans (he true).symm

theorem act_same {α : Type} (p : SubInstrument A W α) (k : α → QComp (gameSpec B) W C Outcome)
    (hk : ∀ r, Same c (k r)) : Same c ((QComp.act p).bind k) := by
  intro h ρ
  rw [mass_act, mass_act]
  exact tsum_congr fun r => hk r _ _

omit [Params] in
theorem sum_step {α : Type} {P Q T D : α → ℝ≥0∞} {u v w t : ℝ≥0∞}
    (h : ∀ i, u * P i ≤ u * Q i + (v * T i + w * D i))
    (ht : ∑' i, T i ≤ t) :
    u * (∑' i, P i) ≤ u * (∑' i, Q i) + (v * t + w * (∑' i, D i)) := by
  have hh := tsum_le_tsum h
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_left] at hh
  exact hh.trans (add_le_add le_rfl (add_le_add (mul_le_mul_right ht _) le_rfl))

omit [Params] in
theorem sum_root {α : Type} {P Q D : α → ℝ≥0∞} {u w : ℝ≥0∞}
    (h : ∀ i, P i ^ (2⁻¹ : ℝ) ≤ Q i ^ (2⁻¹ : ℝ) + (u * (w * D i)) ^ (2⁻¹ : ℝ)) :
    (∑' i, P i) ^ (2⁻¹ : ℝ) ≤ (∑' i, Q i) ^ (2⁻¹ : ℝ) +
      (u * (w * ∑' i, D i)) ^ (2⁻¹ : ℝ) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact rpow_inv_two_tsum_le_of_le_add h

theorem act {α : Type} (p : SubInstrument A W α) (k : α → QComp (gameSpec B) W C Outcome)
    (hk : ∀ r, Safe c n (k r)) : Safe c n ((QComp.act p).bind k) := by
  intro h ρ hr
  rw [mass_act, mass_act, cost_act]
  refine ⟨?_, sum_root (fun r => (hk r h _ (Reach.act p r hr)).2)⟩
  exact sum_step (fun r => (hk r h _ (Reach.act p r hr)).1)
    ((p.frame (ExchangeReg B L)).isCPTNIFamily.tsum_ofReal_trace_re_le ρ.posSemidef)

theorem direct (E : QReg) (f : A ≃ (gameSpec B).In .direct × E)
    (k : (gameSpec B).Result .direct → QComp (gameSpec B) (QReg.of ((gameSpec B).Out .direct × E)) C Outcome)
    (hk : ∀ r, Safe c n (k r)) : Safe c n (QuantumComp₂.queryBind GamePort.direct E f k) := by
  intro h ρ hr
  rw [mass_call, mass_call, cost_call]
  constructor
  case right =>
    refine le_trans ?_ (add_le_add le_rfl (ENNReal.rpow_le_rpow
      (mul_le_mul_right (mul_le_mul_right le_add_self _) _) (by norm_num)))
    exact sum_root (fun r => (hk r h (post c .direct E f h ρ r) (Reach.direct E f hr)).2)
  apply le_trans _ (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right le_add_self _)))
  have ht := ((runtime B L c.pk h).queryStep .direct E f).isCPTNIFamily.tsum_ofReal_trace_re_le
    ρ.posSemidef
  exact sum_step (fun r => (hk r h (post c .direct E f h ρ r) (Reach.direct E f hr)).1) ht

theorem chord (m : Message) (h : SlotHistory) (ρ : SubState (A × ExchangeReg B L))
    (hr : Reach (A := A) c.pk h ρ.matrix) :
    ENNReal.ofReal (MatrixMap.conj (1 - (1 : Matrix A A ℂ) ⊗ₖ
      basisMatrix (exchangeAt c.pk h m)) ρ.matrix).trace.re ≤
      coeff L * potential (occ (live c.pk h ∩ cells c.pk m)) ρ.matrix := by
  by_cases hs : ¬h.Signed m ∧ h.messages.length < signatureLimit
  · have sub : cells (B := B) (L := L) c.pk m ⊆ live c.pk h := by
      intro x hx
      obtain ⟨r,_,hr⟩ := Finset.mem_map.mp hx
      rw [mem_live]
      exact ⟨m,hs.1,r,hr⟩
    rw [Finset.inter_eq_right.mpr sub]
    refine (ENNReal.ofReal_le_ofReal (hr.chord ρ.posSemidef c.width m hs.1 hs.2)).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right ENNReal.ofReal_toReal_le _
  · have hi : basisMatrix (exchangeAt (B := B) (L := L) c.pk h m) = 1 := by
      rw [exchangeAt, dite_eq_right hs]
      ext i j
      by_cases e : i = j <;> simp [basisMatrix, Matrix.one_apply, e]
    rw [hi, one_kronecker_one, sub_self, MatrixMap.conj_zero]
    simp

theorem root_perturb (m : Message) (h : SlotHistory) (ρ : SubState (A × ExchangeReg B L))
    (hr : Reach (A := A) c.pk h ρ.matrix) (x : QComp (gameSpec B) A C Outcome) :
    mass c false x h ρ ^ (2⁻¹ : ℝ) ≤
      mass c false x h (rotate (A := A) (exchangeAt c.pk h m) ρ) ^ (2⁻¹ : ℝ) +
        (coeff L * potential (occ (live c.pk h ∩ cells c.pk m)) ρ.matrix) ^ (2⁻¹ : ℝ) := by
  refine le_trans ?_ (add_le_add le_rfl (ENNReal.rpow_le_rpow (chord c m h ρ hr) (by norm_num)))
  exact Change.root_event (instrRun (spec := gameSpec B) (D := QReg.of (ExchangeReg B L))
    recordReply ((exchangeRuntime B L).init c.pk) ((bank B L).step c.pk) x h)
    (rotate_matrix (A := A) _ ρ)
    (fun b => Stop.score true b.1 b.2.2.2) (fun _ => by simp only [Stop.score, ↓reduceIte]; split <;> simp)

theorem perturb (m : Message) (h : SlotHistory) (ρ : SubState (A × ExchangeReg B L))
    (hr : Reach (A := A) c.pk h ρ.matrix) (x : QComp (gameSpec B) A C Outcome) :
    scale c * mass c false x h ρ ≤
      scale c * mass c false x h (rotate (A := A) (exchangeAt c.pk h m) ρ) +
        (rate c * ENNReal.ofReal ρ.matrix.trace.re +
          coeff L * potential (occ (live c.pk h ∩ cells c.pk m)) ρ.matrix) := by
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl (chord c m h ρ hr)))
  exact Change.event_le (instrRun (spec := gameSpec B) (D := QReg.of (ExchangeReg B L))
    recordReply ((exchangeRuntime B L).init c.pk) ((bank B L).step c.pk) x h) c.a c.ha
    (rotate_unitary A (exchangeAt c.pk h m)) (rotate_matrix (A := A) _ ρ)
    (fun b => Stop.score true b.1 b.2.2.2) (fun _ => by simp only [Stop.score, ↓reduceIte]; split <;> simp)

omit [Params] in
theorem combine {n s : ℕ} {u v w t a b z y : ℝ≥0∞} (hn : n < s)
    (h : u * a ≤ u * b + (v * (s - (n+1) : ℕ) * t + w * z)) :
    u * a + (v*t + w*y) ≤ u*b + (v * (s-n : ℕ) * t + w*(y+z)) := by
  refine (add_le_add h le_rfl).trans_eq ?_
  rw [show s - n = s - (n+1) + 1 by omega, Nat.cast_add,
    Nat.cast_one, mul_add, mul_one, add_mul, mul_add]
  ac_rfl

theorem sign_query (m : Message) (E : QReg) (f : A ≃ (gameSpec B).In (.sign m) × E)
    (k : (gameSpec B).Result (.sign m) →
      QComp (gameSpec B) (QReg.of ((gameSpec B).Out (.sign m) × E)) C Outcome)
    (hn : n < signatureLimit) (hk : ∀ σ, Safe c (n+1) (k (SignReply.reply σ)))
    (ho : Same c (k SignReply.overflow)) :
    Safe c n (QuantumComp₂.queryBind (GamePort.sign m) E f k) := by
  intro h ρ hr
  let next := fun u : SignReply => post c (.sign m) E f h ρ u
  let P := fun (sw : Bool) (u : SignReply) =>
    mass c sw (k u) (recordReply (.sign m) u h) (next u)
  let D := fun (u : SignReply) => cost c (k u) (track (.sign m) u (h,true)) (next u)
  let T := fun (u : SignReply) => ENNReal.ofReal (next u).matrix.trace.re
  have hb (u : SignReply) : scale c * P false u ≤ scale c * P true u +
      (rate c * (signatureLimit - (n+1) : ℕ) * T u + coeff L * D u) := by
    cases u with
    | reply σ => exact (hk σ _ _ (Reach.sign m E f σ hr)).1
    | overflow =>
      have he : P false .overflow = P true .overflow := ho _ _
      rw [he]
      exact le_self_add
  have ht : ∑' u, T u ≤ ENNReal.ofReal ρ.matrix.trace.re :=
    ((runtime B L c.pk h).queryStep (.sign m) E f).isCPTNIFamily.tsum_ofReal_trace_re_le ρ.posSemidef
  have he (u : SignReply) : ((unchanged B L c.pk h).queryStep (.sign m) E f).post
      (rotate (A := A) (exchangeAt c.pk h m) ρ) u = next u :=
    (sign_post c.pk h m u E f ρ).symm
  have heq : (∑' u : SignReply, mass c false (k u) (recordReply (.sign m) u h)
        (((unchanged B L c.pk h).queryStep (.sign m) E f).post
          (rotate (A := A) (exchangeAt c.pk h m) ρ) u)) = ∑' u, P false u := by
    exact tsum_congr fun u => congrArg (mass c false (k u) (recordReply (.sign m) u h)) (he u)
  constructor
  case right =>
    refine (root_perturb c m h ρ hr _).trans ?_
    rw [mass_call, mass_call, cost_call]
    have hroot (u : SignReply) : P false u ^ (2⁻¹ : ℝ) ≤ P true u ^ (2⁻¹ : ℝ) +
        (((signatureLimit - (n+1) : ℕ) : ℝ≥0∞) * (coeff L * D u)) ^ (2⁻¹ : ℝ) := by
      cases u with
      | reply σ => exact (hk σ _ _ (Reach.sign m E f σ hr)).2
      | overflow =>
        have he : P false .overflow = P true .overflow := ho _ _
        rw [he]
        exact le_self_add
    let y := potential (occ (live c.pk h ∩ cells c.pk m)) ρ.matrix
    change (∑' u : SignReply, _) ^ (2⁻¹ : ℝ) + (coeff L * y) ^ (2⁻¹ : ℝ) ≤
      (∑' u, P true u) ^ (2⁻¹ : ℝ) +
        (((signatureLimit - n : ℕ) : ℝ≥0∞) * (coeff L * (y + ∑' u, D u))) ^ (2⁻¹ : ℝ)
    refine (add_le_add (ENNReal.rpow_le_rpow heq.le (by norm_num : (0 : ℝ) ≤ 2⁻¹)) le_rfl).trans ?_
    refine (add_le_add (sum_root hroot) le_rfl).trans ?_
    rw [add_assoc, show signatureLimit - n = signatureLimit - (n+1) + 1 by omega,
      Nat.cast_add, Nat.cast_one, mul_add (coeff L)]
    exact add_le_add le_rfl (Change.join _ _ _)
  refine (perturb c m h ρ hr _).trans ?_
  rw [mass_call, mass_call, cost_call]
  exact (add_le_add (mul_le_mul_right heq.le (scale c)) le_rfl).trans
    (combine (y := potential (occ (live c.pk h ∩ cells c.pk m)) ρ.matrix) hn (sum_step hb ht))

end
end leanSphincs.QuantumProof.Swaps
