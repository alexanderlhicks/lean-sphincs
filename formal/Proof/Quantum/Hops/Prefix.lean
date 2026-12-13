/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Uniform

/-!
# Uniform coordinates through a signing prefix

Row invariance propagates through local instruments, coherent direct calls and
earlier signing requests. The workspace and the column of the density matrix
are arbitrary.
-/

@[expose] public section
open Matrix Quantum Exchange SliceOccupancy
open scoped ENNReal Kronecker ComplexOrder
namespace leanSphincs.QuantumProof.ScanLayout
open QuantumGame
variable {A W : QReg} {D : Type}

def Stable {X : Type} (f : D → D) (M : Matrix (X × D) (X × D) ℂ) : Prop :=
  ∀ a d b, M (a,f d) b = M (a,d) b

section MatrixSteps
variable [Fintype D] [DecidableEq D] {f : D → D}

omit [DecidableEq D] in
theorem local_step {α : Type} (p : SubInstrument A W α) (r : α)
    {M : Matrix (A × D) (A × D) ℂ} (h : Stable f M) :
    Stable f ((p.frame D).branch r M) := by
  intro a d b
  have he : M.submatrix (·,f d) (·,b.2) = M.submatrix (·,d) (·,b.2) :=
    Matrix.ext fun x _ => h x d _
  rw [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply, MatrixMap.amplify_apply]
  exact congrArg (fun N => p.branch r N a b.1) he

theorem query_step {spec : QuantumOracleSpec} (R : QuantumRuntime spec) (i : spec.Port)
    (E : QReg) (e : A ≃ spec.In i × E) (r : spec.Result i) (g : R.D → R.D)
    {M : Matrix (A × R.D) (A × R.D) ℂ} (h : Stable g M)
    (hs : ∀ N, Stable g N → Stable g ((R.step i).branch r N)) :
    Stable g ((R.queryStep i E e).branch r M) := by
  intro a d b
  rw [QuantumRuntime.queryStep_branch_apply, SubInstrument.relabel_branch_apply,
    DSubInstrument.branch_frame_apply, SubInstrument.relabel_branch_apply]
  let N : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ :=
    M.submatrix (fun x => (e.symm (x.1,a.2),x.2)) (fun x => (e.symm (x.1,b.1.2),x.2))
  exact hs N (fun x t y => h (e.symm (x,a.2)) t (e.symm (y.1,b.1.2),y.2)) a.1 d (b.1.1,b.2)

theorem sign_step {α : Type} (e : Equiv.Perm D) (a : D → α) (r : α)
    (he : ∀ d, e (f d) = f (e d)) (ha : ∀ d, a (f d) = a d)
    (M : Matrix (Unit × D) (Unit × D) ℂ) (h : Stable f M) :
    Stable f ((((SubInstrument.relabel e).bind fun _ => fiberMeasure a).reindex
      (Equiv.uniqueProd D Unit).symm (Equiv.uniqueProd D Unit).symm).branch r M) := by
  classical
  intro u d b
  have hi : e.symm (f d) = f (e.symm d) := e.symm_apply_eq.mpr (by rw [he, Equiv.apply_symm_apply])
  simp only [SubInstrument.branch_reindex_apply, DSubInstrument.branch_bind_unit,
    LinearMap.comp_apply, branch_fiberMeasure, SubInstrument.relabel_branch_apply,
    MatrixMap.conj_apply, Matrix.submatrix_apply]
  simp [fiberProj, Matrix.mul_apply, Matrix.diagonal_apply, ha, hi, h ()]

variable [Params]
theorem direct_step {X : Type} [Fintype X] [DecidableEq X] (a : D → X → ShakeOutput)
    (ha : ∀ d, a (f d) = a d) (r : Unit)
    (M : Matrix ((X × ShakeOutput) × D) ((X × ShakeOutput) × D) ℂ) (h : Stable f M) :
    Stable f ((SubInstrument.relabel (xorPerm a)).branch r M) := by
  intro x d b
  rw [SubInstrument.relabel_branch_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
  change M ((x.1,x.2 ^^^ a (f d) x.1),f d) _ = M ((x.1,x.2 ^^^ a d x.1),d) _
  rw [ha, h]

end MatrixSteps


variable [Params] {B L : ℕ}

def replaceRow (j : Fin signatureLimit) (b : Bank L) (a : Bank L) : Bank L :=
  fun i => if i.1 = j then b i else a i

def refill (j : Fin signatureLimit) (b : Bank L) (d : ExchangeReg B L) : ExchangeReg B L :=
  (d.1,replaceRow j b d.2)

theorem refill_swaps (j k : Fin signatureLimit) (hne : k ≠ j) (b : Bank L)
    (z : (AnalysisDom B → ShakeOutput) × Bank L) (c : Fin L → AnalysisDom B) (l : List (Fin L)) :
    ScanBank.swaps c k l (z.1,replaceRow j b z.2) =
      ((ScanBank.swaps c k l z).1, replaceRow j b (ScanBank.swaps c k l z).2) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [ScanBank.swaps_cons, ScanBank.swaps_cons, ih]
    apply Prod.ext
    · simp [cellSwap, Function.Involutive.toPerm, replaceRow, hne]
    · funext t
      by_cases he : t = (k,i)
      · subst t
        simp [cellSwap, Function.Involutive.toPerm, replaceRow, hne]
      · simp [cellSwap, Function.Involutive.toPerm, replaceRow, Function.update_of_ne he]

theorem refill_exchange (j : Fin signatureLimit) (b : Bank L) (pk : PublicKey) (h : SlotHistory)
    (m : Message) {σ : Option Signature} (hs : (recordReply (.sign m) (.reply σ) h).messages.length ≤ j.val)
    (d : ExchangeReg B L) :
    exchangeAt pk h m (refill j b d) = refill j b (exchangeAt pk h m d) := by
  unfold exchangeAt
  split
  · rename_i hf
    have hm : (recordReply (.sign m) (.reply σ) h).messages = h.messages ++ [m] := by
      have hn : m ∉ h.messages := hf.1
      simp only [recordReply, SlotHistory.messages, List.map_append, List.foldl_append,
        List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      exact ite_eq_right hn
    rw [hm, List.length_append, List.length_singleton] at hs
    let k : Fin signatureLimit := ⟨h.messages.length,hf.2⟩
    have e := refill_swaps j k (Fin.ne_of_lt hs) b (d.1.2.2,d.2)
      (fun i : Fin L => scanCell pk m (scanStart pk d.1.2.1 m) i) (List.finRange L)
    exact congrArg (fun w => ((d.1.1,d.1.2.1,w.1),w.2)) e
  · rfl

noncomputable def runtime (B L : ℕ) (pk : PublicKey) (h : SlotHistory) :
    QuantumRuntime (gameSpec B) :=
  ⟨(exchangeRuntime B L).D, (exchangeRuntime B L).init pk, (exchangeRuntime B L).step pk h⟩

/-- A pre-verification branch of the exchanged runtime. Local operations may use arbitrary
workspaces and instruments. A recorded signing reply may be a failure. -/
inductive Reach (pk : PublicKey) : ∀ {A : QReg}, SlotHistory →
    Matrix (A × ExchangeReg B L) (A × ExchangeReg B L) ℂ → Prop
  | init {A : QReg} (M : Matrix A A ℂ) :
      Reach pk (A := A) ⟨[]⟩ (M ⊗ₖ ((exchangeRuntime B L).init pk).matrix)
  | act {A W : QReg} {α : Type} (p : SubInstrument A W α) (r : α) {h M} :
      Reach pk (A := A) h M →
      Reach pk (A := W) h ((p.frame (ExchangeReg B L)).branch r M)
  | direct {A : QReg} (E : QReg) (e : A ≃ (gameSpec B).In .direct × E) {h M} :
      Reach pk (A := A) h M →
      Reach pk (A := QReg.of ((gameSpec B).Out .direct × E)) h
        (((runtime B L pk h).queryStep .direct E e).branch () M)
  | sign {A : QReg} (m : Message) (E : QReg) (e : A ≃ (gameSpec B).In (.sign m) × E)
      (σ : Option Signature) {h M} :
      Reach pk (A := A) h M →
      Reach pk (A := QReg.of ((gameSpec B).Out (.sign m) × E))
        (recordReply (.sign m) (.reply σ) h)
        (((runtime B L pk h).queryStep (.sign m) E e).branch (.reply σ) M)


variable {pk : PublicKey} {h : SlotHistory} {M : Matrix (A × ExchangeReg B L) (A × ExchangeReg B L) ℂ}

theorem Reach.stable (hr : Reach pk (A := A) h M) (f : ExchangeReg B L → ExchangeReg B L)
    (live : SlotHistory → Prop) (hkey : ∀ d, (f d).1.keys = d.1.keys)
    (ht : ∀ d, (f d).1.2.2 = d.1.2.2)
    (hs : ∀ g a σ, live (recordReply (.sign a) (.reply σ) g) →
      live g ∧ (∀ d, exchangeAt pk g a (f d) = f (exchangeAt pk g a d)) ∧
      (∀ d, (f d).1.stopReply L pk g a = d.1.stopReply L pk g a))
    (hl : live h) : Stable f M := by
  induction hr with
  | init N =>
    intro a d b
    exact congrArg (N a b.1 * ·) (fiber_row (fun z : ExchangeReg B L => z.1.keys.1) pk (f d) d
      b.2 (congrArg Prod.fst (hkey d)))
  | act p r _ ih => exact local_step p r (ih hl)
  | @direct A E e g N _ ih =>
    exact query_step (runtime B L pk g) .direct E e () f (ih hl)
      (direct_step (fun d : ExchangeReg B L => fun x : Port B => d.1.2.2 (windowCell x))
        (fun d => by rw [ht]) ())
  | @sign A m E e σ g N _ ih =>
    obtain ⟨hg,he,ha⟩ := hs g m σ hl
    exact query_step (runtime B L pk g) (.sign m) E e (.reply σ) f (ih hg)
      (sign_step (exchangeAt pk g m) (fun d : ExchangeReg B L => d.1.stopReply L pk g m)
        (.reply σ) he ha)

theorem append_messages (g : SlotHistory) (a : Message) (σ : Option Signature) :
    (recordReply (.sign a) (.reply σ) g).messages =
      if g.Signed a then g.messages else g.messages ++ [a] := by
  simp [recordReply, SlotHistory.Signed, SlotHistory.messages, List.foldl_append]
  rfl

theorem Reach.label (hr : Reach pk (A := A) h M) (m : Message) (hm : ¬h.Signed m)
    (p : PublicParameter) (y : ShakeOutput) : Stable (Deferred.put p m y) M := by
  refine hr.stable _ (fun g => ¬g.Signed m) (fun d => Deferred.keys p m y d.1)
    (fun _ => rfl) ?_ hm
  intro g a σ hnew
  have hboth : ¬g.Signed m ∧ a ≠ m := by
    unfold SlotHistory.Signed at hnew
    rw [append_messages] at hnew
    split at hnew
    · rename_i ha
      exact ⟨hnew, fun e => hnew (e ▸ ha : g.Signed m)⟩
    · simp only [List.mem_append, List.mem_singleton, not_or] at hnew
      exact ⟨hnew.1,Ne.symm hnew.2⟩
  exact ⟨hboth.1, fun d => Deferred.put_exchange p m y d _ _ _ hboth.2,
    fun d => Deferred.stopped p m y d.1 _ _ _ hboth.2⟩

theorem Reach.bank (hr : Reach pk (A := A) h M) (j : Fin signatureLimit)
    (hj : h.messages.length ≤ j.val) (b : Bank L) : Stable (refill j b) M := by
  refine hr.stable _ (fun g => g.messages.length ≤ j.val) (fun _ => rfl)
    (fun _ => rfl) ?_ hj
  intro g a σ hnew
  refine ⟨?_,refill_exchange j b pk g a hnew,fun _ => rfl⟩
  rw [append_messages] at hnew
  split at hnew
  · exact hnew
  · rw [List.length_append] at hnew
    exact (Nat.le_add_right _ _).trans hnew


theorem Reach.row_blind (hr : Reach pk (A := A) h M) (j : Fin signatureLimit)
    (hj : h.messages.length ≤ j.val) : Blind (layout B L) (row j) M := by
  intro d d' hs he a b
  have hd : refill j d.2 d' = d := by
    apply (layout B L).injective
    refine Prod.ext (funext ?_) hs.symm
    rintro (r|x|i)
    · exact (he (.inl r) (by simp [row,slot_apply])).symm
    · exact (he (.inr (.inl x)) (by simp [row,slot_apply])).symm
    · change replaceRow j d.2 d'.2 i = d.2 i
      unfold replaceRow
      split
      · rfl
      · rename_i hi
        exact (he (.inr (.inr i)) (by
          intro e
          obtain ⟨k,_,hk⟩ := Finset.mem_map.mp e
          exact hi (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj hk))).symm)).symm
  exact (congrArg (fun t => M (a,t) b) hd.symm).trans (hr.bank j hj d.2 a d' b)

theorem Reach.label_blind (hr : Reach pk (A := A) h M) (m : Message) (hm : ¬h.Signed m) :
    Blind (layout B L) {control pk m} M := by
  intro d d' hs he a b
  let pos := randomizerRole pk.parameter m
  have hd : Deferred.put pk.parameter m (d.1.2.1 pos) d' = d := by
    apply (layout B L).injective
    refine Prod.ext (funext ?_) hs.symm
    rintro (r|x|i)
    · change Function.update d'.1.2.1 pos (d.1.2.1 pos) r = d.1.2.1 r
      by_cases h : r = pos
      · subst r
        rw [Function.update_self]
      · rw [Function.update_of_ne h]
        exact (he (.inl r) (by simpa [control] using h)).symm
    · exact (he (.inr (.inl x)) (by simp [control])).symm
    · exact (he (.inr (.inr i)) (by simp [control])).symm
  exact (congrArg (fun t => M (a,t) b) hd.symm).trans
    (hr.label m hm pk.parameter (d.1.2.1 pos) a d' b)

/-- The squared chord of the actual exchange at a first request after any sequence of
local operations, coherent direct calls and earlier replies. The bound includes all
spectator memory and the postselection mass of the branch. -/
theorem Reach.chord (hr : Reach pk (A := A) h M) (hM : M.PosSemidef)
    (hL : L ≤ 2 ^ digestBits) (m : Message) (hm : ¬h.Signed m)
    (hs : h.messages.length < signatureLimit) :
    (MatrixMap.conj (1 - (1 : Matrix A A ℂ) ⊗ₖ basisMatrix (exchangeAt pk h m)) M).trace.re ≤
      2 * L / (2 : ℝ) ^ 144 *
        (QuantumRuntime.potential (layoutOccupancy MasterSeed (layout B L)
          (Finset.univ.map (slice pk m))) M).toReal := by
  rw [exchangeAt, dite_eq_left ⟨hm,hs⟩]
  exact exchange_cost pk m _ hL hM (project _ _ _ (hr.row_blind _ le_rfl))
    (project _ _ _ (hr.label_blind m hm))

end leanSphincs.QuantumProof.ScanLayout
