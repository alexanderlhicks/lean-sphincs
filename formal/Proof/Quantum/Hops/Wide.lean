/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Xor
public import Proof.Quantum.SchemeFacts
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# H0: the wide game

The game samples Keccak-256 and SHAKE256 lazily in one cache, and a coherent Keccak-256 call XORs
the zero-extended 256-bit answer (`QuantumGame.pad`). The wide game `wideAdvantage` instead samples
one uniform table of full-width answers on the analysis domain: classical Keccak-256 calls read its
low 256 bits, and a coherent call on either port XORs the full answer. The widened adversary
`Adversary.widen` (`Proof/Quantum/Interface/Analysis.lean`) carries an ancilla in `|+⟩` and
conjugates each coherent call by the exchange of the high answer bits with the ancilla on
Keccak-256 ports.

* **Budget** (`Program.Within.widen`). Widening adds local instruments only, so a widened program
  makes the same hash calls and signing requests as the original.
* **Widening on a fixed table** (`Program.evalAt_widen`). Conjugated by the exchange, the high bits
  of a full Keccak-256 answer are XORed into the ancilla, and `|+⟩` is invariant under every XOR,
  so the widened program on the full answers evaluates as the program on the zero-extended answers.
* **Lazy sampling** (`experiment_eq_fixedExperiment`). Every input of the game lies in the analysis
  domain, so the lazy cache is a uniform table sampled first. A cached Keccak-256 answer fixes only
  the low bits of its cell; the high bits stay uniform (`Eager.mean_resample`).
* **H0** (`advantage_widen`). Together: the advantage is the widened adversary's advantage in the
  wide game.

Lazy sampling needs every honest input within 688 bytes, which holds at the shape `KeyShape` of the
two keys.
-/

@[expose] public section

open OracleComp OracleSpec Quantum
open scoped ENNReal Kronecker

namespace leanSphincs.QuantumProof

variable [Params]

open QuantumGame

variable {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- Widening keeps the budget of a program: it adds local instruments around each coherent call and
frames the others, and leaves the classical blocks and the coherent calls in place. -/
theorem _root_.leanSphincs.QuantumGame.Program.Within.widen {p : Program B E} {q s : ℕ}
    (h : p.Within q s) : p.widen.Within q s := by
  induction p generalizing q s with
  | finish g => trivial
  | block calls fits next ih =>
    obtain ⟨q', hq', s', hs', hq, hs, hk⟩ := h
    exact ⟨q', hq', s', hs', hq, hs, fun z => ih z (hk z)⟩
  | hash next ih => exact fun _ => ⟨h.1, fun _ => ih h.2⟩
  | act op next ih => exact fun i => ih i (h i)

/-! ## Fixed tables -/

variable (B) in
/-- Uniform coins, and Keccak-256 and SHAKE256 answered from the table `T` of full-width answers on
the analysis domain (`tableImpl`): Keccak-256 reads the low 256 bits. -/
noncomputable def fixedImpl (T : AnalysisDom B → ShakeOutput) : QueryImpl HashWorld ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp +
    (⟨fun t => pure (tableImpl T t)⟩ : QueryImpl HashesSpec ProbComp)

/-- Continue a classical phase on the table `T`, averaging over its coins. -/
noncomputable def observeAt (T : AnalysisDom B → ShakeOutput) {α : Type}
    (p : OracleComp HashWorld α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z, Pr{let y ← simulateQ (fixedImpl B T) p}[y = z] * f z

/-- The verdict of the verification of a forgery on the table `T`. -/
def verifyAt (T : AnalysisDom B → ShakeOutput) (pk : PublicKey) (g : SignedMessage) : Bool :=
  Id.run (simulateQ (⟨fun b => lowAnswer (T (domCell B .keccak b))⟩ : QueryImpl HashSpec Id)
    (Concrete.verify pk g.message g.signature : OracleComp HashSpec Bool))

/-- Evaluate a program on the table `T`, as `QuantumGame.Program.eval` does on the shared cache:
classical blocks and the verification read `T`, and a coherent call XORs the answers `read`. -/
noncomputable def _root_.leanSphincs.QuantumGame.Program.evalAt (T : AnalysisDom B → ShakeOutput)
    (read : Port B → ShakeOutput) (pk : PublicKey) (sk : Seeded.SecretKey)
    (event : SignedMessage → QueryLog SigningSpec → Bool → ℝ≥0∞) :
    Program B E → QueryLog SigningSpec → SubState (Workspace B E) → ℝ≥0∞
  | .finish g, log, ρ => ENNReal.ofReal ρ.matrix.trace.re * event g log (verifyAt T pk g)
  | .block calls _ next, log, ρ =>
    observeAt T (runBlock sk calls) fun z => (next z.1).evalAt T read pk sk event (log ++ z.2) ρ
  | .hash next, log, ρ =>
    next.evalAt T read pk sk event log
      (((SubInstrument.relabel (queryPerm read)).frame E).post ρ ())
  | .act op next, log, ρ => ∑ i, (next i).evalAt T read pk sk event log (op.post ρ i)

/-- The coherent answers of the game on the table `T`: a Keccak-256 port reads the zero-extended
low 256 bits, a SHAKE256 port the full answer. -/
def narrowRead (T : AnalysisDom B → ShakeOutput) (x : Port B) : ShakeOutput :=
  match x.1 with
  | .keccak => pad (lowAnswer (T (windowCell x)))
  | .shake => T (windowCell x)

/-- The coherent answers of the wide game on the table `T`: every port reads the full answer. -/
def wideRead (T : AnalysisDom B → ShakeOutput) (x : Port B) : ShakeOutput :=
  T (windowCell x)

/-- The expected value of `event` when a uniform master seed and a uniform table of full-width
answers on the analysis domain are sampled, the keys are generated from the seed on the table, and
the program runs on the table with the coherent answers `read T`. -/
noncomputable def fixedExperiment
    (read : (AnalysisDom B → ShakeOutput) → Port B → ShakeOutput) (a : Adversary B E)
    (event : SignedMessage → QueryLog SigningSpec → Bool → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ d : MasterSeed × (AnalysisDom B → ShakeOutput),
    (Fintype.card (MasterSeed × (AnalysisDom B → ShakeOutput)) : ℝ≥0∞)⁻¹ *
      (a.main (keygenAt d.2 d.1).1).evalAt d.2 (read d.2) (keygenAt d.2 d.1).1
        (keygenAt d.2 d.1).2 event [] a.initial

/-! ## The widening on a fixed table -/

/-- A substate beside the ancilla in `|+⟩`, in the layout of the widened workspace. -/
noncomputable def widenState (ρ : SubState (Workspace B E)) :
    SubState (Workspace B (E × WideAncilla)) :=
  (SubInstrument.relabel (Equiv.prodAssoc _ _ _)).post (ρ.prod (SubState.plus WideAncilla)) ()

/-- The widened adversary starts in the widened initial state. -/
theorem Adversary.widen_initial (a : Adversary B E) : a.widen.initial = widenState a.initial :=
  rfl

/-- The narrow part of a widened basis state: the query registers and the adversary's memory. -/
def narrowPart (w : Workspace B (E × WideAncilla)) : Workspace B E :=
  (w.1, w.2.1)

omit [Params] in
/-- The entries of a relabelled substate. -/
theorem matrix_post_relabel_apply {A A' : Type*} [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] (e : A ≃ A') (ρ : SubState A) (w w' : A') :
    ((SubInstrument.relabel e).post ρ ()).matrix w w' = ρ.matrix (e.symm w) (e.symm w') := by
  rw [DSubInstrument.matrix_post, SubInstrument.relabel_branch_apply, Matrix.submatrix_apply]

/-- The entries of a widened substate: the entry of the narrow parts, times `1 / |WideAncilla|`. -/
theorem matrix_widenState_apply (ρ : SubState (Workspace B E))
    (w w' : Workspace B (E × WideAncilla)) :
    (widenState ρ).matrix w w' =
      ρ.matrix (narrowPart w) (narrowPart w') * ((Fintype.card WideAncilla : ℝ) : ℂ)⁻¹ := by
  rw [widenState, matrix_post_relabel_apply, SubState.matrix_prod, Matrix.kroneckerMap_apply,
    SubState.matrix_plus, plusState_mul_conjTranspose_apply]
  rfl

/-- A relabelling of the widened workspace whose inverse acts on the narrow part as the inverse
of `π` sends the widened state of `ρ` to the widened state of the relabelling of `ρ` by `π`. -/
theorem post_relabel_widenState {σ : Equiv.Perm (Workspace B (E × WideAncilla))}
    {π : Equiv.Perm (Workspace B E)} (h : ∀ w, narrowPart (σ.symm w) = π.symm (narrowPart w))
    (ρ : SubState (Workspace B E)) :
    (SubInstrument.relabel σ).post (widenState ρ) () =
      widenState ((SubInstrument.relabel π).post ρ ()) := by
  apply SubState.ext
  ext w w'
  rw [matrix_post_relabel_apply, matrix_widenState_apply, matrix_widenState_apply,
    matrix_post_relabel_apply, h, h]

omit [Params] in
/-- Two relabellings in a row are the relabelling along the composite. -/
theorem post_relabel_post_relabel {A A' A'' : Type*} [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] [Fintype A''] [DecidableEq A''] (e : A ≃ A') (f : A' ≃ A'')
    (ρ : SubState A) :
    (SubInstrument.relabel f).post ((SubInstrument.relabel e).post ρ ()) () =
      (SubInstrument.relabel (e.trans f)).post ρ () := by
  apply SubState.ext
  ext w w'
  simp only [matrix_post_relabel_apply, Equiv.symm_trans_apply]

/-- The local instrument `widenSwapOp` is the relabelling along `widenSwap`. -/
theorem post_widenSwapOp (ρ : SubState (Workspace B (E × WideAncilla))) (i : Fin 1) :
    (widenSwapOp B E).post ρ i = (SubInstrument.relabel (widenSwap B E)).post ρ () := by
  apply SubState.ext
  rw [DSubInstrument.matrix_post, DSubInstrument.matrix_post, widenSwapOp,
    SubInstrument.branch_map_apply, Subsingleton.elim i 0]
  exact tsum_eq_single ⟨(), rfl⟩ (fun u hu => (hu (Subsingleton.elim _ _)).elim) |>.trans rfl

omit [Fintype E] [DecidableEq E] in
/-- `widenSwap` exchanges the high bits of a Keccak-256 answer with the ancilla and fixes the
other basis states. -/
theorem widenSwap_apply (w : Workspace B (E × WideAncilla)) :
    widenSwap B E w = if w.1.1.1 = .keccak then
      ((w.1.1, splitAnswer.symm ((splitAnswer w.1.2).1, w.2.2)), (w.2.1, (splitAnswer w.1.2).2))
    else w := by
  obtain ⟨⟨⟨tag, x⟩, y⟩, e, t⟩ := w
  rw [widenSwap, Equiv.permCongr_apply]
  cases tag <;> simp [wideLayout]

omit [Fintype E] [DecidableEq E] in
/-- `widenSwap` is an involution. -/
theorem widenSwap_symm : (widenSwap B E).symm = widenSwap B E := by
  refine Equiv.ext fun w => (widenSwap B E).symm_apply_eq.mpr ?_
  obtain ⟨⟨⟨tag, x⟩, y⟩, e, t⟩ := w
  cases tag
  · simp only [widenSwap_apply, ite_eq_left, Equiv.apply_symm_apply]
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
  · simp [widenSwap_apply]

omit [Fintype E] [DecidableEq E] in
/-- On the narrow part, the conjugation of the wide coherent call by `widenSwap` is the narrow
coherent call: the ancilla in the high bits of a Keccak-256 answer absorbs its high part. -/
theorem narrowPart_widenSwap_symm (T : AnalysisDom B → ShakeOutput)
    (w : Workspace B (E × WideAncilla)) :
    narrowPart (((widenSwap B E).trans (((queryPerm (wideRead T)).prodCongr
        (Equiv.refl (E × WideAncilla))).trans (widenSwap B E))).symm w) =
      ((queryPerm (narrowRead T)).prodCongr (Equiv.refl E)).symm (narrowPart w) := by
  obtain ⟨⟨⟨tag, x⟩, y⟩, e, t⟩ := w
  cases tag
  · simp [narrowPart, widenSwap_symm, widenSwap_apply, queryPerm, wideRead, narrowRead]
    rw [Equiv.symm_apply_eq, splitAnswer_xor, ← splitAnswer_symm_zero, Equiv.apply_symm_apply]
    refine Prod.ext ?_ (BitVec.xor_zero).symm
    change (splitAnswer (_ ^^^ _)).1 = _
    rw [splitAnswer_xor, Equiv.apply_symm_apply]
    rfl
  · simp [narrowPart, widenSwap_symm, widenSwap_apply, queryPerm, wideRead, narrowRead]

/-- The matrix of a widened substate is `ρ ⊗ |+⟩⟨+|` in the widened layout. -/
theorem matrix_widenState (ρ : SubState (Workspace B E)) :
    (widenState ρ).matrix = (ρ.matrix ⊗ₖ (SubState.plus WideAncilla).matrix).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  rw [widenState, DSubInstrument.matrix_post, SubInstrument.relabel_branch_apply,
    SubState.matrix_prod]

/-- Widening keeps the trace: the ancilla's `|+⟩` has trace one. -/
theorem trace_re_widenState (ρ : SubState (Workspace B E)) :
    (widenState ρ).matrix.trace.re = ρ.matrix.trace.re := by
  rw [widenState, DSubInstrument.matrix_post, SubInstrument.trace_relabel_branch_apply,
    SubState.trace_re_prod, SubState.trace_plus, Complex.one_re, mul_one]

/-- A local instrument framed by the ancilla acts on a widened substate as on the narrow one, and
leaves the ancilla in `|+⟩`. -/
theorem post_frameWide_widenState {n : ℕ}
    (op : SubInstrument (Workspace B E) (Workspace B E) (Fin n)) (ρ : SubState (Workspace B E))
    (i : Fin n) : (frameWide op).post (widenState ρ) i = widenState (op.post ρ i) := by
  apply SubState.ext
  rw [DSubInstrument.matrix_post, frameWide, SubInstrument.branch_reindex_apply,
    matrix_widenState, matrix_widenState, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
    Matrix.submatrix_id_id, DSubInstrument.branch_frame_apply, MatrixMap.amplify_kronecker,
    DSubInstrument.matrix_post]

/-- **The widening on a fixed table.** The widened program, from the widened substate and with the
full-width coherent answers, evaluates as the program from the substate with the zero-extended
Keccak-256 answers: the ancilla in `|+⟩` absorbs the high bits of every Keccak-256 answer. -/
theorem _root_.leanSphincs.QuantumGame.Program.evalAt_widen (T : AnalysisDom B → ShakeOutput)
    (pk : PublicKey) (sk : Seeded.SecretKey)
    (event : SignedMessage → QueryLog SigningSpec → Bool → ℝ≥0∞) (p : Program B E)
    (log : QueryLog SigningSpec) (ρ : SubState (Workspace B E)) :
    p.widen.evalAt T (wideRead T) pk sk event log (widenState ρ) =
      p.evalAt T (narrowRead T) pk sk event log ρ := by
  induction p generalizing log ρ with
  | finish g => rw [Program.widen, Program.evalAt, Program.evalAt, trace_re_widenState]
  | block calls fits next ih =>
    rw [Program.widen, Program.evalAt, Program.evalAt]
    simp only [ih]
  | hash next ih =>
    simp only [Program.widen, Program.evalAt, Fintype.sum_unique]
    rw [← ih]
    congr 1
    rw [post_widenSwapOp, post_widenSwapOp, SubInstrument.frame_relabel,
      SubInstrument.frame_relabel, post_relabel_post_relabel, post_relabel_post_relabel]
    exact post_relabel_widenState (narrowPart_widenSwap_symm T) ρ
  | act op next ih =>
    rw [Program.widen, Program.evalAt, Program.evalAt]
    simp only [post_frameWide_widenState, ih]

/-- The wide game `G0w`: Keccak-256 and SHAKE256 read one uniform table of full-width answers;
classical Keccak-256 calls read the low 256 bits, and a coherent call XORs the full answer on
either port. -/
noncomputable def wideAdvantage (a : Adversary B E) : ℝ≥0∞ :=
  fixedExperiment wideRead a wins

/-- The widened adversary on the wide fixed-table game evaluates as the adversary on the narrow
fixed-table game, for every event. -/
theorem fixedExperiment_widen (a : Adversary B E)
    (event : SignedMessage → QueryLog SigningSpec → Bool → ℝ≥0∞) :
    fixedExperiment wideRead a.widen event = fixedExperiment narrowRead a event := by
  unfold fixedExperiment
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Adversary.widen_initial]
  exact congrArg _ (Program.evalAt_widen _ _ _ _ _ _ _)

/-! ## Lazy sampling: averages -/

namespace Eager

noncomputable section

variable {α β : Type}

section

omit [Params]

/-- The uniform average of `g` over a finite type. -/
def mean [Fintype α] (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ x, (Fintype.card α : ℝ≥0∞)⁻¹ * g x

/-- The expected value of `g` at the output of the probabilistic computation `p`. -/
def value (p : ProbComp α) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, Pr{let y ← p}[y = x] * g x

/-- The expected value at the output of a bind is the iterated expected value. -/
theorem value_bind (p : ProbComp α) (f : α → ProbComp β) (g : β → ℝ≥0∞) :
    value (p >>= f) g = value p (fun x => value (f x) g) := by
  unfold value
  simp_rw [prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  rw [tsum_comm]

/-- The expected value at a returned value is the value of `g` there. -/
theorem value_pure (a : α) (g : α → ℝ≥0∞) : value (pure a) g = g a := by
  classical
  simp [value]

/-- The expected value at a uniform sample is the uniform average. -/
theorem value_sample [Fintype α] [SampleableType α] (g : α → ℝ≥0∞) :
    value ($ᵗ α) g = mean g := by
  simp only [value, SampleableType.prEvent_uniformSample_eq_singleton, mean, tsum_fintype]

/-- Two uniform averages commute. -/
theorem mean_comm [Fintype α] [Fintype β] (g : α → β → ℝ≥0∞) :
    mean (fun x => mean (g x)) = mean (fun y => mean (fun x => g x y)) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- An expected value commutes with a uniform average. -/
theorem value_comm [Fintype β] (p : ProbComp α) (g : α → β → ℝ≥0∞) :
    value p (fun x => mean (g x)) = mean (fun y => value p (fun x => g x y)) := by
  unfold mean value
  simp_rw [← tsum_fintype (β := β) (L := SummationFilter.unconditional _),
    ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

/-- The uniform average over a product is the iterated average. -/
theorem mean_prod [Fintype α] [Fintype β] (f : α × β → ℝ≥0∞) :
    mean f = mean (fun a => mean (fun b => f (a, b))) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, Finset.mul_sum]
  have a : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have b : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [ENNReal.mul_inv (Or.inr b) (Or.inl a), mul_assoc]

/-- The uniform average of a constant over a nonempty type is the constant. -/
theorem mean_const [Fintype α] [Nonempty α] (v : ℝ≥0∞) : mean (fun _ : α => v) = v := by
  rw [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]

variable {I Y R : Type} [DecidableEq I]

/-- Exchange the exposed coordinate `(e (t i)).1` of the cell `i` of a table `t` with an independent
sample, keeping the complementary coordinate `(e (t i)).2` in place. It is an involution. -/
def swap (i : I) (e : Y ≃ α × R) : Equiv.Perm (α × (I → Y)) :=
  Function.Involutive.toPerm
    (fun x => ((e (x.2 i)).1, Function.update x.2 i (e.symm (x.1, (e (x.2 i)).2))))
    fun x => by simp

/-- Resampling the exposed coordinate of one cell of a uniform table keeps the table uniform. -/
theorem mean_resample [Fintype I] [Fintype Y] [Fintype α] [Nonempty α] (i : I) (e : Y ≃ α × R)
    (g : (I → Y) → ℝ≥0∞) :
    mean (fun u => mean fun t : I → Y =>
      g (Function.update t i (e.symm (u, (e (t i)).2)))) = mean g := by
  let f := fun z : α × (I → Y) => g z.2
  have h : mean (fun z => f (swap i e z)) = mean f :=
    Equiv.sum_comp (swap i e) (fun z => (Fintype.card (α × (I → Y)) : ℝ≥0∞)⁻¹ * f z)
  rw [mean_prod, mean_prod f, show (fun a => mean (fun b => f (a, b))) =
    (fun _ : α => mean g) from rfl, mean_const] at h
  exact h

end

/-! ## Lazy sampling: completing a cache on the analysis domain -/

/-- Tables of full-width answers on the analysis domain. -/
abbrev Table (B : ℕ) := AnalysisDom B → ShakeOutput

/-- The hash input of a cell of the analysis domain. -/
def input (x : AnalysisDom B) : HashesSpec.Domain :=
  match x.1 with
  | .keccak => .inl x.2.bytes
  | .shake => .inr x.2.bytes

/-- The cell of the analysis domain of a hash input. -/
def site (B : ℕ) : HashesSpec.Domain → AnalysisDom B
  | .inl b => domCell B .keccak b
  | .inr b => domCell B .shake b

/-- A hash input fits the analysis domain: it has at most `max B 688` bytes. -/
def fits (B : ℕ) : HashesSpec.Domain → Prop
  | .inl b | .inr b => b.length ≤ max B 688

/-- Every cell of the analysis domain is the cell of its input. -/
theorem site_input (x : AnalysisDom B) : site B (input x) = x := by
  obtain ⟨t, a⟩ := x
  have l : a.bytes.length ≤ max B 688 :=
    (Address.bytes_length a).trans_le (Nat.le_of_lt_succ a.1.isLt)
  cases t <;> simp only [input, site, domCell_of_le _ l] <;>
    exact Prod.ext rfl (Address.bytes_injective (addressOf_bytes _ l))

/-- A fitting hash input is the input of its cell. -/
theorem input_site (i : HashesSpec.Domain) (hi : fits B i) : input (site B i) = i := by
  cases i <;> simp only [fits] at hi <;> simp only [input, site, domCell_of_le _ hi,
    addressOf_bytes]

/-- The part of a full-width answer that the random oracle's answer leaves undetermined: the high
bits of a Keccak-256 answer, nothing of a SHAKE256 answer. -/
def rest : HashesSpec.Domain → Type
  | .inl _ => WideAncilla
  | .inr _ => Unit

/-- A full-width answer split into the random oracle's answer at `i` and the undetermined rest. -/
def split : (i : HashesSpec.Domain) → ShakeOutput ≃ HashesSpec.Range i × rest i
  | .inl _ => splitAnswer
  | .inr _ => (Equiv.prodUnique _ Unit).symm

/-- Overlay the cached answer at `i`, if any, on the full-width answer `y`, keeping the rest of `y`.
-/
def fill (c : Cache) (i : HashesSpec.Domain) (y : ShakeOutput) : ShakeOutput :=
  match c i with
  | none => y
  | some u => (split i).symm (u, (split i y).2)

/-- Overlay the cached answers on a table: a cached Keccak-256 answer sets only the low bits of its
cell. -/
def complete (c : Cache) (t : Table B) : Table B :=
  fun x => fill c (input x) (t x)

/-- The honest oracles on a table read the random oracle's part of the input's cell. -/
theorem tableImpl_eq_split (i : HashesSpec.Domain) (t : Table B) :
    tableImpl t i = (split i (t (site B i))).1 := by
  cases i <;> rfl

/-- On a completed table, a cached fitting input answers its cached value. -/
theorem tableImpl_complete_of_eq_some (c : Cache) (i : HashesSpec.Domain) (hi : fits B i)
    (u : HashesSpec.Range i) (h : c i = some u) (t : Table B) :
    tableImpl (complete c t) i = u := by
  rw [tableImpl_eq_split, complete, input_site i hi, fill, h]
  simp

/-- Caching the answer `u` at a fresh fitting input completes the table as writing `u` into the
random oracle's part of the input's cell. -/
theorem complete_cacheQuery (c : Cache) (i : HashesSpec.Domain) (hi : fits B i)
    (h : c i = none) (u : HashesSpec.Range i) (t : Table B) :
    complete (c.cacheQuery i u) t = complete c
      (Function.update t (site B i) ((split i).symm (u, (split i (t (site B i))).2))) := by
  funext x
  by_cases hx : x = site B i
  · subst x
    rw [complete, complete, Function.update_self, input_site i hi, fill, fill,
      QueryCache.cacheQuery_self, h]
  have ne : input x ≠ i := fun e => hx ((site_input x).symm.trans (congrArg (site B) e))
  simp only [complete, Function.update_of_ne hx, fill, QueryCache.cacheQuery_of_ne _ _ ne]

/-- The empty cache completes a table to itself. -/
theorem complete_empty (t : Table B) : complete ∅ t = t := by
  funext x
  rfl

/-- **One lazy query.** Querying the lazy random oracle at a fitting input and then completing a
uniform table by the new cache is completing a uniform table by the old cache and reading the input
on it. -/
theorem value_randomOracle_run (c : Cache) (i : HashesSpec.Domain) (hi : fits B i)
    (k : HashesSpec.Range i → Table B → ℝ≥0∞) :
    value ((randomOracle i).run c) (fun z => mean fun t : Table B => k z.1 (complete z.2 t)) =
      mean (fun t : Table B => k (tableImpl (complete c t) i) (complete c t)) := by
  cases h : c i with
  | some u =>
    rw [QueryImpl.withCaching_run_some _ h, value_pure]
    simp only [tableImpl_complete_of_eq_some c i hi u h]
  | none =>
    rw [QueryImpl.withCaching_run_none _ h, map_eq_bind_pure_comp, value_bind]
    simp only [Function.comp_apply, value_pure]
    let _ : Fintype (HashesSpec.Range i) := Fintype.ofFinite _
    rw [show uniformSampleImpl (spec := HashesSpec) i = ($ᵗ (HashesSpec.Range i)) by rfl,
      value_sample, ← mean_resample (site B i) (split i)
        (fun t => k (tableImpl (complete c t) i) (complete c t))]
    refine congrArg mean (funext fun u => congrArg mean (funext fun t => ?_))
    rw [← complete_cacheQuery c i hi h,
      tableImpl_complete_of_eq_some _ i hi u (QueryCache.cacheQuery_self _ _ _)]

/-- The queries of the shared world that fit the analysis domain: every coin, and every hash input
of at most `max B 688` bytes. -/
def allowed (B : ℕ) : HashWorld.Domain → Prop
  | .inl _ => True
  | .inr i => fits B i

/-- **Lazy sampling of a classical phase.** A classical phase whose queries fit the analysis domain,
run on the lazy oracle from the cache `c` and continued on a uniform completion of the final cache,
is the phase run on a uniform completion of `c`. The continuation may read the whole completed
table, so that a classical phase can feed a later coherent call on the same oracle. -/
theorem observe_eq_mean_observeAt (p : OracleComp HashWorld α)
    (ok : AllQueriesSatisfy p (allowed B)) (c : Cache) (k : α → Table B → ℝ≥0∞) :
    observe c p (fun a d => mean fun t : Table B => k a (complete d t)) =
      mean (fun t : Table B => observeAt (complete c t) p (fun a => k a (complete c t))) := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a =>
    change value _ _ = mean (fun t : Table B =>
      value (simulateQ (fixedImpl B (complete c t)) (pure a)) (fun y => k y (complete c t)))
    simp only [simulateQ_pure, StateT.run_pure, value_pure]
  | query_bind i next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at ok
    change value ((simulateQ impl _).run c) _ = mean (fun t : Table B =>
      value (simulateQ (fixedImpl B (complete c t)) _) (fun y => k y (complete c t)))
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, value_bind]
    have h (y : HashWorld.Range i) (d : Cache) :
        value ((simulateQ impl (next y)).run d)
          (fun z => mean fun t : Table B => k z.1 (complete z.2 t)) =
        mean (fun t : Table B => value (simulateQ (fixedImpl B (complete d t)) (next y))
          (fun a => k a (complete d t))) := ih y (ok.2 y) d
    simp_rw [h]
    cases i with
    | inl n =>
      change value ((fun x => (x, c)) <$> ((QueryImpl.ofLift unifSpec ProbComp) n)) _ = _
      rw [map_eq_bind_pure_comp, value_bind]
      simp only [Function.comp_apply, value_pure, fixedImpl, QueryImpl.add_apply_inl]
      exact value_comm _ _
    | inr i =>
      simp only [fixedImpl, QueryImpl.add_apply_inr, value_pure]
      exact value_randomOracle_run c i ok.1 (fun y t =>
        value (simulateQ (fixedImpl B t) (next y)) (fun a => k a t))

/-! ## Lazy sampling: the honest algorithms in the shared world -/

/-- A computation of the honest oracles whose inputs fit lifts to an allowed computation. -/
theorem allQueriesSatisfy_liftM_hashes {p : OracleComp HashesSpec α}
    (hp : AllQueriesSatisfy p (fits B)) :
    AllQueriesSatisfy (liftM p : OracleComp HashWorld α) (allowed B) := by
  induction p using OracleComp.inductionOn with
  | pure x => rw [liftM_pure]; exact allQueriesSatisfy_pure _ _
  | query_bind i k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hp
    rw [liftM_bind]
    exact allQueriesSatisfy_bind
      ((allQueriesSatisfy_query_iff (spec := HashWorld) (.inr i) _).mpr hp.1)
      fun y => ih y (hp.2 y)

/-- On a fixed table, a lifted computation of the honest oracles returns its run on the table. -/
theorem simulateQ_fixedImpl_liftM_hashes (p : OracleComp HashesSpec α) (t : Table B) :
    simulateQ (fixedImpl B t) (liftM p : OracleComp HashWorld α) =
      pure (Id.run (simulateQ (tableImpl t) p)) := by
  induction p using OracleComp.inductionOn with
  | pure x => rw [liftM_pure, simulateQ_pure, simulateQ_pure]; rfl
  | query_bind i k ih =>
    rw [liftM_bind, simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
    have h : simulateQ (fixedImpl B t)
        (liftM (liftM (HashesSpec.query i) : OracleComp HashesSpec _) : OracleComp HashWorld _) =
        pure (Id.run (tableImpl t i)) := by
      change simulateQ (fixedImpl B t) (liftM (HashWorld.query (.inr i))) = _
      rw [simulateQ_spec_query]
      rfl
    rw [h, pure_bind]
    exact ih _

/-- A lifted coin computation is allowed. -/
theorem allQueriesSatisfy_liftM_coins (p : ProbComp α) (B : ℕ) :
    AllQueriesSatisfy (liftM p : OracleComp HashWorld α) (allowed B) := by
  induction p using OracleComp.inductionOn with
  | pure x => rw [liftM_pure]; exact allQueriesSatisfy_pure _ _
  | query_bind i k ih =>
    rw [liftM_bind]
    exact allQueriesSatisfy_bind
      ((allQueriesSatisfy_query_iff (spec := HashWorld) (.inl i) _).mpr trivial) ih

/-- On a fixed table, a lifted coin computation is itself. -/
theorem simulateQ_fixedImpl_liftM_coins (p : ProbComp α) (t : Table B) :
    simulateQ (fixedImpl B t) (liftM p : OracleComp HashWorld α) = p := by
  induction p using OracleComp.inductionOn with
  | pure x => rw [liftM_pure, simulateQ_pure]
  | query_bind i k ih =>
    rw [liftM_bind, simulateQ_bind]
    have h : simulateQ (fixedImpl B t)
        (liftM (liftM (unifSpec.query i) : ProbComp _) : OracleComp HashWorld _) =
        liftM (unifSpec.query i) := by
      change simulateQ (fixedImpl B t) (liftM (HashWorld.query (.inl i))) = _
      rw [simulateQ_spec_query]
      rfl
    rw [h]
    exact congrArg _ (funext ih)

/-- A Keccak-256 computation whose inputs fit lifts to an allowed computation, which on a fixed
table returns its run on the low bits of the table. -/
theorem simulateQ_fixedImpl_liftM_hashSpec (p : OracleComp HashSpec α) (t : Table B)
    (hp : AllQueriesSatisfy p (fun x => x.length ≤ max B 688)) :
    AllQueriesSatisfy (liftM p : OracleComp HashWorld α) (allowed B) ∧
    simulateQ (fixedImpl B t) (liftM p : OracleComp HashWorld α) =
      pure (Id.run (simulateQ (⟨fun b => lowAnswer (t (domCell B .keccak b))⟩ :
        QueryImpl HashSpec Id) p)) := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    rw [liftM_pure, simulateQ_pure, simulateQ_pure]
    exact ⟨allQueriesSatisfy_pure _ _, rfl⟩
  | query_bind i k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hp
    rw [liftM_bind]
    refine ⟨allQueriesSatisfy_bind
      ((allQueriesSatisfy_query_iff (spec := HashWorld) (.inr (.inl i)) _).mpr hp.1)
      fun y => (ih y (hp.2 y)).1, ?_⟩
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
    have h : simulateQ (fixedImpl B t)
        (liftM (liftM (HashSpec.query i) : OracleComp HashSpec _) : OracleComp HashWorld _) =
        pure (lowAnswer (t (domCell B .keccak i))) := by
      change simulateQ (fixedImpl B t) (liftM (HashWorld.query (.inr (.inl i)))) = _
      rw [simulateQ_spec_query]
      rfl
    rw [h, pure_bind]
    exact (ih _ (hp.2 _)).2

/-- The classical read of a window port is allowed, and on a fixed table it returns the narrow
coherent answer of the port. -/
theorem simulateQ_fixedImpl_readPort (x : Port B) (t : Table B) :
    AllQueriesSatisfy (readPort x) (allowed B) ∧
    simulateQ (fixedImpl B t) (readPort x) = pure (narrowRead t x) := by
  rcases x with ⟨tag, a⟩
  have h : a.bytes.length ≤ max B 688 := ((Address.bytes_length a).trans_le
    (Nat.le_of_lt_succ a.1.isLt)).trans (le_max_left _ _)
  cases tag with
  | keccak =>
    rw [readPort, map_eq_bind_pure_comp]
    refine ⟨allQueriesSatisfy_bind
      ((allQueriesSatisfy_query_iff (spec := HashWorld) (.inr (.inl a.bytes)) _).mpr h)
      fun _ => allQueriesSatisfy_pure _ _, ?_⟩
    rw [simulateQ_bind, simulateQ_spec_query]
    change (pure (lowAnswer (t (domCell B .keccak a.bytes))) >>= _) = _
    rw [pure_bind, Function.comp_apply, simulateQ_pure, narrowRead, windowCell_eq_domCell]
  | shake =>
    rw [readPort]
    refine ⟨(allQueriesSatisfy_query_iff _ _).mpr h, ?_⟩
    rw [simulateQ_spec_query, narrowRead, windowCell_eq_domCell]
    rfl

/-- A sequence of allowed computations, each returning a fixed value on a fixed table, is allowed
and returns the sequence of values. -/
theorem simulateQ_fixedImpl_mOfFn {n : ℕ} (p : Fin n → OracleComp HashWorld α) (t : Table B)
    (f : Fin n → α)
    (h : ∀ i, AllQueriesSatisfy (p i) (allowed B) ∧ simulateQ (fixedImpl B t) (p i) = pure (f i)) :
    AllQueriesSatisfy (Fin.mOfFn n p) (allowed B) ∧
      simulateQ (fixedImpl B t) (Fin.mOfFn n p) = pure f := by
  induction n with
  | zero =>
    rw [Fin.mOfFn_zero, simulateQ_pure]
    exact ⟨allQueriesSatisfy_pure _ _, congrArg pure (Subsingleton.elim _ _)⟩
  | succ n ih =>
    have e := ih (fun j => p j.succ) (fun j => f j.succ) (fun j => h j.succ)
    rw [Fin.mOfFn_succ]
    refine ⟨allQueriesSatisfy_bind (h 0).1 (fun _ => allQueriesSatisfy_bind e.1
      fun _ => allQueriesSatisfy_pure _ _), ?_⟩
    rw [simulateQ_bind, (h 0).2, pure_bind, simulateQ_bind, e.2, pure_bind, simulateQ_pure]
    refine congrArg pure (funext fun j => ?_)
    cases j using Fin.cases <;> simp

/-- The classical read of the whole window is allowed, and on a fixed table it returns the narrow
coherent answers. -/
theorem simulateQ_fixedImpl_readWindow (t : Table B) :
    AllQueriesSatisfy (readWindow B) (allowed B) ∧
    simulateQ (fixedImpl B t) (readWindow B) = pure (narrowRead t) := by
  classical
  let e := Fintype.equivFin (Port B)
  have h := simulateQ_fixedImpl_mOfFn (fun j => readPort (e.symm j)) t
    (fun j => narrowRead t (e.symm j)) (fun j => simulateQ_fixedImpl_readPort _ t)
  unfold readWindow
  rw [map_eq_bind_pure_comp]
  refine ⟨allQueriesSatisfy_bind h.1 fun _ => allQueriesSatisfy_pure _ _, ?_⟩
  rw [simulateQ_bind, h.2, pure_bind, Function.comp_apply, simulateQ_pure]
  simp [e]

/-! ## Lazy sampling: signing blocks and input lengths -/

/-- A block's coin or hash call is a call of the shared world. -/
theorem runBlock_query_inl_bind (sk : Seeded.SecretKey) (i : HashWorld.Domain)
    (k : HashWorld.Range i → OracleComp (HashWorld + SigningSpec) α) :
    runBlock sk (liftM ((HashWorld + SigningSpec).query (.inl i)) >>= k) =
      (liftM (HashWorld.query i) >>= fun y => runBlock sk (k y)) := by
  unfold runBlock
  rw [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inl, WriterT.run_bind']
  change ((liftM (liftM (HashWorld.query i) : OracleComp HashWorld _) :
    WriterT (QueryLog SigningSpec) (OracleComp HashWorld) _).run >>= _) = _
  simp only [WriterT.run_monadLift']
  exact congrArg _ (funext fun _ => id_map _)

/-- A block's signing request runs the signer and logs the request before the rest of the block. -/
theorem runBlock_query_inr_bind (sk : Seeded.SecretKey) (m : Message)
    (k : Option Signature → OracleComp (HashWorld + SigningSpec) α) :
    runBlock sk (liftM ((HashWorld + SigningSpec).query (.inr m)) >>= k) =
      (liftM (Seeded.sign sk m : OracleComp HashesSpec (Option Signature)) >>= fun y =>
        (fun z => (z.1, ⟨m, y⟩ :: z.2)) <$> runBlock sk (k y)) := by
  unfold runBlock Game.signingOracle
  rw [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inr,
    QueryImpl.withLogging_apply]
  simp only [WriterT.run_bind', WriterT.run_monadLift', WriterT.run_tell,
    bind_map_left, pure_bind, bind_assoc, Functor.map_map]
  rfl

/-- At the shape of the two keys, every verifier input length is at most 688. -/
theorem le_of_mem_verifyInputLengths (shape : KeyShape) (b : HashInput)
    (h : b.length ∈ verifyInputLengths) : b.length ≤ max B 688 := by
  rw [verifyInputLengths_eq shape.forsTrees_eq] at h
  simp at h
  omega

/-- At the shape of the two keys, every input of signing fits the analysis domain. -/
theorem sign_fits (shape : KeyShape) (sk : Seeded.SecretKey) (m : Message) :
    AllQueriesSatisfy (Seeded.sign sk m : OracleComp HashesSpec (Option Signature)) (fits B) := by
  apply (sign_queries sk m).mono
  rintro (b | b) hb
  · rcases hb with h | h
    · exact le_of_mem_verifyInputLengths shape b h
    exact h.1.trans_le (by omega : 128 ≤ max B 688)
  exact hb.1.trans_le (by omega : 72 ≤ max B 688)

/-- Sampling a seed and running a fitting computation of the honest oracles on it is allowed. -/
theorem allQueriesSatisfy_seeded (B : ℕ) (p : ProbComp MasterSeed)
    (k : MasterSeed → OracleComp HashesSpec α) (h : ∀ i, AllQueriesSatisfy (k i) (fits B)) :
    AllQueriesSatisfy (do
      let i ← liftM p
      liftM (k i) : OracleComp HashWorld α) (allowed B) :=
  allQueriesSatisfy_bind (allQueriesSatisfy_liftM_coins p B)
    fun i => allQueriesSatisfy_liftM_hashes (h i)

/-- At the shape of the two keys, key generation is allowed. -/
theorem keygen_allowed (shape : KeyShape) : AllQueriesSatisfy keygen (allowed B) := by
  have ok (seed : MasterSeed) : AllQueriesSatisfy
      (Seeded.keygenFromSeed seed : OracleComp HashesSpec (PublicKey × Seeded.SecretKey))
      (fits B) := by
    apply (keygenFromSeed_queries seed).mono
    rintro (b | b) hb
    · exact le_of_mem_verifyInputLengths shape b (tweakLengths_subset_verifyInputLengths hb)
    exact hb.1.trans_le (by omega : 72 ≤ max B 688)
  exact allQueriesSatisfy_seeded B sampleMasterSeed _ ok

/-- At the shape of the two keys, a classical block that fits the window runs, with its signer, to
an allowed computation. -/
theorem runBlock_allowed (shape : KeyShape) (sk : Seeded.SecretKey)
    (p : OracleComp (HashWorld + SigningSpec) α) (hp : Fits B p) :
    AllQueriesSatisfy (runBlock sk p) (allowed B) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    unfold runBlock
    rw [simulateQ_pure, WriterT.run_pure']
    exact allQueriesSatisfy_pure _ _
  | query_bind i k ih =>
    unfold Fits at hp
    rw [allQueriesSatisfy_query_bind_iff] at hp
    cases i with
    | inl i =>
      rw [runBlock_query_inl_bind]
      refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr ?_)
        (fun y => ih y (hp.2 y))
      rcases i with n | (b | b)
      · trivial
      · exact hp.1.trans (le_max_left _ _)
      exact hp.1.trans (le_max_left _ _)
    | inr m =>
      rw [runBlock_query_inr_bind]
      refine allQueriesSatisfy_bind (allQueriesSatisfy_liftM_hashes (sign_fits shape sk m))
        fun y => ?_
      rw [map_eq_bind_pure_comp]
      exact allQueriesSatisfy_bind (ih y (hp.2 y)) (fun _ => allQueriesSatisfy_pure _ _)

/-- A classical phase that returns `a` on the table `t` continues with `f a`. -/
theorem observeAt_eq_of_simulateQ_eq_pure (t : Table B) (p : OracleComp HashWorld α)
    (f : α → ℝ≥0∞) (a : α) (read : simulateQ (fixedImpl B t) p = pure a) :
    observeAt t p f = f a := by
  change value _ _ = _
  rw [read, value_pure]

/-! ## Lazy sampling: programs and key generation -/

/-- **Lazy sampling of a program.** At the shape of the two keys, a program evaluated on the lazy
oracle from the cache `c` is its evaluation on a uniform completion of `c`, the coherent calls
reading the narrow answers of the completed table. -/
theorem eval_eq_mean_evalAt (shape : KeyShape) (pk : PublicKey) (sk : Seeded.SecretKey)
    (event : SignedMessage → QueryLog SigningSpec → Bool → ℝ≥0∞)
    (p : Program B E) (c : Cache) (log : QueryLog SigningSpec) (ρ : SubState (Workspace B E)) :
    p.eval pk sk event c log ρ = mean fun t : Table B =>
      p.evalAt (complete c t) (narrowRead (complete c t)) pk sk event log ρ := by
  induction p generalizing c log ρ with
  | finish g =>
    rw [Program.eval]
    let v := (Concrete.verify pk g.message g.signature : OracleComp HashSpec Bool)
    have check (t : Table B) := simulateQ_fixedImpl_liftM_hashSpec v t
      ((verify_input_lengths pk g.message g.signature).mono (le_of_mem_verifyInputLengths shape))
    have h := observe_eq_mean_observeAt _ (check (fun _ => 0)).1 c
      (fun b _ => ENNReal.ofReal ρ.matrix.trace.re * event g log b)
    simp only [mean_const] at h
    refine h.trans (congrArg mean (funext fun t => ?_))
    rw [Program.evalAt]
    exact observeAt_eq_of_simulateQ_eq_pure _ _ _ _ (check (complete c t)).2
  | block calls fit next ih =>
    rw [Program.eval]
    simp_rw [ih]
    exact observe_eq_mean_observeAt _ (runBlock_allowed shape sk calls fit) c
      (fun z t => (next z.1).evalAt t (narrowRead t) pk sk event (log ++ z.2) ρ)
      |>.trans (congrArg mean (funext fun t => (Program.evalAt.eq_2 ..).symm))
  | hash next ih =>
    rw [Program.eval]
    simp_rw [ih]
    refine (observe_eq_mean_observeAt _ (simulateQ_fixedImpl_readWindow (B := B) (fun _ => 0)).1 c
      (fun r t => next.evalAt t (narrowRead t) pk sk event log
        (((SubInstrument.relabel (queryPerm r)).frame E).post ρ ()))).trans ?_
    apply congrArg mean
    funext t
    rw [Program.evalAt]
    exact observeAt_eq_of_simulateQ_eq_pure _ _ _ _ (simulateQ_fixedImpl_readWindow _).2
  | act op next ih =>
    rw [Program.eval]
    simp_rw [ih, Program.evalAt, mean, Finset.mul_sum]
    rw [Finset.sum_comm]

/-- On a fixed table, sampling a seed and generating keys from it averages over the keys of the
seed on the table. -/
theorem observeAt_seeded (p : ProbComp MasterSeed) (t : Table B)
    (k : PublicKey × Seeded.SecretKey → ℝ≥0∞) :
    observeAt t (do
      let i ← liftM p
      liftM (Seeded.keygenFromSeed i : OracleComp HashesSpec (PublicKey × Seeded.SecretKey))) k =
      value p (fun i => k (keygenAt t i)) := by
  change value _ _ = _
  rw [simulateQ_bind, simulateQ_fixedImpl_liftM_coins, value_bind]
  apply congrArg (value p)
  funext i
  rw [simulateQ_fixedImpl_liftM_hashes, value_pure]
  rfl

/-- On a fixed table, key generation averages over the keys of a uniform seed on the table. -/
theorem observeAt_keygen (t : Table B) (k : PublicKey × Seeded.SecretKey → ℝ≥0∞) :
    observeAt t keygen k = mean (fun i => k (keygenAt t i)) := by
  rw [keygen, observeAt_seeded]
  let _ := SampleableType.ofFintype MasterSeed
  exact value_sample _

/-- **Lazy sampling of key generation.** An allowed key generation that, on every fixed table,
averages over the keys of a uniform seed, continued on a uniform completion of its final cache,
is the average over a uniform seed and a uniform table. -/
theorem observe_eq_mean_keygenAt (p : OracleComp HashWorld (PublicKey × Seeded.SecretKey))
    (hp : AllQueriesSatisfy p (allowed B))
    (he : ∀ (t : Table B) k, observeAt t p k = mean (fun i => k (keygenAt t i)))
    (k : PublicKey × Seeded.SecretKey → Table B → ℝ≥0∞) :
    observe ∅ p (fun z d => mean fun t => k z (complete d t)) =
      mean (fun d : MasterSeed × Table B => k (keygenAt d.2 d.1) d.2) := by
  rw [observe_eq_mean_observeAt p hp ∅ k]
  simp only [complete_empty, he]
  exact (mean_comm (fun (t : Table B) (i : MasterSeed) => k (keygenAt t i) t)).trans
    (mean_prod (fun d : MasterSeed × Table B => k (keygenAt d.2 d.1) d.2)).symm

end

end Eager

/-! ## H0 -/

open Eager in
/-- **Lazy sampling.** At the shape of the two keys, the expected value of every event in the game,
where Keccak-256 and SHAKE256 are sampled lazily in one cache, is its expected value when a uniform
master seed and a uniform table of full-width answers on the analysis domain are sampled first,
Keccak-256 reading the low 256 bits. Every input of the game lies in the analysis domain: the
adversary's classical calls fit its window, and the inputs of key generation, signing and
verification have at most 688 bytes. -/
theorem experiment_eq_fixedExperiment (shape : KeyShape) (a : Adversary B E)
    (event : SignedMessage → QueryLog SigningSpec → Bool → ℝ≥0∞) :
    experiment a event = fixedExperiment narrowRead a event := by
  unfold QuantumGame.experiment
  simp_rw [eval_eq_mean_evalAt shape]
  exact observe_eq_mean_keygenAt (B := B) keygen (keygen_allowed shape) observeAt_keygen
    fun z t => (a.main z.1).evalAt t (narrowRead t) z.1 z.2 event [] a.initial

/-- **H0: the wide game is exact.** At the shape of the two keys, the advantage of `a` is the
advantage of the widened adversary in the wide game, where Keccak-256 and SHAKE256 answer from one
uniform table of full-width answers. -/
theorem advantage_widen (shape : KeyShape) (a : Adversary B E) :
    advantage a = wideAdvantage a.widen :=
  (experiment_eq_fixedExperiment shape a wins).trans (fixedExperiment_widen a wins).symm

end leanSphincs.QuantumProof
