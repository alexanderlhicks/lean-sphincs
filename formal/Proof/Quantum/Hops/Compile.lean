/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Generic.SampledTable
public import Proof.Quantum.Hops.HistoryMass
public import Proof.Quantum.Hops.Wide
public import Proof.Quantum.SchemeFacts
public import VCVio.Quantum.Comp.TotalQueryBound

/-!
# H1: the compiled game

The compiled game `compile a pk` (`Proof/Quantum/Interface/Analysis.lean`) runs the widened
adversary's program as a program of instruments on the ports `direct`, `sign m` and `ver`: a
classical block becomes coins, basis calls on `direct` and signing requests, the request past
`signatureLimit` ends with `lost`, every local instrument and the initial preparation are completed
by a `lost` outcome, and the final verification becomes basis calls on `ver`.

* **Rank budget** (`compile_ranked_le`). Charging each ranked port (`direct`, `ver`) one and the
  signing port zero, every path of `compile a pk` spends at most `q + 812` when every program of `a`
  makes at most `q` direct hash calls: a classical block spends one per hash call, a coherent call
  one, and the final verification at most 812 (`verify_isQueryBound`, at the shape `KeyShape` of
  the two keys). The widening adds no call (`Program.Within.widen`).
* **Losslessness** (`compile_lossless`). Every local operation of `compile a pk` is lossless: the
  initial preparation and every local instrument are completed by a `lost` outcome, coins and basis
  calls are lossless. The completion prepares a basis state of the workspace, so the adversary's
  memory must be nonempty.
* **Fixed register values** (`P_real_eq_sum_fixedMass`). The real game's steps read its register
  (a master seed and a table of full-width answers) only as a computational-basis control, so the
  real game is the average over the register's values of the runs against fixed steps
  (`realFixedStep`).
* **H1** (`wideAdvantage_widen_eq_real`, `advantage_eq_real`). Against fixed steps, the compiled
  game evaluates as the widened program on the fixed table (`fixedMass_compile`): a block's basis
  calls and signing requests read the table (`leafMass_block`), a run past `signatureLimit` never
  wins, and the loss branches of the completions carry no win. With H0 (`advantage_widen`), the
  advantage is the real game's win mass.
-/
@[expose] public section

open OracleComp OracleSpec Quantum
open scoped ENNReal Kronecker

namespace leanSphincs.QuantumProof

/-! ## Charge budgets of fixed-register programs -/

section charge

universe u v u₁ v₁ w w₁

variable {L : LocalSig.{u, v}} {spec : QuantumOracleSpec.{u₁, v₁}} {A B C : QReg} {α : Type w}
  {β : Type w₁}

/-- Port-charge budgets add under sequencing of fixed-register programs. -/
theorem _root_.Quantum.QuantumComp₂.isQueryChargeBound_bind {x : QuantumComp₂ L spec A B α}
    {k : α → QuantumComp₂ L spec B C β} {c : spec.Port → ℕ} {n m : ℕ}
    (hx : x.IsQueryChargeBound c n) (hk : ∀ a, (k a).IsQueryChargeBound c m) :
    (x.bind k).IsQueryChargeBound c (n + m) :=
  QuantumComp.IsQueryChargeBound.bind hx fun _ ⟨h, a⟩ ↦ by
    subst h
    exact hk a

/-- Mapping the value of a fixed-register program keeps its charge budget. -/
theorem _root_.Quantum.QuantumComp₂.isQueryChargeBound_map {x : QuantumComp₂ L spec A A α}
    {c : spec.Port → ℕ} {n : ℕ} {α' : Type w} (f : α → α') (hx : x.IsQueryChargeBound c n) :
    (f <$> x).IsQueryChargeBound c n := by
  rw [QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure, ← Nat.add_zero n]
  exact QuantumComp₂.isQueryChargeBound_bind hx fun _ ↦ QuantumComp.isQueryChargeBound_pure _ _ _

/-- A local subinstrument spends no port charge. -/
theorem _root_.Quantum.QComp.isQueryChargeBound_act {A B : QReg} {α : Type w}
    (p : SubInstrument A B α) (c : spec.Port → ℕ) (n : ℕ) :
    (QComp.act (spec := spec) p).IsQueryChargeBound c n :=
  (QComp.isQueryChargeBound_act_bind_iff p QuantumComp₂.pure c n).mpr fun _ ↦
    QuantumComp.isQueryChargeBound_pure _ _ _

/-- A basis call of port `p` spends the charge of `p`. -/
theorem _root_.Quantum.QComp.isQueryChargeBound_callBasis (p : spec.Port) (B : QReg)
    (a : spec.In p) (read : spec.Out p → spec.Result p → α) (c : spec.Port → ℕ) :
    (QComp.callBasis p B a read).IsQueryChargeBound c (c p) := by
  rw [QComp.callBasis, QComp.isQueryChargeBound_act_bind_iff]
  intro _
  rw [QuantumComp₂.isQueryChargeBound_query_bind_iff]
  exact ⟨le_rfl, fun _ ↦ QComp.isQueryChargeBound_act _ _ _⟩

/-- A classical algorithm making at most `n` queries, each answered by a program within the charge
budget `m`, runs to a program within the charge budget `n * m`. -/
theorem _root_.OracleComp.isQueryChargeBound_toQuantumAt {ι : Type} {ospec : OracleSpec ι}
    {α : Type} {q : QueryImpl ospec (QComp spec A A)} {c : spec.Port → ℕ} {m : ℕ}
    (hq : ∀ t, (q t).IsQueryChargeBound c m) {oa : OracleComp ospec α} {n : ℕ}
    (h : IsTotalQueryBound oa n) : (oa.toQuantumAt q).IsQueryChargeBound c (n * m) := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact QuantumComp.isQueryChargeBound_pure _ _ _
  | query_bind t k ih =>
    rw [isTotalQueryBound_query_bind_iff] at h
    rw [OracleComp.toQuantumAt_query_bind]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.1.ne'
    rw [Nat.succ_mul, add_comm]
    exact QuantumComp₂.isQueryChargeBound_bind (hq t) fun y ↦ by simpa using ih y (h.2 y)

end charge

variable [Params]

open QuantumGame

/-! ## Classical blocks -/

section block

variable {B : ℕ} {W : QReg}

/-- The charge of a ranked port: one for `direct` and `ver`, zero for a signing request. -/
abbrev rankCharge : GamePort → ℕ := fun i => (ranked i).toNat

/-- Sequencing in the block monad adds the charge budgets of every run. -/
theorem blockM_run_bind_charge {β γ : Type} {x : BlockM B W β} {f : β → BlockM B W γ}
    {c : GamePort → ℕ} {k m : ℕ} (hx : ∀ n, ((x.run n).run).IsQueryChargeBound c k)
    (hf : ∀ b n, (((f b).run n).run).IsQueryChargeBound c m) (n : ℕ) :
    (((x >>= f).run n).run).IsQueryChargeBound c (k + m) := by
  rw [StateT.run_bind, ExceptT.run_bind, QuantumComp₂.bind_eq]
  refine QuantumComp₂.isQueryChargeBound_bind (hx n) fun r => ?_
  rcases r with e | ⟨b, n'⟩
  · exact QuantumComp.isQueryChargeBound_pure _ _ _
  · exact hf b n'

/-- Returning in the block monad spends no charge. -/
theorem blockM_run_pure_charge {β : Type} (b : β) (c : GamePort → ℕ) (k n : ℕ) :
    ((((pure b : BlockM B W β)).run n).run).IsQueryChargeBound c k :=
  QuantumComp.isQueryChargeBound_pure _ _ _

/-- A program lifted into the block monad spends its own charge. -/
theorem blockM_run_lift_charge {β : Type} {y : QComp (gameSpec B) W W β} {c : GamePort → ℕ}
    {k : ℕ} (hy : y.IsQueryChargeBound c k) (n : ℕ) :
    (((StateT.lift (ExceptT.lift y) : BlockM B W β).run n).run).IsQueryChargeBound c k := by
  rw [StateT.run_lift, ExceptT.run_bind_lift, QuantumComp₂.bind_eq, ← Nat.add_zero k]
  exact QuantumComp₂.isQueryChargeBound_bind hy fun _ => QuantumComp.isQueryChargeBound_pure _ _ _

/-- An answer of `blockImpl` spends one rank charge on a hash call and none otherwise. -/
theorem blockImpl_charge (t : (HashWorld + SigningSpec).Domain) (n : ℕ) :
    (((blockImpl B W t).run n).run).IsQueryChargeBound rankCharge
      (if IsHashQuery t then 1 else 0) := by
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
        (QComp.isQueryChargeBound_callBasis (spec := gameSpec B) (GamePort.sign m) W _ _ _))
        (fun r n'' => ?_) n'
      rcases r with σ | _
      · rw [← Nat.zero_add 0]
        exact blockM_run_bind_charge (fun _ => QuantumComp.isQueryChargeBound_pure _ _ _)
          (fun _ _ => QuantumComp.isQueryChargeBound_pure _ _ _) n''
      · exact QuantumComp.isQueryChargeBound_pure _ _ _
    · exact QuantumComp.isQueryChargeBound_pure _ _ _

/-- A classical block making at most `k` hash calls spends at most `k` rank charges, from any count
of signing requests. -/
theorem blockImpl_simulate_charge {α : Type} {calls : OracleComp (HashWorld + SigningSpec) α}
    {k : ℕ} (h : IsQueryBoundP calls IsHashQuery k) (n : ℕ) :
    (((simulateQ (blockImpl B W) calls).run n).run).IsQueryChargeBound rankCharge k := by
  induction calls using OracleComp.inductionOn generalizing k n with
  | pure a => exact blockM_run_pure_charge a _ _ n
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query]
    refine (blockM_run_bind_charge (blockImpl_charge t) (fun u n' => ih u (h.2 u) n') n).mono ?_
    by_cases ht : IsHashQuery t
    · simp only [ht, ite_true]
      have := h.1.resolve_left (not_not.mpr ht)
      omega
    · simp [ht]

end block

/-! ## The rank budget -/

variable {B : ℕ} {E' : Type} [Fintype E'] [DecidableEq E']

/-- A compiled program making at most `q` direct hash calls spends at most `q + 812` rank charges at
the shape of the two keys: one per direct call, at most 812 for the final verification. -/
theorem compileProgram_charge (shape : KeyShape) (pk : PublicKey) {p : Program B E'} {q s : ℕ}
    (h : p.Within q s) (n : ℕ) :
    (compileProgram pk p n).IsQueryChargeBound rankCharge (q + 812) := by
  induction p generalizing q s n with
  | finish g =>
    rw [compileProgram]
    refine QuantumComp₂.isQueryChargeBound_map _ ?_
    refine (OracleComp.isQueryChargeBound_toQuantumAt (m := 1) (fun b => ?_)
      (verify_isQueryBound shape pk g.message g.signature)).mono (by omega)
    exact QComp.isQueryChargeBound_callBasis (spec := gameSpec B) GamePort.ver _ _ _ _
  | block calls fits next ih =>
    obtain ⟨q', hq', s', hs', hq, -, hk⟩ := h
    rw [compileProgram, QuantumComp₂.bind_eq]
    refine (QuantumComp₂.isQueryChargeBound_bind (blockImpl_simulate_charge hq n)
      (m := q - q' + 812) fun r => ?_).mono (by omega)
    rcases r with o | ⟨z, n'⟩
    · exact QuantumComp.isQueryChargeBound_pure _ _ _
    · exact ih z (hk z) n'
  | hash next ih =>
    rw [compileProgram]
    refine (QuantumComp.isQueryChargeBound_queryBind_iff _ _ _ _ _ _).mpr
      ⟨show 1 ≤ q + 812 by omega, fun _ => (ih h.2 n).mono (show q - 1 + 812 ≤ q + 812 - 1 by
        have := h.1; omega)⟩
  | act op next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq, QComp.isQueryChargeBound_act_bind_iff]
    rintro (_ | i)
    · exact QuantumComp.isQueryChargeBound_pure _ _ _
    · exact ih i (h i) n

variable {E : Type} [Fintype E] [DecidableEq E]

/-- **Rank budget.** If every program of `a` makes at most `q` direct hash calls, then at the shape
of the two keys every path of the compiled game spends at most `q + 812` rank charges: one for each
call of `direct` or `ver`, none for a signing request. -/
theorem compile_ranked_le (shape : KeyShape) {a : Adversary B E} {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (pk : PublicKey) :
    (compile a pk).IsQueryChargeBound (fun i => (ranked i).toNat) (q + 812) := by
  rw [compile, QComp.isQueryChargeBound_act_bind_iff]
  rintro (_ | _)
  · exact QuantumComp.isQueryChargeBound_pure _ _ _
  · exact compileProgram_charge shape pk (cap pk).widen 0

/-! ## Losslessness -/

omit [Params] in
/-- The state prepared on loss has trace one on a nonempty register. -/
theorem trace_restState (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] :
    (restState A).matrix.trace = 1 := by
  rw [restState, dite_eq_left_of_eq_true (eq_true ‹Nonempty A›)]
  exact SubState.trace_basis _

/-- The workspace of an adversary with nonempty memory is nonempty. -/
theorem nonempty_workspace (B : ℕ) (E : Type) [Nonempty E] : Nonempty (Workspace B E) :=
  ⟨(((.keccak, ⟨0, Fin.elim0⟩), 0), Classical.arbitrary E)⟩

section lossless

variable {W : QReg}

/-- Sequencing in the block monad keeps every run lossless. -/
theorem blockM_run_bind_lossless {β γ : Type} {x : BlockM B W β} {f : β → BlockM B W γ}
    (hx : ∀ n, ((x.run n).run).Lossless .instruments)
    (hf : ∀ b n, (((f b).run n).run).Lossless .instruments) (n : ℕ) :
    (((x >>= f).run n).run).Lossless .instruments := by
  rw [StateT.run_bind, ExceptT.run_bind, QuantumComp₂.bind_eq]
  refine QuantumComp₂.lossless_bind (hx n) fun r => ?_
  rcases r with e | ⟨b, n'⟩
  · exact QuantumComp₂.lossless_pure _
  · exact hf b n'

/-- A lossless program lifted into the block monad runs losslessly. -/
theorem blockM_run_lift_lossless {β : Type} {y : QComp (gameSpec B) W W β}
    (hy : y.Lossless .instruments) (n : ℕ) :
    (((StateT.lift (ExceptT.lift y) : BlockM B W β).run n).run).Lossless .instruments := by
  rw [StateT.run_lift, ExceptT.run_bind_lift, QuantumComp₂.bind_eq]
  exact QuantumComp₂.lossless_bind hy fun _ => QuantumComp₂.lossless_pure _

/-- Every answer of `blockImpl` runs losslessly. -/
theorem blockImpl_lossless (t : (HashWorld + SigningSpec).Domain) (n : ℕ) :
    (((blockImpl B W t).run n).run).Lossless .instruments := by
  rcases t with (m | b | b) | m
  · exact blockM_run_lift_lossless (QComp.lossless_coinImpl m) n
  · refine blockM_run_lift_lossless ?_ n
    rw [QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure]
    exact QuantumComp₂.lossless_bind (QComp.lossless_callBasis _ _ _ _)
      fun _ => QuantumComp₂.lossless_pure _
  · exact blockM_run_lift_lossless (QComp.lossless_callBasis _ _ _ _) n
  · refine blockM_run_bind_lossless (fun _ => QuantumComp₂.lossless_pure _) (fun k n' => ?_) n
    split_ifs
    · refine blockM_run_bind_lossless (blockM_run_lift_lossless (QComp.lossless_callBasis _ _ _ _))
        (fun r n'' => ?_) n'
      rcases r with σ | _
      · exact blockM_run_bind_lossless (fun _ => QuantumComp₂.lossless_pure _)
          (fun _ _ => QuantumComp₂.lossless_pure _) n''
      · exact QuantumComp₂.lossless_pure _
    · exact QuantumComp₂.lossless_pure _

/-- A classical block runs losslessly from any count of signing requests. -/
theorem blockImpl_simulate_lossless {α : Type} (calls : OracleComp (HashWorld + SigningSpec) α)
    (n : ℕ) : (((simulateQ (blockImpl B W) calls).run n).run).Lossless .instruments := by
  induction calls using OracleComp.inductionOn generalizing n with
  | pure a => exact QuantumComp₂.lossless_pure _
  | query_bind t mx ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact blockM_run_bind_lossless (blockImpl_lossless t) (fun u n' => ih u n') n

end lossless

/-- A compiled program is lossless when its workspace is nonempty: every local instrument is
completed by a basis state, and coins and basis calls are lossless. -/
theorem compileProgram_lossless [Nonempty E'] (pk : PublicKey) (p : Program B E') (n : ℕ) :
    (compileProgram pk p n).Lossless .instruments := by
  induction p generalizing n with
  | finish g =>
    rw [compileProgram, QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure]
    exact QuantumComp₂.lossless_bind (OracleComp.lossless_toQuantumAt
      (fun _ => QComp.lossless_callBasis _ _ _ _) _) fun _ => QuantumComp₂.lossless_pure _
  | block calls fits next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq]
    refine QuantumComp₂.lossless_bind (blockImpl_simulate_lossless calls n) fun r => ?_
    rcases r with o | ⟨z, n'⟩
    · exact QuantumComp₂.lossless_pure _
    · exact ih z n'
  | hash next ih =>
    rw [compileProgram]
    exact (QuantumComp.lossless_queryBind_iff _ _ _ _).mpr fun _ => ih n
  | act op next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq, QComp.lossless_act_bind_iff]
    have := nonempty_workspace B E'
    refine ⟨SubInstrument.complete_lossless _ _ (trace_restState (Workspace B E')), ?_⟩
    rintro (_ | i)
    · exact QuantumComp₂.lossless_pure _
    · exact ih i n

/-- **Losslessness.** For an adversary with nonempty memory, every local operation of the compiled
game is lossless: the initial preparation and the local instruments are completed by a `lost`
outcome, and coins and basis calls are lossless. -/
theorem compile_lossless [Nonempty E] (a : Adversary B E) (pk : PublicKey) :
    (compile a pk).Lossless LocalSig.Interp.instruments := by
  rw [compile, QComp.lossless_act_bind_iff]
  have := nonempty_workspace B (E × WideAncilla)
  refine ⟨SubInstrument.complete_lossless _ _ (trace_restState (Workspace B (E × WideAncilla))),
    ?_⟩
  rintro (_ | _)
  · exact QuantumComp₂.lossless_pure _
  · exact compileProgram_lossless pk _ 0

/-! ## The real game on a fixed register value -/

/-- The register of the real game: a master seed and a table of full-width answers. -/
abbrev RealReg (B : ℕ) := MasterSeed × (AnalysisDom B → ShakeOutput)

/-- The keys of a value of the real game's register: key generation from its seed on its table. -/
def RealReg.keys (d : RealReg B) : PublicKey × Seeded.SecretKey :=
  keygenAt d.2 d.1

/-- The steps of the real game on one fixed value `d` of its register, over the trivial register:
`direct` and `ver` XOR the answers of the table of `d`, and the signer answers with the signature
of the secret key of `d` on that table. -/
noncomputable def realFixedStep (d : RealReg B) :
    ∀ i : GamePort, SubInstrument ((gameSpec B).In i × QReg.of Unit)
      ((gameSpec B).Out i × QReg.of Unit) ((gameSpec B).Result i)
  | .direct => SubInstrument.relabel (xorPerm fun (_ : Unit) x => d.2 (windowCell x))
  | .sign m => (SubInstrument.pure (.reply (signAt d.2 d.keys.2 m)) :
      SubInstrument Unit Unit SignReply).reindex (Equiv.uniqueProd Unit Unit).symm
        (Equiv.uniqueProd Unit Unit).symm
  | .ver => SubInstrument.relabel (xorPerm fun (_ : Unit) y => d.2 y)

/-- The mass of an event of the outcome and the signing history in the run of a compiled program
against the fixed steps of `d`, from the trivial input and an empty signing log. -/
noncomputable def fixedMass {W : QReg} (d : RealReg B) (event : Outcome → SlotHistory → Bool)
    (x : QComp (gameSpec B) (QReg.of Unit) W Outcome) : ℝ≥0∞ :=
  ∑' b, if event b.2.2.2 b.1 then
    ENNReal.ofReal ((QuantumRuntime.runWithRuntimeHistory LocalSig.Interp.instruments
      (fun _ _ h => h) recordReply (SubState.basis ()) (fun _ => realFixedStep d) x ⟨[]⟩).branch b
        ((SubState.basis ()).matrix ⊗ₖ (SubState.basis ()).matrix)).trace.re
  else 0

omit [Params] in
/-- Relabelling the outcomes of a subinstrument by an injective map keeps the branch of each
outcome. -/
theorem branch_map_apply_of_injective {A A' α β : Type*} [Fintype A] [Fintype A']
    (p : SubInstrument A A' α) {f : α → β} (hf : Function.Injective f) (a : α) :
    (p.map f).branch (f a) = p.branch a := by
  refine LinearMap.ext fun ρ => ?_
  rw [SubInstrument.branch_map_apply, tsum_eq_single (⟨a, rfl⟩ : f ⁻¹' {f a})
    fun i hi => (hi (Subtype.ext (hf i.2))).elim]

omit [Params] in
/-- Relabelling the outcomes of a subinstrument gives the zero branch off the range of the
relabelling. -/
theorem branch_map_apply_of_forall_ne {A A' α β : Type*} [Fintype A] [Fintype A']
    (p : SubInstrument A A' α) {f : α → β} {b : β} (hb : ∀ a, f a ≠ b) :
    (p.map f).branch b = 0 := by
  refine LinearMap.ext fun ρ => ?_
  have : IsEmpty (f ⁻¹' {b}) := ⟨fun i => hb i.1 i.2⟩
  rw [SubInstrument.branch_map_apply, tsum_empty, LinearMap.zero_apply]

omit [Params] in
/-- The branch of a fiber measurement at `r` is the Kraus map of the fiber projector of `r`. -/
theorem branch_fiberMeasure {A α : Type*} [Fintype A] [DecidableEq A] (g : A → α) (r : α) :
    (fiberMeasure g).branch r = MatrixMap.conj (fiberProj g r) := by
  by_cases hr : r ∈ Set.range g
  · exact branch_map_apply_of_injective _ Subtype.val_injective (⟨r, hr⟩ : Set.range g)
  · refine (branch_map_apply_of_forall_ne _ (f := (Subtype.val : Set.range g → α))
      fun a h => hr (by rw [← h]; exact a.2)).trans ?_
    have h0 : fiberProj g r = 0 := by
      ext a b
      have hne : g a ≠ r := fun h => hr ⟨a, h⟩
      simp [fiberProj, Matrix.diagonal_apply, hne]
    refine LinearMap.ext fun ρ => ?_
    rw [h0, MatrixMap.conj_apply, LinearMap.zero_apply, Matrix.zero_mul, Matrix.zero_mul]

omit [Params] in
/-- Reading the register `K` at `t` beside a system `X` keeps the block of `t`. -/
theorem amplifyLeft_readAt_apply {K X : Type*} [Fintype K] [DecidableEq K] (t : K)
    (N : Matrix (X × K) (X × K) ℂ) (x y : X × Unit) :
    (readAt K t).amplifyLeft X N x y = N (x.1, t) (y.1, t) := by
  rw [MatrixMap.amplifyLeft_apply, readAt_apply]
  simp

/-- Reading the control register at `t` turns the XOR of a table read off the register into the XOR
of the table at `t`. -/
theorem readAt_intertwines_xorPerm {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D]
    [DecidableEq D] (r : D → X → ShakeOutput) (t : D) (u : Unit) :
    (SubInstrument.relabel (xorPerm fun (_ : Unit) x => r t x)).branch u ∘ₗ
        (readAt D t).amplifyLeft (X × ShakeOutput) =
      (readAt D t).amplifyLeft (X × ShakeOutput) ∘ₗ
        (SubInstrument.relabel (xorPerm r)).branch u := by
  refine LinearMap.ext fun N => ?_
  ext x y
  simp only [LinearMap.comp_apply, SubInstrument.relabel_branch_apply, Matrix.submatrix_apply,
    amplifyLeft_readAt_apply]
  rfl

omit [Params] in
/-- Reading the register at `t` turns a fiber measurement of `f`, relabelled by an injective `g`,
into the deterministic reply `g (f t)`. -/
theorem readAt_intertwines_fiberMeasure {D α β : Type*} [Fintype D] [DecidableEq D] (f : D → α)
    {g : α → β} (hg : Function.Injective g) (t : D) (b : β) :
    ((SubInstrument.pure (g (f t)) : SubInstrument Unit Unit β).reindex
        (Equiv.uniqueProd Unit Unit).symm (Equiv.uniqueProd Unit Unit).symm).branch b ∘ₗ
        (readAt D t).amplifyLeft Unit =
      (readAt D t).amplifyLeft Unit ∘ₗ (((fiberMeasure f).map g).reindex
        (Equiv.uniqueProd D Unit).symm (Equiv.uniqueProd D Unit).symm).branch b := by
  refine LinearMap.ext fun N => ?_
  ext x y
  simp only [LinearMap.comp_apply, SubInstrument.branch_reindex_apply, Matrix.submatrix_apply,
    amplifyLeft_readAt_apply]
  by_cases hb : b = g (f t)
  · subst hb
    rw [SubInstrument.branch_pure_self, branch_map_apply_of_injective _ hg, branch_fiberMeasure,
      LinearMap.id_apply, MatrixMap.conj_apply]
    simp [fiberProj, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.submatrix_apply]
  · rw [SubInstrument.branch_pure_of_ne hb, LinearMap.zero_apply]
    by_cases hr : ∃ a, g a = b
    · obtain ⟨a, rfl⟩ := hr
      have hne : f t ≠ a := fun h => hb (h ▸ rfl)
      rw [branch_map_apply_of_injective _ hg, branch_fiberMeasure, MatrixMap.conj_apply]
      simp [fiberProj, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.submatrix_apply, hne]
    · push Not at hr
      rw [branch_map_apply_of_forall_ne _ hr]
      simp

/-- Reading the real game's register at `d` turns each step of the real game into the step of the
fixed runtime of `d`: the steps use the register only as a computational-basis control. -/
theorem realFixedStep_intertwines (d : (realRuntime B).D) (pk : PublicKey) (h : SlotHistory)
    (i : GamePort) (r : (gameSpec B).Result i) :
    (realFixedStep d i).branch r ∘ₗ (readAt (realRuntime B).D d).amplifyLeft ((gameSpec B).In i) =
      (readAt (realRuntime B).D d).amplifyLeft ((gameSpec B).Out i) ∘ₗ
        ((realRuntime B).step pk h i).branch r := by
  cases i with
  | direct => exact readAt_intertwines_xorPerm (fun (d : RealReg B) x => d.2 (windowCell x)) d r
  | ver => exact readAt_intertwines_xorPerm (fun (d : RealReg B) y => d.2 y) d r
  | sign m =>
    exact readAt_intertwines_fiberMeasure (fun d : RealReg B => signAt d.2 d.keys.2 m)
      (fun _ _ h => SignReply.reply.inj h) d r

omit [Params] in
/-- A diagonal entry of the uniform superposition is `1 / |A|`. -/
theorem matrix_uniformState_apply_self {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (d : A) : (uniformState A).matrix d d = (Fintype.card A : ℂ)⁻¹ := by
  rw [matrix_uniformState, MatrixMap.conj_apply]
  simp [Matrix.mul_apply, uniformColumnOn, cellAmp_mul_self]

/-- A diagonal entry of the key-generation fiber at `pk` is `1 / |A|` on the fiber and zero off
it. -/
theorem matrix_keygenFiber_apply_self {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (pkOf : A → PublicKey) (pk : PublicKey) (d : A) :
    (keygenFiber pkOf pk).matrix d d = if pkOf d = pk then (Fintype.card A : ℂ)⁻¹ else 0 := by
  rw [keygenFiber, DSubInstrument.matrix_post, branch_fiberMeasure, MatrixMap.conj_apply]
  by_cases h : pkOf d = pk
  · simp [fiberProj, Matrix.mul_apply, Matrix.diagonal_apply, h,
      matrix_uniformState_apply_self]
  · simp [fiberProj, Matrix.mul_apply, Matrix.diagonal_apply, h]

/-- The real game is the average over the uniform register value `d` of the fixed runs of the
compiled game against the public key of `d`. -/
theorem P_real_eq_sum_fixedMass (a : Adversary B E) :
    P_real a = ∑ d : RealReg B, (Fintype.card (RealReg B) : ℝ≥0∞)⁻¹ *
      fixedMass d Outcome.win (compile a d.keys.1) := by
  have hfix (pk : PublicKey) := QuantumRuntime.eventMass_eq_sum_fixed
    (I := LocalSig.Interp.instruments) (localHistory := fun _ _ h => h)
    (queryHistory := recordReply) (fun b => Outcome.win b.2.2.2 b.1) ((realRuntime B).step pk)
    (fun d _ => realFixedStep d) (fun d h i r => realFixedStep_intertwines d pk h i r)
    ((realRuntime B).init pk) (compile a pk) ⟨[]⟩ (SubState.basis ()).posSemidef
  calc P_real a
      = ∑' pk, ∑ d : RealReg B, ENNReal.ofReal (((realRuntime B).init pk).matrix d d).re *
          fixedMass d Outcome.win (compile a pk) := tsum_congr fun pk => hfix pk
    _ = ∑ d : RealReg B, ∑' pk, ENNReal.ofReal (((realRuntime B).init pk).matrix d d).re *
          fixedMass d Outcome.win (compile a pk) := by
        exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ = _ := Finset.sum_congr rfl fun d _ => by
        rw [tsum_eq_single d.keys.1 fun pk hpk => ?_]
        · change ENNReal.ofReal ((keygenFiber _ d.keys.1).matrix d d).re * _ = _
          rw [matrix_keygenFiber_apply_self]
          simp only [RealReg.keys, ↓reduceIte]
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re,
            ENNReal.ofReal_inv_of_pos
              (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
        · change ENNReal.ofReal ((keygenFiber _ pk).matrix d d).re * _ = 0
          have hne : (keygenAt d.2 d.1).1 ≠ pk := Ne.symm hpk
          rw [matrix_keygenFiber_apply_self]
          simp [hne]

/-! ## The fixed steps as deterministic calls -/

/-- The XOR of the answers `r` into the answer register, as a permutation of a port register. -/
def cellXor {X : Type*} (r : X → ShakeOutput) : Equiv.Perm (X × ShakeOutput) :=
  Function.Involutive.toPerm (fun z => (z.1, z.2 ^^^ r z.1)) fun z => by simp [BitVec.xor_assoc]

/-- The XOR of `r` into the zero answer writes the answer. -/
@[simp]
theorem cellXor_apply_zero {X : Type*} (r : X → ShakeOutput) (x : X) :
    (cellXor r (x, 0)).2 = r x := by
  change (0 : ShakeOutput) ^^^ r x = r x
  simp

/-- A Keccak-256 call of the verification keeps the signing history. -/
@[simp]
theorem recordReply_ver (u : Unit) (h : SlotHistory) : recordReply .ver u h = h :=
  rfl

/-- A call on `direct` keeps the signing history. -/
@[simp]
theorem recordReply_direct (u : Unit) (h : SlotHistory) : recordReply .direct u h = h :=
  rfl

/-- A signer's answer is appended to the signing history. -/
@[simp]
theorem recordReply_sign_reply (m : Message) (σ : Option Signature) (h : SlotHistory) :
    recordReply (.sign m) (.reply σ) h = ⟨h.log ++ [⟨m, σ⟩]⟩ :=
  rfl

omit [Params] in
/-- A relabelling followed by its unit outcome is the relabelling. -/
theorem relabel_bind_pure_unit {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (e : X ≃ Y) :
    (SubInstrument.relabel e).bind (fun _ => SubInstrument.pure ()) = SubInstrument.relabel e :=
  SubInstrument.bind_pure _

omit [Params] in
/-- A return on the trivial register, moved to the square of the trivial register, is the
return. -/
theorem reindex_uniqueProd_pure {β : Type*} (r : β) :
    (SubInstrument.pure r : SubInstrument Unit Unit β).reindex (Equiv.uniqueProd Unit Unit).symm
      (Equiv.uniqueProd Unit Unit).symm = SubInstrument.pure r := by
  classical
  refine DSubInstrument.ext <| funext fun r' => LinearMap.ext fun ρ => ?_
  rw [SubInstrument.branch_reindex_apply]
  by_cases hr : r' = r
  · subst hr
    rw [SubInstrument.branch_pure_self, SubInstrument.branch_pure_self]
    rfl
  · rw [SubInstrument.branch_pure_of_ne hr, SubInstrument.branch_pure_of_ne hr]
    rfl

/-- The `direct` step of the fixed runtime of `d` XORs the full-width answers of its table. -/
theorem realFixedStep_direct (d : RealReg B) :
    realFixedStep d .direct = (SubInstrument.relabel
      ((cellXor (wideRead d.2)).prodCongr (Equiv.refl (QReg.of Unit)))).bind
        fun _ => SubInstrument.pure () := by
  rw [relabel_bind_pure_unit]
  rfl

/-- The `ver` step of the fixed runtime of `d` XORs the answers of its table. -/
theorem realFixedStep_ver (d : RealReg B) :
    realFixedStep d .ver = (SubInstrument.relabel
      ((cellXor d.2).prodCongr (Equiv.refl (QReg.of Unit)))).bind
        fun _ => SubInstrument.pure () := by
  rw [relabel_bind_pure_unit]
  rfl

/-- The signing step of the fixed runtime of `d` answers with the signature on its table. -/
theorem realFixedStep_sign (d : RealReg B) (m : Message) :
    realFixedStep d (.sign m) = (SubInstrument.relabel
      ((Equiv.refl (QReg.of Unit)).prodCongr (Equiv.refl (QReg.of Unit)))).bind
        fun _ => SubInstrument.pure (.reply (signAt d.2 d.keys.2 m)) := by
  rw [Equiv.prodCongr_refl_refl, SubInstrument.relabel_refl, SubInstrument.pure_bind]
  exact reindex_uniqueProd_pure _

/-! ## The compiled program against a fixed register value -/

/-- The weight of a win: one on an outcome that wins at the final signing history. -/
def winWeight (h : SlotHistory) (o : Outcome) : ℝ≥0∞ :=
  if o.win h then 1 else 0

/-- The mass of an event in the fixed run of `d` is the leaf mass of its indicator. -/
theorem fixedMass_eq_leafMass {W : QReg} (d : RealReg B) (event : Outcome → SlotHistory → Bool)
    (x : QComp (gameSpec B) (QReg.of Unit) W Outcome) :
    fixedMass d event x = leafMass recordReply (SubState.basis ()) (fun _ => realFixedStep d) x
      ⟨[]⟩ ((SubState.basis ()).prod (SubState.basis ())) fun h o =>
        if event o h then 1 else 0 := by
  unfold fixedMass leafMass outcomeMass
  refine tsum_congr fun b => ?_
  dsimp only
  by_cases hb : event b.2.2.2 b.1 = true
  · simp only [hb, ↓reduceIte, mul_one]
    rfl
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero]

/-- A Keccak-256 call of the verification is a basis call on `ver`. -/
theorem verifyImpl_apply (W : QReg) (b : HashInput) :
    verifyImpl B W b = QComp.callBasis (spec := gameSpec B) GamePort.ver W
      ((domCell B .keccak b, 0) : AnalysisDom B × _) fun (o : AnalysisDom B × ShakeOutput) _ =>
        lowAnswer o.2 :=
  rfl

/-- The verification reads the table of `d`: each Keccak-256 call of a classical computation on
the `ver` port returns the low part of the table at its analysis-domain cell, and keeps the
substate and the history. -/
theorem leafMass_toQuantumAt_verifyImpl (d : RealReg B) {W : QReg} {β γ : Type}
    (oa : OracleComp HashSpec β) (k : β → QComp (gameSpec B) W W γ) (h : SlotHistory)
    (ρ : SubState (W × QReg.of Unit)) (f : SlotHistory → γ → ℝ≥0∞) :
    leafMass recordReply (SubState.basis ()) (fun _ => realFixedStep d)
        ((oa.toQuantumAt (verifyImpl B W)).bind k) h ρ f =
      leafMass recordReply (SubState.basis ()) (fun _ => realFixedStep d)
        (k (Id.run (simulateQ
          (⟨fun b => lowAnswer (d.2 (domCell B .keccak b))⟩ : QueryImpl HashSpec Id) oa)))
        h ρ f := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    rw [OracleComp.toQuantumAt_pure, QuantumComp₂.pure_bind]
    rfl
  | query_bind t mx ih =>
    rw [OracleComp.toQuantumAt_query_bind, QuantumComp₂.bind_assoc]
    rw [verifyImpl_apply]
    have H := leafMass_callBasis_bind (spec := gameSpec B) recordReply (SubState.basis ())
      (fun _ => realFixedStep d)
      GamePort.ver W ((domCell B .keccak t, 0) : AnalysisDom B × ShakeOutput)
      (fun (o : AnalysisDom B × ShakeOutput) _ => lowAnswer o.2)
      (fun a => ((mx a).toQuantumAt (verifyImpl B W)).bind k) h ρ f (cellXor d.2) ()
      (realFixedStep_ver d)
    erw [H]
    erw [cellXor_apply_zero]
    rw [recordReply_ver, ih, simulateQ_bind, simulateQ_spec_query]
    rfl

/-! ## Classical blocks on a fixed table -/

section observeBlock

variable (T : AnalysisDom B → ShakeOutput) (sk : Seeded.SecretKey) {α : Type}
  (F : α × QueryLog SigningSpec → ℝ≥0∞)

/-- A block that returns at once has an empty signing log. -/
theorem observeAt_runBlock_pure (a : α) : observeAt T (runBlock sk (pure a)) F = F (a, []) := by
  refine Eager.observeAt_eq_of_simulateQ_eq_pure T _ F _ ?_
  unfold runBlock
  rw [simulateQ_pure, WriterT.run_pure', simulateQ_pure]
  rfl

/-- A coin of a block is uniform on its range. -/
theorem observeAt_runBlock_coin (m : ℕ)
    (mx : Fin (m + 1) → OracleComp (HashWorld + SigningSpec) α) :
    observeAt T (runBlock sk (liftM ((HashWorld + SigningSpec).query (.inl (.inl m))) >>= mx)) F =
      ∑ i, ((m : ℝ≥0∞) + 1)⁻¹ * observeAt T (runBlock sk (mx i)) F := by
  rw [Eager.runBlock_query_inl_bind]
  change Eager.value _ _ = _
  rw [simulateQ_bind, simulateQ_spec_query, Eager.value_bind]
  change Eager.value (liftM (unifSpec.query m) : ProbComp _)
    (fun y => observeAt T (runBlock sk (mx y)) F) = _
  unfold Eager.value
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prEvent_liftM_query_eq_card_div]
  simp [Finset.filter_eq']

/-- A hash call of a block reads the table. -/
theorem observeAt_runBlock_hash (i : HashesSpec.Domain)
    (mx : HashesSpec.Range i → OracleComp (HashWorld + SigningSpec) α) :
    observeAt T (runBlock sk (liftM ((HashWorld + SigningSpec).query (.inl (.inr i))) >>= mx)) F =
      observeAt T (runBlock sk (mx (tableImpl T i))) F := by
  rw [Eager.runBlock_query_inl_bind]
  change Eager.value _ _ = _
  rw [simulateQ_bind, simulateQ_spec_query, Eager.value_bind]
  exact Eager.value_pure _ _

/-- A signing request of a block is answered by the signature on the table and logged first. -/
theorem observeAt_runBlock_sign (m : Message)
    (mx : Option Signature → OracleComp (HashWorld + SigningSpec) α) :
    observeAt T (runBlock sk (liftM ((HashWorld + SigningSpec).query (.inr m)) >>= mx)) F =
      observeAt T (runBlock sk (mx (signAt T sk m)))
        fun z => F (z.1, ⟨m, signAt T sk m⟩ :: z.2) := by
  rw [Eager.runBlock_query_inr_bind]
  change Eager.value _ _ = Eager.value _ _
  rw [simulateQ_bind, Eager.simulateQ_fixedImpl_liftM_hashes, Eager.value_bind, Eager.value_pure,
    simulateQ_map, map_eq_bind_pure_comp, Eager.value_bind]
  simp only [Function.comp_apply, Eager.value_pure]
  rfl

end observeBlock

/-! ## Classical blocks against a fixed register value -/

section blockRun

variable {W : QReg}

/-- Running a sequenced block and continuing with `K` continues the first part with the second
part on success, and with `K` on an early end. -/
theorem blockM_run_bind_bind {β γ δ : Type} (x : BlockM B W β) (g : β → BlockM B W γ)
    (K : Except Outcome (γ × ℕ) → QComp (gameSpec B) W W δ) (n : ℕ) :
    (((x >>= g).run n).run).bind K = ((x.run n).run).bind fun r => match r with
      | .error e => K (.error e)
      | .ok (b, n') => (((g b).run n').run).bind K := by
  rw [StateT.run_bind, ExceptT.run_bind, QuantumComp₂.bind_eq, QuantumComp₂.bind_assoc]
  congr 1
  funext r
  rcases r with e | ⟨b, n'⟩
  · exact QuantumComp₂.pure_bind _ _
  · rfl

/-- A program lifted into the block monad runs and succeeds, keeping the count. -/
theorem blockM_run_lift {β : Type} (y : QComp (gameSpec B) W W β) (n : ℕ) :
    ((StateT.lift (ExceptT.lift y) : BlockM B W β).run n).run =
      y.bind fun b => QuantumComp₂.pure (.ok (b, n)) := by
  rw [StateT.run_lift, ExceptT.run_bind_lift, QuantumComp₂.bind_eq]
  rfl

/-- A signing request below the limit is a call of `sign m`; at the limit the block ends with
`lost`. -/
theorem blockImpl_run_sign (m : Message) (n : ℕ) :
    ((blockImpl B W (.inr m)).run n).run = if n < signatureLimit then
      (signCall B W m).bind fun r => match r with
        | .reply σ => QuantumComp₂.pure (.ok (σ, n + 1))
        | .overflow => QuantumComp₂.pure (.error .overflow)
    else QuantumComp₂.pure (.error .lost) := by
  simp only [blockImpl, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hn : n < signatureLimit
  · simp only [hn, ↓reduceIte, StateT.run_bind_lift, ExceptT.run_bind_lift, QuantumComp₂.bind_eq]
    congr 1
    funext r
    rcases r with σ | _
    · rfl
    · rfl
  · simp only [hn, ↓reduceIte]
    rfl

/-- A coin of a block is a coin of the compiled program. -/
theorem blockImpl_coin (m : ℕ) :
    blockImpl B W (.inl (.inl m)) = StateT.lift (ExceptT.lift (QComp.coinImpl (gameSpec B) W m)) :=
  rfl

/-- A Keccak-256 call of a block is a basis call on `direct`, read to its low part. -/
theorem blockImpl_keccak (b : HashInput) :
    blockImpl B W (.inl (.inr (.inl b))) =
      StateT.lift (ExceptT.lift (lowAnswer <$> directCall B W .keccak b)) :=
  rfl

/-- A SHAKE256 call of a block is a basis call on `direct`. -/
theorem blockImpl_shake (b : HashInput) :
    blockImpl B W (.inl (.inr (.inr b))) = StateT.lift (ExceptT.lift (directCall B W .shake b)) :=
  rfl

/-- Against the fixed steps of `d`, a classical hash call on `direct` at an input within the window
continues with the full-width answer of the table of `d` at the input's cell. -/
theorem leafMass_directCall_bind (d : RealReg B) (t : Tag) (b : HashInput) (hb : b.length ≤ B)
    (k : ShakeOutput → QComp (gameSpec B) W W Outcome) (h : SlotHistory)
    (ρ : SubState (W × QReg.of Unit)) (f : SlotHistory → Outcome → ℝ≥0∞) :
    leafMass recordReply (SubState.basis ()) (fun _ => realFixedStep d)
      ((directCall B W t b).bind k) h ρ f =
    leafMass recordReply (SubState.basis ()) (fun _ => realFixedStep d)
      (k (d.2 (domCell B t b))) h ρ f := by
  have H := leafMass_callBasis_bind (spec := gameSpec B) recordReply (SubState.basis ())
    (fun _ => realFixedStep d) GamePort.direct W ((windowPort B t b, 0) : Port B × ShakeOutput)
    (fun (o : Port B × ShakeOutput) _ => o.2) k h ρ f (cellXor (wideRead d.2)) ()
    (realFixedStep_direct d)
  erw [cellXor_apply_zero] at H
  rw [recordReply_direct, wideRead, windowCell_windowPort t hb] at H
  exact H

/-- Against the fixed steps of `d`, a signing request continues with the signature on the table of
`d`, appended to the signing history. -/
theorem leafMass_signCall_bind (d : RealReg B) (m : Message)
    (k : SignReply → QComp (gameSpec B) W W Outcome) (h : SlotHistory)
    (ρ : SubState (W × QReg.of Unit)) (f : SlotHistory → Outcome → ℝ≥0∞) :
    leafMass recordReply (SubState.basis ()) (fun _ => realFixedStep d)
      ((signCall B W m).bind k) h ρ f =
    leafMass recordReply (SubState.basis ()) (fun _ => realFixedStep d)
      (k (.reply (signAt d.2 d.keys.2 m))) ⟨h.log ++ [⟨m, signAt d.2 d.keys.2 m⟩]⟩ ρ f :=
  leafMass_callBasis_bind (spec := gameSpec B) recordReply (SubState.basis ())
    (fun _ => realFixedStep d) (.sign m) W () (fun _ (r : SignReply) => r) k h ρ f
    (Equiv.refl Unit) (.reply (signAt d.2 d.keys.2 m)) (realFixedStep_sign d m)

/-- **A classical block on a fixed register value.** Against the fixed steps of `d`, a block run
from `n ≤ signatureLimit` requests and continued by `K` is the evaluation of the block on the
table of `d`: a run whose log keeps the count within `signatureLimit` continues with its result,
its count and its log appended to the history; a longer run ends with `lost`, of no mass. -/
theorem leafMass_block (d : RealReg B) {α : Type} (calls : OracleComp (HashWorld + SigningSpec) α)
    (hfit : Fits B calls) (K : Except Outcome (α × ℕ) → QComp (gameSpec B) W W Outcome)
    (ρ : SubState (W × QReg.of Unit)) (f : SlotHistory → Outcome → ℝ≥0∞)
    (hK : ∀ h, leafMass recordReply (SubState.basis ()) (fun _ => realFixedStep d)
      (K (.error .lost)) h ρ f = 0)
    (n : ℕ) (hn : n ≤ signatureLimit) (h : SlotHistory) :
    leafMass recordReply (SubState.basis ()) (fun _ => realFixedStep d)
        ((((simulateQ (blockImpl B W) calls).run n).run).bind K) h ρ f =
      observeAt d.2 (runBlock d.keys.2 calls) fun z =>
        if n + z.2.length ≤ signatureLimit then
          leafMass recordReply (SubState.basis ()) (fun _ => realFixedStep d)
            (K (.ok (z.1, n + z.2.length))) ⟨h.log ++ z.2⟩ ρ f
        else 0 := by
  induction calls using OracleComp.inductionOn generalizing n h with
  | pure a =>
    rw [observeAt_runBlock_pure, simulateQ_pure]
    simp only [List.length_nil, add_zero, hn, ↓reduceIte, List.append_nil]
    simp only [StateT.run_pure, ExceptT.run_pure, QuantumComp₂.pure_eq, QuantumComp₂.pure_bind]
  | query_bind t mx ih =>
    unfold Fits at hfit
    rw [allQueriesSatisfy_query_bind_iff] at hfit
    rw [simulateQ_bind, simulateQ_spec_query, blockM_run_bind_bind]
    rcases t with (m | b | b) | m
    · rw [blockImpl_coin, blockM_run_lift, QuantumComp₂.bind_assoc, leafMass_coin_bind,
        observeAt_runBlock_coin]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [QuantumComp₂.pure_bind]
      exact congrArg (_ * ·) (ih i (hfit.2 i) n hn h)
    · rw [blockImpl_keccak, blockM_run_lift, QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure,
        QuantumComp₂.bind_assoc, QuantumComp₂.bind_assoc,
        leafMass_directCall_bind d .keccak b hfit.1]
      simp only [QuantumComp₂.pure_bind]
      erw [observeAt_runBlock_hash _ _ _ (.inl b)]
      exact ih _ (hfit.2 _) n hn h
    · rw [blockImpl_shake, blockM_run_lift, QuantumComp₂.bind_assoc,
        leafMass_directCall_bind d .shake b hfit.1, QuantumComp₂.pure_bind]
      erw [observeAt_runBlock_hash _ _ _ (.inr b)]
      exact ih _ (hfit.2 _) n hn h
    · rw [blockImpl_run_sign, observeAt_runBlock_sign]
      split_ifs with hl
      · rw [QuantumComp₂.bind_assoc, leafMass_signCall_bind, QuantumComp₂.pure_bind]
        have hh := ih (signAt d.2 d.keys.2 m) (hfit.2 _) (n + 1) hl
          ⟨h.log ++ [⟨m, signAt d.2 d.keys.2 m⟩]⟩
        simp only [List.length_cons, List.append_assoc, List.singleton_append,
          show ∀ k, n + 1 + k = n + (k + 1) by intro k; omega] at hh ⊢
        exact hh
      · rw [QuantumComp₂.pure_bind]
        have bad (z : α × QueryLog SigningSpec) : ¬n + (z.2.length + 1) ≤ signatureLimit := by
          omega
        simp only [hK, List.length_cons, bad, ↓reduceIte]
        simp [observeAt]

end blockRun

/-! ## The completed program on the fixed table -/

omit [Params] in
/-- Beside the trivial register, the branch `some i` of a completed instrument acts as the branch
`i` of the instrument. -/
theorem post_complete_prod_unit {A C ι : Type} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C] [Fintype ι] (op : SubInstrument A C ι)
    (σ : SubState C) (ρ : SubState A) (i : ι) :
    (((op.complete σ).frame Unit).post (ρ.prod (SubState.basis ())) (some i)) =
      (op.post ρ i).prod (SubState.basis ()) := by
  apply SubState.ext
  ext ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
  have he : (ρ.prod (SubState.basis ())).matrix.submatrix (·, ()) (·, ()) = ρ.matrix := by
    ext a b
    simp [SubState.matrix_prod, SubState.matrix_basis]
  rw [DSubInstrument.matrix_post, DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply,
    SubInstrument.complete_branch_some]
  erw [he]
  simp only [SubState.matrix_prod, DSubInstrument.matrix_post, Matrix.kroneckerMap_apply,
    SubState.matrix_basis]
  simp

omit [Params] in
/-- Preparing `ρ` from the trivial register's basis state gives `ρ`. -/
theorem prepare_unit {C : Type} [Fintype C] (ρ : SubState C) :
    (prepare ρ).post (SubState.basis ()) () = ρ := by
  apply SubState.ext
  rw [DSubInstrument.matrix_post]
  change MatrixMap.measurePrepare 1 ρ.matrix (SubState.basis ()).matrix = _
  rw [MatrixMap.measurePrepare_apply, one_mul, SubState.trace_basis, one_smul]

/-- Against the fixed steps of `d`, a coherent call on `direct` beside the trivial register is the
coherent call with the full-width answers of the table of `d`, framed by the adversary's memory. -/
theorem post_queryStep_direct (d : RealReg B) (ρ : SubState (Workspace B E)) :
    ((QuantumRuntime.mk (spec := gameSpec B) (QReg.of Unit) (SubState.basis ())
        (realFixedStep d)).queryStep
      (A := QReg.of (Workspace B E)) GamePort.direct (QReg.of E) (Equiv.refl _)).post
        (ρ.prod (SubState.basis ())) () =
      (((SubInstrument.relabel (queryPerm (wideRead d.2))).frame E).post ρ ()).prod
        (SubState.basis ()) := by
  apply SubState.ext
  ext x y
  erw [DSubInstrument.matrix_post, QuantumRuntime.queryStep_branch_apply,
    SubInstrument.relabel_branch_apply, Matrix.submatrix_apply, DSubInstrument.branch_frame_apply,
    MatrixMap.amplify_apply, SubInstrument.relabel_branch_apply]
  erw [SubState.matrix_prod, SubState.matrix_prod, DSubInstrument.matrix_post,
    DSubInstrument.branch_frame_apply, Matrix.kroneckerMap_apply, MatrixMap.amplify_apply,
    SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply]
  rfl

omit [DecidableEq E] in
/-- A program evaluated from a signing log longer than `signatureLimit` never wins: signing logs
only grow, and a win needs a log of at most `signatureLimit` requests. -/
theorem evalAt_eq_zero_of_signatureLimit_lt (d : RealReg B) (p : Program B E)
    (log : QueryLog SigningSpec) (h : signatureLimit < log.length) (ρ : SubState (Workspace B E)) :
    p.evalAt d.2 (wideRead d.2) d.keys.1 d.keys.2 wins log ρ = 0 := by
  induction p generalizing log ρ with
  | finish g =>
    have hn : ¬ SigningTranscript.Valid log := Nat.not_le_of_gt h
    simp [Program.evalAt, wins, hn]
  | block calls fits next ih =>
    rw [Program.evalAt]
    unfold observeAt
    refine tsum_eq_zero_iff.mpr ?_
    intro z
    dsimp only
    rw [ih z.1 _ (by rw [List.length_append]; omega), mul_zero]
  | hash next ih => exact ih log h _
  | act op next ih =>
    rw [Program.evalAt]
    exact Finset.sum_eq_zero fun i _ => ih i log h _

/-- Against the fixed steps of `d`, the win mass of a compiled program run from a signing log of
at most `signatureLimit` requests is the program's fixed-table evaluation with the full-width
coherent answers. -/
theorem leafMass_compileProgram (d : RealReg B) (p : Program B E) (log : QueryLog SigningSpec)
    (hn : log.length ≤ signatureLimit) (ρ : SubState (Workspace B E)) :
    leafMass recordReply (SubState.basis ()) (fun _ => realFixedStep d)
      (compileProgram d.keys.1 p log.length) ⟨log⟩ (ρ.prod (SubState.basis ()))
      (fun h o => if o.win h then 1 else 0) =
    p.evalAt d.2 (wideRead d.2) d.keys.1 d.keys.2 wins log ρ := by
  induction p generalizing log ρ with
  | finish g =>
    rw [compileProgram, QuantumComp₂.map_eq, QuantumComp₂.map_eq_bind_pure,
      leafMass_toQuantumAt_verifyImpl, leafMass_pure, SubState.trace_re_prod,
      SubState.trace_basis, Complex.one_re, mul_one]
    rfl
  | block calls fits next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq, leafMass_block d calls fits _ _ _ _ _ hn,
      Program.evalAt]
    · apply congrArg (observeAt d.2 (runBlock d.keys.2 calls))
      funext z
      split
      · rename_i h
        have hv : (log ++ z.2).length ≤ signatureLimit := by simpa using h
        have hh := ih z.1 (log ++ z.2) hv ρ
        rw [List.length_append] at hh
        exact hh
      · exact (evalAt_eq_zero_of_signatureLimit_lt d _ _
          (by rw [List.length_append]; omega) _).symm
    · intro h
      simp only [QuantumComp₂.pure_eq, leafMass_pure, Outcome.win, Bool.false_eq_true,
        ↓reduceIte, mul_zero]
  | hash next ih =>
    let : Unique ((gameSpec B).Result .direct) := inferInstanceAs (Unique Unit)
    erw [compileProgram, leafMass_queryBind, tsum_fintype, Fintype.sum_unique]
    erw [post_queryStep_direct]
    exact ih log hn _
  | act op next ih =>
    rw [compileProgram, QuantumComp₂.bind_eq, leafMass_act_bind, tsum_fintype,
      Fintype.sum_option, Program.evalAt]
    simp only [QuantumComp₂.pure_eq, leafMass_pure, Outcome.win, Bool.false_eq_true,
      ↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [post_complete_prod_unit op]
    exact ih i log hn _

/-- **Compilation, truncation and completion on a fixed table.** The win mass of the compiled game
against the fixed runtime of `d` is the fixed-table evaluation of the widened program with the
full-width coherent answers: classical blocks become basis calls and signing requests, the request
past `signatureLimit` loses (a log longer than `signatureLimit` never wins), and the loss branches
of the completed instruments carry no win. -/
theorem fixedMass_compile (a : Adversary B E) (d : RealReg B) :
    fixedMass d Outcome.win (compile a d.keys.1) =
      (a.widen.main d.keys.1).evalAt d.2 (wideRead d.2) d.keys.1 d.keys.2 wins []
        a.widen.initial := by
  rw [fixedMass_eq_leafMass, compile, leafMass_act_bind, tsum_fintype, Fintype.sum_option,
    Fintype.sum_unique]
  simp only [leafMass_pure, Outcome.win, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
  erw [post_complete_prod_unit, prepare_unit]
  exact leafMass_compileProgram d _ [] (Nat.zero_le _) _

/-- **H1: compilation is exact.** The wide game of the widened adversary is the real game of the
compiled, truncated and completed program. -/
theorem wideAdvantage_widen_eq_real (a : Adversary B E) : wideAdvantage a.widen = P_real a := by
  rw [P_real_eq_sum_fixedMass, wideAdvantage, fixedExperiment]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [fixedMass_compile]
  rfl

/-- **H0, H1: the compiled game is exact.** At the shape of the two keys, the advantage of `a` is
the win mass of the real game `C`, the compiled, truncated and completed program of the widened
adversary under the purified uniform table. -/
theorem advantage_eq_real (shape : KeyShape) (a : Adversary B E) : advantage a = P_real a :=
  (advantage_widen shape a).trans (wideAdvantage_widen_eq_real a)

end leanSphincs.QuantumProof
