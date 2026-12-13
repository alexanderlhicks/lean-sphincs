/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Compile

/-!
# Runtimes that read a classical register

A game runtime whose register is a finite type `A`, whose `direct` and `ver` tables, signer
replies and key generation are functions of the register's basis value, and whose initial substate
is the key-generation fiber of the uniform superposition (`viewRuntime`), uses the register only as
a computational-basis control. Its event mass is the uniform average over the register values `d`
of the event mass of the compiled game, against the public key of `d`, under the fixed steps that
read the classical view of `d` (`eventMass_viewRuntime`): reading the register at `d` intertwines
each step with the fixed step of the view (`step_intertwines_viewRuntime`), and the diagonal of the
key-generation fiber is `|A|⁻¹` on the values with that public key.

The real game and the seeded games are such runtimes (`realRuntime_eq_viewRuntime`,
`seededRuntime_eq_viewRuntime`).

## Main definitions

* `ClassicalView B`: a public key, the `direct` and `ver` tables and the signer's replies.
* `ClassicalView.step`, `ClassicalView.run`, `ClassicalView.mass`: the fixed steps of a view over
  the trivial register, the history run of a compiled program against them, and the mass of an
  event of that run.
* `viewRuntime v`: the runtime on the register `A` reading the view `v d` of its basis value `d`.
-/

@[expose] public section

open OracleComp OracleSpec Quantum Matrix
open scoped ENNReal Kronecker

namespace leanSphincs.QuantumProof

variable [Params]

open QuantumGame

variable {B : ℕ}

/-! ## Classical views and their fixed runs -/

/-- What the steps of a runtime read from one basis value of its register: the public key that
key generation outputs, the tables of the `direct` and `ver` ports, and the signer's reply to each
message. -/
structure ClassicalView (B : ℕ) where
  /-- The public key of key generation. -/
  publicKey : PublicKey
  /-- The table of the `direct` port, on the window. -/
  direct : Port B → ShakeOutput
  /-- The table of the `ver` port, on the analysis domain. -/
  ver : AnalysisDom B → ShakeOutput
  /-- The signer's reply to each message. -/
  reply : Message → Option Signature

namespace ClassicalView

variable (v : ClassicalView B)

/-- The steps of a view over the trivial register: `direct` and `ver` XOR the answers of its
tables, and a signing request returns its reply. -/
noncomputable def step :
    ∀ i : GamePort, SubInstrument ((gameSpec B).In i × QReg.of Unit)
      ((gameSpec B).Out i × QReg.of Unit) ((gameSpec B).Result i)
  | .direct => SubInstrument.relabel (xorPerm fun (_ : Unit) x => v.direct x)
  | .sign m => (SubInstrument.pure (.reply (v.reply m)) : SubInstrument Unit Unit SignReply).reindex
      (Equiv.uniqueProd Unit Unit).symm (Equiv.uniqueProd Unit Unit).symm
  | .ver => SubInstrument.relabel (xorPerm fun (_ : Unit) y => v.ver y)

open Classical in
/-- A constant reply over the trivial registers has the identity Kraus operator at its outcome and
zero elsewhere. -/
private theorem branch_reindex_pure_unit (a r : SignReply) :
    ((SubInstrument.pure a : SubInstrument Unit Unit SignReply).reindex
      (Equiv.uniqueProd Unit Unit).symm (Equiv.uniqueProd Unit Unit).symm).branch r =
      MatrixMap.conj (if r = a then (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) else 0) := by
  refine LinearMap.ext fun N => ?_
  rw [SubInstrument.branch_reindex_apply]
  by_cases hr : r = a
  · subst hr
    simp only [SubInstrument.branch_pure_self, ↓reduceIte, MatrixMap.conj_one]
    ext ⟨⟩ ⟨⟩
    rfl
  · simp only [SubInstrument.branch_pure_of_ne hr, hr, ↓reduceIte, MatrixMap.conj_zero]
    rfl

open Classical in
/-- The Kraus operator of each outcome of the steps of a view: the table oracles of the `direct`
and `ver` tables, and for a signing request the identity at the view's reply and zero elsewhere. -/
noncomputable def kraus : ∀ i : GamePort, (gameSpec B).Result i →
    Matrix ((gameSpec B).Out i × QReg.of Unit) ((gameSpec B).In i × QReg.of Unit) ℂ
  | .direct, _ => tableOracle (Y := XorWord shakeOutputBits) fun (_ : Unit) x => v.direct x
  | .sign m, r => if r = .reply (v.reply m) then 1 else 0
  | .ver, _ => tableOracle (Y := XorWord shakeOutputBits) fun (_ : Unit) y => v.ver y

/-- Each branch of the steps of a view is the Kraus map of its operator. -/
theorem branch_step (i : GamePort) (r : (gameSpec B).Result i) :
    (v.step i).branch r = MatrixMap.conj (v.kraus i r) := by
  cases i with
  | direct => exact branch_relabel_xorPerm (fun (_ : Unit) x => v.direct x) r
  | ver => exact branch_relabel_xorPerm (fun (_ : Unit) y => v.ver y) r
  | sign m => exact branch_reindex_pure_unit _ _

/-- The history run of a compiled program against the fixed steps of a view, from an empty
signing log. -/
noncomputable def run {W : QReg} (x : QComp (gameSpec B) (QReg.of Unit) W Outcome) :=
  QuantumRuntime.runWithRuntimeHistory LocalSig.Interp.instruments (fun _ _ h => h) recordReply
    (SubState.basis ()) (fun _ => v.step) x ⟨[]⟩

/-- The mass of an event of the outcome and the final signing history in the run of a compiled
program against the fixed steps of a view, from the trivial input. -/
noncomputable def mass {W : QReg} (event : Outcome → SlotHistory → Bool)
    (x : QComp (gameSpec B) (QReg.of Unit) W Outcome) : ℝ≥0∞ :=
  ∑' b, if event b.2.2.2 b.1 then
    ENNReal.ofReal ((v.run x).branch b
      ((SubState.basis ()).matrix ⊗ₖ (SubState.basis ()).matrix)).trace.re
  else 0

end ClassicalView

/-! ## Runtimes reading a classical register -/

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

variable (B) in
/-- The runtime on the register `A` that reads the view `v d` of the register's basis value `d`:
its initial substate is the key-generation fiber of the uniform superposition, `direct` and `ver`
XOR the tables of `v d`, and the signer measures the reply of `v d`. -/
noncomputable def viewRuntime (v : A → ClassicalView B) : GameRuntime B where
  D := QReg.of A
  init := keygenFiber fun d => (v d).publicKey
  direct _ _ d := (v d).direct
  ver _ _ d := (v d).ver
  sign _ _ m := (fiberMeasure fun d => (v d).reply m).map .reply

/-- The diagonal of the key-generation fiber of the uniform superposition: `|A|⁻¹` on the values
whose public key is `pk`, zero elsewhere. -/
theorem keygenFiber_matrix_apply_self (pkOf : A → PublicKey) (pk : PublicKey) (d : A) :
    (keygenFiber pkOf pk).matrix d d = if pkOf d = pk then ((Fintype.card A : ℂ))⁻¹ else 0 :=
  matrix_keygenFiber_apply_self pkOf pk d

/-- Reading the register at `d` turns each step of `viewRuntime v` into the fixed step of the view
`v d`: the register is a computational-basis control. -/
theorem step_intertwines_viewRuntime (v : A → ClassicalView B) (d : A) (pk : PublicKey)
    (h : SlotHistory) (i : GamePort) (r : (gameSpec B).Result i) :
    ((v d).step i).branch r ∘ₗ (readAt A d).amplifyLeft _ =
      (readAt A d).amplifyLeft _ ∘ₗ ((viewRuntime B v).step pk h i).branch r := by
  cases i with
  | direct => exact readAt_intertwines_xorPerm (fun d => (v d).direct) d r
  | ver => exact readAt_intertwines_xorPerm (fun d => (v d).ver) d r
  | sign m =>
    exact readAt_intertwines_fiberMeasure (fun d => (v d).reply m)
      (fun _ _ h => SignReply.reply.inj h) d r

/-- **A classically read register is a uniform average.** The event mass of `viewRuntime v` is
the average over the uniform register value `d` of the event mass of the compiled game against
the public key of `d`, under the fixed steps of the view `v d`. -/
theorem eventMass_viewRuntime {E : Type} [Fintype E] [DecidableEq E] (v : A → ClassicalView B)
    (event : Outcome → SlotHistory → Bool) (a : Adversary B E) :
    (viewRuntime B v).eventMass event a =
      Eager.mean fun d => (v d).mass event (compile a (v d).publicKey) := by
  have hpk : ∀ pk, (∑' b, if event b.2.2.2 b.1 then
      ENNReal.ofReal (((viewRuntime B v).run pk (compile a pk)).branch b
        ((SubState.basis ()).matrix ⊗ₖ ((viewRuntime B v).init pk).matrix)).trace.re
      else 0) =
      ∑' d, if (v d).publicKey = pk then
        (Fintype.card A : ℝ≥0∞)⁻¹ * (v d).mass event (compile a pk) else 0 := fun pk => by
    refine (QuantumRuntime.eventMass_eq_sum_fixed (win := fun b => event b.2.2.2 b.1)
      (s := (viewRuntime B v).step pk) (fixed := fun d _ => (v d).step)
      (hfixed := fun d h i r => step_intertwines_viewRuntime v d pk h i r)
      (σ := (viewRuntime B v).init pk) (x := compile a pk) (h := ⟨[]⟩)
      (SubState.basis ()).posSemidef).trans ?_
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun (d : A) _ => ?_
    change ENNReal.ofReal ((keygenFiber (fun d => (v d).publicKey) pk).matrix d d).re *
      (v d).mass event (compile a pk) = _
    rw [matrix_keygenFiber_apply_self]
    by_cases hd : (v d).publicKey = pk
    · simp only [hd, ite_true]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
    · simp [hd]
  simp only [GameRuntime.eventMass, hpk]
  rw [tsum_comm, tsum_fintype, Eager.mean]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [tsum_eq_single (v d).publicKey fun pk hpk => by simp [Ne.symm hpk]]
  simp

/-! ## The real and seeded games -/

/-- The classical view of a register of the real game: key generation, both ports and the signer
read the table, and the keys are generated from the seed. -/
def realView (d : MasterSeed × (AnalysisDom B → ShakeOutput)) : ClassicalView B where
  publicKey := (keygenAt d.2 d.1).1
  direct x := d.2 (windowCell x)
  ver := d.2
  reply m := signAt d.2 (keygenAt d.2 d.1).2 m

/-- The real game reads its register classically, through `realView`. -/
theorem realRuntime_eq_viewRuntime : realRuntime B = viewRuntime B realView :=
  rfl

/-- The classical view of a register of the seeded games: key generation, `ver` and the signer
read the honest view, and `direct` reads the base table when `disconnect` holds. -/
def seededView (disconnect : Bool) (d : SeededReg B) : ClassicalView B where
  publicKey := d.keys.1
  direct x := if disconnect then d.2.2 (windowCell x) else d.view (windowCell x)
  ver := d.view
  reply := d.reply

/-- The seeded games read their register classically, through `seededView`. -/
theorem seededRuntime_eq_viewRuntime (disconnect : Bool) :
    seededRuntime B disconnect = viewRuntime B (seededView disconnect) :=
  rfl

/-- Without disconnection, the view of a seeded register is the real view of its seed and honest
view. -/
theorem seededView_false (d : SeededReg B) : seededView false d = realView (d.1, d.view) :=
  rfl

end leanSphincs.QuantumProof
