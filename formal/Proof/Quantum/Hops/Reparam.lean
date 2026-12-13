/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Compile

/-!
# Reparametrization by two families of hidden inputs

For a fixed master seed, exchange the Keccak cells first. The PRF key controls this
exchange and is stored in a SHAKE label, so the exchange preserves its control.
Exchange the SHAKE cells second. Both transformations are permutations of the
product of a label table and a base table.
-/

@[expose] public section
open OracleSpec Quantum
open scoped ENNReal Kronecker

namespace leanSphincs.QuantumProof.Reparam
open QuantumGame

noncomputable section

section Exchange
variable {I J Y : Type} (route : I → Option J)

def move (x : (J → Y) × (I → Y)) : (J → Y) × (I → Y) := by
  classical
  exact (fun j => if h : ∃ i, route i = some j then x.2 h.choose else x.1 j,
    fun i => match route i with
      | none => x.2 i
      | some j => x.1 j)

def Unique : Prop := ∀ i k j, route i = some j → route k = some j → i = k

theorem left (x : (J → Y) × (I → Y)) (j : J) (h : ∀ i, route i ≠ some j) :
    (move route x).1 j = x.1 j := by simp [move, show ¬∃ i, route i = some j by simpa]

theorem twice (hu : Unique route) : Function.Involutive (move (Y := Y) route) := by
  classical
  intro x
  apply Prod.ext
  · funext j
    by_cases h : ∃ i, route i = some j
    · simp [move, h, h.choose_spec]
    push Not at h
    rw [left route _ j h, left route _ j h]
  · funext i
    cases e : route i with
    | none => simp [move,e]
    | some j =>
      have h : ∃ k, route k = some j := ⟨i,e⟩
      simp [move, e, h, hu h.choose i j h.choose_spec e]

end Exchange

variable {B : ℕ}

def shake (s : MasterSeed) : AnalysisDom B → Option Role
  | (.shake,x) => keyedRole s 0 (.shake,x)
  | _ => none

def keccak (k : HashOutput) : AnalysisDom B → Option Role
  | (.keccak,x) => keyedRole 0 k (.keccak,x)
  | _ => none

theorem shake_unique (s : MasterSeed) : Unique (shake (B := B) s) := by
  rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩ j hx hy <;> simp only [shake, keyedRole] at hx hy <;> try contradiction
  split at hx <;> try contradiction
  split at hy <;> try contradiction
  rename_i h g
  have e := Sum.inl.inj (Option.some.inj (hx.trans hy.symm))
  congr 1
  apply Address.bytes_injective
  apply List.ext_getElem (h.1.trans g.1.symm)
  intro i ix iy
  by_cases hi : i < 40
  · have hxy := congrFun e ⟨i,hi⟩
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ix,
      List.getElem?_eq_getElem iy, Option.getD_some] using hxy
  have he := congrArg (fun b : List UInt8 => b[i-40]?) (h.2.trans g.2.symm)
  simp only [List.getElem?_drop, show 40+(i-40)=i by omega, List.getElem?_eq_getElem ix,
    List.getElem?_eq_getElem iy, Option.some.injEq] at he
  exact he

theorem keccak_unique (k : HashOutput) : Unique (keccak (B := B) k) := by
  rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩ j hx hy <;> simp only [keccak, keyedRole] at hx hy <;> try contradiction
  split at hx <;> try contradiction
  split at hy <;> try contradiction
  rename_i h g
  have e := Sum.inr.inj (Option.some.inj (hx.trans hy.symm))
  congr 1
  apply Address.bytes_injective
  apply List.ext_getElem (h.1.trans g.1.symm)
  intro i ix iy
  by_cases hi : i < 32
  · have he := congrArg (fun b : List UInt8 => b[i]?) (h.2.trans g.2.symm)
    simpa only [List.getElem?_take, hi, ↓reduceIte, List.getElem?_eq_getElem ix,
      List.getElem?_eq_getElem iy, Option.some.injEq] using he
  have hxy := congrFun e ⟨i-32, by have := h.1; omega⟩
  simpa only [show 32+(i-32)=i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ix,
    List.getElem?_eq_getElem iy, Option.getD_some] using hxy

variable [Params]

abbrev Pair (B : ℕ) := (Role → ShakeOutput) × Eager.Table B

theorem shake_label (t : Pair B) (k : HashOutput) (j : Fin 40 → UInt8) :
    (move (keccak k) t).1 (.inl j) = t.1 (.inl j) := by
  apply left
  rintro ⟨(_|_),a⟩ <;> simp only [keccak, keyedRole] <;> simp

def moveKeccak (t : Pair B) : Pair B := move (keccak (keyPrf (t.1 keysRole))) t

theorem moveKeccak_twice : Function.Involutive (moveKeccak (B := B)) := by
  intro t
  unfold moveKeccak
  rw [show (move (keccak (keyPrf (t.1 keysRole))) t).1 keysRole =
    t.1 keysRole from shake_label _ _ _]
  exact twice _ (keccak_unique _) _

def exchange (s : MasterSeed) : Equiv.Perm (Pair B) :=
  moveKeccak_twice.toPerm.trans (Function.Involutive.toPerm _ (twice _ (shake_unique s)))

theorem exchange_view (s : MasterSeed) (t : Pair B) :
    (exchange s t).2 = honestTable s t.1 t.2 := by
  funext y
  change (move (shake s) (moveKeccak t)).2 y = _
  rcases y with ⟨(_|_),x⟩
  · simp only [move, shake, moveKeccak, keccak, keyedRole, honestTable]
    split_ifs <;> rfl
  · have fix (j : Fin 40 → UInt8) :
        (moveKeccak t).1 (.inl j) = t.1 (.inl j) := shake_label _ _ _
    by_cases h : x.bytes.length = 72 ∧ x.bytes.drop 40 = bytesLE 32 s
    · simp only [honestTable, shake, keyedRole, move, h]
      exact fix _
    · simp only [honestTable, shake, keyedRole, move, h, ↓reduceIte, moveKeccak, keccak]

theorem view_law (f : RealReg B → ℝ≥0∞) :
    Eager.mean (fun d : SeededReg B => f (d.1,d.view)) = Eager.mean f := by
  rw [Eager.mean_prod, Eager.mean_prod f]
  apply congrArg Eager.mean
  funext s
  let g := fun t : Pair B => f (s,t.2)
  have e : Eager.mean (fun t => g (exchange s t)) = Eager.mean g :=
    Equiv.sum_comp (exchange s) (fun t => (Fintype.card (Pair B) : ℝ≥0∞)⁻¹ * g t)
  change Eager.mean (fun t : Pair B => f (s, honestTable s t.1 t.2)) = _
  simp_rw [← exchange_view]
  rw [e, Eager.mean_prod]
  exact Eager.mean_const (α := Role → ShakeOutput)
    (Eager.mean (fun t : Eager.Table B => f (s,t)))

/-- The seeded register as a fixed value of the real runtime. -/
def project (d : SeededReg B) : RealReg B := (d.1,d.view)

theorem step (d : SeededReg B) (pk : PublicKey) (h : SlotHistory)
    (i : GamePort) (r : (gameSpec B).Result i) :
    (realFixedStep (project d) i).branch r ∘ₗ (readAt (SeededReg B) d).amplifyLeft _ =
      (readAt (SeededReg B) d).amplifyLeft _ ∘ₗ
        ((seededRuntime B false).step pk h i).branch r := by
  cases i with
  | direct =>
    exact readAt_intertwines_xorPerm (fun d : SeededReg B => fun x : Port B =>
      d.view (windowCell x)) d r
  | ver => exact readAt_intertwines_xorPerm (fun d : SeededReg B => d.view) d r
  | sign m =>
    exact readAt_intertwines_fiberMeasure (fun d : SeededReg B => d.reply m)
      (g := SignReply.reply) (fun _ _ e => SignReply.reply.inj e) d r

variable {E : Type} [Fintype E] [DecidableEq E]

theorem reparam_mass (a : Adversary B E) :
    P_reparam a = Eager.mean (fun d : SeededReg B =>
      fixedMass (project d) Outcome.win (compile a (project d).keys.1)) := by
  have hfix (pk : PublicKey) := QuantumRuntime.eventMass_eq_sum_fixed
    (I := LocalSig.Interp.instruments) (localHistory := fun _ _ h => h)
    (queryHistory := recordReply) (fun b => Outcome.win b.2.2.2 b.1)
    ((seededRuntime B false).step pk) (fun d _ => realFixedStep (project d))
    (fun d h i r => step d pk h i r) ((seededRuntime B false).init pk)
    (compile a pk) ⟨[]⟩ (SubState.basis ()).posSemidef
  calc P_reparam a
      = ∑' pk, ∑ d : SeededReg B,
          ENNReal.ofReal (((seededRuntime B false).init pk).matrix d d).re *
          fixedMass (project d) Outcome.win (compile a pk) := tsum_congr fun pk => hfix pk
    _ = ∑ d : SeededReg B, ∑' pk,
          ENNReal.ofReal (((seededRuntime B false).init pk).matrix d d).re *
          fixedMass (project d) Outcome.win (compile a pk) :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ = _ := by
      unfold Eager.mean
      apply Finset.sum_congr rfl
      intro d _
      rw [tsum_eq_single d.keys.1 fun pk hpk => ?_]
      · change ENNReal.ofReal ((keygenFiber (fun x : SeededReg B => x.keys.1) d.keys.1).matrix d d).re * _ = _
        rw [matrix_keygenFiber_apply_self, ite_eq_left rfl, ← Complex.ofReal_natCast,
          ← Complex.ofReal_inv, Complex.ofReal_re, ENNReal.ofReal_inv_of_pos
            (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
        rfl
      · change ENNReal.ofReal ((keygenFiber (fun x : SeededReg B => x.keys.1) pk).matrix d d).re * _ = 0
        rw [matrix_keygenFiber_apply_self, ite_eq_right (Ne.symm hpk)]
        simp

/-- Exact equality of the compiled real and reparametrized games. -/
theorem real_eq_reparam (a : Adversary B E) : P_real a = P_reparam a := by
  rw [P_real_eq_sum_fixedMass, reparam_mass]
  exact (view_law (fun d : RealReg B => fixedMass d Outcome.win (compile a d.keys.1))).symm

end
end leanSphincs.QuantumProof.Reparam
