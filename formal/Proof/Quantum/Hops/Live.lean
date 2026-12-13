/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Prefix

/-!
# Occupancy of unsigned digest cells

For a fixed public key the digest slices of distinct messages are disjoint.
The signer and the interval permutation commute with the occupation projector
of every digest cell outside the current message's slice.
-/

@[expose] public section
open OracleComp OracleSpec Quantum Exchange SliceOccupancy Matrix
open scoped ENNReal Kronecker ComplexOrder

namespace leanSphincs.QuantumProof.ScanLayout
open Concrete QuantumGame
variable [Params] {B L : ℕ}

/-- A signing request for one message cannot touch another message's digest input. -/
theorem avoid (pk : PublicKey) {m a : Message} (hn : m ≠ a) (r : Randomness)
    (sk : Seeded.SecretKey) :
    AllQueriesSatisfy (Seeded.sign sk m : OracleComp HashesSpec (Option Signature))
      (Sum.elim (fun x => domCell B .keccak x ≠ scanCell pk a r 0) (fun _ => True)) := by
  let Q := Sum.elim (fun x : HashInput => domCell B .keccak x ≠ scanCell pk a r 0)
    (fun _ : HashInput => True)
  have other {b : HashInput} (h : b.length ≠ 132) :
      AllQueriesSatisfy (oracleHash b : OracleComp HashesSpec HashOutput) Q := by
    refine (allQueriesSatisfy_query_iff (spec := HashesSpec) (.inl _) _).2 ?_
    intro he
    change domCell B .keccak b = scanCell pk a r 0 at he
    have hb := congrArg (fun x : AnalysisDom B => x.2.bytes.length) he
    rw [ScanBank.scan_bytes, Security.messageDigestInput_length', hashBytes_eq] at hb
    by_cases hl : b.length ≤ max B 688
    · rw [domCell_of_le .keccak hl, addressOf_bytes] at hb
      exact h hb
    · simp [domCell, hl, Address.bytes] at hb
  have hd (t : Randomness) :
      AllQueriesSatisfy (messageDigestCall sk.parameter sk.root m t :
        OracleComp HashesSpec HashOutput) Q := by
    refine (allQueriesSatisfy_query_iff (spec := HashesSpec) (.inl _) _).2 ?_
    intro he
    change domCell B .keccak (messageDigestInput sk.parameter sk.root m t) = scanCell pk a r 0 at he
    have hb := congrArg (fun x : AnalysisDom B => x.2.bytes) he
    rw [domCell_of_le .keccak (by rw [Security.messageDigestInput_length', hashBytes_eq]; omega),
      addressOf_bytes, ScanBank.scan_bytes] at hb
    exact hn (Security.messageDigestInput_injective hb).2.2.1
  have loop (n : ℕ) (t : Randomness) :
      AllQueriesSatisfy (Seeded.signDigestLoop sk m n t :
        OracleComp HashesSpec (Option (Randomness × Index))) Q := by
    induction n generalizing t with
    | zero => exact allQueriesSatisfy_pure _ _
    | succ n ih =>
      rw [Seeded.signDigestLoop, Seeded.signAttempt]
      refine allQueriesSatisfy_bind (allQueriesSatisfy_bind (hd t) fun _ => ?_) fun found => ?_
      · split <;> exact allQueriesSatisfy_pure _ _
      · cases found
        · exact ih _
        · exact allQueriesSatisfy_pure _ _
  have hK : KeccakAdmits HashesSpec Q tweakLengths := fun x hx =>
    other (by simp [tweakLengths] at hx; omega)
  have hS : ShakeAdmits HashesSpec Q sk.seed := shakeAdmits_hashes fun _ _ => trivial
  have hR := other (b := randomizerHashInput sk.prf sk.parameter m)
    (by rw [(isPrfInput_randomizerHashInput _ _ _).1]; decide)
  unfold Seeded.sign deriveRandomizer
  refine allQueriesSatisfy_bind
    (allQueriesSatisfy_bind hR fun _ => allQueriesSatisfy_pure _ _) fun base => ?_
  refine allQueriesSatisfy_bind (loop _ _) fun found => ?_
  rcases found with _ | ⟨t, _⟩
  · exact allQueriesSatisfy_pure _ _
  · refine allQueriesSatisfy_bind (allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _
      fun _ => hd t) fun _ => allQueriesSatisfy_pure _ _) fun digest => ?_
    refine allQueriesSatisfy_bind (hK.forsOpen (by rfl) hS _ _ _) fun _ => ?_
    refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceDep _ fun lay =>
      hK.signLayer (by rfl) hS sk rfl _ lay) fun layers => ?_
    cases layers <;> exact allQueriesSatisfy_pure _ _

def replace (d : ExchangeReg B L) (x : Cell B L) (y : ShakeOutput) : ExchangeReg B L :=
  (layout B L).symm (Function.update (layout B L d).1 x y, (layout B L d).2)

theorem replace_view (d : ExchangeReg B L) (pk : PublicKey) (a : Message)
    (r : Randomness) (y : ShakeOutput) (w : AnalysisDom B) (hw : w ≠ scanCell pk a r 0) :
    (replace d (slice pk a r) y).1.view w = d.1.view w := by
  have lab : (replace d (slice pk a r) y).1.2.1 = d.1.2.1 := by
    funext i
    exact Function.update_of_ne (show Sum.inl i ≠ slice (B := B) (L := L) pk a r by
      simp [slice]) y (layout B L d).1
  have tab : (replace d (slice pk a r) y).1.2.2 w = d.1.2.2 w := by
    change Function.update (layout B L d).1 (slice pk a r) y (.inr (.inl w)) =
      (layout B L d).1 (.inr (.inl w))
    exact Function.update_of_ne (by simp [slice,hw]) _ _
  have seed : (replace d (slice pk a r) y).1.1 = d.1.1 := rfl
  simp only [SeededReg.view, honestTable, seed, lab, tab]

theorem replace_keys (d : ExchangeReg B L) (pk : PublicKey) (a : Message)
    (r : Randomness) (y : ShakeOutput) :
    (replace d (slice pk a r) y).1.keys = d.1.keys := by
  refine same_keys (unused_slice pk a) _ _ rfl fun x hx => ?_
  have hne : x ≠ slice pk a r := fun e => hx (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,e.symm⟩)
  simp only [replace, Equiv.apply_symm_apply, Function.update_of_ne hne]

theorem diff_cell (pk : PublicKey) {m a : Message} (hn : m ≠ a) (r t : Randomness) (i : ℕ) :
    scanCell (B := B) pk m t i ≠ scanCell pk a r 0 := by
  intro he
  have hb := congrArg (fun x : AnalysisDom B => x.2.bytes) he
  rw [ScanBank.scan_bytes, ScanBank.scan_bytes] at hb
  exact hn (Security.messageDigestInput_injective hb).2.2.1

theorem replace_stop (d : ExchangeReg B L) (pk : PublicKey) (h : SlotHistory)
    {m a : Message} (hn : m ≠ a) (r : Randomness) (y : ShakeOutput) :
    (replace d (slice pk a r) y).1.stopReply L pk h m = d.1.stopReply L pk h m := by
  have lab : (replace d (slice pk a r) y).1.2.1 = d.1.2.1 := by
    funext i
    exact Function.update_of_ne (show Sum.inl i ≠ slice (B := B) (L := L) pk a r by
      simp [slice]) y (layout B L d).1
  have landed (t : Randomness) :
      landsWithin L (replace d (slice pk a r) y).1.view pk m t = landsWithin L d.1.view pk m t := by
    unfold landsWithin
    exact congrArg (List.any (List.range L)) (funext fun i =>
      congrArg (fun v => decide (Landed (parseIndex v)))
        (replace_view d pk a r y _ (diff_cell pk hn r t i)))
  have rep : (replace d (slice pk a r) y).1.reply m = d.1.reply m := by
    rw [SeededReg.reply, SeededReg.reply, replace_keys]
    refine Deferred.simulate_eq (avoid (B := B) pk hn r d.1.keys.2)
      (replace d (slice pk a r) y).1.view d.1.view ?_
    rintro (x|x) hx
    · exact congrArg lowAnswer (replace_view d pk a r y _ hx)
    · exact replace_view d pk a r y _ (by simp [domCell, scanCell])
  rw [SeededReg.stopReply, SeededReg.stopReply, lab, landed, rep]

theorem scan_commute (pk : PublicKey) (h : SlotHistory)
    {m a : Message} (hn : m ≠ a) (r : Randomness) :
    Commute (basisMatrix (exchangeAt pk h m : Equiv.Perm (ExchangeReg B L)))
      (layoutCellOccupied MasterSeed (layout B L) (slice pk a r)) := by
  rw [exchangeAt]
  split
  · rename_i hj
    let j : Fin signatureLimit := ⟨h.messages.length,hj.2⟩
    refine commute_basisMatrix_layoutCellOccupied_of_controlled (layout B L)
      (control pk m) (fun y => route pk m j (start y)) (fun y => control_fixed pk m j (start y))
      (layout_exchange pk m j) (by simp [slice,control]) ?_
    intro y
    apply fixed
    intro i _
    exact ⟨fun h => diff_cell pk hn r _ _ (Sum.inl.inj (Sum.inr.inj h.symm)),
      by simp [slice,slot_apply]⟩
  · rw [show basisMatrix (Equiv.refl (ExchangeReg B L)) = 1 by
      ext i j; by_cases e : i = j <;> simp [basisMatrix, Matrix.one_apply, e]]
    exact Commute.one_left _

theorem measure_commute (pk : PublicKey) (h : SlotHistory)
    {m a : Message} (hn : m ≠ a) (r : Randomness) (u : SignReply) :
    Commute (fiberProj (fun z : ExchangeReg B L => z.1.stopReply L pk h m) u)
      (layoutCellOccupied MasterSeed (layout B L) (slice pk a r)) := by
  classical
  unfold fiberProj
  apply commute_diagonal_layoutCellOccupied
  intro d y
  rw [show (layout B L).symm _ = replace d (slice pk a r) y from rfl]
  dsimp only
  split_ifs with h₁ h₂ h₃ <;> first | rfl | exact False.elim (by have := replace_stop d pk h hn r y; grind)

def cells (pk : PublicKey) (m : Message) : Finset (Cell B L) := Finset.univ.map (slice pk m)

/-- The finite set is specified extensionally so that reasoning about it never
enumerates messages. -/
noncomputable def live (pk : PublicKey) (h : SlotHistory) : Finset (Cell B L) :=
  (Set.toFinite {x : Cell B L | ∃ a, ¬h.Signed a ∧ ∃ r, slice pk a r = x}).toFinset

theorem mem_live {pk : PublicKey} {h : SlotHistory} {x : Cell B L} :
    x ∈ live pk h ↔ ∃ a, ¬h.Signed a ∧ ∃ r, slice pk a r = x :=
  Set.Finite.mem_toFinset _

theorem after_sign (pk : PublicKey) (h : SlotHistory) (m : Message) (σ : Option Signature) :
    live (B := B) (L := L) pk (recordReply (.sign m) (.reply σ) h) =
      live pk h \ cells pk m := by
  classical
  ext x
  rw [mem_live, Finset.mem_sdiff, mem_live]
  have law (a : Message) :
      ¬(recordReply (.sign m) (.reply σ) h).Signed a ↔ ¬h.Signed a ∧ m ≠ a := by
    unfold SlotHistory.Signed
    rw [append_messages]
    split
    · rename_i hm
      change m ∈ h.messages at hm
      grind
    · simp [eq_comm]
  constructor
  · rintro ⟨a,ha,r,rfl⟩
    obtain ⟨hu,hn⟩ := (law a).mp ha
    refine ⟨⟨a,hu,r,rfl⟩,fun hx => ?_⟩
    obtain ⟨t,_,ht⟩ := Finset.mem_map.mp hx
    exact diff_cell pk hn r t 0 (Sum.inl.inj (Sum.inr.inj ht))
  · rintro ⟨⟨a,ha,r,rfl⟩,hx⟩
    refine ⟨a,(law a).mpr ⟨ha,?_⟩,r,rfl⟩
    rintro rfl
    exact hx (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)

end leanSphincs.QuantumProof.ScanLayout
