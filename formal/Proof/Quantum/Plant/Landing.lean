/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.After

/-!
# The honest digest walk on an exchanged row

Every earlier offset misses, and the landing is inside the actual attempt
budget. All arithmetic on randomizers is modulo the digest space.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.PlantGraph
open Security Concrete QuantumGame
variable [Params] {B L : ℕ}

def offset (r : Randomness) (n : ℕ) := r + BitVec.ofNat digestBits n

theorem shift (r : Randomness) (n : ℕ) : offset (r+1) n = offset r (n+1) := by
  unfold offset
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1 : Randomness)]
  rfl

def indexAt (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (m : Message) (r : Randomness) :=
  blockIndex (f (messageDigestInput sk.parameter sk.root m r))

theorem attempt (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (m : Message)
    (r : Randomness) :
    evalWithAnswerFn f (Seeded.signAttempt sk m r) =
      if Landed (indexAt f sk m r) then some (indexAt f sk m r) else none := by
  rw [Seeded.signAttempt, evalWithAnswerFn_bind]
  have he : evalWithAnswerFn f (messageDigestCall sk.parameter sk.root m r) =
      f (messageDigestInput sk.parameter sk.root m r) := evalWithAnswerFn_query _ _
  rw [he, indexAt]
  split <;> rw [evalWithAnswerFn_pure]

theorem first_hit (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (m : Message)
    (n i : ℕ) (r : Randomness) (hi : i < n)
    (hpre : ∀ u < i, ¬ Landed (indexAt f sk m (offset r u)))
    (hit : Landed (indexAt f sk m (offset r i))) :
    evalWithAnswerFn f (Seeded.signDigestLoop sk m n r) =
      some (offset r i, indexAt f sk m (offset r i)) := by
  induction n generalizing i r with
  | zero => omega
  | succ n ih =>
    rw [Seeded.signDigestLoop, evalWithAnswerFn_bind, attempt]
    have he : offset r 0 = r := BitVec.add_zero r
    cases i with
    | zero =>
      rw [he] at hit ⊢
      rw [ite_eq_left hit]
      exact evalWithAnswerFn_pure _ _
    | succ i =>
      have hn := hpre 0 (Nat.zero_lt_succ _)
      rw [he] at hn
      rw [ite_eq_right hn, ← shift]
      exact ih i (r+1) (by omega) (fun u hu => by rw [shift]; exact hpre _ (by omega))
        (by rw [shift]; exact hit)

theorem digest (f : QueryImpl HashSpec Id) (p : PublicParameter) (root : Digest)
    (m : Message) (r : Randomness) :
    evalWithAnswerFn f (messageDigest p root m r) =
      BitVec.ofNat messageDigestBits (f (messageDigestInput p root m r)).toNat := by
  rw [messageDigest, evalWithAnswerFn_bind, Completeness.eval_sequenceFin,
    evalWithAnswerFn_pure, truncateMessageDigest, leanSphincs.digestValue,
    Finset.sum_eq_single firstCall (fun i _ hi => absurd (digestCall_eq_first i) hi)
      (fun hn => absurd (Finset.mem_univ _) hn)]
  have he : evalWithAnswerFn f (messageDigestCall p root m r) =
      f (messageDigestInput p root m r) := evalWithAnswerFn_query _ _
  simp only [he, firstCall, mul_zero, pow_zero, mul_one]

attribute [local irreducible] digestAttemptLimit

theorem sign_hit [ShakeTable] (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (m : Message) (n : ℕ) (r : Randomness)
    (hr : evalWithAnswerFn f (deriveRandomizer sk.prf sk.parameter m) = r)
    (hn : n < digestAttemptLimit)
    (hpre : ∀ u < n, ¬ Landed (indexAt f sk m (offset r u)))
    (hit : Landed (indexAt f sk m (offset r n))) :
    evalWithAnswerFn f (Seeded.sign sk m) = evalWithAnswerFn f (Seeded.finishSign sk m (offset r n)) := by
  rw [Seeded.sign, evalWithAnswerFn_bind, hr, evalWithAnswerFn_bind, first_hit f sk m _ n r hn hpre hit]
  rfl

variable (hfin : SlotHistory) (z : ExchangeReg B L × PlantAux signatureLimit L B)
  (h : SlotHistory) (m : Message)

theorem read_bank (hL : L ≤ 2 ^ digestBits) (hm : h.Signed m)
    (hj : h.slotOf m < signatureLimit) (i : Fin L) :
    (after z.1 h).view (scanCell z.1.1.keys.1 m
      (scanStart z.1.1.keys.1 z.1.1.2.1 m) i.val) = z.1.2 (⟨h.slotOf m,hj⟩,i) := by
  rw [ScanBank.view]
  exact ScanBank.placed _ _ hL h m hm hj i

theorem index_bank (hL : L ≤ 2 ^ digestBits) (hm : h.Signed m)
    (hj : h.slotOf m < signatureLimit) (i : Fin L) :
    indexAt (hash (after z.1 h)) (after z.1 h).keys.2 m
      (offset (scanStart z.1.1.keys.1 z.1.1.2.1 m) i.val) =
      parseIndex (z.1.2 (⟨h.slotOf m,hj⟩,i)) := by
  rw [indexAt, keys_after]
  change blockIndex (hash (after z.1 h)
    (messageDigestInput z.1.1.parameter (data z.1.1).root m _)) = _
  rw [root_data]
  exact congrArg parseIndex (read_bank z h m hL hm hj i)

theorem start_after : letI := shake z.1.1;
    evalWithAnswerFn (hash (after z.1 h))
      (deriveRandomizer (after z.1 h).keys.2.prf (after z.1 h).keys.2.parameter m) =
      scanStart z.1.1.keys.1 z.1.1.2.1 m := by
  let _ := shake z.1.1
  have he := run_after z.1 h
    (deriveRandomizer (after z.1 h).keys.2.prf (after z.1 h).keys.2.parameter m :
      OracleComp HashesSpec Randomness)
  rw [Natural.tableHom.map_deriveRandomizer] at he
  have hh : scanStart (after z.1 h).keys.1 (after z.1 h).2.1 m =
      scanStart z.1.1.keys.1 z.1.1.2.1 m := by
    rw [roles_after, keys_after, root_data]
    rfl
  have he' : Deferred.actualStart (after z.1 h) m =
      evalWithAnswerFn (hash (after z.1 h))
        (deriveRandomizer (after z.1 h).keys.2.prf (after z.1 h).keys.2.parameter m) := he
  rw [← he', Deferred.start_eq]
  exact hh

theorem finish (hL : L ≤ digestAttemptLimit) (hm : h.Signed m)
    (hj : h.slotOf m < signatureLimit) (i : Fin L)
    (hi : firstLanded (rawTape hfin z.1 z.2 ⟨h.slotOf m,hj⟩) = some i) :
    letI := shake z.1.1
    (after z.1 h).reply m =
      evalWithAnswerFn (hash (after z.1 h)) (Seeded.finishSign (after z.1 h).keys.2 m
        (offset (scanStart z.1.1.keys.1 z.1.1.2.1 m) i.val)) := by
  let _ := shake z.1.1
  have hw := hL.trans digestAttemptLimit_lt.le
  change (after z.1 h).runView (Seeded.sign (after z.1 h).keys.2 m) = _
  rw [run_after, Natural.tableHom.map_sign]
  obtain ⟨hit,hpre⟩ := firstLanded_eq_some_iff.mp hi
  refine sign_hit _ _ _ i.val _ (start_after z h m) (i.isLt.trans_le hL) ?_ ?_
  · intro u hu
    let k : Fin L := ⟨u,hu.trans i.isLt⟩
    rw [index_bank z h m hw hm hj k]
    exact hpre k hu
  · rw [index_bank z h m hw hm hj i]
    exact hit

theorem landing_read (hL : L ≤ digestAttemptLimit) (hh : h.log <+: hfin.log)
    (hm : h.Signed m) (hj : h.slotOf m < signatureLimit)
    (i : Fin L) (hi : firstLanded ((vis hfin z).tape ⟨h.slotOf m,hj⟩) = some i) :
    let j : Fin signatureLimit := ⟨h.slotOf m,hj⟩
    let row := (vis hfin z).tape j
    evalWithAnswerFn (hash (after z.1 h))
      (messageDigest z.1.1.parameter (data z.1.1).root m (landingRandomness row)) =
      parseDigest (landingValue row) := by
  let j : Fin signatureLimit := ⟨h.slotOf m,hj⟩
  have hv : landingValue ((vis hfin z).tape j) = z.1.2 (j,i) := by
    change firstLanded ((rawTape hfin z.1 z.2 j).splice (fun u => z.2.repl (j,u))) = some i at hi
    rw [firstLanded_splice] at hi
    change landingValue ((rawTape hfin z.1 z.2 j).splice (fun u => z.2.repl (j,u))) = _
    rw [landingValue_splice, landingValue, landing_val_of_firstLanded_eq_some hi]
    rfl
  dsimp only
  rw [digest, root_data, landingRandomness, landingOffset, hi, row_start hfin z h hh m hm hj, hv]
  exact congrArg parseDigest (read_bank z h m (hL.trans digestAttemptLimit_lt.le) hm hj i)

/-- A landed request, including a repeat, produces exactly the visible optional
signature. No success hypothesis is imposed on the layer searches. -/
theorem landed_reply (hL : L ≤ digestAttemptLimit) (hh : h.log <+: hfin.log)
    (hm : h.Signed m) (hj : h.slotOf m < signatureLimit)
    (hit : firstLanded ((vis hfin z).tape ⟨h.slotOf m,hj⟩) ≠ none) (g : SlotHistory)
    (hg : g.slotOf m = h.slotOf m) :
    (after z.1 h).reply m = (vis hfin z).signVisible g.log m := by
  let _ := shake z.1.1
  let j : Fin signatureLimit := ⟨h.slotOf m,hj⟩
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hit
  have hd := landing_read hfin z h m hL hh hm hj i hi
  have hr : landingRandomness ((vis hfin z).tape j) =
      offset (scanStart z.1.1.keys.1 z.1.1.2.1 m) i.val := by
    unfold j
    rw [landingRandomness, row_start hfin z h hh m hm hj, landingOffset, hi]
    rfl
  have hl : Landed (digestIndex (evalWithAnswerFn (hash (after z.1 h))
      (messageDigest z.1.1.parameter (data z.1.1).root m
        (landingRandomness ((vis hfin z).tape j))))) := by
    rw [hd]
    exact (landing ((vis hfin z).tape j)).2
  have hi' : firstLanded (rawTape hfin z.1 z.2 j) = some i :=
    (firstLanded_splice _ (fun u => z.2.repl (j,u))).symm.trans hi
  refine (finish hfin z h m hL hm hj i hi').trans ?_
  rw [← hr, keys_after]
  exact (GraphView.eval_finishSign_assembled _ _ _ _ _ (data_after z.1 h) (coords_after z.1 h)
    m _ hl).trans (assembled h hfin z m j hd g hg)

end leanSphincs.QuantumProof.PlantGraph
