/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Plant.Data
public import Proof.Quantum.Hops.Fresh

/-!
# Key material and encoding searches after a scan exchange

Only digest inputs change. The original graph therefore still satisfies the
canonical equations on the exchanged table, including the surrogate boundary.
-/

@[expose] public section
open OracleComp OracleSpec
namespace leanSphincs.QuantumProof.PlantGraph
open Security Security.Graph Security.PrunedGraph Security.GraphCorrectness Concrete QuantumGame
variable [Params] {B L : ℕ} (d : ExchangeReg B L) (h : SlotHistory)

def after (d : ExchangeReg B L) (h : SlotHistory) := (exchState d.1.keys.1 h d).1

theorem seed_eq : (after d h).1 = d.1.1 := by
  rcases h with ⟨log⟩
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton log e ih =>
    rcases e with ⟨m,σ⟩
    rw [after, exchState_record d.1.keys.1 ⟨log⟩ m σ, exchangeAt]
    split <;> exact ih

theorem roles_after : (after d h).2.1 = d.1.2.1 := ScanBank.meta_eq _ _ _

theorem outside_view (a : AnalysisDom B) (hn : a.1 ≠ .keccak ∨ a.2.bytes.length ≠ 132) :
    (after d h).view a = d.1.view a := by
  have hr : (after d h).2.2 a = d.1.2.2 a := by
    apply ScanBank.untouched
    intro m _ _ i he
    subst a
    rcases hn with ht | hl
    · exact ht rfl
    · apply hl
      rw [ScanBank.cell, ScanBank.scan_bytes, messageDigestInput_length', hashBytes_eq]
  simp only [SeededReg.view, honestTable, seed_eq, roles_after, hr]

theorem shake_eq : shake (after d h) = shake d.1 := by
  unfold shake
  congr 1
  funext b
  exact outside_view d h _ (Or.inl (by simp [domCell]))

theorem hash_eq (b : HashInput) (hn : b.length ≠ 132) :
    hash (after d h) b = hash d.1 b := by
  refine congrArg lowAnswer (outside_view d h (domCell B .keccak b) (Or.inr ?_))
  by_cases hb : b.length ≤ max B 688
  · rw [domCell_of_le _ hb, addressOf_bytes]
    exact hn
  simp [domCell, hb, Address.bytes]

theorem starts_after : letI := shake d.1;
    otsSecrets (hash (after d h)) d.1.parameter d.1.1 = d.1.chainStarts := by
  let _ := shake d.1
  rw [starts]
  funext l t i c
  simp only [otsSecrets, Completeness.otsSecret_eq]

theorem secrets_after : letI := shake d.1;
    ftsSecrets (hash (after d h)) d.1.parameter d.1.1 = d.1.forsSecrets := by
  let _ := shake d.1
  rw [secrets]
  funext i tr l
  simp only [ftsSecrets, Completeness.forsSecretValue_eq]

theorem consistent_after : letI := shake d.1;
    Consistent (hash (after d h)) d.1.parameter d.1.1 (labels d.1) := by
  let _ := shake d.1
  intro p hp
  rw [starts_after, secrets_after, hash_eq _ _ _ (by
    rw [canonicalGraphInput, tweakableHashInput_length', flatMap_digests_length, hashBytes_eq]
    omega), starts, secrets]
  exact consistent d.1 p hp

theorem data_after : letI := shake d.1;
    GraphView.DataCorrect (hash (after d h)) d.1.parameter d.1.1 (data d.1) := by
  let _ := shake d.1
  exact GraphView.publicData_correct _ _ _ _ (consistent_after d h) (correct_boundary d.1)

theorem coords_after : letI := shake d.1;
    GraphView.CoordinatesCorrect (hash (after d h)) d.1.parameter d.1.1 (coords d.1) := by
  let _ := shake d.1
  have he := GraphView.coordinates_correct _ _ _ _ (consistent_after d h)
  rwa [starts_after, secrets_after] at he

theorem run_after {α : Type} (oa : OracleComp HashesSpec α) : letI := shake d.1;
    (after d h).runView oa = evalWithAnswerFn (hash (after d h)) (Natural.tableHom.map oa) := by
  have he := run_eq (after d h) oa
  rw [shake_eq] at he
  exact he

theorem key_parameter : letI := shake d.1;
    keyParameter (evalWithAnswerFn (hash (after d h)) (deriveKeys d.1.1)) = d.1.parameter := by
  let _ := shake d.1
  have he := (keys d.1).trans
    (Completeness.eval_keygenFromSeed_honestKey (hash d.1) d.1.1 _ rfl _ rfl)
  have hp := congrArg (fun k => k.1.parameter) he
  dsimp only at hp
  rw [Completeness.eval_deriveKeys] at hp
  rw [Completeness.eval_deriveKeys]
  exact hp.symm

theorem keys_after : letI := shake d.1;
    (after d h).keys = (⟨(data d.1).root, d.1.parameter⟩,
      Completeness.honestKey (hash (after d h)) d.1.1 d.1.parameter (data d.1).root
        (keyPrf (evalWithAnswerFn (hash (after d h)) (deriveKeys d.1.1)))) := by
  let _ := shake d.1
  change (after d h).runView (Seeded.keygenFromSeed (after d h).1) = _
  rw [seed_eq, run_after, Natural.tableHom.map_keygenFromSeed]
  have he := Completeness.eval_keygenFromSeed_honestKey (hash (after d h)) d.1.1 _ rfl
    (data d.1).root (by rw [key_parameter]; exact (data_after d h).root.symm)
  rwa [key_parameter] at he

variable (hfin : SlotHistory) (z : ExchangeReg B L × PlantAux signatureLimit L B)
attribute [local irreducible] encodingAttemptLimit

theorem selection (k : ActiveKey) :
    (vis hfin z).selection k =
      ReferenceChoice.selection (hash (after z.1 h)) (vis hfin z).publicKey.parameter
        k.1.1 k.1.2.1 k.1.2.2 ((vis hfin z).keyMessage k) := by
  have he (c : Counter) : hash (after z.1 h) (enc (vis hfin z) k c) =
      lowAnswer (encAnswers hfin z k c) := hash_eq _ _ _ (by rw [enc_len]; decide)
  unfold enc at he
  rw [Visible.selection, trials, findSome?_stopTrials _ fun _ => Option.isSome_map, allTrials,
    List.findSome?_map, ReferenceChoice.selection, firstEncoding_eq_findSome?,
    List.range_eq_range']
  simp only [Function.comp_def, he]

theorem encodings (i : Kept) :
    GraphView.assembledEncodings (hash (after z.1 h)) z.1.1.parameter (data z.1.1) i.1 =
      Completeness.allSome (fun l => (vis hfin z).selection (keyAt i l)) := by
  unfold GraphView.assembledEncodings
  congr 1
  funext l
  rw [selection h hfin z, message]
  rfl


noncomputable def packet {s w : ℕ} (v : Visible s w) (j : Fin s) : Option Signature :=
  let i := landIdx v.tape j
  let ls := parseLeaves (landingValue (v.tape j))
  (Completeness.allSome fun l => v.selection (keyAt i l)).map fun found =>
    ⟨landingRandomness (v.tape j), v.forsOpening i ls,
      GraphView.layerSignatures v.data i.1 found fun l c =>
        answerLabel (v.revealed (.chain (keyAt i l) c ((found l).2 c)))⟩

theorem sign_eq {s w : ℕ} (v : Visible s w) (g : SlotHistory) (m : Message) (j : Fin s)
    (hj : g.slotOf m = j.val) : v.signVisible g.log m = packet v j := by
  have hs : g.slotOf m < s := hj.trans_lt j.isLt
  change (if h : g.slotOf m < s then packet v ⟨g.slotOf m, h⟩ else none) = _
  rw [dite_eq_left hs, show (⟨g.slotOf m,hs⟩ : Fin s) = j from Fin.ext hj]
theorem assembled (m : Message) (j : Fin signatureLimit)
    (hd : let v := vis hfin z
          evalWithAnswerFn (hash (after z.1 h))
            (messageDigest z.1.1.parameter (data z.1.1).root m (landingRandomness (v.tape j))) =
            parseDigest (landingValue (v.tape j))) (g : SlotHistory)
    (hj : g.slotOf m = j.val) :
    GraphView.assembled (hash (after z.1 h)) z.1.1.parameter (data z.1.1) (coords z.1.1)
      m (landingRandomness ((vis hfin z).tape j)) = (vis hfin z).signVisible g.log m := by
  let v := vis hfin z
  let i := landIdx v.tape j
  have hex := encodings h hfin z i
  rw [sign_eq _ _ _ _ hj, GraphView.assembled]
  rw [hd]
  change Option.map _ (GraphView.assembledEncodings (hash (after z.1 h)) z.1.1.parameter
    (data z.1.1) i.1) = _
  rw [hex, packet]
  refine Option.map_congr fun found hf => ?_
  exact congrArg₂ (Signature.mk (landingRandomness (v.tape j)))
    (fors_open hfin z j).symm (layers hfin z i found hf).symm

end leanSphincs.QuantumProof.PlantGraph
