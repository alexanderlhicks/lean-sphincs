/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Interface.Games
public import Proof.Quantum.SchemeFacts

/-!
# Keyed cells and the reparametrized register

Each role `r` has exactly one cell of the analysis domain keyed by a master seed `S` and a PRF key
`prf` (`keyedCell`): the 72-byte SHAKE256 input `r ‖ S` for a SHAKE role, the 128-byte Keccak-256
input `prf ‖ r` for a Keccak role. `keyedRole S prf` is its inverse on the keyed cells
(`keyedRole_keyedCell`, `eq_keyedCell_of_keyedRole`), and the keyed cells are exactly the secret
inputs of the scheme facts, the ports carrying `S` or keyed by `prf` (`isSome_keyedRole_iff`).

The honest inputs are keyed cells whose roles do not depend on the secret words: a derivation
`P ‖ ADRS ‖ S` has the role `derivationRole P ADRS` (`keyedRole_keygenHashInput`) and a randomizer
input `prf ‖ P ‖ M'` the role `randomizerRole P M'` (`keyedRole_randomizerHashInput`). So the
honest view of a seeded register answers them from its labels, and key generation on the honest
view keeps the seed and reads the PRF key and the public parameter from the label of the key
derivation (`SeededReg.keys_snd_seed`, `SeededReg.keys_snd_prf`, `SeededReg.keys_fst_parameter`).
The verifier's Keccak-256 inputs are never keyed (`verify_input_lengths`), so the honest view
answers them from the base table (`SeededReg.view_domCell_keccak_of_mem_verifyInputLengths`).

A register of the seeded games is a register of the real game, a seed and its honest view, together
with the base answers at the keyed cells (`reparamEquiv`). So the honest view of a uniform seeded
register is a uniform real register.

## Main definitions

* `keyedCell B S prf r`: the cell of the role `r` keyed by `S` and `prf`.
* `derivationRole P ADRS`: the role of the derivation of the domain `ADRS` under the parameter `P`.
* `reparamEquiv`: the seeded register as the real register and the hidden base answers.
-/
@[expose] public section

namespace leanSphincs.QuantumProof

variable [Params]

open QuantumGame

variable {B : ℕ}

/-! ## The keyed cell of a role -/

/-- The function a role is an input of: SHAKE256 for the derivation roles, Keccak-256 for the
randomizer roles. -/
def roleTag : Role → Tag
  | .inl _ => .shake
  | .inr _ => .keccak

/-- The bytes of the input of a role keyed by `S` and `prf`: `r ‖ S` for a SHAKE256 role and
`prf ‖ r` for a Keccak-256 role. -/
def roleBytes (S : MasterSeed) (prf : HashOutput) : Role → HashInput
  | .inl r => List.ofFn r ++ bytesLE 32 S
  | .inr r => bytesLE 32 prf ++ List.ofFn r

/-- The bytes of a PRF key are 32 bytes. -/
private theorem length_bytesLE_prf (prf : HashOutput) : (bytesLE 32 prf).length = 32 :=
  bytesLE_length 32 prf

/-- A keyed input of a role fits the analysis domain: it has 72 or 128 bytes. -/
theorem roleBytes_length (S : MasterSeed) (prf : HashOutput) (r : Role) :
    (roleBytes S prf r).length ≤ 688 := by
  cases r <;> simp [roleBytes, bytesLE_length, length_bytesLE_prf]

variable (B) in
/-- The cell of the analysis domain of the role `r` keyed by `S` and `prf`. -/
def keyedCell (S : MasterSeed) (prf : HashOutput) (r : Role) : AnalysisDom B :=
  domCell B (roleTag r) (roleBytes S prf r)

/-- The keyed cell of a role carries the keyed bytes of the role. -/
theorem keyedCell_eq (S : MasterSeed) (prf : HashOutput) (r : Role) :
    keyedCell B S prf r =
      (roleTag r, addressOf (roleBytes S prf r) ((roleBytes_length S prf r).trans
        (le_max_right B 688))) :=
  domCell_of_le _ _

omit [Params] in
/-- The keyed cell of a SHAKE256 role does not depend on the PRF key. -/
theorem keyedCell_inl (S : MasterSeed) (prf prf' : HashOutput) (r : Fin 40 → UInt8) :
    keyedCell B S prf (.inl r) = keyedCell B S prf' (.inl r) :=
  rfl

/-- The keyed cell of the key derivation does not depend on the PRF key. -/
theorem keyedCell_keysRole (S : MasterSeed) (prf prf' : HashOutput) :
    keyedCell B S prf keysRole = keyedCell B S prf' keysRole :=
  rfl

omit [Params] in
/-- A cell of the analysis domain is the cell of its tag and bytes. -/
theorem cell_eq_domCell (y : AnalysisDom B) : y = domCell B y.1 y.2.bytes := by
  rw [domCell_of_le y.1 ((Address.bytes_length y.2).trans_le (Nat.le_of_lt_succ y.2.1.isLt))]
  exact Prod.ext rfl (Address.bytes_injective (by rw [addressOf_bytes]))

omit [Params] in
/-- A byte of the prefix `List.ofFn r` of a list is the byte of `r`. -/
private theorem getD_ofFn_append {n : ℕ} (r : Fin n → UInt8) (l : List UInt8) (i : Fin n) :
    (List.ofFn r ++ l).getD (i : ℕ) (0 : UInt8) = r i := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp),
    List.getElem_ofFn]

/-- The role of the keyed cell of a role is that role. -/
theorem keyedRole_keyedCell (S : MasterSeed) (prf : HashOutput) (r : Role) :
    keyedRole S prf (keyedCell B S prf r) = some r := by
  rw [keyedCell_eq]
  cases r with
  | inl r =>
    simp only [keyedRole, roleTag, roleBytes, addressOf_bytes, List.length_append,
      List.length_ofFn, bytesLE_length, List.drop_left' (List.length_ofFn (f := r)), and_self,
      ite_true]
    exact congrArg (some ∘ Sum.inl) (funext fun i => getD_ofFn_append r _ i)
  | inr r =>
    simp only [keyedRole, roleTag, roleBytes, addressOf_bytes, List.length_append,
      List.length_ofFn, length_bytesLE_prf, List.take_left' (length_bytesLE_prf prf)]
    refine congrArg (some ∘ Sum.inr) (funext fun i => ?_)
    have h₁ : 32 + (i : ℕ) < (bytesLE 32 prf ++ List.ofFn r).length := by
      rw [List.length_append, length_bytesLE_prf, List.length_ofFn]
      omega
    have h₂ : (bytesLE 32 prf).length ≤ 32 + (i : ℕ) := by
      rw [length_bytesLE_prf]
      omega
    rw [List.getD_eq_getElem _ _ h₁, List.getElem_append_right h₂, List.getElem_ofFn]
    simp only [length_bytesLE_prf, Nat.add_sub_cancel_left]

omit [Params] in
/-- A cell whose role is `r` is the keyed cell of `r`. -/
theorem eq_keyedCell_of_keyedRole {S : MasterSeed} {prf : HashOutput} {y : AnalysisDom B}
    {r : Role} (h : keyedRole S prf y = some r) : y = keyedCell B S prf r := by
  rw [cell_eq_domCell y]
  obtain ⟨tag, x⟩ := y
  cases tag with
  | shake =>
    simp only [keyedRole] at h
    split_ifs at h with hx
    cases h
    refine congrArg (domCell B .shake) ?_
    conv_lhs => rw [← List.take_append_drop 40 x.bytes, hx.2]
    congr 1
    have hi : ∀ i, i < 40 → i < x.bytes.length := fun i hi => by rw [hx.1]; omega
    refine List.ext_getElem (by rw [List.length_take, hx.1, List.length_ofFn]; rfl)
      fun i h₁ h₂ => ?_
    rw [List.length_ofFn] at h₂
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ (hi i h₂), List.getElem_take]
  | keccak =>
    simp only [keyedRole] at h
    split_ifs at h with hx
    cases h
    refine congrArg (domCell B .keccak) ?_
    conv_lhs => rw [← List.take_append_drop 32 x.bytes, hx.2]
    congr 1
    have hi : ∀ i, i < 96 → 32 + i < x.bytes.length := fun i hi => by rw [hx.1]; omega
    refine List.ext_getElem (by rw [List.length_drop, hx.1, List.length_ofFn]) fun i h₁ h₂ => ?_
    rw [List.length_ofFn] at h₂
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ (hi i h₂), List.getElem_drop]

omit [Params] in
/-- **The keyed cells are the secret inputs.** A cell has a role exactly when it is a SHAKE256
input carrying the seed or a Keccak-256 input keyed by the PRF key: the secret inputs of the scheme
facts. -/
theorem isSome_keyedRole_iff (S : MasterSeed) (prf : HashOutput) (y : AnalysisDom B) :
    (keyedRole S prf y).isSome ↔ y ∈ shakeSecretInputs S ∨ y ∈ keccakPrfInputs prf := by
  rcases y with ⟨_ | _, x⟩ <;>
    simp [keyedRole, shakeSecretInputs, keccakPrfInputs, IsSeedInput, IsPrfInput]

/-! ## The roles of the honest inputs -/

omit [Params] in
/-- Lists with the same first `n` bytes have the same byte at each position below `n`. -/
private theorem getD_eq_of_take_eq {x y : List UInt8} {n : ℕ} (h : x.take n = y.take n)
    {i : ℕ} (hi : i < n) : x.getD i 0 = y.getD i 0 := by
  have he := congrArg (fun b => b[i]?) h
  simp only [List.getElem?_take, hi, ↓reduceIte] at he
  simp only [List.getD_eq_getElem?_getD, he]

omit [Params] in
/-- Lists that agree after their first `n` bytes have the same byte at each position from `n`
on. -/
private theorem getD_add_eq_of_drop_eq {x y : List UInt8} {n : ℕ} (h : x.drop n = y.drop n)
    (i : ℕ) : x.getD (n + i) 0 = y.getD (n + i) 0 := by
  have he := congrArg (fun b => b[i]?) h
  simp only [List.getElem?_drop] at he
  simp only [List.getD_eq_getElem?_getD, he]

omit [Params] in
/-- A fitting input keeps its bytes in its cell of the analysis domain. -/
private theorem bytes_domCell_of_le (tag : Tag) {b : HashInput} (h : b.length ≤ max B 688) :
    (domCell B tag b).2.bytes = b := by
  rw [domCell_of_le tag h, addressOf_bytes]

omit [Params] in
/-- A SHAKE256 input carrying the seed `S` is keyed, with the role of its first 40 bytes. -/
theorem keyedRole_domCell_of_isSeedInput {S : MasterSeed} (prf : HashOutput) {x : HashInput}
    (hx : IsSeedInput S x) :
    keyedRole S prf (domCell B .shake x) = some (.inl fun i => x.getD i 0) := by
  rw [domCell_of_le .shake (by rw [hx.1]; omega)]
  simp only [keyedRole, addressOf_bytes, hx.1, hx.2, and_self, ↓reduceIte]

omit [Params] in
/-- A Keccak-256 input keyed by `prf` is keyed, with the role of its last 96 bytes. -/
theorem keyedRole_domCell_of_isPrfInput (S : MasterSeed) {prf : HashOutput} {x : HashInput}
    (hx : IsPrfInput prf x) :
    keyedRole S prf (domCell B .keccak x) = some (.inr fun i => x.getD (32 + i.val) 0) := by
  rw [domCell_of_le .keccak (by rw [hx.1]; omega)]
  simp only [keyedRole, addressOf_bytes, hx.1, hx.2, and_self, ↓reduceIte]

/-- The role of the derivation `P ‖ ADRS ‖ S` of the domain `ADRS` under the parameter `P`: its
first 40 bytes, which do not depend on the seed. -/
def derivationRole (parameter : PublicParameter) (domain : KeygenDomain) : Role :=
  .inl fun i => (keygenHashInput parameter domain 0).getD i 0

/-- The role of the key derivation is `keysRole`. -/
theorem derivationRole_keys : derivationRole keyTag .keys = keysRole :=
  rfl

/-- A derivation `P ‖ ADRS ‖ S` is keyed by `S`, whatever the PRF key, with the role of `P` and
`ADRS`. -/
theorem keyedRole_keygenHashInput (S : MasterSeed) (prf : HashOutput)
    (parameter : PublicParameter) (domain : KeygenDomain) :
    keyedRole S prf (domCell B .shake (keygenHashInput parameter domain S)) =
      some (derivationRole parameter domain) := by
  rw [keyedRole_domCell_of_isSeedInput prf (isSeedInput_keygenHashInput parameter domain S)]
  have ht (a : MasterSeed) : (keygenHashInput parameter domain a).take 40 =
      bytesLE hashBytes parameter ++ fieldBytes (keygenDomainFields domain) := by
    unfold keygenHashInput
    exact List.take_left' (by simp [bytesLE, fieldBytes_length, hashBytes_eq])
  exact congrArg (some ∘ Sum.inl) (funext fun i =>
    getD_eq_of_take_eq ((ht S).trans (ht 0).symm) i.isLt)

/-- A derivation other than the key derivation has a role other than `keysRole`. -/
theorem derivationRole_ne_keysRole (parameter : PublicParameter) {domain : KeygenDomain}
    (hdomain : domain ≠ .keys) : derivationRole parameter domain ≠ keysRole := by
  intro he
  have hc := (eq_keyedCell_of_keyedRole
    (keyedRole_keygenHashInput (B := 0) 0 0 parameter domain)).trans
    ((congrArg (keyedCell 0 0 0) he).trans (eq_keyedCell_of_keyedRole
      (keyedRole_keygenHashInput (B := 0) 0 0 keyTag .keys)).symm)
  have hb := congrArg (fun y : AnalysisDom 0 => y.2.bytes) hc
  simp only [bytes_domCell_of_le (B := 0) .shake
    ((isSeedInput_keygenHashInput _ _ _).1.trans_le (by decide))] at hb
  exact hdomain (Security.keygenInput_injective hb).2.1

/-- A randomizer input `prf ‖ P ‖ M'` is keyed by `prf`, whatever the seed, with the role of `P`
and `M'`. -/
theorem keyedRole_randomizerHashInput (S : MasterSeed) (prf : HashOutput)
    (parameter : PublicParameter) (m : Message) :
    keyedRole S prf (domCell B .keccak (randomizerHashInput prf parameter m)) =
      some (randomizerRole parameter m) := by
  rw [keyedRole_domCell_of_isPrfInput S (isPrfInput_randomizerHashInput prf parameter m)]
  have hd (u : HashOutput) : (randomizerHashInput u parameter m).drop 32 =
      bytesLE hashBytes parameter ++ framedMessage m := by
    rw [randomizerHashInput, List.append_assoc, List.drop_left' (bytesLE_length 32 u)]
  exact congrArg (some ∘ Sum.inr) (funext fun i =>
    getD_add_eq_of_drop_eq ((hd prf).trans (hd 0).symm) i)

/-- A randomizer role is not `keysRole`: the first is a Keccak-256 role, the second a SHAKE256
role. -/
theorem randomizerRole_ne_keysRole (parameter : PublicParameter) (m : Message) :
    randomizerRole parameter m ≠ keysRole :=
  Sum.inr_ne_inl

/-! ## The honest view at the honest inputs -/

namespace SeededReg

variable (d : SeededReg B)

/-- The honest view answers a derivation from the label of its role. -/
theorem view_keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain) :
    d.view (domCell B .shake (keygenHashInput parameter domain d.1)) =
      d.2.1 (derivationRole parameter domain) := by
  simp only [view, honestTable, keyedRole_keygenHashInput]

/-- Key generation on the honest view keeps the seed of the register. -/
theorem keys_snd_seed : d.keys.2.seed = d.1 :=
  keygenAt_snd_seed _ _

/-- Key generation on the honest view reads `SK.prf` from the label of the key derivation. -/
theorem keys_snd_prf : d.keys.2.prf = keyPrf (d.2.1 keysRole) := by
  rw [keys, keygenAt_snd_prf, view_keygenHashInput, derivationRole_keys]

/-- Key generation on the honest view reads the public parameter of the secret key from the label
of the key derivation. -/
theorem keys_snd_parameter : d.keys.2.parameter = keyParameter (d.2.1 keysRole) := by
  rw [keys, keygenAt_snd_parameter, view_keygenHashInput, derivationRole_keys]

/-- Key generation on the honest view reads the public parameter of the public key from the label
of the key derivation. -/
theorem keys_fst_parameter : d.keys.1.parameter = keyParameter (d.2.1 keysRole) := by
  rw [keys, keygenAt_fst_parameter, view_keygenHashInput, derivationRole_keys]

/-- The honest view answers the randomizer input under the PRF key of the register from the label
of its role. -/
theorem view_randomizerHashInput (parameter : PublicParameter) (m : Message) :
    d.view (domCell B .keccak (randomizerHashInput (keyPrf (d.2.1 keysRole)) parameter m)) =
      d.2.1 (randomizerRole parameter m) := by
  simp only [view, honestTable, keyedRole_randomizerHashInput]

/-- The honest view answers a Keccak-256 input of a length the verifier uses from the base table:
such an input is never keyed. -/
theorem view_domCell_keccak_of_mem_verifyInputLengths {x : HashInput}
    (hx : x.length ∈ verifyInputLengths) :
    d.view (domCell B .keccak x) = d.2.2 (domCell B .keccak x) := by
  have hn : x.length ≠ 128 := fun he =>
    seed_prf_lengths_notMem_verifyInputLengths.2 (he ▸ hx)
  by_cases h : x.length ≤ max B 688
  · rw [domCell_of_le .keccak h]
    simp [view, honestTable, keyedRole, addressOf_bytes, hn]
  · simp [view, honestTable, domCell, h, keyedRole, Address.bytes]

end SeededReg

/-! ## The reparametrized register -/

/-- The PRF key that a real register of a seed reads: the PRF part of its answer at the key
derivation of the seed. -/
def tablePrf (S : MasterSeed) (T : AnalysisDom B → ShakeOutput) : HashOutput :=
  keyPrf (T (keyedCell B S 0 keysRole))

/-- The PRF key read off the honest view is the PRF part of the label of the key derivation. -/
theorem tablePrf_honestTable (S : MasterSeed) (lab : Role → ShakeOutput)
    (F : AnalysisDom B → ShakeOutput) :
    tablePrf S (honestTable S lab F) = keyPrf (lab keysRole) := by
  rw [tablePrf, keyedCell_keysRole S 0 (keyPrf (lab keysRole))]
  simp only [honestTable, keyedRole_keyedCell]

/-- The labels that a real register keys at a seed: its answers at the keyed cells. -/
def tableLabels (S : MasterSeed) (T : AnalysisDom B → ShakeOutput) : Role → ShakeOutput :=
  fun r => T (keyedCell B S (tablePrf S T) r)

/-- The seeded register of a real register and base answers `g` at its keyed cells: the labels
are the real answers at the keyed cells, the base table is `g` at them and the real table
elsewhere. -/
def seededOfReal (x : (MasterSeed × (AnalysisDom B → ShakeOutput)) × (Role → ShakeOutput)) :
    SeededReg B :=
  (x.1.1, tableLabels x.1.1 x.1.2, fun y =>
    match keyedRole x.1.1 (tablePrf x.1.1 x.1.2) y with
    | some r => x.2 r
    | none => x.1.2 y)

/-- **The reparametrization.** A seeded register is the real register of its seed and honest
view, together with its base answers at the keyed cells. -/
def reparamEquiv :
    SeededReg B ≃ (MasterSeed × (AnalysisDom B → ShakeOutput)) × (Role → ShakeOutput) where
  toFun d := ((d.1, d.view), fun r => d.2.2 (keyedCell B d.1 (keyPrf (d.2.1 keysRole)) r))
  invFun := seededOfReal
  left_inv := by
    rintro ⟨S, lab, F⟩
    simp only [seededOfReal, SeededReg.view, tablePrf_honestTable]
    refine Prod.ext rfl (Prod.ext (funext fun r => ?_) (funext fun y => ?_))
    · simp only [tableLabels, tablePrf_honestTable, honestTable, keyedRole_keyedCell]
    · dsimp only
      split
      · next r hr => rw [eq_keyedCell_of_keyedRole hr]
      · next hr => simp only [honestTable, hr]
  right_inv := by
    rintro ⟨⟨S, T⟩, g⟩
    have hprf : keyPrf (tableLabels S T keysRole) = tablePrf S T := by
      rw [tableLabels, keyedCell_keysRole S (tablePrf S T) 0]
      rfl
    simp only [seededOfReal, SeededReg.view, hprf]
    refine Prod.ext (Prod.ext rfl (funext fun y => ?_)) (funext fun r => ?_)
    · simp only [honestTable, hprf]
      split
      · next r hr => rw [tableLabels, ← eq_keyedCell_of_keyedRole hr]
      · next hr => simp only [hr]
    · simp only [keyedRole_keyedCell]

/-- The real register of a seeded register is its seed and honest view. -/
@[simp]
theorem reparamEquiv_apply_fst (d : SeededReg B) : (reparamEquiv d).1 = (d.1, d.view) :=
  rfl

end leanSphincs.QuantumProof
