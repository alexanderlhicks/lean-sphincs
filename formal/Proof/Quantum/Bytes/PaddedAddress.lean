/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Wide
public import Proof.Quantum.Tape

/-! # Padded query addresses and finite byte windows

A length field and a full payload admit several addresses with the same prefix.
Honest inputs have a zero tail. The embedding preserves those byte strings and
keeps distinct noncanonical addresses in distinct fresh oracle cells.
-/

@[expose] public section
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
namespace leanSphincs.ByteQrom.Padded
open QuantumGame QuantumProof

/-- The length and payload registers of the separate-port byte oracle. -/
abbrev Field := ZMod 689 × (Fin 688 → ZMod 256)

/-- Honest address for a byte string of at most 688 bytes. -/
def ofBytes (s : List UInt8) : Field :=
  (s.length, fun i => ((s.getD i 0).toNat : ZMod 256))

def payload (x : Field) : List UInt8 :=
  List.ofFn fun i => UInt8.ofNat (x.2 i).val

def usedBytes (x : Field) : List UInt8 := (payload x).take x.1.val

theorem prefix_ofBytes (s : List UInt8) (hs : s.length ≤ 688) : usedBytes (ofBytes s) = s := by
  have hv : ((s.length : ZMod 689)).val = s.length :=
    (ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt (by omega))
  apply List.ext_getElem
  · simp only [usedBytes, payload, ofBytes, hv, List.length_take, List.length_ofFn, min_eq_left hs]
  · intro i h h'
    simp only [usedBytes, payload, ofBytes, List.getElem_take, List.getElem_ofFn, ZMod.val_natCast,
      Option.getD_some, UInt8.ofNat_toNat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h',
      Nat.mod_eq_of_lt (UInt8.toNat_lt _)]

/-- Noncanonical tails use a longer string. Its length recovers the original length
field, and its first 688 bytes retain the full payload. -/
def bytes (x : Field) : List UInt8 :=
  if ofBytes (usedBytes x) = x then usedBytes x
  else payload x ++ List.replicate (x.1.val + 1) 0

theorem bytes_ofBytes (s : List UInt8) (hs : s.length ≤ 688) : bytes (ofBytes s) = s := by
  simp [bytes, prefix_ofBytes s hs]

theorem bytes_length (x : Field) : (bytes x).length ≤ 1377 := by
  have := x.1.val_lt
  simp only [bytes]
  split <;> simp only [usedBytes, payload, List.length_take, List.length_ofFn,
    List.length_replicate, List.length_append] <;> omega

theorem bytes_injective : Function.Injective bytes := by
  intro x y h
  have short (a : Field) : (usedBytes a).length ≤ 688 := by
    simp only [usedBytes, payload, List.length_take, List.length_ofFn]
    exact min_le_right _ _
  have hx := short x
  have hy := short y
  unfold bytes at h
  split at h <;> split at h
  · rename_i ex ey
    exact ex.symm.trans ((congrArg ofBytes h).trans ey)
  · have := congrArg List.length h
    simp only [List.length_append, payload, List.length_ofFn, List.length_replicate] at this
    omega
  · have := congrArg List.length h
    simp only [List.length_append, payload, List.length_ofFn, List.length_replicate] at this
    omega
  · have hl := congrArg List.length h
    simp only [List.length_append, payload, List.length_ofFn, List.length_replicate] at hl
    apply Prod.ext
    · exact ZMod.val_injective _ (by omega)
    · have he := congrArg (List.take 688) h
      rw [List.take_append_of_le_length (by simp only [payload, List.length_ofFn]; rfl),
        List.take_append_of_le_length (by simp only [payload, List.length_ofFn]; rfl)] at he
      have ht (a : Field) : (payload a).take 688 = payload a :=
        List.take_of_length_le (le_of_eq List.length_ofFn)
      rw [ht x, ht y] at he
      funext i
      have eq := congrArg (fun f : Fin 688 → UInt8 => (f i).toNat) (List.ofFn_injective he)
      apply ZMod.val_injective
      simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (x.2 i).val_lt,
        Nat.mod_eq_of_lt (y.2 i).val_lt] using eq

def embed : Field ↪ Address 1377 where
  toFun x := addressOf (bytes x) (bytes_length x)
  inj' x y h := bytes_injective (by simpa only [addressOf_bytes] using congrArg Address.bytes h)

theorem embed_honest (s : List UInt8) (hs : s.length ≤ 688) :
    (embed (ofBytes s)).bytes = s :=
  (addressOf_bytes _ (bytes_length _)).trans (bytes_ofBytes s hs)

/-- Restriction to arbitrary embedded addresses has exactly the uniform table law. -/
theorem uniform_restrict {A D Y : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y]
    (e : A ↪ D) :
    (uniformOfFintype (D → Y)).map (fun f => f ∘ e) = uniformOfFintype (A → Y) := by
  classical
  let eqv := Equiv.ofInjective e e.injective
  let part := Equiv.piEquivPiSubtypeProd (fun x => x ∈ Set.range e) (fun _ => Y)
  let changeIndex := eqv.symm.arrowCongr (Equiv.refl Y)
  have hr : (fun f : D → Y => f ∘ e) = ⇑changeIndex ∘ Prod.fst ∘ ⇑part := rfl
  rw [hr, ← Function.comp_assoc, ← PMF.map_comp, uniformOfFintype_map_equiv,
    ← PMF.map_comp, map_fst_uniformOfFintype, uniformOfFintype_map_equiv]

/-- Embedding the address register keeps the tag, and the coherent tagged query
returns to the embedded subspace. -/
def port : (Tag × Field) ↪ Port 1377 := (Function.Embedding.refl _).prodMap embed

theorem uniform_tagged [Params] :
    (uniformOfFintype (Port 1377 → ShakeOutput)).map (fun f => f ∘ port) =
      uniformOfFintype ((Tag × Field) → ShakeOutput) :=
  uniform_restrict port

/-- Separate the two port tables and the unused high Keccak answer bits. -/
def splitTable [Params] : ((Tag × Field) → ShakeOutput) ≃
    ((Field → HashOutput) × (Field → ShakeOutput)) × (Field → WideAncilla) where
  toFun f := ((fun x => (splitAnswer (f (.keccak,x))).1, fun x => f (.shake,x)),
    fun x => (splitAnswer (f (.keccak,x))).2)
  invFun t
    | (.keccak,x) => splitAnswer.symm (t.1.1 x, t.2 x)
    | (.shake,x) => t.1.2 x
  left_inv f := by
    funext ⟨tag,x⟩
    cases tag with
    | keccak => exact splitAnswer.symm_apply_apply _
    | shake => rfl
  right_inv t := by simp

/-- The full tagged table induces exactly two uniformly and independently
sampled tables of the specified response widths, on every padded address. -/
theorem separate_tables [Params] :
    (uniformOfFintype (Port 1377 → ShakeOutput)).map
      (fun f => ((fun x => lowAnswer (f (port (.keccak,x)))), fun x => f (port (.shake,x)))) =
      uniformOfFintype ((Field → HashOutput) × (Field → ShakeOutput)) := by
  let restrict := fun f : Port 1377 → ShakeOutput => f ∘ port
  change (uniformOfFintype _).map (Prod.fst ∘ ⇑splitTable ∘ restrict) = _
  rw [← Function.comp_assoc, ← PMF.map_comp, uniform_tagged, ← PMF.map_comp,
    uniformOfFintype_map_equiv, map_fst_uniformOfFintype]

/-- A fixed separate-port response, encoded in the common XOR register. -/
def separateRead [Params] (t : (Field → HashOutput) × (Field → ShakeOutput)) :
    Tag × Field → ShakeOutput
  | (.keccak,x) => pad (t.1 x)
  | (.shake,x) => t.2 x

/-- The fixed-table action intertwines with the two separate port responses
on each basis state, for arbitrary initial answer bits and coherent tags. -/
theorem query_embed [Params] (T : AnalysisDom 1377 → ShakeOutput) (x : Tag × Field) (y : ShakeOutput) :
    queryPerm (narrowRead T) (port x, y) =
      (port x, y ^^^ separateRead (splitTable (T ∘ windowCell ∘ port)).1 x) := by
  obtain ⟨tag,x⟩ := x
  cases tag <;> rfl

private theorem conj_basis_intertwine {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (encode : A → B) (actual : B → B) (sim : A → A)
    (h : actual ∘ encode = encode ∘ sim) (ρ : Matrix A A ℂ) :
    Quantum.MatrixMap.conj (Quantum.basisMatrix actual)
        (Quantum.MatrixMap.conj (Quantum.basisMatrix encode) ρ) =
      Quantum.MatrixMap.conj (Quantum.basisMatrix encode)
        (Quantum.MatrixMap.conj (Quantum.basisMatrix sim) ρ) := by
  have hm := congrArg Quantum.basisMatrix h
  rw [Quantum.basisMatrix_comp, Quantum.basisMatrix_comp] at hm
  simpa only [Quantum.MatrixMap.conj_mul, LinearMap.comp_apply] using
    congrArg (fun M : Matrix B A ℂ => Quantum.MatrixMap.conj M ρ) hm

variable [Params]

/-- One coherent tagged call commutes with address encoding on every input state,
including a state entangled with a finite spectator register. -/
theorem query_conj_embed {E : Type} [Fintype E] [DecidableEq E]
    (T : AnalysisDom 1377 → ShakeOutput)
    (ρ : Matrix (((Tag × Field) × ShakeOutput) × E) (((Tag × Field) × ShakeOutput) × E) ℂ) :
    let encode := Prod.map (Prod.map port id) (id : E → E)
    let actual := Prod.map (queryPerm (narrowRead T)) (id : E → E)
    let read := separateRead (splitTable (T ∘ windowCell ∘ port)).1
    let separate := Prod.map (fun (p : (Tag × Field) × ShakeOutput) => (p.1, p.2 ^^^ read p.1))
      (id : E → E)
    Quantum.MatrixMap.conj (Quantum.basisMatrix actual)
        (Quantum.MatrixMap.conj (Quantum.basisMatrix encode) ρ) =
      Quantum.MatrixMap.conj (Quantum.basisMatrix encode)
        (Quantum.MatrixMap.conj (Quantum.basisMatrix separate) ρ) := by
  intro encode actual read separate
  apply conj_basis_intertwine
  funext ⟨⟨x,y⟩,z⟩
  exact congrArg (fun p => (p,z)) (query_embed T x y)

end leanSphincs.ByteQrom.Padded
