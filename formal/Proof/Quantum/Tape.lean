/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Interface.Contract
public import Proof.Quantum.SchemeFacts
public import Proof.Quantum.Certificate.Loads
import Proof.Quantum.Interface.Analysis
import Proof.MultiUser.Reduction.Points

/-!
# The law of the tape and the coverage of its landings

The presampled tape of the planted game (`Tape s w`, `tapeLaw`) and what the structural comparison
and the exchange read from it.

* **Kept instances.** A kept instance is an index below `2^r` (`keptEquiv`), the instances the FORS
  certificate (`Certificate.Good`, `Certificate.cover`) is stated over.
* **Balanced index.** Every index is the digest index of the same number of wide answers
  (`card_parseIndex_fiber`), from the balance of the digest (`MultiUser.Core.average_ptD`).
* **Landings.** The landing of a uniform scan row is a uniform landed answer
  (`rowLaw_map_landing`): a transposition of two landed answers, applied to every answer and to the
  filler, keeps the first landed position and exchanges the two landings. Its kept instance is
  uniform (`rowLaw_map_rowKept`), so the instances of the `s` landings of a uniform tape are
  independent and uniform (`landIdx_law`, and `keptEquiv_landIdx_law` for the certificate's
  ledgers).
* **Overflow.** A row has no landing among its `w` answers with probability `(1 - 2^r/2^h)^w`
  (`rowLaw_overflow`; `overflow_prob` at `h = 28`).
* **Coverage.** A landing opens at most one leaf of each FORS tree of its instance, so the coverage
  of a tape is at most the certificate's `cover` of its ledger of instances (`coverage_le_cover`),
  and at most `2^r · 7^16 / 2^44` on good ledgers (`coverage_density`).
* **The stopped scan.** A row's answers past its landing are never read: the planted game answers
  those scan cells from replacement cells (`Visible.refAnswer_of_row_digest`). Splicing the
  replacement answers into the row past the landing (`ScanRow.splice`) keeps the landing, and with
  the discarded answers it is an involution (`spliceEquiv`, `tapeSpliceEquiv`). Hence a uniform row
  and uniform replacement answers show a uniform start and uniform answers on the scan cells
  (`scan_stopped_eq`), the law of the cut game's scan, and a uniform tape spliced with uniform
  replacement cells is a uniform tape (`tapeLaw_bind_spliceTape`).
-/

@[expose] public section

open scoped ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_prod
  uniformOfFintype_map_equiv)

namespace leanSphincs.QuantumProof

/-! ## Images of uniform laws -/

section Uniform

variable {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

omit [Fintype β] [Nonempty β] in
/-- The mass of a point under the image of a uniform law: the size of its fiber over the size of
the domain. -/
theorem map_uniformOfFintype_apply [DecidableEq β] (f : α → β) (b : β) :
    (uniformOfFintype α).map f b =
      Fintype.card {a // f a = b} * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype, Fintype.card_subtype]
  simp only [uniformOfFintype_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, eq_comm]

/-- The image of a uniform law is uniform when all fibers have the same size. -/
theorem map_uniformOfFintype_of_card_fiber [DecidableEq β] (f : α → β) {c : ℕ}
    (hc : ∀ b, Fintype.card {a // f a = b} = c) :
    (uniformOfFintype α).map f = uniformOfFintype β := by
  have hα : Fintype.card α = Fintype.card β * c := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    simp [hc]
  have hc0 : c ≠ 0 := by
    obtain ⟨a⟩ := ‹Nonempty α›
    rw [← hc (f a)]
    have : Nonempty {a' // f a' = f a} := ⟨⟨a, rfl⟩⟩
    exact Fintype.card_ne_zero
  ext b
  rw [map_uniformOfFintype_apply, hc, uniformOfFintype_apply, hα, Nat.cast_mul,
    ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
    ENNReal.mul_inv_cancel (by exact_mod_cast hc0) (by simp), mul_one]

/-- A map that sends a uniform law to a uniform law has fibers of size `|α| / |β|`. -/
theorem card_fiber_mul_card_of_map [DecidableEq β] {f : α → β}
    (h : (uniformOfFintype α).map f = uniformOfFintype β) (b : β) :
    Fintype.card {a // f a = b} * Fintype.card β = Fintype.card α := by
  have hb := DFunLike.congr_fun h b
  rw [map_uniformOfFintype_apply, uniformOfFintype_apply, ← div_eq_mul_inv,
    inv_eq_one_div, ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp),
    mul_one, mul_comm] at hb
  exact_mod_cast hb

/-- A map that sends a uniform law to a uniform law does so coordinatewise on functions: the
images of independent uniform coordinates are independent and uniform. -/
theorem map_uniformOfFintype_pi {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {f : α → β} (h : (uniformOfFintype α).map f = uniformOfFintype β) :
    (uniformOfFintype (ι → α)).map (fun t i => f (t i)) = uniformOfFintype (ι → β) := by
  have hfib (b : β) : Fintype.card {a // f a = b} = Fintype.card α / Fintype.card β :=
    (Nat.div_eq_of_eq_mul_left Fintype.card_pos (card_fiber_mul_card_of_map h b).symm).symm
  refine map_uniformOfFintype_of_card_fiber _
    (c := (Fintype.card α / Fintype.card β) ^ Fintype.card ι) fun g => ?_
  rw [Fintype.card_congr ((Equiv.subtypeEquivRight
      (q := fun t : ι → α => ∀ i, f (t i) = g i) fun t => funext_iff).trans
      (Equiv.subtypePiEquivPi (β := fun _ => α) (p := fun i a => f a = g i))), Fintype.card_pi]
  simp [hfib]

/-- The first coordinate of a uniform pair is uniform. -/
theorem map_fst_uniformOfFintype [DecidableEq α] :
    (uniformOfFintype (α × β)).map Prod.fst = uniformOfFintype α :=
  map_uniformOfFintype_of_card_fiber _ (c := Fintype.card β) fun a => Fintype.card_congr
    { toFun := fun p => p.1.2
      invFun := fun b => ⟨(a, b), rfl⟩
      left_inv := by rintro ⟨⟨_, _⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }

/-- Sampling a uniform `a`, then the image of a uniform `b` under `g a`, is the image of a uniform
pair. -/
theorem bind_map_uniformOfFintype {γ : Type*} (g : α → β → γ) :
    ((uniformOfFintype α).bind fun a => (uniformOfFintype β).map (g a)) =
      (uniformOfFintype (α × β)).map fun p => g p.1 p.2 := by
  rw [← uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

/-- The probability of an event under a uniform law: the number of its points over the size of the
domain. -/
theorem toOuterMeasure_uniformOfFintype (p : α → Prop) [DecidablePred p] :
    (uniformOfFintype α).toOuterMeasure {a | p a} =
      Fintype.card {a // p a} * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [PMF.toOuterMeasure_apply_fintype, Fintype.card_subtype]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, uniformOfFintype_apply, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

end Uniform

variable [Params]

/-! ## Kept instances -/

/-- The kept instances as the indices below `2^r`: a kept instance is its index (the bijection of
`card_kept`). -/
def keptEquiv : Kept ≃ Fin (2 ^ subtreeHeight) where
  toFun i := ⟨i.1.val, (landed_iff i.1).1 i.2⟩
  invFun j := ⟨⟨j.val, j.isLt.trans_le (Nat.pow_le_pow_right (by decide) Params.subtreeHeight_le)⟩,
    (landed_iff _).2 j.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The index of `keptEquiv i` is that of `i`. -/
@[simp]
theorem keptEquiv_apply_val (i : Kept) : (keptEquiv i).val = i.1.val :=
  rfl

/-- There is a kept instance: index `0`. -/
instance : Nonempty Kept :=
  ⟨⟨⟨0, Nat.two_pow_pos _⟩, (landed_iff _).2 (Nat.two_pow_pos _)⟩⟩

/-- The kept instance of a landed answer: its index. -/
def keptOf (z : LandedAnswer) : Kept :=
  ⟨parseIndex z.1, z.2⟩

/-! ## The digest index of a wide answer -/

/-- The digest index of a uniform Keccak-256 answer is uniform: every index is the digest index of
`|HashOutput| / 2^h` answers. -/
theorem card_blockIndex_fiber (i : Index) :
    Fintype.card {u : HashOutput // Concrete.blockIndex u = i} * 2 ^ totalHeight =
      Fintype.card HashOutput := by
  have h := MultiUser.Core.average_ptD
    (fun d : Index × (FTree → FLeaf) => if d.1 = i then (1 : ℝ≥0∞) else 0)
  show Fintype.card {u : HashOutput // (MultiUser.Core.ptD u).1 = i} * 2 ^ totalHeight = _
  rw [MultiUser.Cover.average_indicator, MultiUser.Cover.average_indicator] at h
  have hsel : (Finset.univ.filter fun d : Index × (FTree → FLeaf) => d.1 = i).card =
      Fintype.card (FTree → FLeaf) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun p => p.1.2
        invFun := fun b => ⟨(i, b), rfl⟩
        left_inv := by rintro ⟨⟨_, _⟩, rfl⟩; rfl
        right_inv := fun _ => rfl }
  rw [hsel, Fintype.card_prod, Fintype.card_fin, ← Fintype.card_subtype,
    ENNReal.div_eq_div_iff (Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by positivity)
      Fintype.card_ne_zero)) (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj] at h
  refine Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := FTree → FLeaf)) ?_
  rw [← h]
  ring

/-- The digest index of a uniform wide answer is uniform: every index is the digest index of
`|ShakeOutput| / 2^h` wide answers. -/
theorem card_parseIndex_fiber (i : Index) :
    Fintype.card {y : ShakeOutput // parseIndex y = i} * 2 ^ totalHeight =
      Fintype.card ShakeOutput := by
  rw [Fintype.card_congr (splitAnswer.subtypeEquiv (p := fun y => parseIndex y = i)
      (q := fun p => Concrete.blockIndex p.1 = i) fun y => by rw [splitAnswer_fst]; rfl),
    Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (β := WideAncilla)
      (p := fun u : HashOutput => Concrete.blockIndex u = i)), Fintype.card_prod, mul_right_comm,
    card_blockIndex_fiber, ← Fintype.card_prod, Fintype.card_congr splitAnswer]

/-- The fiber of `keptOf` over a kept instance is the fiber of its index under `parseIndex`. -/
def keptOfFiberEquiv (i : Kept) :
    {z : LandedAnswer // keptOf z = i} ≃ {y : ShakeOutput // parseIndex y = i.1} where
  toFun z := ⟨z.1.1, congrArg Subtype.val z.2⟩
  invFun y := ⟨⟨y.1, by rw [y.2]; exact i.2⟩, Subtype.ext y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The kept instance of a uniform landed answer is uniform. -/
theorem uniformOfFintype_map_keptOf :
    (uniformOfFintype LandedAnswer).map keptOf = uniformOfFintype Kept :=
  map_uniformOfFintype_of_card_fiber _ (c := Fintype.card ShakeOutput / 2 ^ totalHeight) fun i => by
    rw [Fintype.card_congr (keptOfFiberEquiv i)]
    exact (Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos _) (card_parseIndex_fiber i.1).symm).symm

/-- A share `2^r / 2^h` of the wide answers have a kept index. -/
theorem card_landedAnswer_mul :
    Fintype.card LandedAnswer * 2 ^ totalHeight = 2 ^ subtreeHeight * Fintype.card ShakeOutput := by
  let i : Kept := Classical.arbitrary Kept
  rw [← card_fiber_mul_card_of_map uniformOfFintype_map_keptOf i,
    Fintype.card_congr (keptOfFiberEquiv i), card_kept, mul_right_comm, card_parseIndex_fiber,
    mul_comm]

/-! ## The landing of a scan row -/

variable {s w : ℕ}

/-- A scan row has no landed answer exactly when none of its answers has a kept index. -/
theorem firstLanded_eq_none_iff {row : ScanRow w} :
    firstLanded row = none ↔ ∀ i, ¬ Landed (parseIndex (row.answers i)) := by
  simp [firstLanded, List.find?_eq_none]

/-- The first landed answer of a scan row is the first answer with a kept index. -/
theorem firstLanded_eq_some_iff {row : ScanRow w} {i : Fin w} :
    firstLanded row = some i ↔
      Landed (parseIndex (row.answers i)) ∧ ∀ j < i, ¬ Landed (parseIndex (row.answers j)) := by
  rw [firstLanded, List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hi, k, hk, hki, hlt⟩
    simp only [List.getElem_finRange] at hki
    subst hki
    refine ⟨by simpa using hi, fun j hj => ?_⟩
    simpa using hlt j.val (by simpa [Fin.lt_def] using hj)
  · rintro ⟨hi, hlt⟩
    refine ⟨by simpa using hi, i.val, by simp, by simp, fun j hj => ?_⟩
    have hjw : j < w := hj.trans i.isLt
    simpa using hlt ⟨j, hjw⟩ (by simpa [Fin.lt_def] using hj)

/-- The landing of a row whose first landed answer is at `i` is that answer. -/
theorem landing_val_of_firstLanded_eq_some {row : ScanRow w} {i : Fin w}
    (h : firstLanded row = some i) : (landing row).1 = row.answers i := by
  unfold landing
  split <;> simp_all

/-- The landing of a row without a landed answer is its filler. -/
theorem landing_of_firstLanded_eq_none {row : ScanRow w} (h : firstLanded row = none) :
    landing row = row.filler := by
  unfold landing
  split <;> simp_all

/-- The landing offset of a row whose first landed answer is at `i` is `i`. -/
theorem landingOffset_of_firstLanded_eq_some {row : ScanRow w} {i : Fin w}
    (h : firstLanded row = some i) : landingOffset row = i.val := by
  simp [landingOffset, h]

/-- The landing offset of a row without a landed answer is `w`. -/
theorem landingOffset_of_firstLanded_eq_none {row : ScanRow w} (h : firstLanded row = none) :
    landingOffset row = w := by
  simp [landingOffset, h]

/-- The kept instance of a row's landing. -/
def rowKept (row : ScanRow w) : Kept :=
  keptOf (landing row)

/-- The instance of slot `j` is the kept instance of its row's landing. -/
theorem landIdx_apply (t : Tape s w) (j : Fin s) : landIdx t j = rowKept (t j) :=
  rfl

/-- Apply a permutation of the wide answers that preserves kept indices to every answer and to the
filler of a scan row. -/
def ScanRow.permAnswers (π : Equiv.Perm ShakeOutput)
    (hπ : ∀ y, Landed (parseIndex (π y)) ↔ Landed (parseIndex y)) : Equiv.Perm (ScanRow w) where
  toFun row := ⟨row.start, fun i => π (row.answers i), ⟨π row.filler.1, (hπ _).2 row.filler.2⟩⟩
  invFun row := ⟨row.start, fun i => π.symm (row.answers i),
    ⟨π.symm row.filler.1, (hπ _).1 (by rw [Equiv.apply_symm_apply]; exact row.filler.2)⟩⟩
  left_inv row := by simp
  right_inv row := by simp

/-- A permutation that preserves kept indices keeps the first landed position of a row. -/
theorem firstLanded_permAnswers (π : Equiv.Perm ShakeOutput)
    (hπ : ∀ y, Landed (parseIndex (π y)) ↔ Landed (parseIndex y)) (row : ScanRow w) :
    firstLanded (ScanRow.permAnswers π hπ row) = firstLanded row := by
  simp only [firstLanded, ScanRow.permAnswers, Equiv.coe_fn_mk, hπ]

/-- A permutation that preserves kept indices moves the landing of a row by itself. -/
theorem landing_permAnswers (π : Equiv.Perm ShakeOutput)
    (hπ : ∀ y, Landed (parseIndex (π y)) ↔ Landed (parseIndex y)) (row : ScanRow w) :
    (landing (ScanRow.permAnswers π hπ row)).1 = π (landing row).1 := by
  have hfirst := firstLanded_permAnswers π hπ row
  cases h : firstLanded row with
  | none =>
      rw [landing_of_firstLanded_eq_none (hfirst.trans h), landing_of_firstLanded_eq_none h]
      rfl
  | some i =>
      rw [landing_val_of_firstLanded_eq_some (hfirst.trans h),
        landing_val_of_firstLanded_eq_some h]
      rfl

/-- Any two landed answers are the landing of equally many scan rows. -/
theorem card_landing_fiber (z z' : LandedAnswer) :
    Fintype.card {row : ScanRow w // landing row = z} =
      Fintype.card {row : ScanRow w // landing row = z'} := by
  have hπ (y : ShakeOutput) :
      Landed (parseIndex (Equiv.swap z.1 z'.1 y)) ↔ Landed (parseIndex y) := by
    rcases eq_or_ne y z.1 with rfl | hz
    · simp only [Equiv.swap_apply_left]
      exact ⟨fun _ => z.2, fun _ => z'.2⟩
    rcases eq_or_ne y z'.1 with rfl | hz'
    · simp only [Equiv.swap_apply_right]
      exact ⟨fun _ => z'.2, fun _ => z.2⟩
    rw [Equiv.swap_apply_of_ne_of_ne hz hz']
  refine Fintype.card_congr (Equiv.subtypeEquiv (ScanRow.permAnswers _ hπ) fun row => ?_)
  rw [Subtype.ext_iff, Subtype.ext_iff, landing_permAnswers, ← Equiv.eq_symm_apply,
    Equiv.symm_swap, Equiv.swap_apply_right]

/-- The landing of a uniform scan row is a uniform landed answer. -/
theorem rowLaw_map_landing (w : ℕ) :
    (rowLaw w).map landing = uniformOfFintype LandedAnswer :=
  map_uniformOfFintype_of_card_fiber _ fun z => card_landing_fiber z ⟨0, landed_parseIndex_zero⟩

/-- The kept instance of the landing of a uniform scan row is uniform. -/
theorem rowLaw_map_rowKept (w : ℕ) : (rowLaw w).map rowKept = uniformOfFintype Kept := by
  rw [show (rowKept : ScanRow w → Kept) = keptOf ∘ landing from rfl, ← PMF.map_comp,
    rowLaw_map_landing, uniformOfFintype_map_keptOf]

/-- The instances of the landings of a uniform tape are independent and uniform on the kept
instances. -/
theorem landIdx_law (s w : ℕ) :
    (tapeLaw s w).map landIdx = uniformOfFintype (Fin s → Kept) :=
  map_uniformOfFintype_pi (rowLaw_map_rowKept w)

/-- The ledger of instances of a uniform tape, read as indices below `2^r`, is uniform: it is the
uniform ledger that the FORS certificate averages over. -/
theorem keptEquiv_landIdx_law (s w : ℕ) :
    (tapeLaw s w).map (fun t => keptEquiv ∘ landIdx t) =
      uniformOfFintype (Fin s → Fin (2 ^ subtreeHeight)) := by
  have hcomp : (fun t : Tape s w => keptEquiv ∘ landIdx t) =
      Equiv.arrowCongr (Equiv.refl (Fin s)) keptEquiv ∘ landIdx :=
    rfl
  rw [hcomp, ← PMF.map_comp, landIdx_law, uniformOfFintype_map_equiv]

/-! ## Overflow -/

/-- The answers of a uniform scan row are independent and uniform. -/
theorem rowLaw_map_answers (w : ℕ) :
    (rowLaw w).map ScanRow.answers = uniformOfFintype (Fin w → ShakeOutput) :=
  map_uniformOfFintype_of_card_fiber _ (c := Fintype.card (Randomness × LandedAnswer)) fun a =>
    Fintype.card_congr
      { toFun := fun row => (row.1.start, row.1.filler)
        invFun := fun p => ⟨⟨p.1, a, p.2⟩, rfl⟩
        left_inv := by rintro ⟨⟨_, _, _⟩, rfl⟩; rfl
        right_inv := fun _ => rfl }

/-- `w` independent uniform wide answers have no kept index with probability `(1 - 2^r/2^h)^w`. -/
theorem toOuterMeasure_noLanding (w : ℕ) :
    (uniformOfFintype (Fin w → ShakeOutput)).toOuterMeasure
        {a | ∀ i, ¬ Landed (parseIndex (a i))} =
      (1 - (2 ^ subtreeHeight : ℝ≥0∞) / 2 ^ totalHeight) ^ w := by
  rw [toOuterMeasure_uniformOfFintype, Fintype.card_congr (Equiv.subtypePiEquivPi
    (β := fun _ : Fin w => ShakeOutput) (p := fun _ y => ¬ Landed (parseIndex y)))]
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  have hu : Fintype.card {y : ShakeOutput // ¬ Landed (parseIndex y)} =
      Fintype.card ShakeOutput - Fintype.card LandedAnswer :=
    Fintype.card_subtype_compl _
  have hN0 : (Fintype.card ShakeOutput : ℝ≥0∞) ≠ 0 := by simp
  have hNt : (Fintype.card ShakeOutput : ℝ≥0∞) ≠ ⊤ := by simp
  have hratio : (Fintype.card LandedAnswer : ℝ≥0∞) * (Fintype.card ShakeOutput : ℝ≥0∞)⁻¹ =
      (2 ^ subtreeHeight : ℝ≥0∞) / 2 ^ totalHeight := by
    rw [← div_eq_mul_inv, ENNReal.div_eq_div_iff (by simp) (by simp) hN0 hNt,
      mul_comm (2 ^ totalHeight : ℝ≥0∞)]
    exact_mod_cast card_landedAnswer_mul.trans (mul_comm _ _)
  rw [ENNReal.inv_pow, ← mul_pow, hu, ENNReal.natCast_sub,
    ENNReal.sub_mul fun _ _ => ENNReal.inv_ne_top.2 hN0, ENNReal.mul_inv_cancel hN0 hNt, hratio]

/-- A uniform scan row has no landed answer with probability `(1 - 2^r/2^h)^w`. -/
theorem rowLaw_overflow (w : ℕ) :
    (rowLaw w).toOuterMeasure {row | firstLanded row = none} =
      (1 - (2 ^ subtreeHeight : ℝ≥0∞) / 2 ^ totalHeight) ^ w := by
  have hset : {row : ScanRow w | firstLanded row = none} =
      ScanRow.answers ⁻¹' {a | ∀ i, ¬ Landed (parseIndex (a i))} := by
    ext row
    simp [firstLanded_eq_none_iff]
  rw [hset, ← PMF.toOuterMeasure_map_apply, rowLaw_map_answers, toOuterMeasure_noLanding]

/-- At `h = 28` a uniform scan row has no landed answer with probability `(1 - 2^r/2^28)^w`. -/
theorem overflow_prob (hh : totalHeight = 28) (w : ℕ) :
    (rowLaw w).toOuterMeasure {row | firstLanded row = none} =
      (1 - (2 ^ subtreeHeight : ℝ≥0∞) / 2 ^ 28) ^ w := by
  rw [rowLaw_overflow, hh]

/-- The overflow probability at `h = 28` as a real number. -/
theorem overflow_prob_eq_ofReal (hh : totalHeight = 28) (w : ℕ) :
    (rowLaw w).toOuterMeasure {row | firstLanded row = none} =
      ENNReal.ofReal ((1 - 2 ^ subtreeHeight / 2 ^ 28 : ℝ) ^ w) := by
  have hle : (2 : ℝ) ^ subtreeHeight ≤ 2 ^ 28 :=
    pow_le_pow_right₀ (by norm_num) (hh ▸ Params.subtreeHeight_le)
  have hx : (2 : ℝ) ^ subtreeHeight / 2 ^ 28 ≤ 1 := (div_le_one (by positivity)).2 hle
  rw [overflow_prob hh, ENNReal.ofReal_pow (sub_nonneg.2 hx),
    ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-! ## Coverage -/

/-- A ledger of kept instances and its image under `keptEquiv` have the same loads. -/
theorem loads_keptEquiv {α : Type*} [Fintype α] (f : α → Kept) (i : Kept) :
    Certificate.loads (keptEquiv ∘ f) (keptEquiv i) = Certificate.loads f i := by
  simp only [Certificate.loads, Function.comp_apply, Equiv.apply_eq_iff_eq]

/-- A landing opens one leaf of each FORS tree of its instance: an instance has at most as many
opened leaves in a tree as landings. -/
theorem card_openedLeaves_le (t : Tape s w) (i : Kept) (tr : FTree) :
    (openedLeaves t i tr).card ≤ Certificate.loads (landIdx t) i :=
  Finset.card_image_le

/-- With `16` FORS trees, the coverage of a tape is at most the certificate's `cover` of its
ledger of instances: an instance that `L` landings select has at most `L` opened leaves in each of
its `16` trees, so at most `L^16` of its leaf selections are covered. -/
theorem coverage_le_cover (hk : forsTrees = 16) (t : Tape s w) :
    coverage t ≤ Certificate.cover (keptEquiv ∘ landIdx t) := by
  rw [coverage, Certificate.cover, ← keptEquiv.sum_comp, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [loads_keptEquiv]
  calc ∏ tr : FTree, ((openedLeaves t i tr).card : ℚ)
      ≤ ∏ _tr : FTree, (Certificate.loads (landIdx t) i : ℚ) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
          fun tr _ => by exact_mod_cast card_openedLeaves_le t i tr
    _ = (Certificate.loads (landIdx t) i : ℚ) ^ 16 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hk]

omit [Params] in
/-- On a good ledger the cover is at most that of `7` slots in every instance. -/
theorem cover_le_of_good {α : Type*} [Fintype α] {n : ℕ} {f : α → Fin n}
    (hg : Certificate.Good f) : Certificate.cover f ≤ n * 7 ^ 16 / 2 ^ 44 := by
  calc Certificate.cover f ≤ ∑ _i : Fin n, (7 : ℚ) ^ 16 / 2 ^ 44 :=
        Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hg i) 16) (by positivity)
    _ = n * 7 ^ 16 / 2 ^ 44 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

/-- With `16` FORS trees, a tape whose ledger of instances is good covers a share of the digests
at most `2^r · 7^16 / 2^188`. -/
theorem coverage_density (hk : forsTrees = 16) (t : Tape s w)
    (hg : Certificate.Good (keptEquiv ∘ landIdx t)) :
    coverage t / 2 ^ 144 ≤ 2 ^ subtreeHeight * 7 ^ 16 / 2 ^ 188 := by
  have h := (coverage_le_cover hk t).trans (cover_le_of_good hg)
  push_cast at h
  calc coverage t / 2 ^ 144 ≤ 2 ^ subtreeHeight * 7 ^ 16 / 2 ^ 44 / 2 ^ 144 :=
        div_le_div_of_nonneg_right h (by positivity)
    _ = 2 ^ subtreeHeight * 7 ^ 16 / 2 ^ 188 := by
        rw [div_div, ← pow_add]

/-! ## The stopped scan -/

/-- The answers of a scan row through its landing, and the replacement answers `repl` past it:
what the scan cells show once the row's slot is requested. -/
def spliceAnswers (row : ScanRow w) (repl : Fin w → ShakeOutput) (i : Fin w) : ShakeOutput :=
  if i.val ≤ landingOffset row then row.answers i else repl i

/-- The answers a splice discards: the replacement answers through the landing and the row's
answers past it. -/
def spliceRest (row : ScanRow w) (repl : Fin w → ShakeOutput) (i : Fin w) : ShakeOutput :=
  if i.val ≤ landingOffset row then repl i else row.answers i

/-- Two scan rows with the same start, answers and filler are equal. -/
theorem ScanRow.ext' {r r' : ScanRow w} (hstart : r.start = r'.start)
    (hanswers : r.answers = r'.answers) (hfiller : r.filler = r'.filler) : r = r' := by
  cases r
  cases r'
  simp_all

/-- A scan row with its answers past the landing replaced by `repl`. -/
def ScanRow.splice (row : ScanRow w) (repl : Fin w → ShakeOutput) : ScanRow w :=
  ⟨row.start, spliceAnswers row repl, row.filler⟩

/-- Splicing keeps the first landed answer. -/
theorem firstLanded_splice (row : ScanRow w) (repl : Fin w → ShakeOutput) :
    firstLanded (row.splice repl) = firstLanded row := by
  cases h : firstLanded row with
  | none =>
      have hoff := landingOffset_of_firstLanded_eq_none h
      rw [firstLanded_eq_none_iff] at h ⊢
      intro i
      simpa [ScanRow.splice, spliceAnswers, hoff, i.isLt.le] using h i
  | some i =>
      have hoff := landingOffset_of_firstLanded_eq_some h
      rw [firstLanded_eq_some_iff] at h ⊢
      refine ⟨by simpa [ScanRow.splice, spliceAnswers, hoff] using h.1, fun j hj => ?_⟩
      have hji : j.val ≤ i.val := le_of_lt hj
      simpa [ScanRow.splice, spliceAnswers, hoff, hji] using h.2 j hj

/-- Splicing keeps the landing offset. -/
theorem landingOffset_splice (row : ScanRow w) (repl : Fin w → ShakeOutput) :
    landingOffset (row.splice repl) = landingOffset row := by
  simp only [landingOffset, firstLanded_splice]

/-- Splicing keeps the landing. -/
theorem landing_splice (row : ScanRow w) (repl : Fin w → ShakeOutput) :
    landing (row.splice repl) = landing row := by
  have hfirst := firstLanded_splice row repl
  cases h : firstLanded row with
  | none =>
      rw [landing_of_firstLanded_eq_none (hfirst.trans h), landing_of_firstLanded_eq_none h]
      rfl
  | some i =>
      have hoff := landingOffset_of_firstLanded_eq_some h
      refine Subtype.ext ?_
      rw [landing_val_of_firstLanded_eq_some (hfirst.trans h),
        landing_val_of_firstLanded_eq_some h]
      simp [ScanRow.splice, spliceAnswers, hoff]

/-- Splicing keeps the landing value. -/
theorem landingValue_splice (row : ScanRow w) (repl : Fin w → ShakeOutput) :
    landingValue (row.splice repl) = landingValue row := by
  rw [landingValue, landing_splice, landingValue]

/-- Splicing keeps the randomizer of the landing. -/
theorem landingRandomness_splice (row : ScanRow w) (repl : Fin w → ShakeOutput) :
    landingRandomness (row.splice repl) = landingRandomness row := by
  rw [landingRandomness, landingOffset_splice]
  rfl

/-- Splicing back the discarded answers restores the row. -/
theorem splice_splice_spliceRest (row : ScanRow w) (repl : Fin w → ShakeOutput) :
    (row.splice repl).splice (spliceRest row repl) = row := by
  refine ScanRow.ext' rfl (funext fun i => ?_) rfl
  show spliceAnswers (row.splice repl) (spliceRest row repl) i = row.answers i
  rw [spliceAnswers, landingOffset_splice]
  simp only [ScanRow.splice, spliceAnswers, spliceRest]
  by_cases hi : i.val ≤ landingOffset row <;> simp [hi]

/-- Splicing back the discarded answers discards the replacement answers. -/
theorem spliceRest_splice_spliceRest (row : ScanRow w) (repl : Fin w → ShakeOutput) :
    spliceRest (row.splice repl) (spliceRest row repl) = repl := by
  funext i
  simp only [spliceRest, landingOffset_splice]
  split_ifs <;> simp_all [ScanRow.splice, spliceAnswers]

/-- Splicing a row with replacement answers, together with the discarded answers, as an
involution: the row keeps its start, filler and answers through the landing and takes the
replacement answers past it, while the replacement answers through the landing and the row's
answers past it are set aside. -/
def spliceEquiv (w : ℕ) : Equiv.Perm (ScanRow w × (Fin w → ShakeOutput)) :=
  Function.Involutive.toPerm (fun p => (p.1.splice p.2, spliceRest p.1 p.2)) fun p =>
    Prod.ext (splice_splice_spliceRest p.1 p.2) (spliceRest_splice_spliceRest p.1 p.2)

/-- The law of a slot's scan in the cut game: a uniform start and independent uniform answers on
its `w` scan cells, which the exchange fills from the slot's fresh bank row. -/
noncomputable def lazyScanLaw (w : ℕ) : PMF (Randomness × (Fin w → ShakeOutput)) :=
  uniformOfFintype _

/-- What the scan cells of a tape row show with the replacement answers `repl`: the row's start, its
answers through the landing and the replacement answers past it. -/
def rowObservation (row : ScanRow w) (repl : Fin w → ShakeOutput) :
    Randomness × (Fin w → ShakeOutput) :=
  (row.start, spliceAnswers row repl)

/-- **The stopped-product decomposition.** A uniform tape row read through its landing, with fresh
uniform answers past it, shows the law of the cut game's scan: a uniform start and independent
uniform answers. -/
theorem scan_stopped_eq (w : ℕ) :
    lazyScanLaw w = (rowLaw w).bind fun row =>
      (uniformOfFintype (Fin w → ShakeOutput)).map (rowObservation row) := by
  have hobs : (fun p : ScanRow w × (Fin w → ShakeOutput) => rowObservation p.1 p.2) =
      (fun p => (p.1.start, p.1.answers)) ∘ spliceEquiv w :=
    rfl
  rw [rowLaw, bind_map_uniformOfFintype, hobs, ← PMF.map_comp,
    uniformOfFintype_map_equiv, lazyScanLaw]
  refine (map_uniformOfFintype_of_card_fiber _
    (c := Fintype.card (LandedAnswer × (Fin w → ShakeOutput))) fun v => ?_).symm
  exact Fintype.card_congr
    { toFun := fun p => (p.1.1.filler, p.1.2)
      invFun := fun q => ⟨(⟨v.1, v.2, q.1⟩, q.2), rfl⟩
      left_inv := by rintro ⟨⟨⟨_, _, _⟩, _⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }

/-- A tape with replacement answers past each landing: row `j` takes the replacement answers
`repl (j, ·)`, the replacement cells of its slot. -/
def spliceTape (t : Tape s w) (repl : Fin s × Fin w → ShakeOutput) : Tape s w :=
  fun j => (t j).splice fun i => repl (j, i)

/-- Splicing a tape keeps the instances of its landings. -/
theorem landIdx_spliceTape (t : Tape s w) (repl : Fin s × Fin w → ShakeOutput) :
    landIdx (spliceTape t repl) = landIdx t := by
  funext j
  simp only [landIdx_apply, rowKept, spliceTape, landing_splice]

/-- Splicing a tape keeps its opened leaves. -/
theorem openedLeaves_spliceTape (t : Tape s w) (repl : Fin s × Fin w → ShakeOutput) :
    openedLeaves (spliceTape t repl) = openedLeaves t := by
  funext i tr
  simp only [openedLeaves, landIdx_spliceTape, spliceTape, landingValue_splice]

/-- Splicing a tape keeps its coverage. -/
theorem coverage_spliceTape (t : Tape s w) (repl : Fin s × Fin w → ShakeOutput) :
    coverage (spliceTape t repl) = coverage t := by
  simp only [coverage, openedLeaves_spliceTape]

/-- Splicing a tape with replacement cells, together with the discarded answers, as an involution
(`spliceEquiv` in every row). -/
def tapeSpliceEquiv (s w : ℕ) : Equiv.Perm (Tape s w × (Fin s × Fin w → ShakeOutput)) :=
  Function.Involutive.toPerm
    (fun p => (spliceTape p.1 p.2, fun k => spliceRest (p.1 k.1) (fun i => p.2 (k.1, i)) k.2))
    fun p => by
      refine Prod.ext (funext fun j => splice_splice_spliceRest _ _) (funext fun k => ?_)
      exact congrFun (spliceRest_splice_spliceRest (p.1 k.1) fun i => p.2 (k.1, i)) k.2

/-- **The stopped tape.** A uniform tape spliced with uniform replacement cells past its landings
is a uniform tape. -/
theorem tapeLaw_bind_spliceTape (s w : ℕ) :
    ((tapeLaw s w).bind fun t =>
      (uniformOfFintype (Fin s × Fin w → ShakeOutput)).map (spliceTape t)) = tapeLaw s w := by
  have hsplice : (fun p : Tape s w × (Fin s × Fin w → ShakeOutput) => spliceTape p.1 p.2) =
      Prod.fst ∘ tapeSpliceEquiv s w :=
    rfl
  rw [tapeLaw, bind_map_uniformOfFintype, hsplice, ← PMF.map_comp,
    uniformOfFintype_map_equiv, map_fst_uniformOfFintype]

/-- Once the message `m` holds slot `j`, the reference table answers the scan cell at offset
`i < w` from the slot's start with the spliced answer: the tape's answer through the landing, the
replacement cell `(j, i)` past it. -/
theorem Visible.refAnswer_of_row_digest {B : ℕ} (v : Visible s w) {h : SlotHistory}
    (f : FreeCell s w B → ShakeOutput) {y : AnalysisDom B} {m : Message} {r : Randomness}
    (hy : v.row y = .digest m r) (hm : h.Signed m) (hj : h.slotOf m < s)
    (hoff : (r - (v.tape ⟨h.slotOf m, hj⟩).start).toNat < w) :
    v.refAnswer h f y = spliceAnswers (v.tape ⟨h.slotOf m, hj⟩)
      (fun i => f (.inr (⟨h.slotOf m, hj⟩, i))) ⟨_, hoff⟩ := by
  simp only [Visible.refAnswer, Visible.route, hy, hm, hj, and_self, hoff,
    spliceAnswers]
  split_ifs <;> rfl

end leanSphincs.QuantumProof
