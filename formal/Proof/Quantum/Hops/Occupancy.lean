/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Proof.Quantum.Hops.Live
import VCVio.Quantum.Oracle.Compressed.GoodProjector

/-!
# Charging the live digest slices

Occupation starts at zero in each public key fiber. Each direct call
can raise it by at most its trace. The signing operation preserves the
unretired cells in expectation, including the overflow outcome.
-/

@[expose] public section
open Quantum QuantumRuntime Exchange SliceOccupancy Matrix
open scoped ENNReal Kronecker ComplexOrder
namespace leanSphincs.QuantumProof.ScanLayout
open QuantumGame
variable [Params] {B L : ℕ}

noncomputable def occ (S : Finset (Cell B L)) :=
  layoutOccupancy MasterSeed (layout B L) S

noncomputable def proj (x : Cell B L) :=
  layoutCellOccupied MasterSeed (layout B L) x

theorem sum_cells (S : Finset (Cell B L)) {A : Type} [Fintype A]
    {M : Matrix (A × ExchangeReg B L) (A × ExchangeReg B L) ℂ} (hM : M.PosSemidef) :
    potential (occ S) M = ∑ x ∈ S, potential (proj x) M := by
  refine potential_eq_sum S _ _ ?_ hM
  rw [occ, conjTranspose_layoutOccupancy_mul_self]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [proj, layoutCellOccupied, conjTranspose_submatrix, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_cellOccupied, submatrix_mul_equiv, ← mul_kronecker_mul,
    cellOccupied_mul_self, Matrix.one_mul]

omit [Params] in
theorem kron_zero {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (x : X) : piKron (Pi.mulSingle x (0 : Matrix Y Y ℂ)) = 0 := by
  ext i j
  rw [piKron_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp)

omit [Params] in
theorem zero_of_mul {D A : Type} [Fintype D] [Fintype A] [DecidableEq A] (K : Matrix D D ℂ)
    (M : Matrix (A × D) (A × D) ℂ) (hz : 0 = ((1 : Matrix A A ℂ) ⊗ₖ K) * M) :
    potential K M = 0 := by
  rw [potential, MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply, ← hz]
  simp

theorem init_zero (pk : PublicKey) (h : SlotHistory) {A : Type} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℂ) (hM : M.PosSemidef) :
    potential (occ (B := B) (L := L) (live pk h))
      (M ⊗ₖ ((exchangeRuntime B L).init pk).matrix) = 0 := by
  have hpos := hM.kronecker ((exchangeRuntime B L).init pk).posSemidef
  refine (sum_cells (B := B) (L := L) (live pk h) hpos).trans ?_
  apply Finset.sum_eq_zero
  intro x hx
  rw [mem_live] at hx
  obtain ⟨m,_,r,hr⟩ := hx
  have hu : Unused ({x} : Finset (Cell B L)) := by
    have sub : ({x} : Finset (Cell B L)) ⊆ Finset.univ.map (slice pk m) :=
      Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨r,Finset.mem_univ _,hr⟩)
    exact ⟨fun i hi => (unused_slice pk m).1 i (sub hi),
      fun w hw hi => (unused_slice pk m).2 w hw (sub hi)⟩
  have hh := project _ _ _ (init_blind pk hu M)
  have orth : proj x * (intervalUniform {x} ⊗ₖ (1 : Matrix MasterSeed MasterSeed ℂ)).submatrix
      (layout B L) (layout B L) = 0 := by
    rw [proj, layoutCellOccupied, submatrix_mul_equiv, ← mul_kronecker_mul,
      cellOccupied, intervalUniform_singleton, piKron_mulSingle_mul,
      Matrix.sub_mul, Matrix.one_mul, uniformProj_mul_self, sub_self]
    rw [kron_zero, zero_kronecker]
    rfl
  have he := congrArg (fun N => ((1 : Matrix A A ℂ) ⊗ₖ proj x) * N) hh
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul, orth, kronecker_zero, Matrix.zero_mul] at he
  exact zero_of_mul _ _ he

omit [Params] in
theorem growth {X Y G D J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] (ι : D ≃ (X → Y) × G) (S : Finset X)
    (π : Equiv.Perm (J × D)) (w : J → X) (hpres : ∀ z, (π z).2 = z.2)
    (hread : ∀ q d d', (ι d).1 (w q) = (ι d').1 (w q) → (ι d).2 = (ι d').2 →
      (π (q, d)).1 = (π (q, d')).1)
    {M : Matrix (J × D) (J × D) ℂ} (hM : M.PosSemidef) :
    potential (layoutOccupancy G ι S) (MatrixMap.conj (basisMatrix π) M) ≤
      potential (layoutOccupancy G ι S) M + ENNReal.ofReal M.trace.re :=
  (potential_layoutOccupancy_conj_basisMatrix_le_rowWeight G ι S π w hpres hread hM).trans
    (add_le_add le_rfl (rowWeight_le_trace (fun q => w q ∈ S) hM))

theorem direct_growth (pk : PublicKey) (h : SlotHistory) (S : Finset (Cell B L))
    {M : Matrix ((Port B × ShakeOutput) × ExchangeReg B L)
      ((Port B × ShakeOutput) × ExchangeReg B L) ℂ} (hM : M.PosSemidef) :
    potential (occ S) (((exchangeRuntime B L).step pk h GamePort.direct).branch () M) ≤
      potential (occ S) M + ENNReal.ofReal M.trace.re := by
  classical
  let read := fun d : ExchangeReg B L => fun x : Port B => d.1.2.2 (windowCell x)
  change potential (occ S) ((SubInstrument.relabel (xorPerm read)).branch () M) ≤ _
  rw [SubInstrument.branch_relabel]
  refine growth (layout B L) S (xorPerm read) (fun q => .inr (.inl (windowCell q.1)))
    (fun _ => rfl) ?_ hM
  intro q d d' he _
  exact congrArg (fun v => (q.1,q.2 ^^^ v)) he

noncomputable def signOp (pk : PublicKey) (h : SlotHistory) (m : Message) (u : SignReply) :=
  fiberProj (fun z : ExchangeReg B L => z.1.stopReply L pk h m) u *
    basisMatrix (exchangeAt (B := B) (L := L) pk h m)

omit [Params] in
theorem unit_kraus {D α : Type} [Fintype D] [DecidableEq D] (e : Equiv.Perm D) (a : D → α)
    (u : α) (M : Matrix (Unit × D) (Unit × D) ℂ) :
    (((SubInstrument.relabel e).bind fun _ => fiberMeasure a).reindex
      (Equiv.uniqueProd D Unit).symm (Equiv.uniqueProd D Unit).symm).branch u M =
      MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ (fiberProj a u * basisMatrix e)) M := by
  rw [SubInstrument.branch_reindex_apply, DSubInstrument.branch_bind_unit, branch_fiberMeasure,
    SubInstrument.branch_relabel, ← MatrixMap.conj_mul, submatrix_conj, submatrix_submatrix]
  have he (U : Matrix D D ℂ) :
      U.submatrix (Equiv.uniqueProd D Unit) (Equiv.uniqueProd D Unit) =
      (1 : Matrix Unit Unit ℂ) ⊗ₖ U := by
    ext ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩
    simp
  simp only [Equiv.symm_symm, Equiv.symm_comp_self, submatrix_id_id, he]

theorem branch_sign (pk : PublicKey) (h : SlotHistory) (m : Message) (u : SignReply)
    (M : Matrix (Unit × ExchangeReg B L) (Unit × ExchangeReg B L) ℂ) :
    ((exchangeRuntime B L).step pk h (.sign m)).branch u M =
      MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ signOp pk h m u) M :=
  unit_kraus (exchangeAt pk h m) (fun z : ExchangeReg B L => z.1.stopReply L pk h m) u M

theorem commute_live (pk : PublicKey) (h : SlotHistory) (m : Message) (u : SignReply)
    (x : Cell B L) (hx : x ∈ live pk h \ cells pk m) :
    Commute (signOp pk h m u) (proj x) := by
  rw [Finset.mem_sdiff, mem_live] at hx
  obtain ⟨⟨a,_,r,rfl⟩,hn⟩ := hx
  have ne : m ≠ a := by
    intro he
    rw [he] at hn
    exact hn (Finset.mem_map.mpr ⟨r,Finset.mem_univ _,rfl⟩)
  exact (measure_commute pk h ne r u).mul_left (scan_commute pk h ne r)

omit [Params] in
theorem commute_bound {D α : Type} [Fintype D] [DecidableEq D]
    (p : SubInstrument (Unit × D) (Unit × D) α) (U : α → Matrix D D ℂ)
    (hu : ∀ r M, p.branch r M = MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ U r) M)
    (P : Matrix D D ℂ) (hc : ∀ r, Commute (U r) P)
    {M : Matrix (Unit × D) (Unit × D) ℂ} (hM : M.PosSemidef) :
    ∑' r, potential P (p.branch r M) ≤ potential P M := by
  simp only [potential, MatrixMap.amplifyLeft_conj]
  refine (le_of_eq (tsum_congr fun r => ?_)).trans
    (p.isCPTNIFamily.tsum_ofReal_trace_re_le
      ((MatrixMap.isCP_conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ P)).posSemidef hM))
  rw [hu, hu]
  have he : ((1 : Matrix Unit Unit ℂ) ⊗ₖ P) * (1 ⊗ₖ U r) =
      (1 ⊗ₖ U r) * (1 ⊗ₖ P) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, (hc r).eq]
  have hm := congrArg (fun K => MatrixMap.conj K M) he
  simp only [MatrixMap.conj_mul, LinearMap.comp_apply] at hm
  rw [hm]

theorem sign_retained (pk : PublicKey) (h : SlotHistory) (m : Message)
    {M : Matrix (Unit × ExchangeReg B L) (Unit × ExchangeReg B L) ℂ} (hM : M.PosSemidef) :
    ∑' u : SignReply, potential (occ (live pk h \ cells pk m))
      (((exchangeRuntime B L).step pk h (.sign m)).branch u M) ≤
        potential (occ (live pk h \ cells pk m)) M := by
  let p : SubInstrument (Unit × ExchangeReg B L) (Unit × ExchangeReg B L) SignReply :=
    (exchangeRuntime B L).step pk h (.sign m)
  let S : Finset (Cell B L) := live pk h \ cells pk m
  change ∑' u, potential (occ S) (p.branch u M) ≤ potential (occ S) M
  have he (u : SignReply) := sum_cells S ((p.isCPTNIFamily.isCP u).posSemidef hM)
  simp_rw [he]
  rw [sum_cells S hM, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact Finset.sum_le_sum fun x hx => commute_bound p (signOp pk h m)
    (branch_sign pk h m) (proj x) (fun u => commute_live pk h m u x hx) hM

end leanSphincs.QuantumProof.ScanLayout
