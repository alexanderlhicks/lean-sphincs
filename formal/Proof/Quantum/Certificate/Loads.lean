/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Bin loads of a ledger

A ledger `f : α → β` assigns each of the `|α|` signing slots one of the `|β|` kept FORS instances.
The load `loads f i` is the number of slots landing in instance `i`. Under the uniform law on
ledgers the load vector is `Multinomial(|α|; uniform on |β|)`, and every statement of the FORS
certificate is a statement about sums over all ledgers.

* `Good f`: every load is at most `7`.
* `cover f = ∑_i L_i^16 / 2^44`: an upper bound, in units of `2^-144`, on the fraction of digests
  whose `16` FORS leaves have all been opened, summed over the instances.

The ledger sums used by the certificate depend on a ledger only through its load vector. Two
structural facts handle them:

* `sum_loads_equiv`: relabelling the slots does not change such a sum;
* `sum_filter_loads_eq` (exact conditioning): ledgers with `L_i = k` are, up to the choice of the
  `k` slots, ledgers of `|α| - k` slots over the other `|β| - 1` instances.
-/

@[expose] public section

namespace leanSphincs.QuantumProof.Certificate

open Finset

section Defs

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- The number of slots of the ledger `f` that land in instance `i`. -/
def loads (f : α → β) (i : β) : ℕ := #{x | f x = i}

variable [Fintype β]

/-- Every instance carries at most `7` slots of the ledger. -/
def Good (f : α → β) : Prop := ∀ i, loads f i ≤ 7

/-- `Good` is decidable: the load bound is checked at every instance. -/
instance : DecidablePred (Good : (α → β) → Prop) :=
  fun f => inferInstanceAs (Decidable (∀ i, loads f i ≤ 7))

/-- The coverage weight `∑_i L_i^16 / 2^44` of the ledger. -/
def cover (f : α → β) : ℚ := ∑ i, (loads f i : ℚ) ^ 16 / 2 ^ 44

end Defs

/-! ## Loads as sums -/

section Basic

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- A load as a sum of indicators over the slots. -/
theorem loads_eq_sum (f : α → β) (i : β) : loads f i = ∑ x, if f x = i then 1 else 0 := by
  rw [loads, card_filter]

/-- Relabelling the slots preserves every load. -/
theorem loads_comp_equiv {α' : Type*} [Fintype α'] (e : α' ≃ α) (f : α → β) (i : β) :
    loads (f ∘ e) i = loads f i := by
  rw [loads_eq_sum, loads_eq_sum]
  exact e.sum_comp fun x => if f x = i then 1 else 0

/-- Adding one slot that lands in `b` raises the load of `b` by one. -/
theorem loads_optionElim (b : β) (g : α → β) (i : β) :
    loads (fun o : Option α => o.elim b g) i = loads g i + if b = i then 1 else 0 := by
  rw [loads_eq_sum, loads_eq_sum, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some]
  exact add_comm _ _

end Basic

/-! ## Sums over ledgers -/

section Sums

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : Type*} [AddCommMonoid M]

/-- A sum over ledgers that depends only on the load vector is invariant under relabelling the
slots. -/
theorem sum_loads_equiv {α' : Type*} [Fintype α'] [DecidableEq α'] (e : α' ≃ α)
    (G : (β → ℕ) → M) :
    ∑ f : α → β, G (loads f) = ∑ f : α' → β, G (loads f) := by
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl β)).symm _ _ fun f => ?_
  congr 1
  funext i
  exact (loads_comp_equiv e f i).symm

omit [DecidableEq β] in
/-- A sum over ledgers of `Option α` slots, split at the extra slot. -/
theorem sum_option_arrow (G : (Option α → β) → M) :
    ∑ f : Option α → β, G f = ∑ b : β, ∑ g : α → β, G fun o => o.elim b g := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv Equiv.piOptionEquivProd _ _ fun f => ?_
  congr 1
  funext o
  cases o <;> rfl

end Sums

/-! ## Exact conditioning on one load -/

section Conditioning

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Ledgers whose fiber over `i` is exactly `S` are ledgers of the slots outside `S` over the
instances other than `i`. -/
def fiberEquiv (i : β) (S : Finset α) :
    {f : α → β // ({x | f x = i} : Finset α) = S} ≃ ({x // x ∉ S} → {j // j ≠ i}) where
  toFun f x := ⟨f.1 x.1, fun h => x.2 (by
    have h' : x.1 ∈ ({x | f.1 x = i} : Finset α) := by simp [h]
    rwa [f.2] at h')⟩
  invFun g := ⟨fun x => if h : x ∈ S then i else (g ⟨x, h⟩).1, by
    ext x
    by_cases h : x ∈ S
    · simp [h]
    · simp [h, (g ⟨x, h⟩).2]⟩
  left_inv f := by
    refine Subtype.ext (funext fun x => ?_)
    by_cases h : x ∈ S
    · have hx : x ∈ ({x | f.1 x = i} : Finset α) := by rw [f.2]; exact h
      simp only [mem_filter, mem_univ, true_and] at hx
      simp [h, hx]
    · simp [h]
  right_inv g := by
    funext x
    exact Subtype.ext (by simp [x.2])

omit [Fintype β] in
/-- `fiberEquiv` preserves the loads of the instances other than `i`. -/
theorem loads_fiberEquiv (i : β) (S : Finset α)
    (f : {f : α → β // ({x | f x = i} : Finset α) = S}) (j : {j // j ≠ i}) :
    loads (fiberEquiv i S f) j = loads f.1 j.1 := by
  have hS : ∀ x ∈ S, f.1 x = i := fun x h => by
    have hx : x ∈ ({x | f.1 x = i} : Finset α) := by rw [f.2]; exact h
    simpa using hx
  rw [loads_eq_sum, loads_eq_sum, ← sum_add_sum_compl S,
    sum_eq_zero (s := S) (f := fun x => if f.1 x = j.1 then 1 else 0)
      (fun x hx => ite_eq_right_iff.2 fun h => absurd (h.symm.trans (hS x hx)) j.2), zero_add,
    sum_subtype Sᶜ (p := fun x => x ∉ S) (by simp)]
  refine Fintype.sum_congr _ _ fun x => ?_
  simp only [fiberEquiv, Equiv.coe_fn_mk, Subtype.ext_iff]

/-- The number of slots outside `S`. -/
theorem card_compl_subtype (S : Finset α) :
    Fintype.card {x // x ∉ S} = Fintype.card α - #S := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- Exact conditioning on the load of one instance. Summing a function of the other loads over
the ledgers with `L_i = k` is `C(|α|, k)` times the same sum over ledgers of `|α| - k` slots over
the `|β| - 1` other instances. -/
theorem sum_filter_loads_eq {M : Type*} [AddCommMonoid M] (i : β) (k : ℕ)
    (H : ({j // j ≠ i} → ℕ) → M) :
    ∑ f : α → β with loads f i = k, H (fun j => loads f j.1) =
      (Fintype.card α).choose k •
        ∑ g : Fin (Fintype.card α - k) → {j // j ≠ i}, H (loads g) := by
  rw [← sum_fiberwise_of_maps_to (s := ({f : α → β | loads f i = k} : Finset (α → β)))
    (t := powersetCard k univ) (g := fun f : α → β => ({x | f x = i} : Finset α))
    (fun f hf => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hf).2⟩)]
  have hfiber : ∀ S ∈ powersetCard k (univ : Finset α),
      ∑ f ∈ ({f : α → β | loads f i = k} : Finset (α → β)) with
          ({x | f x = i} : Finset α) = S, H (fun j => loads f j.1) =
        ∑ g : Fin (Fintype.card α - k) → {j // j ≠ i}, H (loads g) := by
    intro S hS
    have hcard : #S = k := (mem_powersetCard.1 hS).2
    rw [filter_filter]
    rw [sum_subtype (p := fun f : α → β => ({x | f x = i} : Finset α) = S) _
      (fun f => by
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun h => ⟨by rw [loads, h, hcard], h⟩⟩)]
    rw [← Fintype.sum_equiv (fiberEquiv i S).symm _ _ (fun _ => rfl)]
    have hloads : ∀ g : {x // x ∉ S} → {j // j ≠ i},
        (fun j : {j // j ≠ i} => loads ((fiberEquiv i S).symm g).1 j.1) = loads g := by
      intro g
      funext j
      rw [← loads_fiberEquiv i S ((fiberEquiv i S).symm g) j, Equiv.apply_symm_apply]
    simp_rw [hloads]
    exact sum_loads_equiv (β := {j // j ≠ i})
      (Fintype.equivFinOfCardEq (by rw [card_compl_subtype, hcard])).symm H
  rw [sum_congr rfl hfiber, sum_const, card_powersetCard, card_univ]

end Conditioning

end leanSphincs.QuantumProof.Certificate
