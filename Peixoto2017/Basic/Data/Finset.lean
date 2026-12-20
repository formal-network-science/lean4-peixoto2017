module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Finite sets of natural numbers

A finite set of natural numbers that contains every number below each of its elements is the
range of its cardinality; a set of `m` natural numbers has sum at least `m(m - 1)/2`; and the
`r ∈ Fin (q d)` with `⌊r/d⌋ = t` are `d` in number. -/

@[expose] public section

open Finset

namespace Finset

/-- A finite set of natural numbers that contains every number below each of its elements is the
range of its cardinality. -/
theorem eq_range_card_of_forall_lt_mem {S : Finset ℕ} (h : ∀ a ∈ S, ∀ b < a, b ∈ S) :
    S = range #S := by
  refine eq_of_subset_of_card_le (fun a ha => mem_range.2 ?_) (by rw [card_range])
  have hsub : range (a + 1) ⊆ S := fun b hb => by
    rcases (Nat.lt_succ_iff.1 (mem_range.1 hb)).lt_or_eq with hb | rfl
    · exact h a ha b hb
    · exact ha
  have := card_le_card hsub
  rw [card_range] at this
  omega

/-- `m (m - 1) ≤ 2 ∑_{d ∈ S} d` for a set `S` of `m` natural numbers. -/
theorem card_mul_pred_le_two_mul_sum (S : Finset ℕ) :
    #S * (#S - 1) ≤ 2 * ∑ d ∈ S, d := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    have haT : a ∉ T := fun h => lt_irrefl a (hlt a h)
    have hT : #T ≤ a := by
      have hsub : T ⊆ range a := fun x hx => mem_range.2 (hlt x hx)
      have := card_le_card hsub
      rwa [card_range] at this
    rw [card_insert_of_notMem haT, sum_insert haT, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos #T with h | h
    · rw [h]; omega
    · have : #T * (#T - 1) + 2 * #T = (#T + 1) * #T := by
        cases h' : #T with
        | zero => omega
        | succ t => simp; ring
      nlinarith

end Finset

namespace Fin

/-- The `r ∈ Fin (q d)` with `⌊r/d⌋ = t` are `d` in number. -/
theorem card_filter_div_eq {n q d : ℕ} (hn : n = q * d) (t : Fin q) :
    #{r : Fin n | (r : ℕ) / d = t} = d := by
  subst hn
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Nat.le_zero.1 ((card_filter_le _ _).trans (by simp))
  rw [card_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have h : ∀ (t' : Fin q) (j : Fin d), ((finProdFinEquiv (t', j) : Fin (q * d)) : ℕ) / d = t' :=
    fun t' j => by
      rw [finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt j.isLt,
        zero_add]
  simp only [h, Fin.val_inj]
  simp

end Fin
