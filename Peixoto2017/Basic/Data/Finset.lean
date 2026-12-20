module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

/-! # Finite sets of natural numbers closed downwards

A finite set of natural numbers that contains every number below each of its elements is the
range of its cardinality. -/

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

end Finset
