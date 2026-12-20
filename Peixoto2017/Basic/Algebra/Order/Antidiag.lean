module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The functions to `ℕ` with a given sum

Stars and bars for `Finset.piAntidiag`: the functions `κ : ι → ℕ` with support in `s` and sum `m`
number `((|s| m))`, the multisets of size `m` on `s`; and the functions on a finite type with sum
`m` are those with values in `{0, …, m}` and sum `m`. -/

@[expose] public section

namespace Finset

variable {ι : Type*} [DecidableEq ι]

/-- **Stars and bars.** The functions `κ : ι → ℕ` with support in `s` and `∑ κ = m` number
`((|s| m))`: they are the multisets of size `m` on `s`. -/
theorem card_piAntidiag_nat_eq_multichoose (s : Finset ι) (m : ℕ) :
    #(s.piAntidiag m) = (#s).multichoose m := by
  rw [← card_finsuppAntidiag_nat_eq_multichoose, finsuppAntidiag, card_map, card_attach]

/-- The functions `κ : ι → ℕ` with `∑ κ = m` have their values in `{0, …, m}`: they are the
antidiagonal `piAntidiag univ m`. -/
theorem filter_piFinset_range_sum_eq_piAntidiag [Fintype ι] (m : ℕ) :
    {κ ∈ Fintype.piFinset (fun _ : ι => range (m + 1)) | ∑ i, κ i = m} =
      piAntidiag univ m := by
  ext κ
  simp only [mem_filter, Fintype.mem_piFinset, mem_range, mem_piAntidiag, mem_univ,
    implies_true, and_true]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  exact Nat.lt_succ_of_le
    (le_of_le_of_eq (single_le_sum (f := κ) (fun j _ => Nat.zero_le _) (mem_univ i)) h)

end Finset
