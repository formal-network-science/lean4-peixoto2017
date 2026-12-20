module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-! # The functions to `ℕ` with a given sum

Stars and bars for `Finset.piAntidiag`: the functions `κ : ι → ℕ` with support in `s` and sum `m`
number `((|s| m))`, the multisets of size `m` on `s`; the functions on a finite type with sum `m`
are those with values in `{0, …, m}` and sum `m`; and those with a given value `d` at `i₀` are the
functions on the other points with sum `m - d`. -/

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

/-- The functions `κ : ι → ℕ` with sum `e` and `κ i₀ = d ≤ e` are the functions on the other points
with sum `e - d`, completed by `κ i₀ = d`. -/
theorem sum_filter_piAntidiag_univ_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {e d : ℕ} (hd : d ≤ e) (F : (ι → ℕ) → ℝ) :
    ∑ κ ∈ piAntidiag univ e with κ i₀ = d, F κ =
      ∑ κ ∈ piAntidiag (univ.erase i₀) (e - d), F (Function.update κ i₀ d) := by
  refine sum_nbij' (fun κ => Function.update κ i₀ 0) (fun κ => Function.update κ i₀ d)
    ?_ ?_ ?_ ?_ ?_
  · intro κ hκ
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hκ
    obtain ⟨h1, h2⟩ := hκ
    simp only [mem_piAntidiag, mem_erase, ne_eq, mem_univ, and_true]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _]
      have := add_sum_erase univ κ (mem_univ i₀)
      have h1' : ∑ x, κ x = e := h1
      omega
    · rintro rfl
      simp at hj
  · intro κ hκ
    simp only [mem_piAntidiag, mem_erase, ne_eq, mem_univ, and_true] at hκ
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true,
      Function.update_self]
    rw [← add_sum_erase univ _ (mem_univ i₀), Function.update_self,
      sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _, hκ.1]
    omega
  · intro κ hκ
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hκ
    simp only [Function.update_idem]
    rw [← hκ.2, Function.update_eq_self]
  · intro κ hκ
    simp only [mem_piAntidiag, mem_erase, ne_eq, mem_univ, and_true] at hκ
    simp only [Function.update_idem]
    have h0 : κ i₀ = 0 := by
      by_contra h
      exact hκ.2 i₀ h rfl
    rw [← h0, Function.update_eq_self]
  · intro κ hκ
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hκ
    simp only [Function.update_idem]
    rw [← hκ.2, Function.update_eq_self]

/-- The sum over the functions `κ ∈ {0, …, e}^ι` with `κ i₀ = d` of a factor that vanishes unless
`∑ κ = e`, as a sum over the functions on the other points with sum `e - d`. -/
theorem sum_filter_piFinset_range_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {e d : ℕ} (hd : d ≤ e) (F : (ι → ℕ) → ℝ) :
    ∑ κ ∈ Fintype.piFinset (fun _ : ι => range (e + 1)) with κ i₀ = d,
        (if ∑ j, κ j = e then F κ else 0) =
      ∑ κ ∈ piAntidiag (univ.erase i₀) (e - d), F (Function.update κ i₀ d) := by
  rw [← sum_filter_piAntidiag_univ_eq i₀ hd, ← filter_piFinset_range_sum_eq_piAntidiag, filter_filter,
    ← sum_filter, filter_filter]
  congr 1
  ext κ
  simp only [mem_filter]
  tauto

end Finset
