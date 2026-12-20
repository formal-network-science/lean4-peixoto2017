module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-! # Sums over the functions grouped by the fibres of a map

A sum over the functions `k` on `Fin N` with `k i ∈ t (b i)` of a product over `r` of factors that
depend only on the restriction of `k` to the fibre `b⁻¹(r)` is the product over `r` of the sums of
the factors over the functions on that fibre. -/

@[expose] public section

namespace Finset

/-- The sum over the functions on `Fin N` of a product over the fibres of `b`, each factor
depending only on the values on its fibre, is the product over the fibres of the sums over the
functions on each fibre: the functions on `Fin N` are the families of their restrictions to the
fibres. -/
theorem sum_piFinset_prod_fibers {N B : ℕ} (b : Fin N → Fin B) (t : Fin B → Finset ℕ)
    (g : (r : Fin B) → ({i // b i = r} → ℕ) → ℝ) :
    ∑ k ∈ Fintype.piFinset (fun i => t (b i)), ∏ r, g r (fun i => k i.1) =
      ∏ r, ∑ κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => t r), g r κ := by
  rw [prod_univ_sum]
  refine sum_nbij' (fun k r i => k i.1) (fun x i => x (b i) ⟨i, rfl⟩) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Fintype.mem_piFinset] at hk ⊢
    intro r i
    have := hk i.1
    rwa [i.2] at this
  · intro x hx
    simp only [Fintype.mem_piFinset] at hx ⊢
    exact fun i => hx (b i) ⟨i, rfl⟩
  · intro k _
    rfl
  · intro x _
    funext r i
    obtain ⟨i, rfl⟩ := i
    rfl
  · intro k _
    rfl

end Finset
