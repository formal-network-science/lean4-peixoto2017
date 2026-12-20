module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Order.Field.Basic

/-! # Sums over the fibres of a map, and over the pairs of `Fin B`

A sum over the functions `k` on `Fin N` with `k i ∈ t (b i)` of a product over `r` of factors that
depend only on the restriction of `k` to the fibre `b⁻¹(r)` is the product over `r` of the sums of
the factors over the functions on that fibre; double sums regrouped by the fibres of a map, and
sums over the fibres of a composite. Sums over the pairs `s ≤ r` of `Fin B`: of a symmetric
function, as the pairs `r < s` and the diagonal; of a function with one value on the diagonal and
one off it; and the numbers `B(B + 1)/2` and `B(B - 1)/2` of the pairs `r ≤ s` and `r < s`. -/

@[expose] public section

open Finset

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

/-- A double sum over `Fin N`, regrouped by the values of `b` at the two indices:
`∑_{r,s} f(r, s) ∑_{b i = r} ∑_{b j = s} g(i, j) = ∑_{i,j} f(b i, b j) g(i, j)`. -/
theorem sum_sum_mul_sum_fiber_eq {N B : ℕ} {R : Type*} [CommSemiring R] (b : Fin N → Fin B)
    (f : Fin B → Fin B → R) (g : Fin N → Fin N → R) :
    ∑ r, ∑ s, f r s * ∑ i with b i = r, ∑ j with b j = s, g i j =
      ∑ i, ∑ j, f (b i) (b j) * g i j := by
  simp only [Finset.mul_sum]
  rw [← Finset.sum_fiberwise univ b (fun i => ∑ j, f (b i) (b j) * g i j)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : b i = r := (Finset.mem_filter.mp hi).2
  rw [← Finset.sum_fiberwise univ b (fun j => f (b i) (b j) * g i j)]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j hj => ?_
  rw [hi, (Finset.mem_filter.mp hj).2]

/-- Composing the fibres: the sum over the `r` with `f r = t` of the sums over the fibres
`b⁻¹(r)` is the sum over the fibre of `t` under `f ∘ b`. -/
theorem sum_filter_sum_filter_comp {n m q : ℕ} (b : Fin n → Fin m) (f : Fin m → Fin q) (t : Fin q)
    (g : Fin n → ℕ) : ∑ r with f r = t, ∑ i with b i = r, g i = ∑ i with f (b i) = t, g i := by
  rw [← sum_fiberwise_of_maps_to (s := {i | f (b i) = t}) (t := {r | f r = t}) (g := b)
    (fun i hi => by simpa using hi)]
  refine sum_congr rfl fun r hr => ?_
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  constructor
  · rintro rfl
    exact ⟨hr, rfl⟩
  · exact fun h => h.2

end Finset

namespace Fin

variable {B : ℕ}

/-- A sum over the pairs `s ≤ r` of a symmetric function: the pairs `r < s` and the diagonal. -/
theorem sum_sum_Iic_of_symm {M : Type*} [AddCommMonoid M] (f : Fin B → Fin B → M)
    (hf : ∀ r s, f r s = f s r) :
    ∑ r, ∑ s ∈ Iic r, f r s = (∑ r, ∑ s ∈ Ioi r, f r s) + ∑ r, f r r := by
  have h1 : ∀ r, ∑ s ∈ Iic r, f r s = ∑ s ∈ Iio r, f r s + f r r := by
    intro r
    rw [← Finset.insert_Iio, sum_insert (by simp), add_comm]
  simp only [h1, sum_add_distrib]
  congr 1
  rw [Finset.sum_comm' (t' := univ) (s' := fun s => Ioi s)]
  · exact sum_congr rfl fun s _ => sum_congr rfl fun r _ => hf r s
  · intro r s
    simp

/-- `∑_r #{s > r} + B = B(B+1)/2`, the number of pairs `r ≤ s` in `Fin B`. -/
theorem sum_card_Ioi_add (B : ℕ) : ∑ r : Fin B, #(Ioi r) + B = B * (B + 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => B - 1 - i) B]
  have h1 : ∑ i ∈ range B, (B - 1 - i) = ∑ i ∈ range B, i := sum_range_reflect (fun i => i) B
  have h2 := Finset.sum_range_id_mul_two B
  rw [h1]
  symm
  apply Nat.div_eq_of_eq_mul_left two_pos
  rcases B with _ | m
  · simp
  · simp only [Nat.add_sub_cancel] at h2
    nlinarith [h2]

/-- A sum over the pairs `s ≤ r` of a function that takes the value `D` on the diagonal and `O`
off it: `B D + (B(B-1)/2) O`. -/
theorem sum_sum_Iic_ite (D O : ℝ) :
    ∑ r : Fin B, ∑ s ∈ Iic r, (if r = s then D else O) = B * D + B * (B - 1) / 2 * O := by
  have h1 : ∀ r : Fin B, ∑ s ∈ Iic r, (if r = s then D else O) = D + (r : ℕ) * O := by
    intro r
    have : ∀ s, (if r = s then D else O) = O + (if r = s then D - O else 0) := by
      intro s; split_ifs <;> ring
    simp only [this, sum_add_distrib, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, sum_ite_eq,
      mem_Iic, le_refl, ite_true]
    push_cast; ring
  simp only [h1, sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul,
    ← sum_mul]
  have h2 : (∑ i : Fin B, ((i : ℕ) : ℝ)) * 2 = B * (B - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) B]
    rcases B.eq_zero_or_pos with rfl | hB
    · simp
    · have := Finset.sum_range_id_mul_two B
      have h' : ((∑ i ∈ range B, i : ℕ) : ℝ) * 2 = B * ((B - 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast [Nat.cast_sub hB] at h'
      exact h'
  linear_combination O / 2 * h2

/-- The pairs `r < s` in `Fin q` are `q(q - 1)/2` in number. -/
theorem sum_card_Ioi (q : ℕ) : ∑ r : Fin q, #(Ioi r) = q * (q - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => q - 1 - i) q]
  have h1 : ∑ i ∈ range q, (q - 1 - i) = ∑ i ∈ range q, i := sum_range_reflect (fun i => i) q
  rw [h1]
  exact (Nat.div_eq_of_eq_mul_left two_pos (sum_range_id_mul_two q).symm).symm

/-- A sum over `1, …, m` of a function that vanishes at `0` is its sum over `0, …, m`. -/
theorem sum_univ_eq_sum_range_succ_of_zero {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M)
    (h0 : f 0 = 0) : ∑ d : Fin m, f ((d : ℕ) + 1) = ∑ x ∈ range (m + 1), f x := by
  rw [sum_range_succ', h0, add_zero, Fin.sum_univ_eq_sum_range (fun d => f (d + 1))]

end Fin
