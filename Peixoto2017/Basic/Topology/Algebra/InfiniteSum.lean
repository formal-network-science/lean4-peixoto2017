module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Sums over a product of nonnegative real families

The sum over `∏_i X_i` of a product `∏_i F_i(x_i)` of nonnegative real families with sums `s_i`
is `∏_i s_i`, for a finite index type: the finite product of the series, by induction on the
number of factors with `HasSum.mul`. -/

@[expose] public section

open Finset

/-- The sum over `∏_{i < n} X_i` of a product `∏_i F_i(x_i)` of nonnegative families with sums
`s_i` is `∏_i s_i`. -/
private theorem hasSum_fin_pi_prod_of_nonneg {n : ℕ} {X : Fin n → Type*} (F : ∀ i, X i → ℝ)
    (s : Fin n → ℝ) (h0 : ∀ i x, 0 ≤ F i x) (h : ∀ i, HasSum (F i) (s i)) :
    HasSum (fun x : (∀ i, X i) => ∏ i, F i (x i)) (∏ i, s i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique (fun _ : (∀ i : Fin 0, X i) => (1 : ℝ))
  | succ n ih =>
    have hrest := ih (fun i => F i.succ) (fun i => s i.succ) (fun i => h0 i.succ)
      (fun i => h i.succ)
    have hmul := (h 0).mul hrest ((h 0).summable.mul_of_nonneg hrest.summable (fun x => h0 0 x)
      (fun x => Finset.prod_nonneg fun i _ => h0 _ _))
    rw [← (Fin.consEquiv X).hasSum_iff, Fin.prod_univ_succ]
    convert hmul using 1
    funext x
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- The sum over `∏_i X_i` of a product `∏_i F_i(x_i)` of nonnegative families with sums `s_i` is
`∏_i s_i`, for a finite index type. -/
theorem hasSum_pi_prod_of_nonneg {ι : Type*} [Fintype ι] {X : ι → Type*} (F : ∀ i, X i → ℝ)
    (s : ι → ℝ) (h0 : ∀ i x, 0 ≤ F i x) (h : ∀ i, HasSum (F i) (s i)) :
    HasSum (fun x : (∀ i, X i) => ∏ i, F i (x i)) (∏ i, s i) := by
  let e := (Fintype.equivFin ι).symm
  have hfin := hasSum_fin_pi_prod_of_nonneg (fun j => F (e j)) (fun j => s (e j))
    (fun j => h0 (e j)) (fun j => h (e j))
  rw [← (Equiv.piCongrLeft X e).hasSum_iff]
  convert hfin using 1
  · funext y
    exact (Fintype.prod_equiv e _ _ fun j => by
      simp only [Equiv.piCongrLeft_apply_apply]).symm
  · exact (Fintype.prod_equiv e _ _ fun _ => rfl).symm
