module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Sums of nonnegative real families

The sum over `∏_i X_i` of a product `∏_i F_i(x_i)` of nonnegative real families with sums `s_i`
is `∏_i s_i`, for a finite index type: the finite product of the series, by induction on the
number of factors with `HasSum.mul`. A sum of nonnegative terms over a product or a sigma type is
computed fibre by fibre, and the uniform distribution on a finite nonempty set sums to `1`. -/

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

/-- The uniform distribution on a finite nonempty set is a probability distribution. -/
theorem hasSum_ite_inv_natCard {α : Type*} (P : α → Prop) [DecidablePred P]
    (h : Nat.card {x // P x} ≠ 0) :
    HasSum (fun x => if P x then ((Nat.card {x // P x} : ℕ) : ℝ)⁻¹ else 0) 1 := by
  have hfin : Set.Finite {x | P x} := by
    have : Finite {x // P x} := Nat.finite_of_card_ne_zero h
    exact Set.toFinite _
  have hcard : Nat.card {x // P x} = #hfin.toFinset := Nat.card_eq_card_finite_toFinset hfin
  have h1 : HasSum (fun x => if P x then ((Nat.card {x // P x} : ℕ) : ℝ)⁻¹ else 0)
      (∑ x ∈ hfin.toFinset, if P x then ((Nat.card {x // P x} : ℕ) : ℝ)⁻¹ else 0) :=
    hasSum_sum_of_ne_finset_zero fun x hx => ite_eq_right (by simpa using hx)
  rwa [sum_congr rfl fun x hx => ite_eq_left (by simpa using hx), sum_const, nsmul_eq_mul,
    ← hcard, mul_inv_cancel₀ (by exact_mod_cast h)] at h1

/-- A sum of nonnegative terms over a product, computed fiber by fiber. -/
theorem hasSum_prod_of_nonneg {α β : Type*} {f : α × β → ℝ} {g : α → ℝ} {a : ℝ}
    (h0 : ∀ x, 0 ≤ f x) (hf : ∀ x, HasSum (fun y => f (x, y)) (g x)) (hg : HasSum g a) :
    HasSum f a := by
  have hsum : Summable f := (summable_prod_of_nonneg fun x => h0 x).2
    ⟨fun x => (hf x).summable, by simpa only [fun x => (hf x).tsum_eq] using hg.summable⟩
  rw [hg.unique (hsum.hasSum.prod_fiberwise hf)]
  exact hsum.hasSum

/-- A sum of nonnegative terms over a sigma type, computed fiber by fiber. -/
theorem hasSum_sigma_of_nonneg {β : Type*} {γ : β → Type*} {f : (Σ x, γ x) → ℝ}
    {g : β → ℝ} {a : ℝ} (h0 : ∀ x, 0 ≤ f x) (hf : ∀ x, HasSum (fun y => f ⟨x, y⟩) (g x))
    (hg : HasSum g a) : HasSum f a :=
  hg.sigma_of_hasSum hf ((summable_sigma_of_nonneg h0).2
    ⟨fun x => (hf x).summable, by simpa only [fun x => (hf x).tsum_eq] using hg.summable⟩)
