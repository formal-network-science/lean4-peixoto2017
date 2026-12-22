module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Sums of nonnegative real families

A sum of nonnegative terms over a product or a sigma type is computed fibre by fibre, and the
uniform distribution on a finite nonempty set sums to `1`. -/

@[expose] public section

open Finset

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
