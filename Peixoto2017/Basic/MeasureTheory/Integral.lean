module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Integrals over `(0, ∞)` and series

Integrals over `(0, ∞)` against series: `(0, ∞)` is the disjoint union of the intervals
`(k, k + 1]`, `k ∈ ℕ`, so that an integrable function has the sum of its integrals over them as
its integral, and bounds on each interval compare the integral with a series. The Gamma integral
of `t^m e^{-at}` against an exponential density. -/

@[expose] public section

open Set
open scoped Nat

namespace Real

/-- `(0, ∞)` is the union of the intervals `(k, k + 1]`, `k ∈ ℕ`. -/
theorem iUnion_Ioc_natCast_eq_Ioi : ⋃ k : ℕ, Ioc (k : ℝ) (k + 1) = Ioi 0 := by
  ext x
  simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨k, hk, -⟩
    exact lt_of_le_of_lt (Nat.cast_nonneg k) hk
  · intro hx
    have h1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx).ne'
    refine ⟨⌈x⌉₊ - 1, ?_, ?_⟩
    · rw [Nat.cast_sub h1, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hx.le]
    · rw [Nat.cast_sub h1, Nat.cast_one]
      linarith [Nat.le_ceil x]

/-- The intervals `(k, k + 1]`, `k ∈ ℕ`, are pairwise disjoint. -/
theorem pairwise_disjoint_Ioc_natCast :
    Pairwise (Function.onFun Disjoint fun k : ℕ => Ioc (k : ℝ) (k + 1)) := by
  have key : ∀ j k : ℕ, j < k → Disjoint (Ioc (j : ℝ) (j + 1)) (Ioc (k : ℝ) (k + 1)) := by
    intro j k h
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith [hx.2, hx'.1]
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h
  · exact (key k j h).symm

open MeasureTheory in
/-- The Gamma integral against an exponential density:
`∫_0^∞ t^m e^{-a t} e^{-t/β}/β dt = m! β^m / (a β + 1)^{m+1}`. -/
theorem integral_pow_mul_exp_neg_mul_exp_density (m : ℕ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(t * a)) * (Real.exp (-t / β) / β) =
      (m ! : ℝ) * β ^ m / (a * β + 1) ^ (m + 1) := by
  have hr : 0 < a + 1 / β := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := a + 1 / β)
    (by positivity) hr
  have e : ∀ t : ℝ, t ^ m * Real.exp (-(t * a)) * (Real.exp (-t / β) / β) =
      1 / β * (t ^ ((m : ℝ) + 1 - 1) * Real.exp (-((a + 1 / β) * t))) := by
    intro t
    rw [add_sub_cancel_right, Real.rpow_natCast,
      show -((a + 1 / β) * t) = -(t * a) + -t / β by ring, Real.exp_add]
    ring
  simp_rw [e]
  rw [integral_const_mul, h, Real.Gamma_nat_eq_factorial,
    show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_pow]
  have : a + 1 / β = (a * β + 1) / β := by field_simp
  rw [this, div_pow, one_pow]
  field_simp
  ring

end Real

namespace MeasureTheory

/-- An integral over `(0, ∞)` is the sum of the integrals over the intervals `(k, k + 1]`. -/
theorem hasSum_integral_Ioc_natCast {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    HasSum (fun k : ℕ => ∫ x in Ioc (k : ℝ) (k + 1), g x) (∫ x in Ioi 0, g x) := by
  have h := hasSum_integral_iUnion (μ := volume) (f := g) (fun k : ℕ => measurableSet_Ioc)
    Real.pairwise_disjoint_Ioc_natCast (by rwa [Real.iUnion_Ioc_natCast_eq_Ioi])
  rwa [Real.iUnion_Ioc_natCast_eq_Ioi] at h

/-- Each interval `(k, k + 1]`, `k ∈ ℕ`, lies in `(0, ∞)`. -/
private theorem Ioc_natCast_subset_Ioi (k : ℕ) : Ioc (k : ℝ) (k + 1) ⊆ Ioi 0 :=
  fun _ hx => lt_of_le_of_lt (Nat.cast_nonneg k) hx.1

/-- A bound on `(k, k + 1]` bounds the integral over it. -/
theorem setIntegral_Ioc_natCast_le {g : ℝ → ℝ} {k : ℕ} {b : ℝ}
    (hg : IntegrableOn g (Ioc (k : ℝ) (k + 1))) (h : ∀ x ∈ Ioc (k : ℝ) (k + 1), g x ≤ b) :
    ∫ x in Ioc (k : ℝ) (k + 1), g x ≤ b := by
  have h' := setIntegral_mono_on hg (integrableOn_const (C := b) (by simp)) measurableSet_Ioc h
  rwa [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
    one_smul] at h'

/-- A lower bound on `(k, k + 1]` bounds the integral over it from below. -/
theorem le_setIntegral_Ioc_natCast {g : ℝ → ℝ} {k : ℕ} {a : ℝ}
    (hg : IntegrableOn g (Ioc (k : ℝ) (k + 1))) (h : ∀ x ∈ Ioc (k : ℝ) (k + 1), a ≤ g x) :
    a ≤ ∫ x in Ioc (k : ℝ) (k + 1), g x := by
  have h' := setIntegral_mono_on (integrableOn_const (C := a) (by simp)) hg measurableSet_Ioc h
  rwa [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
    one_smul] at h'

/-- Comparison of an integral over `(0, ∞)` with a series: if `g ≤ b k` on each `(k, k + 1]`,
then `∫_0^∞ g ≤ ∑_k b k`. -/
theorem integral_Ioi_le_of_hasSum {g : ℝ → ℝ} {b : ℕ → ℝ} {B : ℝ}
    (hg : IntegrableOn g (Ioi 0)) (hb : HasSum b B)
    (h : ∀ k : ℕ, ∀ x ∈ Ioc (k : ℝ) (k + 1), g x ≤ b k) :
    ∫ x in Ioi 0, g x ≤ B :=
  hasSum_le (fun k => setIntegral_Ioc_natCast_le (hg.mono_set (Ioc_natCast_subset_Ioi k)) (h k))
    (MeasureTheory.hasSum_integral_Ioc_natCast hg) hb

/-- Comparison of a series with an integral over `(0, ∞)`: if `a k ≤ g` on each `(k, k + 1]`,
then `∑_k a k ≤ ∫_0^∞ g`. -/
theorem le_integral_Ioi_of_hasSum {g : ℝ → ℝ} {a : ℕ → ℝ} {A : ℝ}
    (hg : IntegrableOn g (Ioi 0)) (ha : HasSum a A)
    (h : ∀ k : ℕ, ∀ x ∈ Ioc (k : ℝ) (k + 1), a k ≤ g x) :
    A ≤ ∫ x in Ioi 0, g x :=
  hasSum_le (fun k => le_setIntegral_Ioc_natCast (hg.mono_set (Ioc_natCast_subset_Ioi k)) (h k))
    ha (MeasureTheory.hasSum_integral_Ioc_natCast hg)

end MeasureTheory
