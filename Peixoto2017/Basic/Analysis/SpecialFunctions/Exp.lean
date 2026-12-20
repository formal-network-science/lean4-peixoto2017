module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Inequalities for `e^x - 1`

Inequalities and an asymptotic equivalence for `e^x - 1`: `1 - e^{-t} ≤ √t`; the decrease of
`t/(e^t - 1)`; the ratio `(e^x - 1)/(e^y - 1)` between `1` and `(x/y) e^{x - y}`;
`|1/(e^x - 1) - 1/x| ≤ 1`, so that `1/(e^x - 1) ~ 1/x` as `x → 0`; and
`∑_{k=1}^{n} e^{-ak} a ≤ 1 - e^{-an}` for `a > 0`. -/

@[expose] public section

open Finset Filter Asymptotics
open scoped Topology

namespace Real

/-- `e^λ - 1 > 0` for `λ > 0`. -/
theorem exp_sub_one_pos {lam : ℝ} (hlam : 0 < lam) : 0 < Real.exp lam - 1 := by
  linarith [Real.add_one_lt_exp hlam.ne']

/-- `1 - e^{-t} ≤ sqrt t` for `t ≥ 0`: it is at most `min(1, t)`. -/
theorem one_sub_exp_neg_le_sqrt {t : ℝ} (ht : 0 ≤ t) : 1 - Real.exp (-t) ≤ Real.sqrt t := by
  rcases le_total t 1 with h | h
  · have h1 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    have h2 : t ≤ Real.sqrt t := (Real.le_sqrt ht ht).2 (by nlinarith)
    linarith
  · have : 1 ≤ Real.sqrt t := Real.one_le_sqrt.2 h
    linarith [Real.exp_pos (-t)]

/-- `t/(e^t - 1)` decreases on `(0, ∞)`. -/
theorem div_exp_sub_one_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    t / (Real.exp t - 1) ≤ s / (Real.exp s - 1) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have key := convexOn_exp.secant_mono (a := 0) (x := s) (y := t) (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) hs.ne' ht.ne' hst
  simp only [Real.exp_zero, sub_zero] at key
  have hs1 : 0 < Real.exp s - 1 := by linarith [Real.add_one_lt_exp hs.ne']
  have ht1 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht.ne']
  rw [div_le_div_iff₀ hs ht] at key
  rw [div_le_div_iff₀ ht1 hs1]
  linarith

/-- For `0 < y ≤ x`, `1 ≤ (e^x - 1)/(e^y - 1) ≤ (x/y) e^{x - y}`. -/
theorem exp_sub_one_div_exp_sub_one_bounds {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    1 ≤ (Real.exp x - 1) / (Real.exp y - 1) ∧
      (Real.exp x - 1) / (Real.exp y - 1) ≤ x / y * Real.exp (x - y) := by
  have hx : 0 < x := lt_of_lt_of_le hy hxy
  have hy1 : 0 < Real.exp y - 1 := by linarith [Real.add_one_lt_exp hy.ne']
  have hexy : Real.exp y ≤ Real.exp x := Real.exp_le_exp.2 hxy
  refine ⟨by rw [le_div_iff₀ hy1]; linarith, ?_⟩
  -- the secant slope `(1 - e^{-t})/t` of `exp` on `[-t, 0]` decreases in `t`
  have key := convexOn_exp.secant_mono (a := 0) (x := -x) (y := -y) (Set.mem_univ _)
    (Set.mem_univ _) (Set.mem_univ _) (by linarith) (by linarith) (by linarith)
  simp only [Real.exp_zero, sub_zero] at key
  have key' : (1 - Real.exp (-x)) * y ≤ (1 - Real.exp (-y)) * x := by
    rw [div_neg, div_neg, neg_le_neg_iff, div_le_div_iff₀ hy hx] at key
    linarith
  have hxe : Real.exp (x - y) = Real.exp x * Real.exp (-y) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hxe' : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hye' : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have e1 : Real.exp x - 1 = Real.exp x * (1 - Real.exp (-x)) := by rw [mul_sub, hxe', mul_one]
  have e2 : Real.exp (x - y) * (Real.exp y - 1) = Real.exp x * (1 - Real.exp (-y)) := by
    rw [hxe]; linear_combination (Real.exp x) * hye'
  rw [div_le_iff₀ hy1, mul_assoc, e2, e1, div_mul_eq_mul_div, le_div_iff₀ hy]
  have hEx : 0 < Real.exp x := Real.exp_pos x
  calc Real.exp x * (1 - Real.exp (-x)) * y = Real.exp x * ((1 - Real.exp (-x)) * y) := by ring
    _ ≤ Real.exp x * ((1 - Real.exp (-y)) * x) := mul_le_mul_of_nonneg_left key' hEx.le
    _ = x * (Real.exp x * (1 - Real.exp (-y))) := by ring

/-- For `x, y > 0`, the ratio `(e^x - 1)/(e^y - 1)` lies between `1` and `(x/y) e^{x - y}`. -/
theorem abs_exp_sub_one_div_exp_sub_one_sub_one_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |(Real.exp x - 1) / (Real.exp y - 1) - 1| ≤ |x / y * Real.exp (x - y) - 1| := by
  rcases le_total y x with h | h
  · obtain ⟨h1, h2⟩ := Real.exp_sub_one_div_exp_sub_one_bounds hy h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨h1, h2⟩ := Real.exp_sub_one_div_exp_sub_one_bounds hx h
    have hx1 : 0 < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx.ne']
    have hy1 : 0 < Real.exp y - 1 := by linarith [Real.add_one_lt_exp hy.ne']
    have hinv : (Real.exp x - 1) / (Real.exp y - 1) = ((Real.exp y - 1) / (Real.exp x - 1))⁻¹ :=
      (inv_div _ _).symm
    have hq : x / y * Real.exp (x - y) = (y / x * Real.exp (y - x))⁻¹ := by
      rw [mul_inv, inv_div, ← Real.exp_neg, neg_sub]
    set r := (Real.exp y - 1) / (Real.exp x - 1)
    set q := y / x * Real.exp (y - x)
    have hr0 : 0 < r := by positivity
    rw [hinv, hq]
    have h3 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have h4 : q⁻¹ ≤ r⁻¹ := inv_anti₀ hr0 h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- `|1/(e^x - 1) - 1/x| ≤ 1` for `x ≠ 0`. -/
theorem abs_one_div_exp_sub_one_sub_inv_le {x : ℝ} (hx : x ≠ 0) :
    |1 / (Real.exp x - 1) - x⁻¹| ≤ 1 := by
  set a := Real.exp x - 1 with ha
  have hax : x ≤ a := by linarith [Real.add_one_le_exp x]
  have hpos : 0 < a * x := by
    rcases hx.lt_or_gt with h | h
    · have : a < 0 := by linarith [Real.exp_lt_one_iff.2 h]
      nlinarith
    · have : 0 < a := by linarith [Real.add_one_lt_exp h.ne']
      positivity
  have ha0 : a ≠ 0 := by rintro h0; rw [h0, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hkey : 0 ≤ Real.exp x * (x - 1) + 1 := by
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  rw [one_div, inv_sub_inv ha0 hx, abs_div, div_le_one (abs_pos.2 (mul_ne_zero ha0 hx)),
    abs_of_pos hpos, abs_of_nonpos (by linarith)]
  rw [ha]
  nlinarith

/-- As `x → 0`, `1/(e^x - 1) ~ 1/x` (both sides are `0` at `x = 0`). -/
theorem isEquivalent_one_div_exp_sub_one {ι : Type*} {l : Filter ι} {x : ι → ℝ}
    (hx : Tendsto x l (𝓝 0)) :
    (fun i => 1 / (Real.exp (x i) - 1)) ~[l] fun i => (x i)⁻¹ := by
  refine IsLittleO.of_bound fun ε hε => ?_
  have hev : ∀ᶠ i in l, |x i| ≤ ε := by
    have := (tendsto_zero_iff_abs_tendsto_zero _).1 hx
    exact this.eventually (ge_mem_nhds hε)
  filter_upwards [hev] with i hi
  rcases eq_or_ne (x i) 0 with h0 | h0
  · simp [h0]
  · rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
    have hpos : 0 < |x i| := abs_pos.2 h0
    calc |1 / (Real.exp (x i) - 1) - (x i)⁻¹| ≤ 1 := Real.abs_one_div_exp_sub_one_sub_inv_le h0
      _ = ε * (|x i|)⁻¹ * (|x i| / ε) := by field_simp
      _ ≤ ε * (|x i|)⁻¹ * 1 := by
          gcongr
          rw [div_le_one hε]; exact hi
      _ = ε * (|x i|)⁻¹ := mul_one _

/-- `∑_{k=1}^{n} e^{-ak} ≤ (1 - e^{-an})/a` for `a > 0`: the sum is `y (1 - y^n)/(1 - y)` with
`y = e^{-a}`, and `y/(1 - y) = 1/(e^a - 1) ≤ 1/a`. -/
theorem sum_Icc_exp_neg_pow_mul_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ k ∈ Icc 1 n, Real.exp (-a) ^ k * a ≤ 1 - Real.exp (-a) ^ n := by
  set y := Real.exp (-a) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeom : (∑ k ∈ Icc 1 n, y ^ k) * (1 - y) = y * (1 - y ^ n) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp_rw [pow_add, pow_one, ← mul_sum]
    rw [mul_assoc, geom_sum_mul_neg]
  have hya : y * a ≤ 1 - y := by
    have h := Real.add_one_le_exp a
    have hye : y * Real.exp a = 1 := by rw [hy, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  have hyn : y ^ n ≤ 1 := pow_le_one₀ hy0.le hy1.le
  rw [← sum_mul]
  have h1y : 0 < 1 - y := by linarith
  refine le_of_mul_le_mul_right ?_ h1y
  calc (∑ k ∈ Icc 1 n, y ^ k) * a * (1 - y) = y * a * (1 - y ^ n) := by
        rw [mul_right_comm, hgeom]; ring
    _ ≤ (1 - y) * (1 - y ^ n) := mul_le_mul_of_nonneg_right hya (by linarith)
    _ = (1 - y ^ n) * (1 - y) := mul_comm _ _

end Real
