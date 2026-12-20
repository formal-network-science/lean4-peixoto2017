module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum

/-! # Weighted geometric sums

Sums `∑_{i < L} i s^i`: their closed form times `(s - 1)²`, and their bound `2` for
`0 < s ≤ 1/2`. -/

@[expose] public section

open Finset

/-- `(s - 1)² ∑_{i < L} i s^i = (L - 1) s^{L+1} - L s^L + s`. -/
theorem sq_sub_one_mul_sum_range_mul_pow (s : ℝ) (L : ℕ) :
    (s - 1) ^ 2 * ∑ i ∈ range L, (i : ℝ) * s ^ i = (L - 1) * s ^ (L + 1) - L * s ^ L + s := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `∑_{j < n} j x^j ≤ 2` for `0 < x ≤ 1/2`. -/
theorem sum_range_mul_pow_le_two {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ range n, (j : ℝ) * x ^ j ≤ 2 := by
  have h := sq_sub_one_mul_sum_range_mul_pow x n
  set P := ∑ j ∈ range n, (j : ℝ) * x ^ j
  have hxn : 0 ≤ x ^ n := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ((n : ℝ) - 1) * x ^ (n + 1) - n * x ^ n ≤ 0 := by
    rw [pow_succ]
    have : ((n : ℝ) - 1) * x ≤ n := by nlinarith
    nlinarith
  have h2 : (x - 1) ^ 2 * P ≤ x := by linarith
  have h3 : 1 / 4 ≤ (x - 1) ^ 2 := by nlinarith
  have hP0 : 0 ≤ P := sum_nonneg fun j _ => by positivity
  nlinarith
