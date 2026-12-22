module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp

/-! # Factorials and multiset coefficients

Facts about natural numbers: `1/((n m))` as a ratio of factorials; the positivity of `n^n`, `n‼`
and `n(n + 1)/2`; `σ(σ + 1)/2` as a real number; and `L² ≤ 4 ⋅ 2^L`. -/

@[expose] public section

open Finset
open scoped Nat

namespace Nat

/-- The natural number `σ(σ+1)/2` as a real number is `σ(σ+1)/2`. -/
theorem cast_mul_succ_div_two (σ : ℕ) :
    (((σ * (σ + 1) / 2 : ℕ)) : ℝ) = (σ : ℝ) * (σ + 1) / 2 := by
  rw [Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_succ_self σ)) two_ne_zero]
  push_cast
  ring

/-- `L² ≤ 4 ⋅ 2^L`. -/
theorem cast_sq_le_four_mul_two_pow (L : ℕ) : (L : ℝ) ^ 2 ≤ 4 * 2 ^ L := by
  have h : L ^ 2 ≤ 4 * 2 ^ L := by
    induction L with
    | zero => norm_num
    | succ L ih =>
      have := Nat.lt_two_pow_self (n := L)
      have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := _root_.pow_succ' 2 L
      nlinarith
  exact_mod_cast h

/-- `1/((n m)) = m! (n - 1)!/(m + n - 1)!` for `n > 0`. -/
theorem cast_multichoose_inv {n m : ℕ} (hn : 0 < n) :
    ((Nat.multichoose n m : ℕ) : ℝ)⁻¹ = (m ! : ℝ) * ((n - 1)! / ((m + n - 1)! : ℝ)) := by
  rw [Nat.multichoose_eq, Nat.cast_choose ℝ (by omega : m ≤ n + m - 1),
    show n + m - 1 - m = n - 1 by omega, show n + m - 1 = m + n - 1 by omega]
  field_simp

/-- `n^n > 0` in `ℝ` for every natural `n` (`0^0 = 1`). -/
theorem cast_pow_self_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · positivity

/-- `n‼ > 0` in `ℝ`. -/
theorem cast_doubleFactorial_pos (n : ℕ) : (0 : ℝ) < ((n‼ : ℕ) : ℝ) := by
  exact_mod_cast Nat.doubleFactorial_pos n

/-- `n(n + 1)/2 > 0` for `n > 0`. -/
theorem mul_succ_div_two_pos {n : ℕ} (hn : 0 < n) : 0 < n * (n + 1) / 2 :=
  Nat.div_pos (Nat.mul_le_mul hn (by omega : 2 ≤ n + 1)) two_pos

end Nat
