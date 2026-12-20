module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Bounds on `ln m!` and on `ln ((m E))`

Bounds on `ln m!` from Stirling's formula, `m ln m - m + ½ ln m ≤ ln m! ≤ m ln m - m + ½ ln m + 1`
for `m ≥ 1`, and `ln m! ≥ m ln m - m`, `ln m! ≤ m ln m` for every `m`; `ln m!` as a sum; and the
bounds on `ln ((m E))` that follow from `E^E/E! ≤ C(m + E - 1, E) ≤ (m + E - 1)^E/E!`. -/

@[expose] public section

open Finset
open scoped Nat

namespace Stirling

/-- **Stirling's upper bound** `ln m! ≤ m ln m - m + ½ ln m + 1` for `m ≥ 1`: the sequence
`m!/(√(2m) (m/exp 1)^m)` decreases from its value `exp 1/√2` at `m = 1`. -/
theorem log_factorial_le {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m ! : ℝ) ≤ m * Real.log m - m + Real.log m / 2 + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hanti : Stirling.stirlingSeq (j + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  have hlog := Real.log_le_log (Stirling.stirlingSeq'_pos j) hanti
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
    Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_sqrt (by norm_num)]
    at hlog
  have hj : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hj.ne', Real.log_div hj.ne' (Real.exp_pos 1).ne',
    Real.log_exp] at hlog
  push_cast at hlog ⊢
  nlinarith

/-- **Stirling's lower bound** `ln m! ≥ m ln m - m + ½ ln m` for `m ≥ 1`
(`Stirling.le_log_factorial_stirling`, dropping `½ ln 2π > 0`). -/
theorem le_log_factorial {m : ℕ} (hm : 1 ≤ m) :
    m * Real.log m - m + Real.log m / 2 ≤ Real.log (m ! : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (n := m) (by omega)
  have h2 : 0 ≤ Real.log (2 * Real.pi) / 2 := by
    have : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.two_le_pi]
    have := Real.log_nonneg this
    linarith
  linarith

/-- `ln m! ≥ m ln m - m` for every `m`. -/
theorem mul_log_sub_le_log_factorial (m : ℕ) :
    m * Real.log m - m ≤ Real.log (m ! : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h := Stirling.le_log_factorial hm
    have : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    linarith

end Stirling

namespace Real

/-- `ln n! ≤ n ln n`. -/
theorem log_factorial_le_mul_log (n : ℕ) :
    Real.log (n ! : ℝ) ≤ n * Real.log n := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)

/-- `ln n! = ∑_{j < n} ln(1 + j)`. -/
theorem log_factorial_eq_sum (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ j ∈ range n, Real.log (1 + j) := by
  rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
    Real.log_prod (fun j _ => by positivity)]
  push_cast
  exact sum_congr rfl fun j _ => by ring_nf

/-- `E ln m - ln E! ≤ ln ((m  E))` for `m ≥ 1`. -/
theorem mul_log_sub_log_factorial_le_log_multichoose {m E : ℕ} (hm : 1 ≤ m) :
    E * Real.log m - Real.log (E ! : ℝ) ≤ Real.log (Nat.multichoose m E : ℝ) := by
  have h := Nat.pow_le_choose (α := ℝ) E (m + E - 1)
  rw [show m + E - 1 + 1 - E = m by omega, ← Nat.multichoose_eq] at h
  have hpos : (0 : ℝ) < (m : ℝ) ^ E / (E ! : ℝ) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have := Real.log_le_log hpos h
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at this
  linarith

/-- `ln ((m  E)) ≤ E ln(m + E - 1) - ln E!` for `m ≥ 1`. -/
theorem log_multichoose_le_mul_log_sub_log_factorial {m E : ℕ} (hm : 1 ≤ m) :
    Real.log (Nat.multichoose m E : ℝ) ≤
      E * Real.log ((m + E - 1 : ℕ) : ℝ) - Real.log (E ! : ℝ) := by
  have h := Nat.choose_le_pow_div (α := ℝ) E (m + E - 1)
  rw [← Nat.multichoose_eq] at h
  have hpos : (0 : ℝ) < Nat.multichoose m E := by
    rw [Nat.multichoose_eq]; exact_mod_cast Nat.choose_pos (by omega)
  have := Real.log_le_log hpos h
  have hmE : (0 : ℝ) < ((m + E - 1 : ℕ) : ℝ) ^ E ∨ E = 0 := by
    rcases Nat.eq_zero_or_pos E with h0 | h0
    · exact Or.inr h0
    · left; have : (0 : ℝ) < ((m + E - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + E - 1)
      positivity
  rcases hmE with hmE | rfl
  · rw [Real.log_div hmE.ne' (by positivity), Real.log_pow] at this
    linarith
  · simp [Nat.multichoose_zero_right]

/-- `(m - 1) ln(E + 1) - ln (m - 1)! ≤ ln ((m  E))` for `m ≥ 1`. -/
theorem mul_log_succ_sub_log_factorial_le_log_multichoose {m E : ℕ} (hm : 1 ≤ m) :
    ((m - 1 : ℕ) : ℝ) * Real.log ((E + 1 : ℕ) : ℝ) - Real.log ((m - 1)! : ℝ) ≤
      Real.log (Nat.multichoose m E : ℝ) := by
  have h := Nat.pow_le_choose (α := ℝ) (m - 1) (m + E - 1)
  rw [show m + E - 1 + 1 - (m - 1) = E + 1 by omega, show m + E - 1 = (m - 1) + E by omega,
    Nat.choose_symm_add, show m - 1 + E = m + E - 1 by omega, ← Nat.multichoose_eq] at h
  have hpos : (0 : ℝ) < ((E + 1 : ℕ) : ℝ) ^ (m - 1) / ((m - 1)! : ℝ) := by positivity
  have := Real.log_le_log hpos h
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at this
  linarith

/-- `ln ((m  E)) ≤ (m - 1) ln(m + E - 1)` for `m ≥ 1`. -/
theorem log_multichoose_le_mul_log {m E : ℕ} (hm : 1 ≤ m) :
    Real.log (Nat.multichoose m E : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * Real.log ((m + E - 1 : ℕ) : ℝ) := by
  have h := Nat.choose_le_pow_div (α := ℝ) (m - 1) (m + E - 1)
  rw [show m + E - 1 = (m - 1) + E by omega, Nat.choose_symm_add,
    show m - 1 + E = m + E - 1 by omega, ← Nat.multichoose_eq] at h
  have hpos : (0 : ℝ) < Nat.multichoose m E := by
    rw [Nat.multichoose_eq]; exact_mod_cast Nat.choose_pos (by omega)
  have h' : (Nat.multichoose m E : ℝ) ≤ ((m + E - 1 : ℕ) : ℝ) ^ (m - 1) := by
    refine h.trans (div_le_self (by positivity) ?_)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have := Real.log_le_log hpos h'
  rwa [Real.log_pow] at this

/-- `ln ((m  E)) ≤ E (ln((m + E)/E) + 1)` for `m, E ≥ 1`, by Stirling's lower bound
`ln E! ≥ E ln E - E`. -/
theorem log_multichoose_le_mul_log_div_add_one {m E : ℕ} (hm : 1 ≤ m) (hE : 1 ≤ E) :
    Real.log (Nat.multichoose m E : ℝ) ≤ E * (Real.log (((m : ℝ) + E) / E) + 1) := by
  have h1 := Real.log_multichoose_le_mul_log_sub_log_factorial (E := E) hm
  have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : Real.log ((m + E - 1 : ℕ) : ℝ) ≤ Real.log ((m : ℝ) + E) := by
    refine Real.log_le_log (by exact_mod_cast (by omega : 0 < m + E - 1)) ?_
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hS := Stirling.le_log_factorial_stirling (Nat.one_le_iff_ne_zero.mp hE)
  have hlogE : 0 ≤ Real.log (E : ℝ) := Real.log_nonneg hE'
  have hlog2π : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [pi_gt_three])
  rw [Real.log_div (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ E)]

end Real
