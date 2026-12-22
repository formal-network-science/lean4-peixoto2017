module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! # `ln Γ` between factorials

`ln Γ(y)` between consecutive factorials for `y ∈ [n, n + 1)`, by the log-convexity of `Γ`
(Bohr-Mollerup), and `ln Γ(y + n) = ln Γ(y) + ∑_{j < n} ln(y + j)`. -/

@[expose] public section

open Finset
open scoped Nat

namespace Real

/-- `ln Γ(y)` between consecutive factorials: for `n ≥ 1` and `y ∈ [n, n + 1)`,
`ln n! - ln y ≤ ln Γ(y) ≤ ln n!`, by the log-convexity of `Γ` (Bohr-Mollerup) at `n, y, n + 1`
and at `y, n + 1, y + 1`, and `Γ(y + 1) = y Γ(y)`. -/
theorem log_Gamma_bounds {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hny : (n : ℝ) ≤ y)
    (hyn : y < n + 1) :
    Real.log (n ! : ℝ) - Real.log y ≤ Real.log (Real.Gamma y) ∧
      Real.log (Real.Gamma y) ≤ Real.log (n ! : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < y := by linarith
  set t := y - n with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t < 1 := by linarith
  have hconv := Real.convexOn_log_Gamma.2
  -- `Γ(n) = (n - 1)!` and `Γ(n + 1) = n!`
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hG1 : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m ! : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hG2 : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) = ((m + 1)! : ℝ) :=
    Real.Gamma_nat_eq_factorial _
  have hfac : Real.log ((m + 1)! : ℝ) = Real.log (m ! : ℝ) + Real.log ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_comm]
  constructor
  · -- `n + 1 = t y + (1 - t)(y + 1)`
    have h := hconv (x := y) hy0 (y := y + 1) (by simp only [Set.mem_Ioi]; linarith)
      (a := t) (b := 1 - t) ht0 (by linarith) (by ring)
    have e1 : t • y + (1 - t) • (y + 1) = ((m + 1 : ℕ) : ℝ) + 1 := by
      simp only [smul_eq_mul, ht]
      ring
    rw [e1] at h
    simp only [Function.comp, smul_eq_mul, hG2] at h
    rw [Real.Gamma_add_one hy0.ne', Real.log_mul hy0.ne' (Real.Gamma_pos_of_pos hy0).ne'] at h
    have hly : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    nlinarith
  · -- `y = (1 - t) n + t (n + 1)`
    have h := hconv (x := ((m + 1 : ℕ) : ℝ)) (by simp only [Set.mem_Ioi]; linarith)
      (y := ((m + 1 : ℕ) : ℝ) + 1) (by simp only [Set.mem_Ioi]; linarith)
      (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
    have e1 : (1 - t) • ((m + 1 : ℕ) : ℝ) + t • (((m + 1 : ℕ) : ℝ) + 1) = y := by
      simp only [smul_eq_mul, ht]
      ring
    rw [e1] at h
    simp only [Function.comp, smul_eq_mul, hG1, hG2] at h
    rw [hfac] at h
    have hl : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1))
    rw [hfac]
    nlinarith

/-- `ln Γ(y + n) = ln Γ(y) + ∑_{j < n} ln(y + j)` for `y > 0`. -/
theorem log_Gamma_add_nat {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Real.log (Real.Gamma (y + n)) = Real.log (Real.Gamma y) + ∑ j ∈ range n, Real.log (y + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity),
      Real.log_mul (by positivity) (Real.Gamma_pos_of_pos (by positivity)).ne', ih, sum_range_succ]
    ring

end Real
