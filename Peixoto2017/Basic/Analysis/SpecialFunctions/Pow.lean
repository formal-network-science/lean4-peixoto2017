module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The power `3/2`

`t^{3/2} = t √t` for `t ≥ 0`. -/

@[expose] public section

namespace Real

/-- `t^{3/2} = t sqrt t` for `t ≥ 0`. -/
theorem rpow_three_halves {t : ℝ} (ht : 0 ≤ t) : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rcases ht.lt_or_eq with ht | ht
  · rw [Real.rpow_add ht, Real.rpow_one]
  · subst ht; rw [Real.zero_rpow (by norm_num), zero_mul]

end Real
