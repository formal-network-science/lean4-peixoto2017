module

public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.ENNReal.Operations

/-! # A fixed point in `[0, 1]`

A solution `S ≤ 1` of `S = a + q S` with `a + q = 1` and `a ≠ 0`, in `ℝ≥0∞`, is `1`. -/

@[expose] public section

namespace ENNReal

/-- A solution `S ≤ 1` of `S = a + q S` with `a + q = 1` and `a ≠ 0` is `1`. -/
theorem eq_one_of_eq_add_mul {S a q : ENNReal} (hS : S ≤ 1) (ha : a ≠ 0)
    (haq : a + q = 1) (h : S = a + q * S) : S = 1 := by
  have hS' : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hS
  have ha' : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (haq ▸ le_self_add)
  have hq' : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (haq ▸ le_add_self)
  have h1 : S.toReal = a.toReal + q.toReal * S.toReal := by
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_add ha' (ENNReal.mul_ne_top hq' hS'), ← h]
  have h2 : a.toReal + q.toReal = 1 := by
    rw [← ENNReal.toReal_add ha' hq', haq, ENNReal.toReal_one]
  have hpos : 0 < a.toReal := ENNReal.toReal_pos ha ha'
  have h3 : a.toReal * (S.toReal - 1) = 0 := by linear_combination h1 + S.toReal * h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 hpos.ne'
  · exact (ENNReal.toReal_eq_one_iff S).1 (by linarith)

end ENNReal
