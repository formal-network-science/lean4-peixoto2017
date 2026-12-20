module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Inequalities and limits for the logarithm

Inequalities and limits for the logarithm: `t - t²/2 ≤ ln(1 + t) ≤ t` and
`1/(B + 1) < ln(1 + 1/B) ≤ 1/B`; `x ln x - x` between its tangents; `x ln(t/x) ≤ t/e`;
`(ln y)² ≤ 4y`; the monotonicity of `u ln(1 + c/u)`; `ln n‼` for even `n`;
`n H = n ln n - ∑ f_i ln f_i` for the entropy `H` of counts `f`; the elementary Gibbs inequality
`-x ln x ≤ -x ln y + y - x`, with equality only at `x = y`; and the limits of `ln x/√x`,
`ln(1 + x)/√x`, `(c + ln x)/x`, `ln(ln x)/ln x` and `ln(A ln x + c)/ln x` at infinity, with the
eventual inequalities between `x √N`, `N/2`, `√N` and `N/ln N` that follow. -/

@[expose] public section

open Finset Filter
open scoped Nat Topology

namespace Real

/-- For `0 ≤ x ≤ y`, `(y - x)(ln y - 1) ≤ S(y) - S(x) ≤ (y - x) ln y` with `S(t) = t ln t - t`:
the slope of `S`, `ln t`, is at most `ln y` on `[x, y]`, and `x ln(y/x) ≤ y - x`. -/
theorem mul_log_sub_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) * (Real.log y - 1) ≤ (y * Real.log y - y) - (x * Real.log x - x) ∧
      (y * Real.log y - y) - (x * Real.log x - x) ≤ (y - x) * Real.log y := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp only [Real.log_zero, mul_zero, sub_zero, sub_self]
    constructor <;> nlinarith [hxy]
  have hy0 : 0 < y := hx0.trans_le hxy
  have h1 : 0 ≤ x * (Real.log y - Real.log x) :=
    mul_nonneg hx (sub_nonneg.2 (Real.log_le_log hx0 hxy))
  have h2 : x * (Real.log y - Real.log x) ≤ y - x := by
    rw [← Real.log_div hy0.ne' hx0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    have e : x * (y / x - 1) = y - x := by field_simp
    nlinarith
  constructor <;> nlinarith

/-- `ln n‼ = (n/2) ln 2 + ln (n/2)!` for even `n`. -/
theorem log_doubleFactorial_of_even {n : ℕ} (hn : Even n) :
    Real.log ((n‼ : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) * Real.log 2 + Real.log ((n / 2)! : ℝ) := by
  obtain ⟨m, rfl⟩ := hn.two_dvd
  rw [Nat.mul_div_cancel_left m two_pos, Nat.doubleFactorial_two_mul]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

/-- `1/(B + 1) < ln(1 + 1/B) ≤ 1/B` for `B ≥ 1`, from `ln x ≤ x - 1`, strict for `x ≠ 1`. -/
theorem log_one_add_inv_bounds {B : ℕ} (hB : 1 ≤ B) :
    1 / ((B : ℝ) + 1) < Real.log (1 + 1 / B) ∧ Real.log (1 + 1 / B) ≤ 1 / B := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨?_, ?_⟩
  · have h := Real.log_lt_sub_one_of_pos (x := (1 + 1 / (B : ℝ))⁻¹) (by positivity)
      (by rw [Ne, inv_eq_one]; intro h; have : (1 : ℝ) / B = 0 := by linarith
          exact (by positivity : (0:ℝ) < 1 / B).ne' this)
    rw [Real.log_inv] at h
    have : (1 + 1 / (B : ℝ))⁻¹ - 1 = -(1 / ((B : ℝ) + 1)) := by field_simp; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (x := 1 + 1 / (B : ℝ)) (by positivity)
    linarith

/-- `t - t²/2 ≤ ln(1 + t) ≤ t` for `t ≥ 0`. -/
theorem log_one_add_bounds {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t := by
  refine ⟨le_trans ?_ (Real.le_log_one_add_of_nonneg ht), ?_⟩
  · rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg ht 3]
  · have h := Real.log_le_sub_one_of_pos (x := 1 + t) (by linarith)
    linarith

/-- `x ln(t/x) ≤ t/exp 1` for `x ≥ 0`, `t > 0`: `ln y ≤ y/exp 1`. -/
theorem mul_log_div_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x * Real.log (t / x) ≤ t / Real.exp 1 := by
  rcases hx.lt_or_eq with hx | rfl
  · have hy : 0 < t / x := div_pos ht hx
    have h := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
    rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    calc x * Real.log (t / x) ≤ x * (t / x / Real.exp 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hx.le
      _ = t / Real.exp 1 := by field_simp
  · simp only [zero_mul]
    positivity

/-- `n H = n ln n - ∑_i f_i ln f_i` for counts `f` adding up to `n`, `H` the entropy of `f/n`. -/
theorem mul_sum_negMulLog_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ) {n : ℕ}
    (hn : ∑ i ∈ s, f i = n) :
    (n : ℝ) * ∑ i ∈ s, Real.negMulLog ((f i : ℝ) / n) =
      (n : ℝ) * Real.log n - ∑ i ∈ s, (f i : ℝ) * Real.log (f i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hN
  · have h0 : ∀ i ∈ s, f i = 0 := (sum_eq_zero_iff.1 hn)
    have h1 : ∑ i ∈ s, (f i : ℝ) * Real.log (f i) = 0 :=
      sum_eq_zero fun i hi => by simp [h0 i hi]
    rw [h1]
    simp
  have hsum : ∑ i ∈ s, (f i : ℝ) = n := by exact_mod_cast hn
  have hN' : (n : ℝ) ≠ 0 := by positivity
  rw [mul_sum, ← hsum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.eq_zero_or_pos (f i) with h0 | h0
  · simp [h0]
  · rw [hsum, Real.negMulLog, Real.log_div (by positivity) hN']
    field_simp
    ring

/-- `ln ∏_r n_r^{n_r} = ∑_r n_r ln n_r`. -/
theorem log_prod_pow_self {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Real.log (∏ i ∈ s, ((f i : ℝ) ^ f i)) = ∑ i ∈ s, (f i : ℝ) * Real.log (f i) := by
  rw [Real.log_prod fun i _ => ?_]
  · exact sum_congr rfl fun i _ => Real.log_pow _ _
  · rcases Nat.eq_zero_or_pos (f i) with h | h
    · simp [h]
    · positivity

/-- `φ(u) = u ln(1 + c/u)` is strictly increasing on `(0, ∞)` for `c > 0`: its derivative
`ln(1 + c/u) - c/(u + c)` is positive, by `ln x < x - 1` at `x = u/(u + c)`. -/
theorem strictMonoOn_mul_log_one_add_div {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun u : ℝ => u * Real.log (1 + c / u)) (Set.Ioi 0) := by
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt (fun u : ℝ => u * Real.log (1 + c / u))
      (Real.log (1 + c / u) - c / (u + c)) u := by
    intro u hu
    have h1 : 0 < 1 + c / u := by positivity
    have h := (hasDerivAt_id u).mul
      (((hasDerivAt_inv hu.ne').const_mul c).const_add 1 |>.log h1.ne')
    convert h using 1
    · funext v
      simp [div_eq_mul_inv]
    · simp only [id, one_mul]
      field_simp
      ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Ioi] at hu
  have hu : (0 : ℝ) < u := hu
  rw [(hd u hu).deriv]
  -- with `x = u/(u + c)`: `ln(1 + c/u) = -ln x > 1 - x = c/(u + c)`
  have hx0 : 0 < u / (u + c) := by positivity
  have hx1 : u / (u + c) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq (by positivity)]
    linarith
  have hlog := Real.log_lt_sub_one_of_pos hx0 hx1
  have e : 1 + c / u = (u / (u + c))⁻¹ := by
    field_simp
  rw [e, Real.log_inv]
  have : 1 - u / (u + c) = c / (u + c) := by
    field_simp
    ring
  linarith

/-- `(ln y)² ≤ 4 y` for `y ≥ 1`. -/
theorem log_sq_le_four_mul {y : ℝ} (hy : 1 ≤ y) : Real.log y ^ 2 ≤ 4 * y := by
  have hs : 0 < √y := Real.sqrt_pos.2 (by linarith)
  have h1 : Real.log y = 2 * Real.log √y := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h2 := Real.log_le_sub_one_of_pos hs
  have h3 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h4 : √y ^ 2 = y := Real.sq_sqrt (by linarith)
  nlinarith

/-- `ln y ≤ 2 ln x` for `0 < y ≤ x²`. -/
theorem log_le_two_mul_log {x y : ℝ} (hy : 0 < y) (h : y ≤ x ^ 2) :
    Real.log y ≤ 2 * Real.log x := by
  have : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  rw [← this]
  exact Real.log_le_log hy h

/-- `n ≤ 2 ln q` when `2 ≤ s` and `s^n < q`. -/
theorem natCast_le_two_mul_log {s q : ℝ} {n : ℕ} (hs : 2 ≤ s) (hlow : s ^ n < q) :
    (n : ℝ) ≤ 2 * Real.log q := by
  have h1 : (2 : ℝ) ^ n ≤ s ^ n := pow_le_pow_left₀ (by norm_num) hs n
  have h2 : (n : ℝ) * Real.log 2 < Real.log q := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) (by linarith)
  have h3 := Real.log_two_gt_d9
  have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- `log x / √x → 0` as `x → ∞`. -/
theorem tendsto_log_div_sqrt_atTop : Tendsto (fun x : ℝ => Real.log x / √x) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun x : ℝ => 2 * (Real.log √x ^ 1 / (1 * √x + 0))) atTop (𝓝 (2 * 0)) :=
    h.const_mul 2
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.log_sqrt hx.le]
  simp only [pow_one, one_mul, add_zero]
  ring

/-- `ln(1 + x)/sqrt x → 0` as `x → ∞`. -/
theorem tendsto_log_one_add_div_sqrt_atTop :
    Tendsto (fun x : ℝ => Real.log (1 + x) / Real.sqrt x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log y / Real.sqrt y) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
    refine this.congr fun y => ?_
    rw [Real.sqrt_eq_rpow]
  have h2 : Tendsto (fun x : ℝ => 2 * (Real.log (1 + x) / Real.sqrt (1 + x))) atTop (𝓝 0) := by
    have := (h1.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul 2
    simpa using this
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 1] with x hx
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hl : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
    have hs1 : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.2 (by linarith)
    have hss : Real.sqrt (1 + x) ≤ 2 * Real.sqrt x := by
      rw [show 2 * Real.sqrt x = Real.sqrt (4 * x) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ hs]
    calc Real.log (1 + x) = Real.log (1 + x) / Real.sqrt (1 + x) * Real.sqrt (1 + x) := by
          field_simp
      _ ≤ Real.log (1 + x) / Real.sqrt (1 + x) * (2 * Real.sqrt x) := by gcongr
      _ = 2 * (Real.log (1 + x) / Real.sqrt (1 + x)) * Real.sqrt x := by ring

/-- `ln(A ln x + c)/ln x → 0` as `x → ∞`, for `A ≥ 0`, `c ≥ 1`. -/
theorem tendsto_log_mul_log_add_div_log_atTop {A c : ℝ} (hA : 0 ≤ A) (hc : 1 ≤ c) :
    Tendsto (fun x : ℝ => Real.log (A * Real.log x + c) / Real.log x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => (Real.log (A + c + 1) + Real.log y) / y) atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => Real.log (A + c + 1) / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa [add_div] using h2.add h3
  have h4 : Tendsto (fun y : ℝ => Real.log (A * y + c) / y) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 1] with y hy
      exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with y hy
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      rw [← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by nlinarith) (by nlinarith)
  exact h4.comp Real.tendsto_log_atTop

/-- `(c + ln x)/x → 0` as `x → ∞`. -/
theorem tendsto_const_add_log_div_atTop {c : ℝ} :
    Tendsto (fun x : ℝ => (c + Real.log x) / x) atTop (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ => c / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa [add_div] using h2.add h3

/-- `ln(ln x)/ln x → 0` as `x → ∞`. -/
theorem tendsto_log_log_div_log_atTop :
    Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h.comp Real.tendsto_log_atTop

/-- `x √N ≤ N/2` eventually. -/
theorem eventually_mul_sqrt_le_div_two {ι : Type*} {l : Filter ι} {N : ι → ℝ}
    (hN : Tendsto N l atTop) (x : ℝ) : ∀ᶠ i in l, x * √(N i) ≤ N i / 2 := by
  filter_upwards [hN.eventually_ge_atTop (4 * x ^ 2), hN.eventually_gt_atTop 0] with i hi hi0
  have hs : 2 * |x| ≤ √(N i) := (Real.le_sqrt (by positivity) hi0.le).2 (by
    rw [mul_pow, sq_abs]; linarith)
  have hss : √(N i) * √(N i) = N i := Real.mul_self_sqrt hi0.le
  nlinarith [le_abs_self x, Real.sqrt_nonneg (N i)]

/-- `N/ln N ≥ √N` for `N` large. -/
theorem eventually_sqrt_le_div_log {ι : Type*} {l : Filter ι} {N : ι → ℝ}
    (hN : Tendsto N l atTop) : ∀ᶠ i in l, √(N i) ≤ N i / Real.log (N i) := by
  filter_upwards [(Real.tendsto_log_div_sqrt_atTop.comp hN).eventually (gt_mem_nhds one_pos),
    hN.eventually_gt_atTop 1] with i hi hN1
  have hN0 : 0 < N i := by linarith
  have hs : 0 < √(N i) := Real.sqrt_pos.2 hN0
  have hl : 0 < Real.log (N i) := Real.log_pos hN1
  have : Real.log (N i) / √(N i) < 1 := hi
  rw [div_lt_one hs] at this
  rw [le_div_iff₀ hl]
  have hss : √(N i) * √(N i) = N i := Real.mul_self_sqrt hN0.le
  nlinarith

/-- If `q/√N → x > 0` and `N → ∞`, then `q/√(N/ln N) → ∞`. -/
theorem tendsto_div_sqrt_div_log_atTop {ι : Type*} {l : Filter ι} {N q : ι → ℝ} {x : ℝ}
    (hN : Tendsto N l atTop) (hx : 0 < x)
    (hq : Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 x)) :
    Tendsto (fun i => q i / Real.sqrt (N i / Real.log (N i))) l atTop := by
  have hlog : Tendsto (fun i => Real.sqrt (Real.log (N i))) l atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hN)
  refine (hq.pos_mul_atTop hx hlog).congr' ?_
  filter_upwards [hN.eventually_gt_atTop 1] with i hi
  have h1 : 0 < Real.log (N i) := Real.log_pos hi
  have h2 : 0 < Real.sqrt (N i) := Real.sqrt_pos.2 (by linarith)
  have h3 : 0 < Real.sqrt (Real.log (N i)) := Real.sqrt_pos.2 h1
  rw [Real.sqrt_div' _ h1.le]
  field_simp

/-- The elementary form of the Gibbs inequality: for `x ≥ 0` and `y > 0`,
`-x ln x ≤ -x ln y + y - x`, from `ln t ≤ t - 1` at `t = y/x`. -/
theorem negMulLog_le_neg_mul_log_add_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.negMulLog x ≤ -x * Real.log y + y - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hy.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hx.le
    rw [Real.negMulLog]
    have : x * (y / x - 1) = y - x := by field_simp
    nlinarith

/-- The equality case of `Real.negMulLog_le_neg_mul_log_add_sub`: equality only for `x = y`. -/
theorem eq_of_negMulLog_eq_neg_mul_log_add_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (h : Real.negMulLog x = -x * Real.log y + y - x) : x = y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp at h; linarith
  · by_contra hne
    have h1 : y / x ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hx.ne').1 h1).symm
    have h2 := Real.log_lt_sub_one_of_pos (div_pos hy hx) h1
    rw [Real.log_div hy.ne' hx.ne'] at h2
    have h' := mul_lt_mul_of_pos_left h2 hx
    rw [Real.negMulLog] at h
    have : x * (y / x - 1) = y - x := by field_simp
    nlinarith

end Real
