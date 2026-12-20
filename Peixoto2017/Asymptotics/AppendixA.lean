module

public import Peixoto2017.AppendixA
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Order.IntermediateValue

/-! # Peixoto 2017, Appendix A: the degree counts of the uniform hyperprior (asymptotics)

The Lagrange multipliers `(λ, μ)` of the canonical ensemble of the degree counts are fixed by the
constraints of Eqs. (A9)-(A10), `∑_{k ≥ 0} ⟨n_k⟩ = N` and `∑_{k ≥ 0} k ⟨n_k⟩ = E`, with the
Bose-Einstein occupation `⟨n_k⟩ = 1/(e^{λ + μk} - 1)` of Eq. (A8). They have exactly one solution
with `λ, μ > 0` for every `N, E > 0`.

The paper replaces both sums by the integrals of Eqs. (A11)-(A12). For the count constraint this
drops the term `k = 0`, `⟨n_0⟩ = 1/(e^λ - 1)`, which carries almost all of `N` when `λ → 0`: the
nodes condense at degree `0`, `λN → 1`, and the integral route's `e^{-λ} = 1 - e^{-Nμ}` is wrong.
The conclusions for the degrees `k ≥ 1` hold: as `N → ∞` at a mean degree `E/N → c > 0`,
`μ sqrt E → sqrt ζ(2)`, the profile of Eq. (A13) for the degrees `k = o(E)`, the growth of `⟨k²⟩`
as `sqrt N` with the factor `2ζ(3)` (Eq. (A15), where the paper prints `ζ(3)/2`), and the limit
forms of Eq. (A16), for the profile and for the occupations `⟨n_k⟩`.

The limits are stated for every family of solutions `(N_i, E_i, λ_i, μ_i)` along a filter on which
`N_i → ∞` and `E_i/N_i → c > 0` (`BoseLimit`); by uniqueness, `λ` and `μ` are functions of `N` and
`E`. Here `ζ(2) = π²/6` (Mathlib's `hasSum_zeta_two`) and `ζ(3) = Li_3(1) = polylog 3 1`.

The sums are compared with the integrals of Eqs. (A11), (A12) and (A14) interval by interval: on
`(k, k + 1]` the occupation `1/(e^{λ + μx} - 1)` lies between its values at `k + 1` and `k`. For the
mean, the decreasing function `(λ + μx)/(e^{λ + μx} - 1)` gives `|μE - Li_2(e^{-λ})/μ| ≤ 1`. The
count constraint forces `⟨n_0⟩ ≥ 1` eventually, so that `Li_2(e^{-λ}) ≥ 1/2` and `μ²E ≥ 1/4`; then
`∑_{k ≥ 1} ⟨n_k⟩ ≤ ln(1 + N)/μ = O(sqrt N ln N)`, which is the condensation at degree `0`. -/

@[expose] public section

namespace Peixoto2017

open Filter Topology Asymptotics

/-- The Bose-Einstein occupation `⟨n_k⟩ = 1/(e^{λ + μk} - 1)` of the degree `k` (Peixoto 2017,
Eq. (A8)): the mean number of nodes of degree `k` in the canonical ensemble of the degree counts
with multipliers `λ` and `μ` (`equationA8`). -/
noncomputable def boseOccupation (lam μ : ℝ) (k : ℕ) : ℝ :=
  1 / (Real.exp (lam + μ * k) - 1)

/-- The multipliers `(λ, μ)` solve the constraints of Eqs. (A9)-(A10) (Peixoto 2017, Appendix A)
for the number of nodes `N` and the total degree `E`: `λ, μ > 0`, `∑_{k ≥ 0} ⟨n_k⟩ = N` and
`∑_{k ≥ 0} k ⟨n_k⟩ = E`, the sums converging, with the occupation `⟨n_k⟩` of `boseOccupation`. -/
def BoseConstraints (N E lam μ : ℝ) : Prop :=
  0 < lam ∧ 0 < μ ∧ HasSum (fun k : ℕ => boseOccupation lam μ k) N ∧
    HasSum (fun k : ℕ => (k : ℝ) * boseOccupation lam μ k) E

/-- The thermodynamic limit of Appendix A (Peixoto 2017, "for sufficiently large `E` and `N`"), at
the mean degree `c > 0`: along the filter `l`, `N_i → ∞`, `E_i/N_i → c`, and eventually
`(λ_i, μ_i)` solves the constraints of Eqs. (A9)-(A10) for `N_i` and `E_i`. The mean degree
`⟨k⟩ = E/N` is held at a positive limit, as in Eq. (A15), which writes `⟨k²⟩` in terms of `⟨k⟩`
and `N`. -/
structure BoseLimit {ι : Type*} (l : Filter ι) (N E lam μ : ι → ℝ) (c : ℝ) : Prop where
  /-- The limit mean degree is positive. -/
  pos : 0 < c
  /-- The number of nodes tends to infinity. -/
  tendsto_nodes : Tendsto N l atTop
  /-- The mean degree `E/N` tends to `c`. -/
  tendsto_mean : Tendsto (fun i => E i / N i) l (𝓝 c)
  /-- Eventually, `(λ_i, μ_i)` solves the constraints for `N_i` and `E_i`. -/
  solves : ∀ᶠ i in l, BoseConstraints (N i) (E i) (lam i) (μ i)

/-! ## Sums against integrals -/

section SumIntegral

open MeasureTheory Set

/-- `(0, ∞)` is the union of the intervals `(k, k + 1]`, `k ∈ ℕ`. -/
theorem appA_iUnion_Ioc : ⋃ k : ℕ, Ioc (k : ℝ) (k + 1) = Ioi 0 := by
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
theorem appA_pairwise_disjoint_Ioc :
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

/-- An integral over `(0, ∞)` is the sum of the integrals over the intervals `(k, k + 1]`. -/
theorem appA_hasSum_integral_Ioc {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    HasSum (fun k : ℕ => ∫ x in Ioc (k : ℝ) (k + 1), g x) (∫ x in Ioi 0, g x) := by
  have h := hasSum_integral_iUnion (μ := volume) (f := g) (fun k : ℕ => measurableSet_Ioc)
    appA_pairwise_disjoint_Ioc (by rwa [appA_iUnion_Ioc])
  rwa [appA_iUnion_Ioc] at h

/-- Each interval `(k, k + 1]`, `k ∈ ℕ`, lies in `(0, ∞)`. -/
private theorem appA_Ioc_subset_Ioi (k : ℕ) : Ioc (k : ℝ) (k + 1) ⊆ Ioi 0 :=
  fun _ hx => lt_of_le_of_lt (Nat.cast_nonneg k) hx.1

/-- A bound on `(k, k + 1]` bounds the integral over it. -/
theorem appA_setIntegral_Ioc_le {g : ℝ → ℝ} {k : ℕ} {b : ℝ}
    (hg : IntegrableOn g (Ioc (k : ℝ) (k + 1))) (h : ∀ x ∈ Ioc (k : ℝ) (k + 1), g x ≤ b) :
    ∫ x in Ioc (k : ℝ) (k + 1), g x ≤ b := by
  have h' := setIntegral_mono_on hg (integrableOn_const (C := b) (by simp)) measurableSet_Ioc h
  rwa [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
    one_smul] at h'

/-- A lower bound on `(k, k + 1]` bounds the integral over it from below. -/
theorem appA_le_setIntegral_Ioc {g : ℝ → ℝ} {k : ℕ} {a : ℝ}
    (hg : IntegrableOn g (Ioc (k : ℝ) (k + 1))) (h : ∀ x ∈ Ioc (k : ℝ) (k + 1), a ≤ g x) :
    a ≤ ∫ x in Ioc (k : ℝ) (k + 1), g x := by
  have h' := setIntegral_mono_on (integrableOn_const (C := a) (by simp)) hg measurableSet_Ioc h
  rwa [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
    one_smul] at h'

/-- Comparison of an integral over `(0, ∞)` with a series: if `g ≤ b k` on each `(k, k + 1]`,
then `∫_0^∞ g ≤ ∑_k b k`. -/
theorem appA_integral_Ioi_le_of_hasSum {g : ℝ → ℝ} {b : ℕ → ℝ} {B : ℝ}
    (hg : IntegrableOn g (Ioi 0)) (hb : HasSum b B)
    (h : ∀ k : ℕ, ∀ x ∈ Ioc (k : ℝ) (k + 1), g x ≤ b k) :
    ∫ x in Ioi 0, g x ≤ B :=
  hasSum_le (fun k => appA_setIntegral_Ioc_le (hg.mono_set (appA_Ioc_subset_Ioi k)) (h k))
    (appA_hasSum_integral_Ioc hg) hb

/-- Comparison of a series with an integral over `(0, ∞)`: if `a k ≤ g` on each `(k, k + 1]`,
then `∑_k a k ≤ ∫_0^∞ g`. -/
theorem appA_le_integral_Ioi_of_hasSum {g : ℝ → ℝ} {a : ℕ → ℝ} {A : ℝ}
    (hg : IntegrableOn g (Ioi 0)) (ha : HasSum a A)
    (h : ∀ k : ℕ, ∀ x ∈ Ioc (k : ℝ) (k + 1), a k ≤ g x) :
    A ≤ ∫ x in Ioi 0, g x :=
  hasSum_le (fun k => appA_le_setIntegral_Ioc (hg.mono_set (appA_Ioc_subset_Ioi k)) (h k))
    ha (appA_hasSum_integral_Ioc hg)

end SumIntegral

/-! ## The exponential and the polylogarithm -/

section Exp

open Set

/-- `e^λ - 1 > 0` for `λ > 0`. -/
theorem appA_exp_pos_sub_one {lam : ℝ} (hlam : 0 < lam) : 0 < Real.exp lam - 1 := by
  linarith [Real.add_one_lt_exp hlam.ne']

/-- `1 - e^{-t} ≤ sqrt t` for `t ≥ 0`: it is at most `min(1, t)`. -/
theorem appA_one_sub_exp_neg_le_sqrt {t : ℝ} (ht : 0 ≤ t) : 1 - Real.exp (-t) ≤ Real.sqrt t := by
  rcases le_total t 1 with h | h
  · have h1 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    have h2 : t ≤ Real.sqrt t := (Real.le_sqrt ht ht).2 (by nlinarith)
    linarith
  · have : 1 ≤ Real.sqrt t := Real.one_le_sqrt.2 h
    linarith [Real.exp_pos (-t)]

/-- `t/(e^t - 1)` decreases on `(0, ∞)`. -/
theorem appA_div_exp_sub_one_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    t / (Real.exp t - 1) ≤ s / (Real.exp s - 1) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have key := convexOn_exp.secant_mono (a := 0) (x := s) (y := t) (mem_univ _) (mem_univ _)
    (mem_univ _) hs.ne' ht.ne' hst
  simp only [Real.exp_zero, sub_zero] at key
  have hs1 : 0 < Real.exp s - 1 := by linarith [Real.add_one_lt_exp hs.ne']
  have ht1 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht.ne']
  rw [div_le_div_iff₀ hs ht] at key
  rw [div_le_div_iff₀ ht1 hs1]
  linarith

/-- For `0 < y ≤ x`, `1 ≤ (e^x - 1)/(e^y - 1) ≤ (x/y) e^{x - y}`. -/
theorem appA_ratio_exp_sub_one {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    1 ≤ (Real.exp x - 1) / (Real.exp y - 1) ∧
      (Real.exp x - 1) / (Real.exp y - 1) ≤ x / y * Real.exp (x - y) := by
  have hx : 0 < x := lt_of_lt_of_le hy hxy
  have hy1 : 0 < Real.exp y - 1 := by linarith [Real.add_one_lt_exp hy.ne']
  have hexy : Real.exp y ≤ Real.exp x := Real.exp_le_exp.2 hxy
  refine ⟨by rw [le_div_iff₀ hy1]; linarith, ?_⟩
  -- the secant slope `(1 - e^{-t})/t` of `exp` on `[-t, 0]` decreases in `t`
  have key := convexOn_exp.secant_mono (a := 0) (x := -x) (y := -y) (mem_univ _) (mem_univ _)
    (mem_univ _) (by linarith) (by linarith) (by linarith)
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
theorem appA_abs_ratio_sub_one_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |(Real.exp x - 1) / (Real.exp y - 1) - 1| ≤ |x / y * Real.exp (x - y) - 1| := by
  rcases le_total y x with h | h
  · obtain ⟨h1, h2⟩ := appA_ratio_exp_sub_one hy h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨h1, h2⟩ := appA_ratio_exp_sub_one hx h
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
theorem appA_abs_one_div_exp_sub_one_sub_inv_le {x : ℝ} (hx : x ≠ 0) :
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
theorem appA_isEquivalent_one_div_exp_sub_one {ι : Type*} {l : Filter ι} {x : ι → ℝ}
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
    calc |1 / (Real.exp (x i) - 1) - (x i)⁻¹| ≤ 1 := appA_abs_one_div_exp_sub_one_sub_inv_le h0
      _ = ε * (|x i|)⁻¹ * (|x i| / ε) := by field_simp
      _ ≤ ε * (|x i|)⁻¹ * 1 := by
          gcongr
          rw [div_le_one hε]; exact hi
      _ = ε * (|x i|)⁻¹ := mul_one _

/-- `ln(1 + x)/sqrt x → 0` as `x → ∞`. -/
theorem appA_tendsto_log_div_sqrt :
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

/-- `t^{3/2} = t sqrt t` for `t ≥ 0`. -/
theorem appA_rpow_three_halves {t : ℝ} (ht : 0 ≤ t) : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rcases ht.lt_or_eq with ht | ht
  · rw [Real.rpow_add ht, Real.rpow_one]
  · subst ht; rw [Real.zero_rpow (by norm_num), zero_mul]

/-- The series of `Li_s(z)` converges for `s ≥ 0` and `0 ≤ z ≤ 1`, when `z < 1` or `s > 1`. -/
theorem appA_polylog_summable {s z : ℝ} (hs : 0 ≤ s) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (h : z < 1 ∨ 1 < s) :
    Summable fun n : ℕ => z ^ (n + 1) / ((n : ℝ) + 1) ^ s := by
  rcases h with h | h
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_geometric_of_lt_one hz0 h).mul_left z)
    rw [pow_succ', div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ ((n : ℝ) + 1) ^ s :=
      Real.one_le_rpow (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) hs
    have h2 : 0 ≤ z * z ^ n := by positivity
    nlinarith
  · have hsum : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s := by
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 h)
      simpa [one_div] using this
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
    gcongr
    exact pow_le_one₀ hz0 hz1

/-- `z ≤ Li_s(z)` for `s ≥ 0` and `0 ≤ z < 1`: the first term of the series. -/
theorem appA_le_polylog {s z : ℝ} (hs : 0 ≤ s) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    z ≤ polylog s z := by
  have h := (appA_polylog_summable hs hz0 hz1.le (Or.inl hz1)).le_tsum 0
    (fun j _ => by positivity)
  simpa [polylog] using h

/-- `Li_s(z) ≤ Li_s(1) = ζ(s)` for `s > 1` and `0 ≤ z ≤ 1`. -/
theorem appA_polylog_le_one {s z : ℝ} (hs : 1 < s) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    polylog s z ≤ polylog s 1 := by
  refine Summable.tsum_le_tsum (fun n => ?_)
    (appA_polylog_summable (by linarith) hz0 hz1 (Or.inr hs))
    (appA_polylog_summable (by linarith) zero_le_one le_rfl (Or.inr hs))
  gcongr

/-- `Li_2(1) = ζ(2) = π²/6` (`hasSum_zeta_two`). -/
theorem appA_polylog_two_one : polylog 2 1 = Real.pi ^ 2 / 6 := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at h
  rw [polylog, ← h.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [one_pow, Real.rpow_two]
  push_cast
  ring

/-- `Li_s(1) = ζ(s) > 0` for `s > 1`. -/
theorem appA_polylog_one_pos {s : ℝ} (hs : 1 < s) : 0 < polylog s 1 := by
  have hsum := appA_polylog_summable (by linarith) zero_le_one le_rfl (Or.inr hs)
  exact hsum.tsum_pos (fun n => by positivity) 0 (by simp)

/-- `Li_s(1) - Li_s(e^{-λ}) = O(sqrt λ)`, uniformly in `s ≥ 2`. -/
theorem appA_polylog_one_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 2 ≤ s → ∀ lam : ℝ, 0 < lam →
    polylog s 1 - polylog s (Real.exp (-lam)) ≤ C * Real.sqrt lam := by
  set u : ℕ → ℝ := fun n => 1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) with hu
  have hus : Summable u := by
    have h := (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2))
    refine h.congr fun n => ?_
    simp only [hu]
    push_cast
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn, Real.rpow_one,
      ← Real.sqrt_eq_rpow, one_div]
  refine ⟨∑' n, u n, tsum_nonneg fun n => by positivity, fun s hs lam hlam => ?_⟩
  have hz0 : 0 ≤ Real.exp (-lam) := (Real.exp_pos _).le
  have hz1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1 := appA_polylog_summable (by linarith) zero_le_one le_rfl (Or.inr (by linarith : 1 < s))
  have h2 := appA_polylog_summable (s := s) (by linarith) hz0 hz1.le (Or.inl hz1)
  rw [polylog, polylog, ← h1.tsum_sub h2, ← tsum_mul_right]
  refine Summable.tsum_le_tsum (fun n => ?_) (h1.sub h2) (hus.mul_right _)
  simp only [hu]
  have hm : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hm0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hsq : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 hm0
  have hpow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ s := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hm hs
  have hnum : 1 - Real.exp (-lam) ^ (n + 1) ≤ Real.sqrt ((n : ℝ) + 1) * Real.sqrt lam := by
    rw [← Real.exp_mul_natCast, ← Real.sqrt_mul hm0.le]
    have := appA_one_sub_exp_neg_le_sqrt (t := ((n : ℝ) + 1) * lam) (by positivity)
    push_cast at this ⊢
    convert this using 3
    ring
  have hnum0 : 0 ≤ 1 - Real.exp (-lam) ^ (n + 1) := by
    have : Real.exp (-lam) ^ (n + 1) ≤ 1 := pow_le_one₀ hz0 hz1.le
    linarith
  rw [one_pow, ← sub_div]
  calc (1 - Real.exp (-lam) ^ (n + 1)) / ((n : ℝ) + 1) ^ s
      ≤ (1 - Real.exp (-lam) ^ (n + 1)) / ((n : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_left hnum0 (by positivity) hpow
    _ ≤ Real.sqrt ((n : ℝ) + 1) * Real.sqrt lam / ((n : ℝ) + 1) ^ 2 := by gcongr
    _ = 1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) * Real.sqrt lam := by
        have hss : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
          Real.mul_self_sqrt hm0.le
        field_simp
        nlinarith [hss]

end Exp

/-! ## The constraints against the integrals

At a solution of the constraints, the sums are compared with the integrals of Eqs. (A11), (A12) and
(A14) on the intervals `(k, k + 1]`, on which the occupation `1/(e^{λ + μx} - 1)` lies between its
values at `k + 1` and `k`. -/

section Solution

open MeasureTheory Set

/-- The occupation `1/(e^{λ + μx} - 1)` is positive where `λ + μx > 0`. -/
private theorem appA_occ_pos {lam μ x : ℝ} (h : 0 < lam + μ * x) :
    0 < 1 / (Real.exp (lam + μ * x) - 1) := by
  have : 1 < Real.exp (lam + μ * x) := Real.one_lt_exp_iff.2 h
  exact one_div_pos.2 (by linarith)

/-- The occupation `1/(e^{λ + μx} - 1)` decreases in `x` where `λ + μx > 0`, for `μ ≥ 0`. -/
private theorem appA_occ_anti {lam μ x y : ℝ} (hμ : 0 ≤ μ) (hx : 0 < lam + μ * x) (hxy : x ≤ y) :
    1 / (Real.exp (lam + μ * y) - 1) ≤ 1 / (Real.exp (lam + μ * x) - 1) := by
  have h1 : 1 < Real.exp (lam + μ * x) := Real.one_lt_exp_iff.2 hx
  have h2 : Real.exp (lam + μ * x) ≤ Real.exp (lam + μ * y) :=
    Real.exp_le_exp.2 (by nlinarith)
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- `⟨n_0⟩ = 1/(e^λ - 1)`. -/
private theorem appA_bose_zero (lam μ : ℝ) : boseOccupation lam μ 0 = 1 / (Real.exp lam - 1) := by
  simp only [boseOccupation, Nat.cast_zero, mul_zero, add_zero]

/-- `⟨n_{k+1}⟩ = 1/(e^{λ + μ(k + 1)} - 1)`. -/
private theorem appA_bose_succ (lam μ : ℝ) (k : ℕ) :
    boseOccupation lam μ (k + 1) = 1 / (Real.exp (lam + μ * ((k : ℝ) + 1)) - 1) := by
  rw [boseOccupation]
  push_cast
  rfl

/-- The occupations are positive for `λ > 0` and `μ ≥ 0`. -/
private theorem appA_bose_pos {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) (k : ℕ) :
    0 < boseOccupation lam μ k :=
  appA_occ_pos (by positivity)

/-- At a solution of the constraints, `⟨n_0⟩ ≤ N`. -/
private theorem appA_sol_f0_le {N E lam μ : ℝ} (hs : BoseConstraints N E lam μ) :
    1 / (Real.exp lam - 1) ≤ N := by
  obtain ⟨hlam, hμ, hN, -⟩ := hs
  rw [← appA_bose_zero lam μ]
  exact le_hasSum hN 0 fun j _ => (appA_bose_pos hlam hμ.le j).le

/-- `Li_s(e^{-λ}) > 0` for `s ≥ 0` and `λ > 0`. -/
private theorem appA_polylog_exp_neg_pos {s lam : ℝ} (hs : 0 ≤ s) (hlam : 0 < lam) :
    0 < polylog s (Real.exp (-lam)) :=
  lt_of_lt_of_le (Real.exp_pos _)
    (appA_le_polylog hs (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)))

/-- The integrand of Eq. (A11) is integrable on `(0, ∞)`: its integral is positive. -/
private theorem appA_integrableOn_occ {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    IntegrableOn (fun x : ℝ => 1 / (Real.exp (lam + μ * x) - 1)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [equationA11 hlam hμ]
  have := appA_polylog_exp_neg_pos (s := 1) zero_le_one hlam
  positivity

/-- The integrand of Eq. (A12) is integrable on `(0, ∞)`: its integral is positive. -/
private theorem appA_integrableOn_id_occ {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    IntegrableOn (fun x : ℝ => x / (Real.exp (lam + μ * x) - 1)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [equationA12 hlam hμ]
  have := appA_polylog_exp_neg_pos (s := 2) zero_le_two hlam
  positivity

/-- The integrand of Eq. (A14) is integrable on `(0, ∞)`: its integral is positive. -/
private theorem appA_integrableOn_sq_occ {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    IntegrableOn (fun x : ℝ => x ^ 2 / (Real.exp (lam + μ * x) - 1)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [equationA14 hlam hμ]
  have := appA_polylog_exp_neg_pos (s := 3) (by norm_num) hlam
  positivity

/-- The count constraint against the integral of Eq. (A11): `∑_{k ≥ 1} ⟨n_k⟩ ≤ Li_1(e^{-λ})/μ ≤
∑_{k ≥ 0} ⟨n_k⟩ = N`. -/
private theorem appA_sol_count {N E lam μ : ℝ} (hs : BoseConstraints N E lam μ) :
    N - 1 / (Real.exp lam - 1) ≤ polylog 1 (Real.exp (-lam)) / μ ∧
      polylog 1 (Real.exp (-lam)) / μ ≤ N := by
  obtain ⟨hlam, hμ, hN, -⟩ := hs
  have hA := equationA11 hlam hμ
  have hint := appA_integrableOn_occ hlam hμ
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < lam + μ * x := fun x hx => by positivity
  constructor
  · have hN1 : HasSum (fun k : ℕ => boseOccupation lam μ (k + 1)) (N - 1 / (Real.exp lam - 1)) := by
      have := (hasSum_nat_add_iff' 1).2 hN
      rwa [Finset.sum_range_one, appA_bose_zero] at this
    rw [← hA]
    refine appA_le_integral_Ioi_of_hasSum hint hN1 fun k x hx => ?_
    rw [appA_bose_succ]
    exact appA_occ_anti hμ.le (hpos x (lt_of_le_of_lt (Nat.cast_nonneg k) hx.1).le) hx.2
  · rw [← hA]
    exact appA_integral_Ioi_le_of_hasSum hint hN fun k x hx =>
      appA_occ_anti hμ.le (hpos k (Nat.cast_nonneg k)) hx.1.le

/-- `λ/(e^λ - 1) ≤ 1` for `λ > 0`. -/
private theorem appA_lam_div_le_one {lam : ℝ} (hlam : 0 < lam) :
    lam * (1 / (Real.exp lam - 1)) ≤ 1 := by
  have : lam + 1 < Real.exp lam := Real.add_one_lt_exp hlam.ne'
  rw [mul_one_div, div_le_one (by linarith)]
  linarith

/-- The mean constraint against the integral of Eq. (A12): `|μE - Li_2(e^{-λ})/μ| ≤ 1`. The
function `(λ + μx)/(e^{λ + μx} - 1)` decreases, and its sum and integral are
`λN + μE` and `λ Li_1(e^{-λ})/μ + Li_2(e^{-λ})/μ`. -/
private theorem appA_sol_mean {N E lam μ : ℝ} (hs : BoseConstraints N E lam μ) :
    polylog 2 (Real.exp (-lam)) / μ - 1 ≤ μ * E ∧
      μ * E ≤ polylog 2 (Real.exp (-lam)) / μ + 1 := by
  obtain ⟨hcount1, hcount2⟩ := appA_sol_count hs
  obtain ⟨hlam, hμ, hN, hE⟩ := hs
  set L1 := polylog 1 (Real.exp (-lam))
  set L2 := polylog 2 (Real.exp (-lam))
  set f0 := 1 / (Real.exp lam - 1) with hf0def
  have hf0 : lam * f0 ≤ 1 := appA_lam_div_le_one hlam
  set g : ℝ → ℝ := fun x => lam * (1 / (Real.exp (lam + μ * x) - 1)) +
    μ * (x / (Real.exp (lam + μ * x) - 1)) with hg
  have hi1 := (appA_integrableOn_occ hlam hμ).const_mul lam
  have hi2 := (appA_integrableOn_id_occ hlam hμ).const_mul μ
  have hint : IntegrableOn g (Ioi 0) := hi1.add hi2
  have hIg : ∫ x in Ioi 0, g x = lam * (L1 / μ) + μ * (L2 / μ ^ 2) := by
    rw [hg, integral_add hi1 hi2, integral_const_mul, integral_const_mul, equationA11 hlam hμ,
      equationA12 hlam hμ]
  have hgh : ∀ x, g x = (lam + μ * x) / (Real.exp (lam + μ * x) - 1) := fun x => by
    simp only [hg]; ring
  have hanti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → g y ≤ g x := fun x y hx hxy => by
    rw [hgh, hgh]
    exact appA_div_exp_sub_one_anti (by positivity) (by nlinarith)
  have hsum : HasSum (fun k : ℕ => g k) (lam * N + μ * E) := by
    have := (hN.mul_left lam).add (hE.mul_left μ)
    convert this using 1
    funext k
    simp only [hg, boseOccupation]
    ring
  have hsum1 : HasSum (fun k : ℕ => g ((k : ℝ) + 1)) (lam * N + μ * E - lam * f0) := by
    have := (hasSum_nat_add_iff' 1).2 hsum
    rw [Finset.sum_range_one] at this
    convert this using 2
    · push_cast; rfl
    · simp only [hg, hf0def, Nat.cast_zero, mul_zero, add_zero, zero_div]
  have h1 : lam * (L1 / μ) + μ * (L2 / μ ^ 2) ≤ lam * N + μ * E := by
    rw [← hIg]
    exact appA_integral_Ioi_le_of_hasSum hint hsum fun k x hx =>
      hanti _ _ (Nat.cast_nonneg k) hx.1.le
  have h2 : lam * N + μ * E - lam * f0 ≤ lam * (L1 / μ) + μ * (L2 / μ ^ 2) := by
    rw [← hIg]
    exact appA_le_integral_Ioi_of_hasSum hint hsum1 fun k x hx =>
      hanti _ _ (lt_of_le_of_lt (Nat.cast_nonneg k) hx.1).le hx.2
  have hμL : μ * (L2 / μ ^ 2) = L2 / μ := by field_simp
  rw [hμL] at h1 h2
  constructor
  · nlinarith
  · nlinarith

/-- The second moment against the integral of Eq. (A14): `∑_k k² ⟨n_k⟩` converges, and
`2 Li_3(e^{-λ})/μ³ - 2E - N ≤ ∑_k k² ⟨n_k⟩ ≤ 2 Li_3(e^{-λ})/μ³ + 2E`. -/
private theorem appA_sol_second {N E lam μ : ℝ} (hs : BoseConstraints N E lam μ) :
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * boseOccupation lam μ k) ∧
      2 * polylog 3 (Real.exp (-lam)) / μ ^ 3 - 2 * E - N ≤
        ∑' k : ℕ, (k : ℝ) ^ 2 * boseOccupation lam μ k ∧
      ∑' k : ℕ, (k : ℝ) ^ 2 * boseOccupation lam μ k ≤
        2 * polylog 3 (Real.exp (-lam)) / μ ^ 3 + 2 * E := by
  obtain ⟨hlam, hμ, hN, hE⟩ := hs
  -- summability: `k² ⟨n_k⟩ ≤ k² e^{-μk}/(e^λ - 1)`
  have hsum : Summable fun k : ℕ => (k : ℝ) ^ 2 * boseOccupation lam μ k := by
    have hr : ‖Real.exp (-μ)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.2 (by linarith)
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (by positivity) (appA_bose_pos hlam hμ.le k).le) (fun k => ?_)
      ((summable_pow_mul_geometric_of_norm_lt_one 2 hr).mul_left (1 / (Real.exp lam - 1)))
    have hb : boseOccupation lam μ k ≤ 1 / (Real.exp lam - 1) * Real.exp (-μ) ^ k := by
      rw [← Real.exp_mul_natCast, boseOccupation]
      have h1 : 0 < Real.exp lam - 1 := by linarith [Real.add_one_lt_exp hlam.ne']
      have h2 : 1 ≤ Real.exp (μ * k) := Real.one_le_exp (by positivity)
      have h3 : Real.exp (lam + μ * k) = Real.exp lam * Real.exp (μ * k) := Real.exp_add _ _
      have h4 : Real.exp (-μ * k) * Real.exp (μ * k) = 1 := by
        rw [← Real.exp_add]; simp
      have h5 : Real.exp (-μ * k) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h6 : Real.exp (-μ * k) * (Real.exp lam * Real.exp (μ * k) - 1) =
          Real.exp lam - Real.exp (-μ * k) := by
        linear_combination (Real.exp lam) * h4
      have h7 : 0 < Real.exp lam * Real.exp (μ * k) - 1 := by nlinarith
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by rw [h3]; exact h7) h1, h3, h6]
      linarith
    calc (k : ℝ) ^ 2 * boseOccupation lam μ k
        ≤ (k : ℝ) ^ 2 * (1 / (Real.exp lam - 1) * Real.exp (-μ) ^ k) := by gcongr
      _ = 1 / (Real.exp lam - 1) * ((k : ℝ) ^ 2 * Real.exp (-μ) ^ k) := by ring
  set M := ∑' k : ℕ, (k : ℝ) ^ 2 * boseOccupation lam μ k
  have hM : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * boseOccupation lam μ k) M := hsum.hasSum
  have hint2 := appA_integrableOn_sq_occ hlam hμ
  have hA3 := equationA14 hlam hμ
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < lam + μ * x := fun x hx => by positivity
  -- `∫ x² f ≤ ∑_k (k + 1)² ⟨n_k⟩ = M + 2E + N`
  have hup : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * boseOccupation lam μ k +
      2 * ((k : ℝ) * boseOccupation lam μ k) + boseOccupation lam μ k) (M + 2 * E + N) :=
    (hM.add (hE.mul_left 2)).add hN
  have h1 : 2 * polylog 3 (Real.exp (-lam)) / μ ^ 3 ≤ M + 2 * E + N := by
    rw [← hA3]
    refine appA_integral_Ioi_le_of_hasSum hint2 hup fun k x hx => ?_
    have hx0 : 0 ≤ x := (lt_of_le_of_lt (Nat.cast_nonneg k) hx.1).le
    have hfx : 1 / (Real.exp (lam + μ * x) - 1) ≤ boseOccupation lam μ k :=
      appA_occ_anti hμ.le (hpos k (Nat.cast_nonneg k)) hx.1.le
    have hfx0 := appA_occ_pos (hpos x hx0)
    have hxk : x ≤ (k : ℝ) + 1 := hx.2
    have hsq : x ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hx0 hxk 2
    have hprod := mul_le_mul hsq hfx hfx0.le (by positivity)
    rw [show x ^ 2 / (Real.exp (lam + μ * x) - 1) = x ^ 2 * (1 / (Real.exp (lam + μ * x) - 1))
      by ring]
    nlinarith
  -- `∑_k ((k + 1)² - 2(k + 1)) ⟨n_{k+1}⟩ = M - 2E ≤ ∫ x² f`
  have hlow : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * boseOccupation lam μ (k + 1) -
      2 * (((k + 1 : ℕ) : ℝ) * boseOccupation lam μ (k + 1))) (M - 2 * E) := by
    have h1 := (hasSum_nat_add_iff' 1).2 hM
    have h2 := (hasSum_nat_add_iff' 1).2 hE
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, sub_zero] at h1 h2
    exact h1.sub (h2.mul_left 2)
  have h2 : M - 2 * E ≤ 2 * polylog 3 (Real.exp (-lam)) / μ ^ 3 := by
    rw [← hA3]
    refine appA_le_integral_Ioi_of_hasSum hint2 hlow fun k x hx => ?_
    have hx0 : 0 ≤ x := (lt_of_le_of_lt (Nat.cast_nonneg k) hx.1).le
    rw [appA_bose_succ]
    have hfx : 1 / (Real.exp (lam + μ * ((k : ℝ) + 1)) - 1) ≤
        1 / (Real.exp (lam + μ * x) - 1) := appA_occ_anti hμ.le (hpos x hx0) hx.2
    have hf1 := appA_occ_pos (hpos ((k : ℝ) + 1) (by positivity))
    have hkx : (k : ℝ) < x := hx.1
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [show x ^ 2 / (Real.exp (lam + μ * x) - 1) = x ^ 2 * (1 / (Real.exp (lam + μ * x) - 1))
      by ring]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 hfx),
      mul_nonneg (show 0 ≤ x ^ 2 - (k : ℝ) ^ 2 + 1 by nlinarith) hf1.le]
  exact ⟨hsum, by linarith, by linarith⟩

/-- `1 + 1/(e^λ - 1) = (1 - e^{-λ})⁻¹`. -/
private theorem appA_one_add_f0 {lam : ℝ} (hlam : 0 < lam) :
    1 + 1 / (Real.exp lam - 1) = (1 - Real.exp (-lam))⁻¹ := by
  have h1 := appA_exp_pos_sub_one hlam
  have h0 : Real.exp lam ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.exp_neg, show 1 - (Real.exp lam)⁻¹ = (Real.exp lam - 1) / Real.exp lam by
    field_simp, inv_div]
  field_simp
  ring

/-- `Li_1(e^{-λ}) = ln(1 + ⟨n_0⟩)`, `⟨n_0⟩ = 1/(e^λ - 1)`. -/
private theorem appA_L1_eq {lam : ℝ} (hlam : 0 < lam) :
    polylog 1 (Real.exp (-lam)) = Real.log (1 + 1 / (Real.exp lam - 1)) := by
  have hz : |Real.exp (-lam)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (by linarith)
  rw [polylog_one hz, appA_one_add_f0 hlam, Real.log_inv]

/-- `e^{-λ} (1 + ⟨n_0⟩) = ⟨n_0⟩`. -/
private theorem appA_exp_neg_mul {lam : ℝ} (hlam : 0 < lam) :
    Real.exp (-lam) * (1 + 1 / (Real.exp lam - 1)) = 1 / (Real.exp lam - 1) := by
  have h1 := appA_exp_pos_sub_one hlam
  have h0 : Real.exp lam ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.exp_neg]
  field_simp
  ring

/-- `ζ(2) = π²/6 < 2`. -/
private theorem appA_pi_sq_div_six_lt : Real.pi ^ 2 / 6 < 2 := by
  have := Real.pi_lt_d2
  have := Real.pi_pos
  nlinarith

/-- At a solution with `E ≥ 4`, `N > 3` and `E ≤ (N - 3)(N - 1)/2`: `μ < 1`, `⟨n_0⟩ ≥ 1`,
`1/4 ≤ μ²E`, and `Li_2(e^{-λ}) - μ ≤ μ²E ≤ Li_2(e^{-λ}) + μ`. -/
private theorem appA_sol_bounds {N E lam μ : ℝ} (hs : BoseConstraints N E lam μ) (hE4 : 4 ≤ E)
    (hN3 : 3 < N) (hEN : E ≤ (N - 3) * (N - 1) / 2) :
    μ < 1 ∧ 1 ≤ 1 / (Real.exp lam - 1) ∧ 1 / 4 ≤ μ ^ 2 * E ∧
      polylog 2 (Real.exp (-lam)) - μ ≤ μ ^ 2 * E ∧
      μ ^ 2 * E ≤ polylog 2 (Real.exp (-lam)) + μ := by
  obtain ⟨hc1, hc2⟩ := appA_sol_count hs
  obtain ⟨hm1, hm2⟩ := appA_sol_mean hs
  have hf0N := appA_sol_f0_le hs
  obtain ⟨hlam, hμ, -, -⟩ := hs
  have hL1 := appA_L1_eq hlam
  have ha := appA_exp_neg_mul hlam
  set f0 := 1 / (Real.exp lam - 1) with hf0
  set L1 := polylog 1 (Real.exp (-lam))
  set L2 := polylog 2 (Real.exp (-lam))
  set a := Real.exp (-lam) with hadef
  have hf0pos : 0 < f0 := one_div_pos.2 (appA_exp_pos_sub_one hlam)
  have hz0 : 0 < a := Real.exp_pos _
  have hz1 : a < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hL2le : L2 ≤ Real.pi ^ 2 / 6 := by
    rw [← appA_polylog_two_one]; exact appA_polylog_le_one (by norm_num) hz0.le hz1.le
  have hL2ge : a ≤ L2 := appA_le_polylog zero_le_two hz0.le hz1
  have hpi := appA_pi_sq_div_six_lt
  have hL1f0 : L1 ≤ f0 := by
    rw [hL1]; linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + f0)]
  have hE0 : 0 < E := by linarith
  have hup : μ ^ 2 * E ≤ L2 + μ := by
    have e : μ * (L2 / μ + 1) = L2 + μ := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hm2 hμ.le]
  have hlow : L2 - μ ≤ μ ^ 2 * E := by
    have e : μ * (L2 / μ - 1) = L2 - μ := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hm1 hμ.le]
  have hμ1 : μ < 1 := by
    by_contra h
    replace h := not_lt.1 h
    have h1 : L2 / μ ≤ L2 := div_le_self (by linarith) h
    nlinarith
  have hf01 : 1 ≤ f0 := by
    by_contra h
    replace h := not_le.1 h
    -- `e^{-λ} ≥ ⟨n_0⟩/2`, `Li_1 ≤ ⟨n_0⟩`
    have ha2 : f0 ≤ 2 * a := by nlinarith
    have h1 : μ * (N - f0) ≤ f0 := by
      have := mul_le_mul_of_nonneg_left hc1 hμ.le
      have e : μ * (L1 / μ) = L1 := by field_simp
      linarith
    have h2 : μ * (N - 1) < 1 := by nlinarith
    have h3 : (N - 3) / 2 < μ * E := by
      have e : μ * (L2 / μ - 1) = L2 - μ := by field_simp
      have := mul_le_mul_of_nonneg_left hm1 hμ.le
      nlinarith
    nlinarith [mul_pos hE0 (show 0 < 1 - μ * (N - 1) by linarith)]
  have hL2half : 1 / 2 ≤ L2 := by nlinarith
  refine ⟨hμ1, hf01, ?_, hlow, hup⟩
  rcases le_or_gt μ (1 / 4) with h | h
  · linarith
  · nlinarith

end Solution

/-! ## Eqs. (A9)-(A10): the multipliers -/

section Existence

open Set

/-- `(1/(e^s - 1) - 1/(e^t - 1))(s - t) < 0` for `s ≠ t` positive: the occupation decreases
strictly. -/
private theorem appA_occ_sub_mul_sub_neg {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    (1 / (Real.exp s - 1) - 1 / (Real.exp t - 1)) * (s - t) < 0 := by
  rcases hst.lt_or_gt with h | h
  · have h1 : 1 / (Real.exp t - 1) < 1 / (Real.exp s - 1) :=
      one_div_lt_one_div_of_lt (appA_exp_pos_sub_one hs) (by linarith [Real.exp_lt_exp.2 h])
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · have h1 : 1 / (Real.exp s - 1) < 1 / (Real.exp t - 1) :=
      one_div_lt_one_div_of_lt (appA_exp_pos_sub_one ht) (by linarith [Real.exp_lt_exp.2 h])
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- `(1/(e^s - 1) - 1/(e^t - 1))(s - t) ≤ 0` for `s, t > 0`. -/
private theorem appA_occ_sub_mul_sub_nonpos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (1 / (Real.exp s - 1) - 1 / (Real.exp t - 1)) * (s - t) ≤ 0 := by
  rcases eq_or_ne s t with h | h
  · subst h; simp
  · exact (appA_occ_sub_mul_sub_neg hs ht h).le

/-- Uniqueness of the multipliers: for two solutions `(λ, μ)` and `(λ', μ')` of the constraints,
`∑_k (⟨n_k⟩ - ⟨n_k⟩')((λ + μk) - (λ' + μ'k)) = (λ - λ')(N - N) + (μ - μ')(E - E) = 0`, a sum of
nonpositive terms, which vanish only where `λ + μk = λ' + μ'k`; at `k = 0` and `k = 1`, `λ = λ'`
and `μ = μ'`. -/
private theorem appA_constraints_unique {N E lam μ lam' μ' : ℝ} (h : BoseConstraints N E lam μ)
    (h' : BoseConstraints N E lam' μ') : lam = lam' ∧ μ = μ' := by
  obtain ⟨hl, hm, hN, hE⟩ := h
  obtain ⟨hl', hm', hN', hE'⟩ := h'
  set d : ℕ → ℝ := fun k => (boseOccupation lam μ k - boseOccupation lam' μ' k) *
    ((lam + μ * k) - (lam' + μ' * k)) with hd
  have hsum : HasSum d 0 := by
    have := ((hN.sub hN').mul_left (lam - lam')).add ((hE.sub hE').mul_left (μ - μ'))
    simp only [sub_self, mul_zero, add_zero] at this
    convert this using 1
    funext k
    simp only [hd]
    ring
  have hle : ∀ k : ℕ, d k ≤ 0 := fun k =>
    appA_occ_sub_mul_sub_nonpos (by positivity) (by positivity)
  have hzero : ∀ k : ℕ, d k = 0 := by
    have h0 : HasSum (fun k => -d k) 0 := by simpa using hsum.neg
    have := (hasSum_zero_iff_of_nonneg (fun k => neg_nonneg.2 (hle k))).1 h0
    intro k
    have := congr_fun this k
    simpa using this
  have key : ∀ k : ℕ, lam + μ * k = lam' + μ' * k := by
    intro k
    by_contra hne
    exact (appA_occ_sub_mul_sub_neg (by positivity) (by positivity) hne).ne (hzero k)
  have h0 := key 0
  have h1 := key 1
  simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one] at h0 h1
  exact ⟨h0, by linarith⟩

/-- The sums `∑_k k^j ⟨n_k⟩` as functions of `(λ, μ)`. -/
private noncomputable def appA_S (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ j * boseOccupation p.1 p.2 k

/-- `⟨n_k⟩ ≤ e^{-μk}/(e^λ - 1)`, since `e^{λ + μk} - 1 ≥ e^{μk}(e^λ - 1)`. -/
private theorem appA_bose_le_geom {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) (k : ℕ) :
    boseOccupation lam μ k ≤ 1 / (Real.exp lam - 1) * Real.exp (-μ) ^ k := by
  rw [← Real.exp_mul_natCast, boseOccupation]
  have h1 : 0 < Real.exp lam - 1 := appA_exp_pos_sub_one hlam
  have h3 : Real.exp (lam + μ * k) = Real.exp lam * Real.exp (μ * k) := Real.exp_add _ _
  have h4 : Real.exp (-μ * k) * Real.exp (μ * k) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : 1 ≤ Real.exp (μ * k) := Real.one_le_exp (by positivity)
  have h5 : Real.exp (-μ * k) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h6 : Real.exp (-μ * k) * (Real.exp lam * Real.exp (μ * k) - 1) =
      Real.exp lam - Real.exp (-μ * k) := by
    linear_combination (Real.exp lam) * h4
  have h7 : 0 < Real.exp lam * Real.exp (μ * k) - 1 := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by rw [h3]; exact h7) h1, h3, h6]
  linarith

/-- `e^{-λ - μk} ≤ ⟨n_k⟩`. -/
private theorem appA_le_bose {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) (k : ℕ) :
    Real.exp (-lam) * Real.exp (-μ) ^ k ≤ boseOccupation lam μ k := by
  rw [← Real.exp_mul_natCast, ← Real.exp_add, boseOccupation]
  have h1 : 0 < Real.exp (lam + μ * k) - 1 := appA_exp_pos_sub_one (by positivity)
  rw [le_div_iff₀ h1, show -lam + -μ * k = -(lam + μ * k) by ring, Real.exp_neg]
  have h2 : 0 < Real.exp (lam + μ * k) := Real.exp_pos _
  rw [inv_mul_eq_div, div_le_one h2]
  linarith

/-- The series `∑_k k^j ⟨n_k⟩` converges for `λ, μ > 0`. -/
private theorem appA_summable_S (j : ℕ) {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    Summable fun k : ℕ => (k : ℝ) ^ j * boseOccupation lam μ k := by
  have hr : ‖Real.exp (-μ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (by linarith)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (by positivity) (appA_bose_pos hlam hμ.le k).le) (fun k => ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one j hr).mul_left (1 / (Real.exp lam - 1)))
  calc (k : ℝ) ^ j * boseOccupation lam μ k
      ≤ (k : ℝ) ^ j * (1 / (Real.exp lam - 1) * Real.exp (-μ) ^ k) := by
        gcongr; exact appA_bose_le_geom hlam hμ.le k
    _ = 1 / (Real.exp lam - 1) * ((k : ℝ) ^ j * Real.exp (-μ) ^ k) := by ring

/-- `∑_k k^j ⟨n_k⟩` is continuous in `(λ, μ)` on the open quadrant: near `(λ₀, μ₀)` the series
converges uniformly on `λ > λ₀/2`, `μ > μ₀/2`. -/
private theorem appA_continuousAt_S (j : ℕ) {p : ℝ × ℝ} (hp1 : 0 < p.1) (hp2 : 0 < p.2) :
    ContinuousAt (appA_S j) p := by
  set a := p.1 / 2
  set b := p.2 / 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  set U : Set (ℝ × ℝ) := {q | a < q.1 ∧ b < q.2} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have hpU : p ∈ U := ⟨by simp only [a]; linarith, by simp only [b]; linarith⟩
  have hr : ‖Real.exp (-b)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hcont : ContinuousOn (appA_S j) U := by
    refine continuousOn_tsum (u := fun k : ℕ => 1 / (Real.exp a - 1) *
      ((k : ℝ) ^ j * Real.exp (-b) ^ k)) (fun k => ?_)
      ((summable_pow_mul_geometric_of_norm_lt_one j hr).mul_left _) (fun k q hq => ?_)
    · have hc : ContinuousOn (fun q : ℝ × ℝ => (k : ℝ) ^ j *
          (1 / (Real.exp (q.1 + q.2 * k) - 1))) U := by
        refine continuousOn_const.mul (continuousOn_const.div ?_ fun q hq => ?_)
        · exact ((Real.continuous_exp.comp (by fun_prop :
            Continuous fun q : ℝ × ℝ => q.1 + q.2 * k)).sub continuous_const).continuousOn
        · have h1 := lt_trans ha hq.1
          have h2 := lt_trans hb hq.2
          have : 0 < q.1 + q.2 * k := by positivity
          exact (appA_exp_pos_sub_one this).ne'
      exact hc
    · have hq1 : 0 < q.1 := lt_trans ha hq.1
      have hq2 : 0 < q.2 := lt_trans hb hq.2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (appA_bose_pos hq1 hq2.le k).le)]
      have h1 := appA_bose_le_geom hq1 hq2.le k
      have h2 : 1 / (Real.exp q.1 - 1) ≤ 1 / (Real.exp a - 1) :=
        one_div_le_one_div_of_le (appA_exp_pos_sub_one ha)
          (by linarith [Real.exp_le_exp.2 hq.1.le])
      have h3 : Real.exp (-q.2) ^ k ≤ Real.exp (-b) ^ k :=
        pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith [hq.2])) k
      have h2' : 0 ≤ 1 / (Real.exp a - 1) := (one_div_pos.2 (appA_exp_pos_sub_one ha)).le
      have hkj : (0 : ℝ) ≤ (k : ℝ) ^ j := by positivity
      calc (k : ℝ) ^ j * boseOccupation q.1 q.2 k
          ≤ (k : ℝ) ^ j * (1 / (Real.exp q.1 - 1) * Real.exp (-q.2) ^ k) :=
            mul_le_mul_of_nonneg_left h1 hkj
        _ ≤ (k : ℝ) ^ j * (1 / (Real.exp a - 1) * Real.exp (-b) ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (by positivity) h2') hkj
        _ = 1 / (Real.exp a - 1) * ((k : ℝ) ^ j * Real.exp (-b) ^ k) := by ring
  exact hcont.continuousAt (hUo.mem_nhds hpU)

/-- `appA_S 0` is the count `∑_k ⟨n_k⟩`. -/
private theorem appA_S_zero_eq (lam μ : ℝ) :
    appA_S 0 (lam, μ) = ∑' k : ℕ, boseOccupation lam μ k := by
  simp [appA_S]

/-- `appA_S 1` is the mean `∑_k k ⟨n_k⟩`. -/
private theorem appA_S_one_eq (lam μ : ℝ) :
    appA_S 1 (lam, μ) = ∑' k : ℕ, (k : ℝ) * boseOccupation lam μ k := by
  simp [appA_S]

/-- The count `∑_k ⟨n_k⟩` decreases in `λ`. -/
private theorem appA_S_zero_anti {μ a b : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hab : a ≤ b) :
    appA_S 0 (b, μ) ≤ appA_S 0 (a, μ) := by
  rw [appA_S_zero_eq, appA_S_zero_eq]
  have hb : 0 < b := lt_of_lt_of_le ha hab
  refine Summable.tsum_le_tsum (fun k => ?_) (by simpa using appA_summable_S 0 hb hμ)
    (by simpa using appA_summable_S 0 ha hμ)
  exact one_div_le_one_div_of_le (appA_exp_pos_sub_one (by positivity : 0 < a + μ * k))
    (by linarith [Real.exp_le_exp.2 (by linarith : a + μ * k ≤ b + μ * k)])

/-- The count `∑_k ⟨n_k⟩` decreases strictly in `λ`. -/
private theorem appA_S_zero_strictAnti {μ a b : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hab : a < b) :
    appA_S 0 (b, μ) < appA_S 0 (a, μ) := by
  rw [appA_S_zero_eq, appA_S_zero_eq]
  have hb : 0 < b := lt_trans ha hab
  have hle : ∀ k : ℕ, boseOccupation b μ k ≤ boseOccupation a μ k := fun k =>
    one_div_le_one_div_of_le (appA_exp_pos_sub_one (by positivity : 0 < a + μ * k))
      (by linarith [Real.exp_le_exp.2 (by linarith : a + μ * k ≤ b + μ * k)])
  have hlt : boseOccupation b μ 0 < boseOccupation a μ 0 := by
    rw [appA_bose_zero, appA_bose_zero]
    exact one_div_lt_one_div_of_lt (appA_exp_pos_sub_one ha)
      (by linarith [Real.exp_lt_exp.2 hab])
  exact hasSum_lt hle hlt (by simpa using (appA_summable_S 0 hb hμ).hasSum)
    (by simpa using (appA_summable_S 0 ha hμ).hasSum)

/-- `∑_k ⟨n_k⟩ ≤ (1 - e^{-μ})⁻¹/(e^λ - 1)`. -/
private theorem appA_S_zero_le {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    appA_S 0 (lam, μ) ≤ 1 / (Real.exp lam - 1) * (1 - Real.exp (-μ))⁻¹ := by
  have hr0 : 0 ≤ Real.exp (-μ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  rw [appA_S_zero_eq, ← tsum_geometric_of_lt_one hr0 hr1, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun k => appA_bose_le_geom hlam hμ.le k)
    (by simpa using appA_summable_S 0 hlam hμ)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left _)

/-- `∑_k k ⟨n_k⟩ ≤ (e^{-μ}/(1 - e^{-μ})²)/(e^λ - 1)`. -/
private theorem appA_S_one_le {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    appA_S 1 (lam, μ) ≤
      1 / (Real.exp lam - 1) * (Real.exp (-μ) / (1 - Real.exp (-μ)) ^ 2) := by
  have hr : ‖Real.exp (-μ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (by linarith)
  rw [appA_S_one_eq, ← tsum_coe_mul_geometric_of_norm_lt_one hr, ← tsum_mul_left]
  have hs2 : Summable fun k : ℕ => 1 / (Real.exp lam - 1) * ((k : ℝ) * Real.exp (-μ) ^ k) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (1 / (Real.exp lam - 1))
    simp only [pow_one] at this
    exact this
  refine Summable.tsum_le_tsum (fun k => ?_) (by simpa using appA_summable_S 1 hlam hμ) hs2
  calc (k : ℝ) * boseOccupation lam μ k
      ≤ (k : ℝ) * (1 / (Real.exp lam - 1) * Real.exp (-μ) ^ k) :=
        mul_le_mul_of_nonneg_left (appA_bose_le_geom hlam hμ.le k) (Nat.cast_nonneg k)
    _ = 1 / (Real.exp lam - 1) * ((k : ℝ) * Real.exp (-μ) ^ k) := by ring

/-- `e^{-λ} e^{-μ}/(1 - e^{-μ})² ≤ ∑_k k ⟨n_k⟩`. -/
private theorem appA_le_S_one {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    Real.exp (-lam) * (Real.exp (-μ) / (1 - Real.exp (-μ)) ^ 2) ≤ appA_S 1 (lam, μ) := by
  have hr : ‖Real.exp (-μ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (by linarith)
  rw [appA_S_one_eq, ← tsum_coe_mul_geometric_of_norm_lt_one hr, ← tsum_mul_left]
  have hs2 : Summable fun k : ℕ => Real.exp (-lam) * ((k : ℝ) * Real.exp (-μ) ^ k) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (Real.exp (-lam))
    simp only [pow_one] at this
    exact this
  refine Summable.tsum_le_tsum (fun k => ?_) hs2 (by simpa using appA_summable_S 1 hlam hμ)
  calc Real.exp (-lam) * ((k : ℝ) * Real.exp (-μ) ^ k)
      = (k : ℝ) * (Real.exp (-lam) * Real.exp (-μ) ^ k) := by ring
    _ ≤ (k : ℝ) * boseOccupation lam μ k :=
        mul_le_mul_of_nonneg_left (appA_le_bose hlam hμ.le k) (Nat.cast_nonneg k)

/-- Existence of the multipliers. For each `μ > 0` the count constraint has a solution
`λ = Λ(μ) > 0` (intermediate values; the count decreases strictly in `λ`), and `Λ` is continuous.
The mean `g(μ) = ∑_k k ⟨n_k⟩` at `(Λ(μ), μ)` is continuous, with
`N/(N + 1) t ≤ g(μ) ≤ N t(1 + t)` at `t = 1/(e^μ - 1)`; it takes the value `E`. -/
private theorem appA_constraints_exists {N E : ℝ} (hN : 0 < N) (hE : 0 < E) :
    ∃ lam μ : ℝ, BoseConstraints N E lam μ := by
  have hΛ : ∀ μ : ℝ, 0 < μ → ∃ lam : ℝ, 0 < lam ∧ appA_S 0 (lam, μ) = N := by
    intro μ hμ
    have hr0 : 0 < Real.exp (-μ) := Real.exp_pos _
    have hr1 : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hq : 0 < 1 - Real.exp (-μ) := by linarith
    have hN1 : 0 < 1 / N := by positivity
    have hN2 : 0 < 1 / (N * (1 - Real.exp (-μ))) := by positivity
    set l1 := Real.log (1 + 1 / N) with hl1def
    set l2 := Real.log (1 + 1 / (N * (1 - Real.exp (-μ)))) with hl2def
    have he1 : Real.exp l1 = 1 + 1 / N := Real.exp_log (by positivity)
    have he2 : Real.exp l2 = 1 + 1 / (N * (1 - Real.exp (-μ))) := Real.exp_log (by positivity)
    have hl1 : 0 < l1 := Real.log_pos (by linarith)
    have hl2 : 0 < l2 := Real.log_pos (by linarith)
    have hS1 : N ≤ appA_S 0 (l1, μ) := by
      have h := (show Summable fun k => boseOccupation l1 μ k by
        simpa using appA_summable_S 0 hl1 hμ).le_tsum 0
        (fun j _ => (appA_bose_pos hl1 hμ.le j).le)
      rw [appA_S_zero_eq]
      calc N = 1 / (Real.exp l1 - 1) := by rw [he1]; field_simp; ring
        _ = boseOccupation l1 μ 0 := (appA_bose_zero l1 μ).symm
        _ ≤ _ := h
    have hS2 : appA_S 0 (l2, μ) ≤ N := by
      refine (appA_S_zero_le hl2 hμ).trans (le_of_eq ?_)
      rw [he2]
      field_simp
      ring
    have hcont : ContinuousOn (fun lam => appA_S 0 (lam, μ)) (uIcc l1 l2) := by
      intro x hx
      have hx0 : 0 < x := by rcases Set.mem_uIcc.1 hx with h | h <;> linarith [h.1]
      have hf : ContinuousAt (fun lam : ℝ => (lam, μ)) x :=
        (continuous_id.prodMk continuous_const).continuousAt
      have hg : ContinuousAt (appA_S 0) ((fun lam : ℝ => (lam, μ)) x) :=
        appA_continuousAt_S 0 (p := (x, μ)) hx0 hμ
      exact (ContinuousAt.comp (g := appA_S 0) (f := fun lam : ℝ => (lam, μ)) hg
        hf).continuousWithinAt
    obtain ⟨lam, hlam, hval⟩ :=
      intermediate_value_uIcc hcont (Set.mem_uIcc.2 (Or.inr ⟨hS2, hS1⟩))
    exact ⟨lam, by rcases Set.mem_uIcc.1 hlam with h | h <;> linarith [h.1], hval⟩
  choose! Λ hΛpos hΛeq using hΛ
  -- `Λ` is continuous
  have hΛcont : ∀ μ0 : ℝ, 0 < μ0 → ContinuousAt Λ μ0 := by
    intro μ0 hμ0
    have hc : ∀ x : ℝ, 0 < x → ContinuousAt (fun μ => appA_S 0 (x, μ)) μ0 := by
      intro x hx
      have hf : ContinuousAt (fun μ : ℝ => (x, μ)) μ0 :=
        (continuous_const.prodMk continuous_id).continuousAt
      have hg : ContinuousAt (appA_S 0) ((fun μ : ℝ => (x, μ)) μ0) :=
        appA_continuousAt_S 0 (p := (x, μ0)) hx hμ0
      exact ContinuousAt.comp (g := appA_S 0) (f := fun μ : ℝ => (x, μ)) hg hf
    have hΛ0 := hΛpos μ0 hμ0
    rw [ContinuousAt, tendsto_order]
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · set a' := max a (Λ μ0 / 2)
      have ha'pos : 0 < a' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have ha'lt : a' < Λ μ0 := max_lt ha (by linarith)
      have h1 : N < appA_S 0 (a', μ0) := by
        rw [← hΛeq μ0 hμ0]; exact appA_S_zero_strictAnti hμ0 ha'pos ha'lt
      filter_upwards [(hc a' ha'pos).eventually (lt_mem_nhds h1), lt_mem_nhds hμ0] with μ h2 hμ
      by_contra hcon
      replace hcon := not_lt.1 hcon
      have hle : Λ μ ≤ a' := hcon.trans (le_max_left a (Λ μ0 / 2))
      have := appA_S_zero_anti hμ (hΛpos μ hμ) hle
      rw [hΛeq μ hμ] at this
      linarith
    · have hb0 : 0 < b := lt_trans hΛ0 hb
      have h1 : appA_S 0 (b, μ0) < N := by
        rw [← hΛeq μ0 hμ0]; exact appA_S_zero_strictAnti hμ0 hΛ0 hb
      filter_upwards [(hc b hb0).eventually (gt_mem_nhds h1), lt_mem_nhds hμ0] with μ h2 hμ
      by_contra hcon
      replace hcon := not_lt.1 hcon
      have := appA_S_zero_anti hμ hb0 hcon
      rw [hΛeq μ hμ] at this
      linarith
  -- the mean along `λ = Λ(μ)`
  set g : ℝ → ℝ := fun μ => appA_S 1 (Λ μ, μ) with hg
  have hgcont : ∀ μ0 : ℝ, 0 < μ0 → ContinuousAt g μ0 := by
    intro μ0 hμ0
    have hf : ContinuousAt (fun μ : ℝ => (Λ μ, μ)) μ0 := (hΛcont μ0 hμ0).prodMk continuousAt_id
    have hg' : ContinuousAt (appA_S 1) ((fun μ : ℝ => (Λ μ, μ)) μ0) :=
      appA_continuousAt_S 1 (p := (Λ μ0, μ0)) (hΛpos μ0 hμ0) hμ0
    exact ContinuousAt.comp (g := appA_S 1) (f := fun μ : ℝ => (Λ μ, μ)) hg' hf
  have hbounds : ∀ t : ℝ, 0 < t → N / (N + 1) * t ≤ g (Real.log (1 + 1 / t)) ∧
      g (Real.log (1 + 1 / t)) ≤ N * (t * (1 + t)) := by
    intro t ht
    have ht1 : 0 < 1 / t := one_div_pos.2 ht
    set μ := Real.log (1 + 1 / t) with hμdef
    have hμ : 0 < μ := Real.log_pos (by linarith)
    have hq : Real.exp (-μ) = t / (1 + t) := by
      rw [Real.exp_neg, hμdef, Real.exp_log (by positivity)]
      field_simp
      ring
    have hlam := hΛpos μ hμ
    have hS0 := hΛeq μ hμ
    have hf0 : 1 / (Real.exp (Λ μ) - 1) ≤ N := by
      rw [← hS0, appA_S_zero_eq, ← appA_bose_zero (Λ μ) μ]
      exact (show Summable fun k => boseOccupation (Λ μ) μ k by
        simpa using appA_summable_S 0 hlam hμ).le_tsum 0
        (fun j _ => (appA_bose_pos hlam hμ.le j).le)
    have he2 := appA_S_zero_le hlam hμ
    have he3 := appA_S_one_le hlam hμ
    have he4 := appA_le_S_one hlam hμ
    rw [hS0] at he2
    rw [hq] at he2 he3 he4
    have e1 : (1 - t / (1 + t))⁻¹ = 1 + t := by field_simp; ring
    have e2 : t / (1 + t) / (1 - t / (1 + t)) ^ 2 = t * (1 + t) := by field_simp; ring
    rw [e1] at he2
    rw [e2] at he3 he4
    have hX : 1 < Real.exp (Λ μ) := Real.one_lt_exp_iff.2 hlam
    have hX1 : 0 < Real.exp (Λ μ) - 1 := by linarith
    have hXinv : Real.exp (-Λ μ) * Real.exp (Λ μ) = 1 := by rw [← Real.exp_add]; simp
    have hXpos : 0 < Real.exp (-Λ μ) := Real.exp_pos _
    constructor
    · -- `N e^λ ≤ (N + 1)(1 + t)`
      have hNX : N * (Real.exp (Λ μ) - 1) ≤ 1 + t := by
        have := mul_le_mul_of_nonneg_left he2 hX1.le
        rwa [← mul_assoc, mul_one_div_cancel hX1.ne', one_mul, mul_comm] at this
      have key : N * t ≤ Real.exp (-Λ μ) * (t * (1 + t)) * (N + 1) := by
        have h1 : N * Real.exp (Λ μ) ≤ (N + 1) * (1 + t) := by nlinarith
        have h2 : N * t * (Real.exp (-Λ μ) * Real.exp (Λ μ)) ≤
            Real.exp (-Λ μ) * ((N + 1) * (1 + t)) * t := by
          rw [hXinv]
          nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hXpos.le ht.le)]
        rw [hXinv, mul_one] at h2
        linarith
      calc N / (N + 1) * t = N * t / (N + 1) := by ring
        _ ≤ Real.exp (-Λ μ) * (t * (1 + t)) * (N + 1) / (N + 1) := by gcongr
        _ = Real.exp (-Λ μ) * (t * (1 + t)) := by field_simp
        _ ≤ g μ := he4
    · calc g μ ≤ 1 / (Real.exp (Λ μ) - 1) * (t * (1 + t)) := he3
        _ ≤ N * (t * (1 + t)) := by gcongr
  -- the endpoints
  set ta := (N + 1) * E / N with hta
  set tb := E / (2 * N + E) with htb
  have hta0 : 0 < ta := by positivity
  have htb0 : 0 < tb := by positivity
  set μa := Real.log (1 + 1 / ta)
  set μb := Real.log (1 + 1 / tb)
  have hμa : 0 < μa := Real.log_pos (by have := one_div_pos.2 hta0; linarith)
  have hμb : 0 < μb := Real.log_pos (by have := one_div_pos.2 htb0; linarith)
  have hga : E ≤ g μa := by
    have := (hbounds ta hta0).1
    have e : N / (N + 1) * ta = E := by rw [hta]; field_simp
    linarith
  have hgb : g μb ≤ E := by
    have := (hbounds tb htb0).2
    have htb1 : tb ≤ 1 := by rw [htb, div_le_one (by positivity)]; linarith
    have h2 : N * (2 * tb) ≤ E := by
      have e : N * (2 * tb) = 2 * N * E / (2 * N + E) := by rw [htb]; field_simp
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hcont : ContinuousOn g (uIcc μa μb) := fun x hx =>
    (hgcont x (by rcases Set.mem_uIcc.1 hx with h | h <;> linarith [h.1])).continuousWithinAt
  obtain ⟨μ, hμmem, hgμ⟩ :=
    intermediate_value_uIcc hcont (Set.mem_uIcc.2 (Or.inr ⟨hgb, hga⟩))
  have hμ : 0 < μ := by rcases Set.mem_uIcc.1 hμmem with h | h <;> linarith [h.1]
  have hlam := hΛpos μ hμ
  refine ⟨Λ μ, μ, hlam, hμ, ?_, ?_⟩
  · have hs : Summable fun k => boseOccupation (Λ μ) μ k := by
      simpa using appA_summable_S 0 hlam hμ
    have := hΛeq μ hμ
    rw [appA_S_zero_eq] at this
    rw [← this]
    exact hs.hasSum
  · have hs : Summable fun k : ℕ => (k : ℝ) * boseOccupation (Λ μ) μ k := by
      simpa using appA_summable_S 1 hlam hμ
    have : appA_S 1 (Λ μ, μ) = E := hgμ
    rw [appA_S_one_eq] at this
    rw [← this]
    exact hs.hasSum

end Existence


/-- **Eqs. (A9)-(A10)** (`peixoto2017:eqA9`). For every `N, E > 0`, the constraints
`∑_{k ≥ 0} 1/(e^{λ + μk} - 1) = N` and `∑_{k ≥ 0} k/(e^{λ + μk} - 1) = E` have exactly one
solution `(λ, μ)` with `λ, μ > 0`. The map `(λ, μ) ↦ (∑_k ⟨n_k⟩, ∑_k k ⟨n_k⟩)` is minus the
gradient of the log partition function `ln Z = -∑_k ln(1 - e^{-λ - μk})` of Eqs. (A6)-(A7), which
is strictly convex on the open quadrant `λ, μ > 0` where `Z` is finite; the range of the map is the
whole quadrant `N, E > 0`.

Proof: uniqueness is the strict monotonicity of the gradient of a strictly convex function: for two
solutions, `∑_k (⟨n_k⟩ - ⟨n_k⟩')((λ + μk) - (λ' + μ'k)) = (λ - λ')(N - N) + (μ - μ')(E - E) = 0`,
a sum of nonpositive terms that vanish only where `λ + μk = λ' + μ'k`.
Existence: for each `μ > 0` the count constraint has one solution `λ = Λ(μ)`, since the count
decreases strictly in `λ`; `Λ` is continuous, and the mean at `(Λ(μ), μ)` lies between `Nt/(N + 1)`
and `Nt(1 + t)`, `t = 1/(e^μ - 1)`, so that it takes the value `E`. -/
theorem appA_constraints_existsUnique {N E : ℝ} (hN : 0 < N) (hE : 0 < E) :
    ∃! p : ℝ × ℝ, BoseConstraints N E p.1 p.2 := by
  obtain ⟨lam, μ, h⟩ := appA_constraints_exists hN hE
  refine ⟨(lam, μ), h, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := appA_constraints_unique hp h
  exact Prod.ext h1 h2

/-! ## The limit of many nodes -/

section Limits

/-- The thermodynamic limit, eventually: the constraints hold, `E ≥ 4`, `N ≥ 1`, `N > 3`,
`cN/2 ≤ E ≤ (c + 1)N` and `E ≤ (N - 3)(N - 1)/2`. -/
private theorem appA_eventually {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    ∀ᶠ i in l, BoseConstraints (N i) (E i) (lam i) (μ i) ∧ 4 ≤ E i ∧ 1 ≤ N i ∧ 3 < N i ∧
      c / 2 * N i ≤ E i ∧ E i ≤ (c + 1) * N i ∧ E i ≤ (N i - 3) * (N i - 1) / 2 := by
  have hc := h.pos
  have h1 : ∀ᶠ i in l, E i / N i < c + 1 :=
    h.tendsto_mean.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ i in l, c / 2 < E i / N i :=
    h.tendsto_mean.eventually (lt_mem_nhds (by linarith))
  have h3 : ∀ᶠ i in l, max (2 * c + 10) (8 / c) ≤ N i :=
    h.tendsto_nodes.eventually (eventually_ge_atTop _)
  filter_upwards [h.solves, h1, h2, h3] with i hs hi1 hi2 hi3
  have hNa : 2 * c + 10 ≤ N i := le_trans (le_max_left _ _) hi3
  have hNb : 8 / c ≤ N i := le_trans (le_max_right _ _) hi3
  have hN : 0 < N i := by linarith
  rw [div_lt_iff₀ hN] at hi1
  rw [lt_div_iff₀ hN] at hi2
  have h8 : 8 ≤ c * N i := by rwa [div_le_iff₀ hc, mul_comm] at hNb
  refine ⟨hs, by nlinarith, by linarith, by linarith, by linarith, by linarith, by nlinarith⟩

/-- Condensation, with an explicit rate: eventually
`0 ≤ 1 - ⟨n_0⟩/N`, `Li_1(e^{-λ})/(μN) ≤ 2 sqrt(c + 1) ln(1 + N)/sqrt N` and the same bound for
`1 - ⟨n_0⟩/N`. -/
private theorem appA_eventually_count {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    ∀ᶠ i in l, 1 / (Real.exp (lam i) - 1) / N i ≤ 1 ∧
      polylog 1 (Real.exp (-lam i)) / μ i / N i ≤
        2 * Real.sqrt (c + 1) * (Real.log (1 + N i) / Real.sqrt (N i)) ∧
      1 - 1 / (Real.exp (lam i) - 1) / N i ≤
        2 * Real.sqrt (c + 1) * (Real.log (1 + N i) / Real.sqrt (N i)) := by
  filter_upwards [appA_eventually h] with i hi
  obtain ⟨hs, hE4, hN1, hN3, -, hEc, hEN⟩ := hi
  obtain ⟨-, -, hq, -, -⟩ := appA_sol_bounds hs hE4 hN3 hEN
  obtain ⟨hc1, -⟩ := appA_sol_count hs
  have hf0N := appA_sol_f0_le hs
  obtain ⟨hlam, hμ, -, -⟩ := hs
  have hL1 := appA_L1_eq hlam
  set f0 := 1 / (Real.exp (lam i) - 1)
  set L1 := polylog 1 (Real.exp (-lam i))
  have hf0pos : 0 < f0 := one_div_pos.2 (appA_exp_pos_sub_one hlam)
  have hN : 0 < N i := by linarith
  have hL1N : L1 ≤ Real.log (1 + N i) := by
    rw [hL1]; exact Real.log_le_log (by linarith) (by linarith)
  have hL10 : 0 ≤ L1 := by rw [hL1]; exact Real.log_nonneg (by linarith)
  have hlog0 : 0 ≤ Real.log (1 + N i) := Real.log_nonneg (by linarith)
  have hsE := Real.sq_sqrt (show 0 ≤ E i by linarith)
  have hsN := Real.sq_sqrt hN.le
  have hsEpos : 0 < Real.sqrt (E i) := Real.sqrt_pos.2 (by linarith)
  have hsNpos : 0 < Real.sqrt (N i) := Real.sqrt_pos.2 hN
  -- `1 ≤ 2 μ sqrt E`
  have hμE : 1 ≤ 2 * μ i * Real.sqrt (E i) := by
    by_contra hcon
    replace hcon := not_le.1 hcon
    have : (μ i * Real.sqrt (E i)) ^ 2 < 1 / 4 := by
      have h0 : 0 ≤ μ i * Real.sqrt (E i) := by positivity
      nlinarith
    rw [mul_pow, hsE] at this
    linarith
  -- `sqrt E ≤ sqrt (c + 1) sqrt N`
  have hEle : Real.sqrt (E i) ≤ Real.sqrt (c + 1) * Real.sqrt (N i) := by
    rw [← Real.sqrt_mul (by linarith [h.pos])]
    exact Real.sqrt_le_sqrt hEc
  -- `Li_1/μ ≤ 2 sqrt(c + 1) ln(1 + N) sqrt N`
  have hkey : L1 / μ i ≤ 2 * Real.sqrt (c + 1) * Real.log (1 + N i) * Real.sqrt (N i) := by
    rw [div_le_iff₀ hμ]
    calc L1 ≤ Real.log (1 + N i) * (2 * μ i * Real.sqrt (E i)) := by nlinarith
      _ ≤ Real.log (1 + N i) * (2 * μ i * (Real.sqrt (c + 1) * Real.sqrt (N i))) := by gcongr
      _ = _ := by ring
  have hdiv : 2 * Real.sqrt (c + 1) * Real.log (1 + N i) * Real.sqrt (N i) / N i =
      2 * Real.sqrt (c + 1) * (Real.log (1 + N i) / Real.sqrt (N i)) := by
    field_simp
    rw [hsN]
    ring
  refine ⟨by rw [div_le_one hN]; exact hf0N, ?_, ?_⟩
  · rw [← hdiv]; gcongr
  · rw [← hdiv, one_sub_div hN.ne']
    gcongr
    linarith

variable {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}

/-- In the thermodynamic limit, `E → ∞`. -/
private theorem appA_tendsto_E (h : BoseLimit l N E lam μ c) : Tendsto E l atTop := by
  refine tendsto_atTop_mono' l ?_ (h.tendsto_nodes.const_mul_atTop (by linarith [h.pos] :
    (0 : ℝ) < c / 2))
  filter_upwards [appA_eventually h] with i hi
  exact hi.2.2.2.2.1

/-- Condensation: `⟨n_0⟩/N → 1`, from the rate of `appA_eventually_count`. -/
private theorem appA_tendsto_f0_div (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => 1 / (Real.exp (lam i) - 1) / N i) l (𝓝 1) := by
  have hB : Tendsto (fun i => 2 * Real.sqrt (c + 1) * (Real.log (1 + N i) / Real.sqrt (N i))) l
      (𝓝 0) := by
    simpa using (appA_tendsto_log_div_sqrt.comp h.tendsto_nodes).const_mul (2 * Real.sqrt (c + 1))
  have h1 : Tendsto (fun i => 1 - 1 / (Real.exp (lam i) - 1) / N i) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hB
    · filter_upwards [appA_eventually_count h] with i hi
      linarith [hi.1]
    · filter_upwards [appA_eventually_count h] with i hi
      exact hi.2.2
  simpa using h1.const_sub 1

/-- `λN → 1`, from `N(1 - e^{-λ}) ≤ λN ≤ N(e^λ - 1)`, with `N(e^λ - 1) = N/⟨n_0⟩` and
`N(1 - e^{-λ}) = N/(⟨n_0⟩ + 1)`. -/
private theorem appA_tendsto_lam_mul (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => lam i * N i) l (𝓝 1) := by
  have hf := appA_tendsto_f0_div h
  have hNinv : Tendsto (fun i => (N i)⁻¹) l (𝓝 0) := h.tendsto_nodes.inv_tendsto_atTop
  have hup : Tendsto (fun i => (1 / (Real.exp (lam i) - 1) / N i)⁻¹) l (𝓝 1) := by
    simpa using hf.inv₀ one_ne_zero
  have hlow : Tendsto (fun i => (1 / (Real.exp (lam i) - 1) / N i + (N i)⁻¹)⁻¹) l (𝓝 1) := by
    simpa using (hf.add hNinv).inv₀ (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [appA_eventually h] with i hi
    obtain ⟨⟨hlam, -, -, -⟩, -, hN1, -⟩ := hi
    have h1 := appA_exp_pos_sub_one hlam
    have hN : 0 < N i := by linarith
    have e : (1 / (Real.exp (lam i) - 1) / N i + (N i)⁻¹)⁻¹ = (1 - Real.exp (-lam i)) * N i := by
      have he := appA_one_add_f0 hlam
      rw [show 1 / (Real.exp (lam i) - 1) / N i + (N i)⁻¹ = (1 + 1 / (Real.exp (lam i) - 1)) / N i
        by field_simp; ring, he, div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
    rw [e]
    have := Real.one_sub_le_exp_neg (lam i)
    nlinarith
  · filter_upwards [appA_eventually h] with i hi
    obtain ⟨⟨hlam, -, -, -⟩, -, hN1, -⟩ := hi
    have h1 := appA_exp_pos_sub_one hlam
    have hN : 0 < N i := by linarith
    have e : (1 / (Real.exp (lam i) - 1) / N i)⁻¹ = (Real.exp (lam i) - 1) * N i := by
      field_simp
    rw [e]
    have := Real.add_one_le_exp (lam i)
    nlinarith

/-- `λ → 0`. -/
private theorem appA_tendsto_lam (h : BoseLimit l N E lam μ c) : Tendsto lam l (𝓝 0) := by
  have := (appA_tendsto_lam_mul h).mul h.tendsto_nodes.inv_tendsto_atTop
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [appA_eventually h] with i hi
  have hN : N i ≠ 0 := by linarith [hi.2.2.1]
  simp only [Pi.inv_apply]
  field_simp

/-- Eventually `0 < μ ≤ sqrt 3/sqrt E` and `1 ≤ 2μ sqrt E`. -/
private theorem appA_eventually_mu (h : BoseLimit l N E lam μ c) :
    ∀ᶠ i in l, 0 < μ i ∧ μ i ≤ Real.sqrt 3 / Real.sqrt (E i) ∧ 1 ≤ 2 * μ i * Real.sqrt (E i) := by
  filter_upwards [appA_eventually h] with i hi
  obtain ⟨hs, hE4, hN1, hN3, -, -, hEN⟩ := hi
  obtain ⟨hμ1, -, hq, -, hup⟩ := appA_sol_bounds hs hE4 hN3 hEN
  have hlam := hs.1
  have hμ := hs.2.1
  have hz0 : 0 < Real.exp (-lam i) := Real.exp_pos _
  have hz1 : Real.exp (-lam i) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hL2le : polylog 2 (Real.exp (-lam i)) ≤ Real.pi ^ 2 / 6 := by
    rw [← appA_polylog_two_one]; exact appA_polylog_le_one (by norm_num) hz0.le hz1.le
  have hpi := appA_pi_sq_div_six_lt
  have hsE := Real.sq_sqrt (show 0 ≤ E i by linarith)
  have hsEpos : 0 < Real.sqrt (E i) := Real.sqrt_pos.2 (by linarith)
  have h0 : 0 ≤ μ i * Real.sqrt (E i) := by positivity
  refine ⟨hμ, ?_, ?_⟩
  · rw [le_div_iff₀ hsEpos]
    have h3 : (μ i * Real.sqrt (E i)) ^ 2 ≤ 3 := by rw [mul_pow, hsE]; linarith
    calc μ i * Real.sqrt (E i) = Real.sqrt ((μ i * Real.sqrt (E i)) ^ 2) :=
          (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt h3
  · by_contra hcon
    replace hcon := not_le.1 hcon
    have : (μ i * Real.sqrt (E i)) ^ 2 < 1 / 4 := by nlinarith
    rw [mul_pow, hsE] at this
    linarith

/-- `μ → 0`. -/
private theorem appA_tendsto_mu (h : BoseLimit l N E lam μ c) : Tendsto μ l (𝓝 0) := by
  have hE := appA_tendsto_E h
  have h0 : Tendsto (fun i => Real.sqrt 3 / Real.sqrt (E i)) l (𝓝 0) :=
    (tendsto_const_nhds (x := Real.sqrt 3)).div_atTop (Real.tendsto_sqrt_atTop.comp hE)
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [appA_eventually_mu h] with i hi
    exact hi.1.le
  · filter_upwards [appA_eventually_mu h] with i hi
    exact hi.2.1

/-- `Li_2(e^{-λ}) - μ ≤ μ²E ≤ ζ(2) + μ` and `ζ(2) - Li_2(e^{-λ}) ≤ C sqrt λ`, eventually. -/
private theorem appA_eventually_mu_sq (h : BoseLimit l N E lam μ c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in l, |μ i ^ 2 * E i - Real.pi ^ 2 / 6| ≤ μ i + C * Real.sqrt (lam i) := by
  obtain ⟨C, hC, hCb⟩ := appA_polylog_one_sub_le
  refine ⟨C, hC, ?_⟩
  filter_upwards [appA_eventually h] with i hi
  obtain ⟨hs, hE4, hN1, hN3, -, -, hEN⟩ := hi
  obtain ⟨-, -, -, hlow, hup⟩ := appA_sol_bounds hs hE4 hN3 hEN
  have hlam := hs.1
  have hz0 : 0 < Real.exp (-lam i) := Real.exp_pos _
  have hz1 : Real.exp (-lam i) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hL2le : polylog 2 (Real.exp (-lam i)) ≤ Real.pi ^ 2 / 6 := by
    rw [← appA_polylog_two_one]; exact appA_polylog_le_one (by norm_num) hz0.le hz1.le
  have hb := hCb 2 le_rfl (lam i) hlam
  rw [appA_polylog_two_one] at hb
  have hs0 : 0 ≤ C * Real.sqrt (lam i) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- `μ²E → ζ(2)`. -/
private theorem appA_tendsto_mu_sq_mul (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => μ i ^ 2 * E i) l (𝓝 (Real.pi ^ 2 / 6)) := by
  obtain ⟨C, hC, hev⟩ := appA_eventually_mu_sq h
  have hb : Tendsto (fun i => μ i + C * Real.sqrt (lam i)) l (𝓝 0) := by
    have := (appA_tendsto_mu h).add
      (((Real.continuous_sqrt.tendsto 0).comp (appA_tendsto_lam h)).const_mul C)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) hev hb

/-- `μ sqrt E → sqrt ζ(2)`. -/
private theorem appA_tendsto_mu_sqrt (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => μ i * Real.sqrt (E i)) l (𝓝 (Real.sqrt (Real.pi ^ 2 / 6))) := by
  have := (Real.continuous_sqrt.tendsto _).comp (appA_tendsto_mu_sq_mul h)
  refine this.congr' ?_
  filter_upwards [appA_eventually_mu h] with i hi
  simp only [Function.comp_apply]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hi.1.le]

/-- `λE → c`. -/
private theorem appA_tendsto_lam_mul_E (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => lam i * E i) l (𝓝 c) := by
  have := (appA_tendsto_lam_mul h).mul h.tendsto_mean
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [appA_eventually h] with i hi
  have hN : N i ≠ 0 := by linarith [hi.2.2.1]
  field_simp

/-- The second-order estimate: `|μ - sqrt(ζ(2)/E)| E` is eventually bounded. -/
private theorem appA_eventually_mu_sub (h : BoseLimit l N E lam μ c) :
    ∃ B : ℝ, ∀ᶠ i in l, |μ i - Real.sqrt (Real.pi ^ 2 / 6 / E i)| * E i ≤ B := by
  obtain ⟨C, hC, hev⟩ := appA_eventually_mu_sq h
  have hc := h.pos
  refine ⟨1 + 2 * C * Real.sqrt (c + 1), ?_⟩
  have hlE : ∀ᶠ i in l, lam i * E i < c + 1 :=
    (appA_tendsto_lam_mul_E h).eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev, hlE, appA_eventually_mu h, appA_eventually h] with i h1 h2 h3 h4
  obtain ⟨hμ, -, hμE⟩ := h3
  have hE : 0 < E i := by linarith [h4.2.1]
  have hlam := h4.1.1
  set ν := Real.sqrt (Real.pi ^ 2 / 6 / E i) with hν
  have hν0 : 0 ≤ ν := Real.sqrt_nonneg _
  have hν2 : ν ^ 2 * E i = Real.pi ^ 2 / 6 := by
    rw [hν, Real.sq_sqrt (by positivity)]; field_simp
  have hfac : (μ i - ν) * E i * (μ i + ν) = μ i ^ 2 * E i - Real.pi ^ 2 / 6 := by
    rw [← hν2]; ring
  have habs : |μ i - ν| * E i * μ i ≤ μ i + C * Real.sqrt (lam i) := by
    calc |μ i - ν| * E i * μ i ≤ |μ i - ν| * E i * (μ i + ν) := by
          have : 0 ≤ |μ i - ν| * E i := by positivity
          nlinarith
      _ = |μ i ^ 2 * E i - Real.pi ^ 2 / 6| := by
          rw [← hfac, abs_mul, abs_mul, abs_of_pos hE, abs_of_nonneg (by positivity : 0 ≤ μ i + ν)]
      _ ≤ _ := h1
  have hsl : Real.sqrt (lam i) * Real.sqrt (E i) ≤ Real.sqrt (c + 1) := by
    rw [← Real.sqrt_mul hlam.le]; exact Real.sqrt_le_sqrt h2.le
  have hCs : C * Real.sqrt (lam i) ≤ μ i * (2 * C * Real.sqrt (c + 1)) := by
    have h0 : 0 ≤ C * Real.sqrt (lam i) := by positivity
    calc C * Real.sqrt (lam i) ≤ C * Real.sqrt (lam i) * (2 * μ i * Real.sqrt (E i)) := by
          nlinarith
      _ = 2 * C * μ i * (Real.sqrt (lam i) * Real.sqrt (E i)) := by ring
      _ ≤ 2 * C * μ i * Real.sqrt (c + 1) := by gcongr
      _ = μ i * (2 * C * Real.sqrt (c + 1)) := by ring
  have : |μ i - ν| * E i * μ i ≤ (1 + 2 * C * Real.sqrt (c + 1)) * μ i := by nlinarith
  exact le_of_mul_le_mul_right this hμ

/-- `λ sqrt E → 0`, since `λ sqrt E = sqrt λ sqrt(λE)` and `λE → c`. -/
private theorem appA_tendsto_lam_mul_sqrt (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => lam i * Real.sqrt (E i)) l (𝓝 0) := by
  have h1 := (Real.continuous_sqrt.tendsto 0).comp (appA_tendsto_lam h)
  have h2 := (Real.continuous_sqrt.tendsto c).comp (appA_tendsto_lam_mul_E h)
  have := h1.mul h2
  rw [Real.sqrt_zero, zero_mul] at this
  refine this.congr' ?_
  filter_upwards [appA_eventually h] with i hi
  have hlam := hi.1.1
  simp only [Function.comp_apply]
  rw [Real.sqrt_mul hlam.le, ← mul_assoc, Real.mul_self_sqrt hlam.le]

end Limits

/-- `k sqrt(ζ(2)/E) = (k/sqrt E) sqrt ζ(2)`, for every `k` and `E`. -/
private theorem appA_mul_sqrt_eq (k E : ℝ) :
    k * Real.sqrt (Real.pi ^ 2 / 6 / E) = k / Real.sqrt E * Real.sqrt (Real.pi ^ 2 / 6) := by
  rw [Real.sqrt_div (by positivity)]
  ring

/-- The bound `2 sqrt(c + 1) ln(1 + N)/sqrt N` of `appA_eventually_count` tends to `0`. -/
private theorem appA_tendsto_count_bound {ι : Type*} {l : Filter ι} {N : ι → ℝ} (c : ℝ)
    (hN : Tendsto N l atTop) :
    Tendsto (fun i => 2 * Real.sqrt (c + 1) * (Real.log (1 + N i) / Real.sqrt (N i))) l (𝓝 0) := by
  simpa using (appA_tendsto_log_div_sqrt.comp hN).const_mul (2 * Real.sqrt (c + 1))


/-- **Appendix A** (`peixoto2017:appA:solve`). The paper's `μ ≈ sqrt(ζ(2)/E)`, read as the limit
`μ sqrt E → sqrt ζ(2)`, `ζ(2) = π²/6`, in the thermodynamic limit at a fixed mean degree. The paper
derives it from the integral of Eq. (A12) with `λ → 0`; it holds for the exact constraints of
Eqs. (A9)-(A10), since the term `k = 0` does not enter `∑_k k ⟨n_k⟩` and `λ` is small against `μ`
(`λ ~ 1/N`, `appA_lam_mul_tendsto`, while `μ ~ sqrt(ζ(2)/(cN))`).

Proof: the mean against the integral of Eq. (A12) gives `|μ²E - Li_2(e^{-λ})| ≤ μ`, and
`0 ≤ ζ(2) - Li_2(e^{-λ}) ≤ C sqrt λ`; with `λ, μ → 0`, `μ²E → ζ(2)`. Departure from the paper:
`λ → 0` comes from the term `k = 0` of the count constraint, not from the solution of Eq. (A11),
which is not the `λ` of the constraints (`appA_integral_route_false`). -/
theorem appA_mu_sqrt_tendsto {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => μ i * Real.sqrt (E i)) l (𝓝 (Real.sqrt (Real.pi ^ 2 / 6))) := by
  exact appA_tendsto_mu_sqrt h

/-- **Appendix A** (`peixoto2017:appA:solve`): condensation at degree `0`. The paper replaces the
sum of Eq. (A9) by the integral of Eq. (A11), which drops the term `k = 0`,
`⟨n_0⟩ = 1/(e^λ - 1)`. In the thermodynamic limit that term carries almost all of the nodes:
`⟨n_0⟩/N → 1`. The paper's `λ → 0` holds, at the rate of `appA_lam_mul_tendsto`.

Proof: `N - ⟨n_0⟩ = ∑_{k ≥ 1} ⟨n_k⟩ ≤ Li_1(e^{-λ})/μ = ln(1 + ⟨n_0⟩)/μ ≤ ln(1 + N)/μ`, the sum
against the integral of Eq. (A11); and eventually `1/μ ≤ 2 sqrt E`, since `μ²E ≥ 1/2 - μ` (from
Eq. (A12)) once `⟨n_0⟩ ≥ 1`, while `⟨n_0⟩ < 1` would force `E > (N - 3)(N - 1)/2`. So
`N - ⟨n_0⟩ = O(sqrt N ln N)`. -/
theorem appA_condensation {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => boseOccupation (lam i) (μ i) 0 / N i) l (𝓝 1) := by
  simpa only [appA_bose_zero] using appA_tendsto_f0_div h

/-- **Appendix A** (`peixoto2017:appA:solve`). The multiplier `λ` of the exact constraints of
Eqs. (A9)-(A10) satisfies `λ N → 1` in the thermodynamic limit: `λ → 0` as the paper says, with
`λ ~ 1/N`, since the nodes of degree `0` number `⟨n_0⟩ = 1/(e^λ - 1) ~ N`
(`appA_condensation`).

Proof: `N/(⟨n_0⟩ + 1) = N(1 - e^{-λ}) ≤ λN ≤ N(e^λ - 1) = N/⟨n_0⟩`. -/
theorem appA_lam_mul_tendsto {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => lam i * N i) l (𝓝 1) := by
  exact appA_tendsto_lam_mul h

/-- **Appendix A** (`peixoto2017:appA:solve`) and **Eq. (A11)** (`peixoto2017:eq:lambda`): the
integral route gives the wrong `λ`. Eq. (A11) holds exactly when `e^{-λ} = 1 - e^{-Nμ}`
(`appA_solve`), that is `λ = -ln(1 - e^{-Nμ}) ≈ e^{-Nμ}`, exponentially small in `sqrt N`. The
`λ` of the exact constraints of Eqs. (A9)-(A10) is larger than that value by a factor that tends to
infinity in the thermodynamic limit (it is `~ 1/N`, `appA_lam_mul_tendsto`).

Proof: `-ln(1 - e^{-x}) ≤ 1/(e^x - 1)` at `x = Nμ ≥ sqrt N/(2 sqrt(c + 1))`, and `λ ≥ 1/(2N)`, so
that the ratio is at least `λ(e^{Nμ} - 1) ≥ sqrt N/(96 (c + 1)^{3/2}) - 1`. -/
theorem appA_integral_route_false {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => lam i / -Real.log (1 - Real.exp (-(N i * μ i)))) l atTop := by
  have hc := h.pos
  set K := Real.sqrt (c + 1) with hKdef
  have hK : 0 < K := Real.sqrt_pos.2 (by linarith)
  have hg : Tendsto (fun i => Real.sqrt (N i) / (96 * K ^ 3) + -1) l atTop :=
    tendsto_atTop_add_const_right _ (-1)
      ((Real.tendsto_sqrt_atTop.comp h.tendsto_nodes).atTop_div_const (by positivity))
  refine tendsto_atTop_mono' l ?_ hg
  have hlN : ∀ᶠ i in l, 1 / 2 < lam i * N i ∧ lam i * N i < 2 := by
    have := appA_tendsto_lam_mul h
    exact (this.eventually (lt_mem_nhds (by norm_num))).and
      (this.eventually (gt_mem_nhds (by norm_num)))
  filter_upwards [appA_eventually h, appA_eventually_mu h, hlN] with i hi hm hl
  obtain ⟨⟨hlam, hμ, -, -⟩, hE4, hN1, hN3, -, hEc, -⟩ := hi
  obtain ⟨-, -, hμE⟩ := hm
  have hN : 0 < N i := by linarith
  set x := N i * μ i with hxdef
  have hx : 0 < x := by positivity
  have hx1 := appA_exp_pos_sub_one hx
  have hD : -Real.log (1 - Real.exp (-x)) = Real.log (1 + 1 / (Real.exp x - 1)) := by
    rw [appA_one_add_f0 hx, Real.log_inv]
  have hu : 0 < 1 / (Real.exp x - 1) := one_div_pos.2 hx1
  have hDpos : 0 < Real.log (1 + 1 / (Real.exp x - 1)) := Real.log_pos (by linarith)
  have hDle : Real.log (1 + 1 / (Real.exp x - 1)) ≤ 1 / (Real.exp x - 1) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 1 / (Real.exp x - 1))]
  rw [hD]
  -- `λ/D ≥ λ (e^x - 1)`
  have h1 : lam i * (Real.exp x - 1) ≤ lam i / Real.log (1 + 1 / (Real.exp x - 1)) := by
    rw [le_div_iff₀ hDpos]
    calc lam i * (Real.exp x - 1) * Real.log (1 + 1 / (Real.exp x - 1))
        ≤ lam i * (Real.exp x - 1) * (1 / (Real.exp x - 1)) := by gcongr
      _ = lam i := by field_simp
  -- `x ≥ sqrt N/(2K)`
  have hsN := Real.mul_self_sqrt hN.le
  have hsNpos : 0 < Real.sqrt (N i) := Real.sqrt_pos.2 hN
  have hEle : Real.sqrt (E i) ≤ K * Real.sqrt (N i) := by
    rw [hKdef, ← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt hEc
  have hx2 : Real.sqrt (N i) ≤ 2 * K * x := by
    have : 1 ≤ 2 * μ i * (K * Real.sqrt (N i)) :=
      le_trans hμE (by gcongr)
    calc Real.sqrt (N i) ≤ Real.sqrt (N i) * (2 * μ i * (K * Real.sqrt (N i))) := by
          nlinarith
      _ = 2 * K * x := by rw [hxdef]; nlinarith [hsN]
  have hx3 : x ^ 3 / 6 ≤ Real.exp x := by
    have := Real.pow_div_factorial_le_exp x hx.le 3
    norm_num [Nat.factorial] at this
    linarith
  have hlam1 : lam i ≤ 1 := by nlinarith
  have hcube : Real.sqrt (N i) ^ 3 ≤ (2 * K * x) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hx2 3
  have e1 : lam i * x ^ 3 / 6 - 1 ≤ lam i * (Real.exp x - 1) := by nlinarith
  have e2 : x ^ 3 / (12 * N i) ≤ lam i * x ^ 3 / 6 := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 < x ^ 3 := by positivity
    nlinarith
  have e3 : Real.sqrt (N i) / (96 * K ^ 3) ≤ x ^ 3 / (12 * N i) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : Real.sqrt (N i) ^ 3 = N i * Real.sqrt (N i) := by
      rw [show Real.sqrt (N i) ^ 3 = Real.sqrt (N i) ^ 2 * Real.sqrt (N i) by ring,
        Real.sq_sqrt hN.le]
    have : Real.sqrt (N i) * (12 * N i) = 12 * Real.sqrt (N i) ^ 3 := by rw [h3]; ring
    rw [this]
    nlinarith
  linarith

/-- **Eq. (A11)** (`peixoto2017:eq:lambda`). At the solution of the exact constraints of
Eqs. (A9)-(A10), the integral `Li_1(e^{-λ})/μ` of Eq. (A11), which the paper equates to `N`, is a
vanishing fraction of `N` in the thermodynamic limit: the integral misses the nodes of degree `0`
(`appA_condensation`).

Proof: `Li_1(e^{-λ})/μ = ln(1 + ⟨n_0⟩)/μ ≤ 2 ln(1 + N) sqrt E = O(sqrt N ln N)`, as in
`appA_condensation`. -/
theorem appA_integral_count_false {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => polylog 1 (Real.exp (-lam i)) / μ i / N i) l (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (appA_tendsto_count_bound c h.tendsto_nodes)
  · filter_upwards [appA_eventually h] with i hi
    obtain ⟨⟨hlam, hμ, -, -⟩, -, hN1, -⟩ := hi
    have := appA_polylog_exp_neg_pos (s := 1) zero_le_one hlam
    have hN : 0 < N i := by linarith
    positivity
  · filter_upwards [appA_eventually_count h] with i hi
    exact hi.2.1

/-! ## Eq. (A13): the profile of the degree counts -/

/-- **Eq. (A13)** (`peixoto2017:eq:bose-einstein`). `⟨n_k⟩ ≈ 1/(exp(k sqrt(ζ(2)/E)) - 1)`,
`ζ(2) = π²/6`, read as the ratio of the two sides tending to `1` in the thermodynamic limit,
uniformly in the degrees `1 ≤ k = o(E)`: along every sequence of degrees `k_i ≥ 1` with
`k_i/E_i → 0`, `⟨n_{k_i}⟩ (exp(k_i sqrt(ζ(2)/E_i)) - 1) → 1`. A constant degree `k ≥ 1` is the
case of a constant sequence. The degree `0` is excluded: there the profile is singular, and
`⟨n_0⟩ ~ N` (`appA_condensation`).

Numerically, the range `k = o(E)` cannot be widened (not proved here): at `E = 10N`,
`(μ - sqrt(ζ(2)/E)) E = -0.607, -0.352, -0.284, -0.262` at `N = 10³, 10⁴, 10⁵, 10⁶`, approaching
`-1/4`, so that along `k/E → t > 0` the ratio would tend to `e^{t/4}`; at `k = E` the ratio is
`1.83, 1.42, 1.33, 1.30` at the same `N`, against `e^{1/4} ≈ 1.284`. At `N = 10⁶` the ratio is
`0.9976, 1.0000, 1.0001, 1.0047, 1.0164` at `k = 1, E^{1/4}, E^{1/2}, E^{3/4}, E/ln E`.

Proof: the ratio is `(e^x - 1)/(e^y - 1)`, `x = k sqrt(ζ(2)/E)`, `y = λ + μk`, which lies between
`1` and `(x/y) e^{x - y}`. Here `x/y → 1`, since `μ sqrt E → sqrt ζ(2)` and `λ sqrt E → 0` (from
`λN → 1`, `appA_lam_mul_tendsto`, and `λE → c`), and
`x - y → 0` by the second-order estimate `|μ - sqrt(ζ(2)/E)| E = O(1)`: the sums against the
integrals of Eqs. (A11)-(A12) give `|μ²E - ζ(2)| ≤ μ + C sqrt λ`, and `sqrt(λE) = O(1)`. -/
theorem equationA13 {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) {k : ι → ℕ} (hk : ∀ᶠ i in l, 1 ≤ k i)
    (hkE : Tendsto (fun i => (k i : ℝ) / E i) l (𝓝 0)) :
    Tendsto (fun i => boseOccupation (lam i) (μ i) (k i) *
      (Real.exp (k i * Real.sqrt (Real.pi ^ 2 / 6 / E i)) - 1)) l (𝓝 1) := by
  obtain ⟨B, hB⟩ := appA_eventually_mu_sub h
  set ν : ι → ℝ := fun i => Real.sqrt (Real.pi ^ 2 / 6 / E i) with hν
  set x : ι → ℝ := fun i => (k i : ℝ) * ν i with hx
  set y : ι → ℝ := fun i => lam i + μ i * k i with hy
  have hz : 0 < Real.sqrt (Real.pi ^ 2 / 6) := Real.sqrt_pos.2 (by positivity)
  -- `x - y = k (ν - μ) - λ → 0`
  have hxy : Tendsto (fun i => x i - y i) l (𝓝 0) := by
    have hb : Tendsto (fun i => (k i : ℝ) / E i * B + lam i) l (𝓝 0) := by
      simpa using (hkE.mul_const B).add (appA_tendsto_lam h)
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_ hb
    filter_upwards [hB, appA_eventually h] with i h1 h2
    have hE : 0 < E i := by linarith [h2.2.1]
    have hlam := h2.1.1
    have hk0 : (0 : ℝ) ≤ k i := Nat.cast_nonneg _
    calc |x i - y i| = |(k i : ℝ) * (ν i - μ i) - lam i| := by
          congr 1; simp only [hx, hy]; ring
      _ ≤ |(k i : ℝ) * (ν i - μ i)| + |lam i| := abs_sub _ _
      _ = (k i : ℝ) / E i * (|μ i - ν i| * E i) + lam i := by
          rw [abs_mul, abs_of_nonneg hk0, abs_sub_comm, abs_of_pos hlam]
          field_simp
      _ ≤ (k i : ℝ) / E i * B + lam i := by gcongr
  -- `x/y = sqrt ζ(2)/(μ sqrt E + (λ/k) sqrt E) → 1`
  have hxy' : Tendsto (fun i => x i / y i) l (𝓝 1) := by
    have hs : Tendsto (fun i => lam i / k i * Real.sqrt (E i)) l (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (appA_tendsto_lam_mul_sqrt h)
      · filter_upwards [appA_eventually h] with i h2
        have := h2.1.1
        positivity
      · filter_upwards [appA_eventually h, hk] with i h2 hk1
        have hlam := h2.1.1
        have hk1' : (1 : ℝ) ≤ k i := by exact_mod_cast hk1
        gcongr
        exact div_le_self hlam.le hk1'
    have := (tendsto_const_nhds (x := Real.sqrt (Real.pi ^ 2 / 6))).div
      ((appA_tendsto_mu_sqrt h).add hs) (by rw [add_zero]; exact hz.ne')
    rw [add_zero, div_self hz.ne'] at this
    refine this.congr' ?_
    filter_upwards [appA_eventually h, hk] with i h2 hk1
    have hE : 0 < E i := by linarith [h2.2.1]
    have hk1' : (0 : ℝ) < k i := by exact_mod_cast hk1
    have hsE : 0 < Real.sqrt (E i) := Real.sqrt_pos.2 hE
    have hlam := h2.1.1
    have hμ := h2.1.2.1
    simp only [Pi.div_apply, hx, hy, hν]
    rw [Real.sqrt_div (x := Real.pi ^ 2 / 6) (by positivity) (E i)]
    field_simp
    ring
  have hq : Tendsto (fun i => x i / y i * Real.exp (x i - y i)) l (𝓝 1) := by
    simpa using hxy'.mul ((Real.continuous_exp.tendsto 0).comp hxy)
  have hq' : Tendsto (fun i => |x i / y i * Real.exp (x i - y i) - 1|) l (𝓝 0) := by
    simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.1 hq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hq'
  filter_upwards [hk, appA_eventually h] with i hk1 h2
  have hE : 0 < E i := by linarith [h2.2.1]
  have hk1' : (0 : ℝ) < k i := by exact_mod_cast hk1
  have hlam := h2.1.1
  have hμ := h2.1.2.1
  have hxpos : 0 < x i := by
    simp only [hx, hν]
    have : 0 < Real.sqrt (Real.pi ^ 2 / 6 / E i) := Real.sqrt_pos.2 (by positivity)
    positivity
  have hypos : 0 < y i := by simp only [hy]; positivity
  rw [Real.norm_eq_abs]
  have e : boseOccupation (lam i) (μ i) (k i) *
      (Real.exp (k i * Real.sqrt (Real.pi ^ 2 / 6 / E i)) - 1) =
      (Real.exp (x i) - 1) / (Real.exp (y i) - 1) := by
    simp only [boseOccupation, hx, hy, hν]
    ring
  rw [e]
  exact appA_abs_ratio_sub_one_le hxpos hypos

/-! ## Eqs. (A14)-(A15): the second moment -/

section SolveLimits

variable {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}

/-- The limits of the multipliers that the second moment uses, from `appA_lam_mul_tendsto` and
`appA_mu_sqrt_tendsto`: `λ → 0`, `μ → 0` and `μ²E → ζ(2)`. -/
private theorem appA_solve_limits (h : BoseLimit l N E lam μ c) :
    Tendsto lam l (𝓝 0) ∧ Tendsto μ l (𝓝 0) ∧
      Tendsto (fun i => μ i ^ 2 * E i) l (𝓝 (Real.pi ^ 2 / 6)) := by
  have hE := appA_tendsto_E h
  have hm := appA_mu_sqrt_tendsto h
  refine ⟨?_, ?_, ?_⟩
  · have := (appA_lam_mul_tendsto h).mul h.tendsto_nodes.inv_tendsto_atTop
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [appA_eventually h] with i hi
    have hN : N i ≠ 0 := by linarith [hi.2.2.1]
    simp only [Pi.inv_apply]
    field_simp
  · have := hm.div_atTop (Real.tendsto_sqrt_atTop.comp hE)
    refine this.congr' ?_
    filter_upwards [hE.eventually (eventually_gt_atTop 0)] with i hi
    have : 0 < Real.sqrt (E i) := Real.sqrt_pos.2 hi
    simp only [Function.comp_apply]
    field_simp
  · have := hm.pow 2
    rw [Real.sq_sqrt (by positivity)] at this
    refine this.congr' ?_
    filter_upwards [hE.eventually (eventually_gt_atTop 0)] with i hi
    rw [mul_pow, Real.sq_sqrt hi.le]

end SolveLimits


/-- **Eq. (A14)** (`peixoto2017:eqA14`), for the sum. In the thermodynamic limit,
`N⟨k²⟩ = ∑_k k² ⟨n_k⟩ ~ 2ζ(3)/μ³`, `ζ(3) = Li_3(1)`: the sum is asymptotic to the integral
`2 Li_3(e^{-λ})/μ³` of Eq. (A14) (`equationA14`), with `λ → 0`. The term `k = 0` does not enter
the sum. The paper prints `Li_3(e^{-λ})/(2μ³)` for the integral, which is false
(`equationA14_printed_false`).

Proof: on `(k, k + 1]`, `(k² - 1)⟨n_{k+1}⟩ ≤ x²/(e^{λ + μx} - 1) ≤ (k + 1)²⟨n_k⟩`, so that the sum
and the integral differ by at most `2E + N = O(N) = o(μ^{-3})`; and `Li_3(e^{-λ}) → ζ(3)`, with
`λ, μ → 0` and `μ²E → ζ(2)` (`appA_lam_mul_tendsto`, `appA_mu_sqrt_tendsto`). -/
theorem appA_secondMoment_isEquivalent {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    (fun i => ∑' k : ℕ, (k : ℝ) ^ 2 * boseOccupation (lam i) (μ i) k) ~[l]
      fun i => 2 * polylog 3 1 / μ i ^ 3 := by
  have hζ3 : 0 < polylog 3 1 := appA_polylog_one_pos (by norm_num)
  obtain ⟨C, hC, hCb⟩ := appA_polylog_one_sub_le
  obtain ⟨hlam0, hmu, hμ2E⟩ := appA_solve_limits h
  have hμ3E : Tendsto (fun i => μ i ^ 3 * E i) l (𝓝 0) := by
    have := hmu.mul hμ2E
    rw [zero_mul] at this
    exact this.congr fun i => by ring
  have hμ3N : Tendsto (fun i => μ i ^ 3 * N i) l (𝓝 0) := by
    have := hμ3E.mul (h.tendsto_mean.inv₀ h.pos.ne')
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [appA_eventually h] with i hi
    have hN : N i ≠ 0 := by linarith [hi.2.2.1]
    have hE : E i ≠ 0 := by linarith [hi.2.1]
    field_simp
  have hlow : Tendsto (fun i => 2 * polylog 3 1 - 2 * (C * Real.sqrt (lam i)) -
      (2 * (μ i ^ 3 * E i) + μ i ^ 3 * N i)) l (𝓝 (2 * polylog 3 1)) := by
    have hs := ((Real.continuous_sqrt.tendsto 0).comp hlam0).const_mul C
    rw [Real.sqrt_zero, mul_zero] at hs
    have := ((tendsto_const_nhds (x := 2 * polylog 3 1)).sub (hs.const_mul 2)).sub
      ((hμ3E.const_mul 2).add hμ3N)
    simpa using this
  have hup : Tendsto (fun i => 2 * polylog 3 1 + 2 * (μ i ^ 3 * E i)) l
      (𝓝 (2 * polylog 3 1)) := by
    simpa using (tendsto_const_nhds (x := 2 * polylog 3 1)).add (hμ3E.const_mul 2)
  have hM : Tendsto (fun i => (∑' k : ℕ, (k : ℝ) ^ 2 * boseOccupation (lam i) (μ i) k) *
      μ i ^ 3) l (𝓝 (2 * polylog 3 1)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [appA_eventually h] with i hi
      obtain ⟨-, hlo, -⟩ := appA_sol_second hi.1
      have hlam := hi.1.1
      have hμ := hi.1.2.1
      have hb := hCb 3 (by norm_num) (lam i) hlam
      have hμ3 : 0 < μ i ^ 3 := by positivity
      have e : 2 * polylog 3 (Real.exp (-lam i)) / μ i ^ 3 * μ i ^ 3 =
          2 * polylog 3 (Real.exp (-lam i)) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hlo hμ3.le]
    · filter_upwards [appA_eventually h] with i hi
      obtain ⟨-, -, hhi⟩ := appA_sol_second hi.1
      have hlam := hi.1.1
      have hμ := hi.1.2.1
      have hz0 : 0 < Real.exp (-lam i) := Real.exp_pos _
      have hz1 : Real.exp (-lam i) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have hL3 : polylog 3 (Real.exp (-lam i)) ≤ polylog 3 1 :=
        appA_polylog_le_one (by norm_num) hz0.le hz1.le
      have hμ3 : 0 < μ i ^ 3 := by positivity
      have e : 2 * polylog 3 (Real.exp (-lam i)) / μ i ^ 3 * μ i ^ 3 =
          2 * polylog 3 (Real.exp (-lam i)) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hhi hμ3.le]
  refine isEquivalent_of_tendsto_one ?_
  have := hM.div_const (2 * polylog 3 1)
  rw [div_self (by positivity)] at this
  refine this.congr fun i => ?_
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div, mul_div_assoc]

/-- **Eq. (A15)** (`peixoto2017:eqA15`). In the thermodynamic limit, the second moment
`⟨k²⟩ = N⁻¹ ∑_k k² ⟨n_k⟩` satisfies `⟨k²⟩ ~ 2ζ(3)(⟨k⟩/ζ(2))^{3/2} sqrt N`, with `⟨k⟩ = E/N`,
`ζ(2) = π²/6` and `ζ(3) = Li_3(1)`. The paper prints the factor `ζ(3)/2`, which is false
(`equationA15_printed_false`); this is the correct form: the factor `Γ(3) = 2` of the integral of
Eq. (A14) multiplies.

Proof: `2ζ(3)(⟨k⟩/ζ(2))^{3/2} sqrt N = (2ζ(3)/(μ³N)) (μ²E/ζ(2))^{3/2}`, with
`∑_k k² ⟨n_k⟩ ~ 2ζ(3)/μ³` (`appA_secondMoment_isEquivalent`) and `μ²E → ζ(2)`. -/
theorem equationA15 {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    (fun i => (∑' k : ℕ, (k : ℝ) ^ 2 * boseOccupation (lam i) (μ i) k) / N i) ~[l]
      fun i => 2 * polylog 3 1 * (E i / N i / (Real.pi ^ 2 / 6)) ^ ((3 : ℝ) / 2) *
        Real.sqrt (N i) := by
  have hζ2 : 0 < Real.pi ^ 2 / 6 := by positivity
  have hζ3 : polylog 3 1 ≠ 0 := (appA_polylog_one_pos (by norm_num)).ne'
  have h1 := (appA_secondMoment_isEquivalent h).div (IsEquivalent.refl (u := N))
  refine h1.trans ?_
  have h2 : Tendsto (fun i => (μ i ^ 2 * E i / (Real.pi ^ 2 / 6)) ^ ((3 : ℝ) / 2)) l (𝓝 1) := by
    have := ((appA_solve_limits h).2.2.div_const (Real.pi ^ 2 / 6)).rpow_const
      (p := (3 : ℝ) / 2) (Or.inr (by norm_num))
    rwa [div_self hζ2.ne', Real.one_rpow] at this
  refine (isEquivalent_of_tendsto_one ?_).symm
  refine h2.congr' ?_
  filter_upwards [appA_eventually h] with i hi
  have hN : 0 < N i := by linarith [hi.2.2.1]
  have hE : 0 < E i := by linarith [hi.2.1]
  have hμ := hi.1.2.1
  simp only [Pi.div_apply]
  have hsN := Real.mul_self_sqrt hN.le
  have hsNpos : 0 < Real.sqrt (N i) := Real.sqrt_pos.2 hN
  set a := E i / (Real.pi ^ 2 / 6)
  have ha : 0 < a := by positivity
  have e1 : μ i ^ 2 * E i / (Real.pi ^ 2 / 6) = μ i ^ 2 * a := by simp only [a]; ring
  have e2 : E i / N i / (Real.pi ^ 2 / 6) = a / N i := by simp only [a]; ring
  rw [e1, e2, appA_rpow_three_halves (by positivity), appA_rpow_three_halves (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq hμ.le, Real.sqrt_div ha.le]
  field_simp

/-- **Eq. (A15)** (`peixoto2017:eqA15`). The second moment `⟨k²⟩ = N⁻¹ ∑_k k² ⟨n_k⟩` diverges in
the thermodynamic limit. -/
theorem equationA15_tendsto_atTop {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => (∑' k : ℕ, (k : ℝ) ^ 2 * boseOccupation (lam i) (μ i) k) / N i) l
      atTop := by
  have hζ3 : 0 < polylog 3 1 := appA_polylog_one_pos (by norm_num)
  have hζ2 : 0 < Real.pi ^ 2 / 6 := by positivity
  refine (equationA15 h).symm.tendsto_atTop ?_
  have h1 : Tendsto (fun i => 2 * polylog 3 1 * (E i / N i / (Real.pi ^ 2 / 6)) ^ ((3 : ℝ) / 2))
      l (𝓝 (2 * polylog 3 1 * (c / (Real.pi ^ 2 / 6)) ^ ((3 : ℝ) / 2))) :=
    ((h.tendsto_mean.div_const _).rpow_const (Or.inr (by norm_num))).const_mul _
  have hpos : 0 < 2 * polylog 3 1 * (c / (Real.pi ^ 2 / 6)) ^ ((3 : ℝ) / 2) := by
    have := h.pos
    positivity
  exact h1.pos_mul_atTop hpos (Real.tendsto_sqrt_atTop.comp h.tendsto_nodes)

/-- **Eq. (A15)** (`peixoto2017:eqA15`). The printed form `⟨k²⟩ = (ζ(3)/2)(⟨k⟩/ζ(2))^{3/2} sqrt N`
is wrong by a factor `4`: in the thermodynamic limit, the ratio of `⟨k²⟩` to it tends to `4`. -/
theorem equationA15_printed_false {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => (∑' k : ℕ, (k : ℝ) ^ 2 * boseOccupation (lam i) (μ i) k) / N i /
      (polylog 3 1 / 2 * (E i / N i / (Real.pi ^ 2 / 6)) ^ ((3 : ℝ) / 2) * Real.sqrt (N i))) l
      (𝓝 4) := by
  have hζ3 : 0 < polylog 3 1 := appA_polylog_one_pos (by norm_num)
  have hne : ∀ᶠ i in l, 2 * polylog 3 1 * (E i / N i / (Real.pi ^ 2 / 6)) ^ ((3 : ℝ) / 2) *
      Real.sqrt (N i) ≠ 0 := by
    filter_upwards [appA_eventually h] with i hi
    have hN : 0 < N i := by linarith [hi.2.2.1]
    have hE : 0 < E i := by linarith [hi.2.1]
    have : 0 < Real.sqrt (N i) := Real.sqrt_pos.2 hN
    positivity
  have := ((isEquivalent_iff_tendsto_one hne).1 (equationA15 h)).const_mul 4
  rw [mul_one] at this
  refine this.congr fun i => ?_
  simp only [Pi.div_apply]
  ring

/-! ## Eq. (A16): the limit forms of the profile -/

/-- **Eq. (A16)** (`peixoto2017:eqA16`), for `k ≪ sqrt E`. The profile
`1/(exp(k sqrt(ζ(2)/E)) - 1)` of Eq. (A13), `ζ(2) = π²/6`, is asymptotic to the power law
`sqrt(E/ζ(2))/k` when `k/sqrt E → 0`, along any filter. The paper's degrees are `k ≥ 1` and
`E > 0`; the statement needs no sign condition (where `k = 0` or `E ≤ 0` both sides are `0` in
Lean, and the profile is `~ 1/x` as its argument `x` tends to `0` from either side).

Proof: `|1/(e^x - 1) - 1/x| ≤ 1` for `x ≠ 0`, at `x = (k/sqrt E) sqrt ζ(2) → 0`. -/
theorem equationA16_small {ι : Type*} {l : Filter ι} {k E : ι → ℝ}
    (h : Tendsto (fun i => k i / Real.sqrt (E i)) l (𝓝 0)) :
    (fun i => 1 / (Real.exp (k i * Real.sqrt (Real.pi ^ 2 / 6 / E i)) - 1)) ~[l]
      fun i => Real.sqrt (E i / (Real.pi ^ 2 / 6)) / k i := by
  have hx : Tendsto (fun i => k i * Real.sqrt (Real.pi ^ 2 / 6 / E i)) l (𝓝 0) := by
    have := h.mul_const (Real.sqrt (Real.pi ^ 2 / 6))
    rw [zero_mul] at this
    exact this.congr fun i => (appA_mul_sqrt_eq _ _).symm
  convert appA_isEquivalent_one_div_exp_sub_one hx using 1
  funext i
  rw [appA_mul_sqrt_eq, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 6), mul_inv,
    inv_div]
  ring

/-- **Eq. (A16)** (`peixoto2017:eqA16`), for `k ≫ sqrt E`. The profile
`1/(exp(k sqrt(ζ(2)/E)) - 1)` of Eq. (A13), `ζ(2) = π²/6`, is asymptotic to the exponential
`exp(-k sqrt(ζ(2)/E))` when `k/sqrt E → ∞`, along any filter.

Proof: the ratio of the two sides is `1/(1 - e^{-x}) → 1`, `x = (k/sqrt E) sqrt ζ(2) → ∞`. -/
theorem equationA16_large {ι : Type*} {l : Filter ι} {k E : ι → ℝ}
    (h : Tendsto (fun i => k i / Real.sqrt (E i)) l atTop) :
    (fun i => 1 / (Real.exp (k i * Real.sqrt (Real.pi ^ 2 / 6 / E i)) - 1)) ~[l]
      fun i => Real.exp (-(k i * Real.sqrt (Real.pi ^ 2 / 6 / E i))) := by
  have hz : 0 < Real.sqrt (Real.pi ^ 2 / 6) := Real.sqrt_pos.2 (by positivity)
  have hx : Tendsto (fun i => k i * Real.sqrt (Real.pi ^ 2 / 6 / E i)) l atTop :=
    (h.atTop_mul_const hz).congr fun i => (appA_mul_sqrt_eq _ _).symm
  refine isEquivalent_of_tendsto_one ?_
  have h1 : Tendsto (fun i => (1 - Real.exp (-(k i * Real.sqrt (Real.pi ^ 2 / 6 / E i))))⁻¹)
      l (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hx)).inv₀ (by norm_num)
    simpa using this
  refine h1.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with i hi
  set x := k i * Real.sqrt (Real.pi ^ 2 / 6 / E i)
  have hx1 := appA_exp_pos_sub_one hi
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  simp only [Pi.div_apply]
  rw [div_div, one_div, inv_inj]
  linear_combination -h2

/-- **Eq. (A16)** (`peixoto2017:eqA16`), for `k ≪ sqrt E`, for the occupations `⟨n_k⟩`
themselves. In the thermodynamic limit, along every sequence of degrees `k_i ≥ 1` with
`k_i/sqrt E_i → 0`, `⟨n_{k_i}⟩ ~ sqrt(E_i/ζ(2))/k_i`, `ζ(2) = π²/6`: the degree counts decrease
as `1/k`. It follows from Eq. (A13) (`equationA13`) and the limit form of its profile
(`equationA16_small`). Numbers, at `N = 10⁶`, `E = 10N`: the ratio of the two sides is
`0.9974, 0.9887` at `k = 1, E^{1/4}`. -/
theorem equationA16_occupation_small {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) {k : ι → ℕ} (hk : ∀ᶠ i in l, 1 ≤ k i)
    (hkE : Tendsto (fun i => (k i : ℝ) / Real.sqrt (E i)) l (𝓝 0)) :
    (fun i => boseOccupation (lam i) (μ i) (k i)) ~[l]
      fun i => Real.sqrt (E i / (Real.pi ^ 2 / 6)) / k i := by
  have hE := appA_tendsto_E h
  have hkE' : Tendsto (fun i => (k i : ℝ) / E i) l (𝓝 0) := by
    have := hkE.mul (Real.tendsto_sqrt_atTop.comp hE).inv_tendsto_atTop
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [hE.eventually (eventually_gt_atTop 0)] with i hi
    simp only [Pi.inv_apply, Function.comp_apply]
    rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, Real.mul_self_sqrt hi.le]
  have h13 := equationA13 h hk hkE'
  have h1 : (fun i => boseOccupation (lam i) (μ i) (k i)) ~[l]
      fun i => 1 / (Real.exp (k i * Real.sqrt (Real.pi ^ 2 / 6 / E i)) - 1) := by
    refine isEquivalent_of_tendsto_one (h13.congr fun i => ?_)
    simp only [Pi.div_apply]
    rw [div_div_eq_mul_div, div_one]
  exact h1.trans (equationA16_small (k := fun i => (k i : ℝ)) hkE)

/-- **Eq. (A16)** (`peixoto2017:eqA16`), for `k ≫ sqrt E`, for the occupations `⟨n_k⟩`
themselves. In the thermodynamic limit, along every sequence of degrees `k_i` with
`k_i/sqrt E_i → ∞` and `k_i/E_i → 0`, `⟨n_{k_i}⟩ ~ exp(-k_i sqrt(ζ(2)/E_i))`, `ζ(2) = π²/6`: the
degree counts decrease exponentially. It follows from Eq. (A13) (`equationA13`) and the limit
form of its profile (`equationA16_large`).

Numerically, the condition `k/E → 0` is needed for the ratio (not proved here): at `k = E` the
ratio of the two sides is `1.83, 1.42, 1.33, 1.30` at `N = 10³, 10⁴, 10⁵, 10⁶`, `E = 10N`,
approaching `e^{1/4} ≈ 1.284`, as `(μ - sqrt(ζ(2)/E)) E` approaches `-1/4` (`equationA13`). Numbers,
at `N = 10⁶`, `E = 10N`: the ratio is `1.0047, 1.0164` at `k = E^{3/4}, E/ln E`. -/
theorem equationA16_occupation_large {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) {k : ι → ℕ}
    (hkE : Tendsto (fun i => (k i : ℝ) / Real.sqrt (E i)) l atTop)
    (hkE' : Tendsto (fun i => (k i : ℝ) / E i) l (𝓝 0)) :
    (fun i => boseOccupation (lam i) (μ i) (k i)) ~[l]
      fun i => Real.exp (-(k i * Real.sqrt (Real.pi ^ 2 / 6 / E i))) := by
  have hk : ∀ᶠ i in l, 1 ≤ k i := by
    filter_upwards [hkE.eventually (eventually_gt_atTop 0)] with i hi
    rcases Nat.eq_zero_or_pos (k i) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_div] at hi; exact absurd hi (lt_irrefl 0)
    · exact h0
  have h13 := equationA13 h hk hkE'
  have h1 : (fun i => boseOccupation (lam i) (μ i) (k i)) ~[l]
      fun i => 1 / (Real.exp (k i * Real.sqrt (Real.pi ^ 2 / 6 / E i)) - 1) := by
    refine isEquivalent_of_tendsto_one (h13.congr fun i => ?_)
    simp only [Pi.div_apply]
    rw [div_div_eq_mul_div, div_one]
  exact h1.trans (equationA16_large (k := fun i => (k i : ℝ)) hkE)

end Peixoto2017
