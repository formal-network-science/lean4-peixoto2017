module

public import Peixoto2017.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Peixoto 2017, Appendix A: degree distributions of the uniform priors (exact parts)

The canonical relaxation of the uniform degree prior of Eq. (26): on the degree sequences
`k ∈ ℕ^N` of one group, the distribution of largest entropy with `E` half-edges on average is
`P(k) = e^{-λ ∑_i k_i}/Z`, `Z = (1 - e^{-λ})^{-N}`, `λ = ln(1 + N/E)` (Eqs. (A1)-(A3)), whose
marginal is the geometric law `(1 - p) p^k`, `p = e^{-λ}`, of mean `p/(1 - p) = E/N`
(Eqs. (A4)-(A5)). The canonical relaxation of the hyperprior of Eq. (29): on the degree counts
`{n_k}`, the partition function factorizes over the degrees and each `n_k` is geometric of mean
`1/(e^{λ + μk} - 1)` (Eqs. (A6)-(A8)). The integrals of the Bose-Einstein occupation numbers in
terms of the polylogarithm (Eqs. (A11), (A12), (A14)), and the solution of Eq. (A11) for `λ`.

The step from the sums of Eqs. (A9)-(A10) to the integrals, and the limits that follow from it
(Eqs. (A13), (A15), (A16)), are approximations, not stated here. -/

@[expose] public section

namespace Peixoto2017

open Finset MeasureTheory
open scoped Nat

/-! ## The polylogarithm -/

/-- The polylogarithm `Li_s(z) = ∑_{n ≥ 1} z^n / n^s` (Peixoto 2017, Appendix A), for real `s`
and `z`. The series converges absolutely for `|z| < 1`, and for `|z| = 1` when `s > 1`; where it
does not, `tsum` gives `0`. -/
noncomputable def polylog (s z : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ (n + 1) / ((n : ℝ) + 1) ^ s

/-- For `t > 0` and `0 < |z| < 1`, `t^{s-1}/(e^t/z - 1) = ∑_{n ≥ 1} t^{s-1} (z e^{-t})^n`, the
geometric series of the Bose-Einstein factor. -/
private theorem appendixA_hasSum_bose {s z t : ℝ} (hz0 : z ≠ 0) (hz : |z| < 1) (ht : 0 < t) :
    HasSum (fun n : ℕ => t ^ (s - 1) * (z * Real.exp (-t)) ^ (n + 1))
      (t ^ (s - 1) / (Real.exp t / z - 1)) := by
  have hE : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
  have hq : |z * Real.exp (-t)| < 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |z| * Real.exp (-t) ≤ |z| * 1 := by
          gcongr; exact Real.exp_le_one_iff.2 (by linarith)
      _ < 1 := by simpa using hz
  have h := (hasSum_geometric_of_abs_lt_one hq).mul_left (t ^ (s - 1) * (z * Real.exp (-t)))
  convert h using 1
  · funext n; ring
  · have hzE : Real.exp t - z ≠ 0 := by
      have := neg_abs_le z; have := le_abs_self z; intro h; linarith
    have hE0 : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have h1 : 1 - z * Real.exp (-t) = (Real.exp t - z) / Real.exp t := by
      rw [Real.exp_neg]; field_simp
    have h2 : Real.exp t / z - 1 = (Real.exp t - z) / z := by field_simp
    rw [h1, h2, Real.exp_neg]
    field_simp

/-- The Gamma integral of one term: `∫_0^∞ t^{s-1} (w e^{-t})^{n+1} dt = w^{n+1} Γ(s)/(n+1)^s`. -/
private theorem appendixA_integral_term {s : ℝ} (hs : 0 < s) (w : ℝ) (n : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) * (w * Real.exp (-t)) ^ (n + 1) =
      w ^ (n + 1) * ((1 / ((n : ℝ) + 1)) ^ s * Real.Gamma s) := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity : (0 : ℝ) < (n : ℝ) + 1),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

/-- Each term `t^{s-1} (w e^{-t})^{n+1}` is integrable on `(0, ∞)`. -/
private theorem appendixA_integrable_term {s : ℝ} (hs : 0 < s) (w : ℝ) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * (w * Real.exp (-t)) ^ (n + 1)) (Set.Ioi 0) := by
  have hr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hint : IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-(((n : ℝ) + 1) * t)))
      (Set.Ioi 0) :=
    Integrable.of_integral_ne_zero (by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr]
      exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos hs)).ne')
  refine IntegrableOn.congr_fun (Integrable.const_mul hint (w ^ (n + 1))) (fun t _ => ?_)
    measurableSet_Ioi
  rw [mul_pow, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

/-- **Appendix A** (`peixoto2017:appA:polylog`). The paper's definition of the polylogarithm,
`Li_s(z) = Γ(s)⁻¹ ∫_0^∞ t^{s-1} / (e^t/z - 1) dt`, agrees with the series, for `s > 0` and
`|z| < 1`. The proof expands `1/(e^t/z - 1) = ∑_{n ≥ 1} z^n e^{-nt}` and integrates termwise, the
series of the integrals of the absolute values converging, with the Gamma integral
`∫_0^∞ t^{s-1} e^{-nt} dt = Γ(s)/n^s`. -/
theorem polylog_eq_integral {s z : ℝ} (hs : 0 < s) (hz : |z| < 1) :
    polylog s z =
      (Real.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t / z - 1) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · -- at `z = 0` both sides vanish: the integrand is `-t^{s-1}`, which is not integrable
    have h0 : polylog s 0 = 0 := by simp [polylog]
    have hint : ¬ IntegrableOn (fun t : ℝ => t ^ (s - 1) / (Real.exp t / 0 - 1)) (Set.Ioi 0) := by
      intro h
      refine not_integrableOn_Ioi_rpow (s - 1) ?_
      simpa [div_neg, div_one, neg_neg] using h.neg
    rw [h0, integral_undef hint, mul_zero]
  · have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
    -- termwise integration of `t^{s-1} ∑_{n ≥ 1} (z e^{-t})^n`
    have hsum : ∀ t ∈ Set.Ioi (0 : ℝ),
        ∑' n : ℕ, t ^ (s - 1) * (z * Real.exp (-t)) ^ (n + 1) =
          t ^ (s - 1) / (Real.exp t / z - 1) :=
      fun t ht => (appendixA_hasSum_bose hz0 hz ht).tsum_eq
    have hnorm : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ),
        ‖t ^ (s - 1) * (z * Real.exp (-t)) ^ (n + 1)‖ =
          |z| ^ (n + 1) * ((1 / ((n : ℝ) + 1)) ^ s * Real.Gamma s) := by
      intro n
      rw [← appendixA_integral_term hs |z| n]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0 _), abs_pow, abs_mul,
        abs_of_pos (Real.exp_pos _)]
    have hsummable : Summable fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ),
        ‖t ^ (s - 1) * (z * Real.exp (-t)) ^ (n + 1)‖ := by
      simp_rw [hnorm]
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_right (|z| * Real.Gamma s))
      have h1 : (1 / ((n : ℝ) + 1)) ^ s ≤ 1 :=
        Real.rpow_le_one (by positivity) (by rw [div_le_one (by positivity)]; linarith
          [(n.cast_nonneg : (0 : ℝ) ≤ n)]) hs.le
      calc |z| ^ (n + 1) * ((1 / ((n : ℝ) + 1)) ^ s * Real.Gamma s)
          ≤ |z| ^ (n + 1) * (1 * Real.Gamma s) := by gcongr
        _ = |z| ^ n * (|z| * Real.Gamma s) := by ring
    have key := integral_tsum_of_summable_integral_norm
      (fun n => appendixA_integrable_term hs z n) hsummable
    rw [setIntegral_congr_fun measurableSet_Ioi hsum] at key
    rw [← key]
    simp_rw [appendixA_integral_term hs z]
    rw [polylog, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
    field_simp

/-- **Eq. (A11)** (`peixoto2017:eq:lambda`). `Li_1(z) = -ln(1 - z)` for `|z| < 1`. -/
theorem polylog_one {z : ℝ} (hz : |z| < 1) : polylog 1 z = -Real.log (1 - z) := by
  rw [polylog, ← (Real.hasSum_pow_div_log_of_abs_lt_one hz).tsum_eq]
  simp only [Real.rpow_one]

/-! ## Eqs. (A1)-(A5): the canonical uniform degree prior -/

/-- The partition function `Z = (1 - e^{-λ})^{-N}` of Eq. (A3). -/
noncomputable def degreePartitionFunction (N : ℕ) (lam : ℝ) : ℝ :=
  (1 - Real.exp (-lam)) ^ (-(N : ℤ))

/-- The canonical distribution of the degree sequences `k ∈ ℕ^N` of one group (Peixoto 2017,
Eq. (A2)): `P(k) = e^{-λ ∑_i k_i} / Z`, with `Z` of Eq. (A3). -/
noncomputable def maxEntDegreeLaw (N : ℕ) (lam : ℝ) (k : Fin N → ℕ) : ℝ :=
  Real.exp (-lam * ∑ i, (k i : ℝ)) / degreePartitionFunction N lam

/-- The sum over `∏_i X_i` of a product `∏_i F_i(x_i)` of nonnegative families with sums `s_i`
is `∏_i s_i`. -/
theorem appendixA_hasSum_pi_prod {n : ℕ} {X : Fin n → Type*} (F : ∀ i, X i → ℝ) (s : Fin n → ℝ)
    (h0 : ∀ i x, 0 ≤ F i x) (h : ∀ i, HasSum (F i) (s i)) :
    HasSum (fun x : (∀ i, X i) => ∏ i, F i (x i)) (∏ i, s i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique (fun _ : (∀ i : Fin 0, X i) => (1 : ℝ))
  | succ n ih =>
    have hrest := ih (fun i => F i.succ) (fun i => s i.succ) (fun i => h0 i.succ)
      (fun i => h i.succ)
    have hmul := (h 0).mul hrest ((h 0).summable.mul_of_nonneg hrest.summable (fun x => h0 0 x)
      (fun x => Finset.prod_nonneg fun i _ => h0 _ _))
    rw [← (Fin.consEquiv X).hasSum_iff, Fin.prod_univ_succ]
    convert hmul using 1
    funext x
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- `e^{-λ ∑_i k_i} = ∏_i (e^{-λ})^{k_i}`. -/
private theorem appendixA_exp_sum (lam : ℝ) {N : ℕ} (k : Fin N → ℕ) :
    Real.exp (-lam * ∑ i, (k i : ℝ)) = ∏ i, Real.exp (-lam) ^ k i := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.exp_mul_natCast, mul_comm]

/-- `Z = (1 - p)^{-N} = ((1 - p)⁻¹)^N`. -/
private theorem appendixA_partition_eq (N : ℕ) (lam : ℝ) :
    degreePartitionFunction N lam = ((1 - Real.exp (-lam))⁻¹) ^ N := by
  rw [degreePartitionFunction, zpow_neg, zpow_natCast, inv_pow]

/-- For `λ > 0`, `p = e^{-λ}` lies in `(0, 1)`. -/
private theorem appendixA_exp_neg_mem {lam : ℝ} (hlam : 0 < lam) :
    0 < Real.exp (-lam) ∧ Real.exp (-lam) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩

/-- The product structure seen from one node `i`: the sum over `k ∈ ℕ^N` of
`g(k_i) ∏_{j ≠ i} p^{k_j}` is `(∑_m g(m)) (1 - p)^{-(N-1)}`. -/
private theorem appendixA_hasSum_coord {N : ℕ} (i : Fin N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {g : ℕ → ℝ} (hg0 : ∀ m, 0 ≤ g m) {t : ℝ} (hg : HasSum g t) :
    HasSum (fun k : Fin N → ℕ => g (k i) * ∏ j ∈ Finset.univ.erase i, p ^ k j)
      (t * ((1 - p)⁻¹) ^ (N - 1)) := by
  have h := appendixA_hasSum_pi_prod (X := fun _ => ℕ)
    (fun j m => if j = i then g m else p ^ m) (fun j => if j = i then t else (1 - p)⁻¹)
    (fun j m => by split_ifs; exacts [hg0 m, pow_nonneg hp0 m])
    (fun j => by split_ifs; exacts [hg, hasSum_geometric_of_lt_one hp0 hp1])
  convert h using 1
  · funext k
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl,
      Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- The canonical law seen from node `i`: `P(k) = p^{k_i} ∏_{j ≠ i} p^{k_j} / Z`. -/
private theorem appendixA_law_coord {N : ℕ} (lam : ℝ) (i : Fin N) (k : Fin N → ℕ) :
    maxEntDegreeLaw N lam k =
      Real.exp (-lam) ^ k i * (∏ j ∈ Finset.univ.erase i, Real.exp (-lam) ^ k j) /
        degreePartitionFunction N lam := by
  rw [maxEntDegreeLaw, appendixA_exp_sum,
    Finset.mul_prod_erase Finset.univ (fun j => Real.exp (-lam) ^ k j) (Finset.mem_univ i)]

/-- `(1 - p)^{-(N-1)} / (1 - p)^{-N} = 1 - p` for a node `i` (so `N ≥ 1`). -/
private theorem appendixA_ratio {N : ℕ} (i : Fin N) {p : ℝ} (hp1 : p < 1) :
    ((1 - p)⁻¹) ^ (N - 1) / ((1 - p)⁻¹) ^ N = 1 - p := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.pos; omega⟩
  have h : 1 - p ≠ 0 := by linarith
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

/-- At `λ = ln(1 + N/E)`, `p = e^{-λ} = E/(E + N)` and `N p/(1 - p) = E`. -/
private theorem appendixA_mean_eq {N : ℕ} (hN : 0 < N) {E : ℝ} (hE : 0 < E) :
    (N : ℝ) * (Real.exp (-Real.log (1 + N / E)) / (1 - Real.exp (-Real.log (1 + N / E)))) = E := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : 0 < 1 + (N : ℝ) / E := by positivity
  have hE' : E ≠ 0 := hE.ne'
  rw [Real.exp_neg, Real.exp_log h1]
  field_simp
  rw [add_sub_cancel_left, div_self hN']

/-- **Eq. (A3)** (`peixoto2017:eqA3`). The partition function: for `λ > 0`,
`Z = ∑_k e^{-λ ∑_i k_i} = (1 - e^{-λ})^{-N}`. -/
theorem equationA3 {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    HasSum (fun k : Fin N → ℕ => Real.exp (-lam * ∑ i, (k i : ℝ)))
      (degreePartitionFunction N lam) := by
  -- the sum factorizes over the nodes into geometric series `∑_m e^{-λm} = (1 - e^{-λ})^{-1}`
  obtain ⟨hp0, hp1⟩ := appendixA_exp_neg_mem hlam
  have h := appendixA_hasSum_pi_prod (X := fun _ : Fin N => ℕ)
    (fun _ m => Real.exp (-lam) ^ m) (fun _ => (1 - Real.exp (-lam))⁻¹)
    (fun _ _ => by positivity) (fun _ => hasSum_geometric_of_lt_one hp0.le hp1)
  simp_rw [appendixA_exp_sum, appendixA_partition_eq]
  simpa [Finset.prod_const] using h

/-- **Eq. (A3)** (`peixoto2017:eqA3`). The multiplier `λ = ln(1 + N/E)` enforces the constraint
`E = -∂ ln Z/∂λ`, for `N ≥ 1` nodes and `E > 0`. -/
theorem equationA3_lambda {N : ℕ} (hN : 0 < N) {E : ℝ} (hE : 0 < E) :
    HasDerivAt (fun l => Real.log (degreePartitionFunction N l)) (-E)
      (Real.log (1 + N / E)) := by
  -- `ln Z = -N ln(1 - e^{-λ})`, whose derivative is `-N e^{-λ}/(1 - e^{-λ}) = -N/(e^λ - 1)`
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 0 < 1 + (N : ℝ) / E := by positivity
  set l := Real.log (1 + N / E) with hl
  have hl0 : 0 < l := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have hfun : (fun l => Real.log (degreePartitionFunction N l)) =
      fun l => -(N : ℝ) * Real.log (1 - Real.exp (-l)) := by
    funext l
    rw [degreePartitionFunction, Real.log_zpow]
    push_cast
    ring
  have hne : 1 - Real.exp (-l) ≠ 0 := (sub_pos.2 (appendixA_exp_neg_mem hl0).2).ne'
  have hd : HasDerivAt (fun l => 1 - Real.exp (-l)) (Real.exp (-l)) l := by
    simpa using ((Real.hasDerivAt_exp (-l)).comp l (hasDerivAt_neg l)).const_sub 1
  rw [hfun]
  convert (hd.log hne).const_mul (-(N : ℝ)) using 1
  rw [hl, Real.exp_neg, Real.exp_log h1]
  field_simp
  rw [add_sub_cancel_left, div_self hN'.ne']

/-- The mean energy is minus the derivative of the logarithm of the partition function: for
weights `e^{-(λ + s) a_i}` (`a_i ≥ 0`) with sums `Z(λ)` for every `λ > 0`, the mean
`∑_i a_i e^{-(λ + s) a_i} / Z(λ)` is `-∂ ln Z/∂λ`. The derivative of `Z` is taken under the sum:
for `λ' > λ/2` the derivatives `-a_i e^{-(λ' + s) a_i}` are bounded by the summable
`(4/λ) e^{-(λ/4 + s) a_i}`. -/
theorem appendixA_hasSum_mean_of_hasDerivAt {ι : Type*} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {s : ℝ}
    (Z : ℝ → ℝ)
    (hZ : ∀ l, 0 < l → HasSum (fun i => Real.exp (-(l + s) * a i)) (Z l)) {lam D : ℝ}
    (hlam : 0 < lam) (hZ0 : Z lam ≠ 0) (hD : HasDerivAt (fun l => Real.log (Z l)) D lam) :
    HasSum (fun i => Real.exp (-(lam + s) * a i) / Z lam * a i) (-D) := by
  set c := lam / 2 with hc
  have hc0 : 0 < c := by positivity
  -- the summable bound on the termwise derivatives on `(c, ∞)`
  have hbound : ∀ i l, c < l →
      a i * Real.exp (-(l + s) * a i) ≤ 2 / c * Real.exp (-(c / 2 + s) * a i) := by
    intro i l hl
    have h1 : c / 2 * a i + 1 ≤ Real.exp (c / 2 * a i) := Real.add_one_le_exp _
    have h2 : Real.exp (-(l + s) * a i) ≤ Real.exp (-(c + s) * a i) :=
      Real.exp_le_exp.2 (by nlinarith [ha i])
    have h3 : Real.exp (c / 2 * a i) * Real.exp (-(c + s) * a i) =
        Real.exp (-(c / 2 + s) * a i) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : a i ≤ 2 / c * Real.exp (c / 2 * a i) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      nlinarith
    calc a i * Real.exp (-(l + s) * a i) ≤ a i * Real.exp (-(c + s) * a i) :=
          mul_le_mul_of_nonneg_left h2 (ha i)
      _ ≤ 2 / c * Real.exp (c / 2 * a i) * Real.exp (-(c + s) * a i) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = 2 / c * Real.exp (-(c / 2 + s) * a i) := by rw [mul_assoc, h3]
  have hu : Summable fun i => 2 / c * Real.exp (-(c / 2 + s) * a i) :=
    (hZ (c / 2) (by positivity)).summable.mul_left _
  have hlamc : lam ∈ Set.Ioi c := by
    rw [Set.mem_Ioi, hc]
    linarith
  have hT := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi c)
    (g := fun i l => Real.exp (-(l + s) * a i)) (g' := fun i l => -a i * Real.exp (-(l + s) * a i))
    hu isOpen_Ioi isPreconnected_Ioi
    (fun i l _ => by
      have hin : HasDerivAt (fun l : ℝ => -(l + s) * a i) (-a i) l := by
        convert ((hasDerivAt_id' l).add_const s).mul_const (-a i) using 1
        · funext x
          ring
        · ring
      convert hin.exp using 1
      ring)
    (fun i l hl => by
      rw [Real.norm_eq_abs, neg_mul, abs_neg,
        abs_of_nonneg (mul_nonneg (ha i) (Real.exp_pos _).le)]
      exact hbound i l hl)
    hlamc (hZ lam hlam).summable hlamc
  -- the series is `Z` near `λ`
  have hZd : HasDerivAt Z (∑' i, -a i * Real.exp (-(lam + s) * a i)) lam := by
    refine hT.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hlam] with l hl
    exact (hZ l hl).tsum_eq.symm
  have hDeq := hD.unique (hZd.log hZ0)
  have hsum : Summable fun i => a i * Real.exp (-(lam + s) * a i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i) (Real.exp_pos _).le)
      (fun i => hbound i lam hlamc) hu
  rw [hDeq, tsum_congr (fun i => neg_mul (a i) _), tsum_neg, neg_div, neg_neg]
  convert hsum.hasSum.div_const (Z lam) using 1
  funext i
  ring

/-- **Eqs. (A2)-(A3)** (`peixoto2017:eqA2`). At `λ = ln(1 + N/E)`, the canonical distribution is
a probability distribution on `ℕ^N` whose mean number of half-edges `∑_k P(k) ∑_i k_i` is `E`
(`N ≥ 1`, `E > 0`). The normalization is Eq. (A3); the mean is `-∂ ln Z/∂λ`
(`appendixA_hasSum_mean_of_hasDerivAt`), which the multiplier `λ = ln(1 + N/E)` makes `E`
(`equationA3_lambda`). -/
theorem equationA2 {N : ℕ} (hN : 0 < N) {E : ℝ} (hE : 0 < E) :
    (∀ k, 0 ≤ maxEntDegreeLaw N (Real.log (1 + N / E)) k) ∧
      HasSum (fun k => maxEntDegreeLaw N (Real.log (1 + N / E)) k) 1 ∧
      HasSum (fun k => maxEntDegreeLaw N (Real.log (1 + N / E)) k * ∑ i, (k i : ℝ)) E := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hl0 : 0 < Real.log (1 + N / E) :=
    Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  obtain ⟨hp0, hp1⟩ := appendixA_exp_neg_mem hl0
  have hZ : 0 < degreePartitionFunction N (Real.log (1 + N / E)) := by
    rw [appendixA_partition_eq]
    exact pow_pos (inv_pos.2 (by linarith)) N
  refine ⟨fun k => div_nonneg (Real.exp_pos _).le hZ.le, ?_, ?_⟩
  · -- normalization by the partition function of Eq. (A3)
    have h := (equationA3 hl0 N).div_const (degreePartitionFunction N (Real.log (1 + N / E)))
    rwa [div_self hZ.ne'] at h
  · -- the constraint `E = -∂ ln Z/∂λ` (Eq. (A3)): the mean of `∑_i k_i` is `-∂ ln Z/∂λ`
    have h := appendixA_hasSum_mean_of_hasDerivAt (fun k : Fin N → ℕ => ∑ i, (k i : ℝ))
      (fun k => Finset.sum_nonneg fun i _ => Nat.cast_nonneg _) (s := 0)
      (degreePartitionFunction N) (fun l hl => by simpa only [add_zero] using equationA3 hl N)
      hl0 hZ.ne' (equationA3_lambda hN hE)
    rw [neg_neg] at h
    convert h using 1
    funext k
    simp only [maxEntDegreeLaw, add_zero]

/-- The elementary form of the Gibbs inequality: for `x ≥ 0` and `y > 0`,
`-x ln x ≤ -x ln y + y - x`, from `ln t ≤ t - 1` at `t = y/x`. -/
private theorem appendixA_gibbs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.negMulLog x ≤ -x * Real.log y + y - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hy.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hx.le
    rw [Real.negMulLog]
    have : x * (y / x - 1) = y - x := by field_simp
    nlinarith

/-- The equality case of `appendixA_gibbs`: equality only for `x = y`. -/
private theorem appendixA_gibbs_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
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

/-- The data of the Gibbs inequality for Eq. (A1): at `λ = ln(1 + N/E)`, the canonical law `Q`
is positive with `-ln Q(k) = λ ∑_i k_i + ln Z`, and for every `P` with the constraints of
Eq. (A1) the bound `-P ln Q + Q - P` of `appendixA_gibbs` has sum `λE + ln Z`, which is also the
entropy of `Q`. -/
private theorem appendixA_gibbs_data {N : ℕ} (hN : 0 < N) {E : ℝ} (hE : 0 < E)
    (P : (Fin N → ℕ) → ℝ) (hP1 : HasSum P 1)
    (hPE : HasSum (fun k => P k * ∑ i, (k i : ℝ)) E) :
    let Q := maxEntDegreeLaw N (Real.log (1 + N / E))
    (∀ k, 0 < Q k) ∧
      HasSum (fun k => -P k * Real.log (Q k) + Q k - P k)
        (Real.log (1 + N / E) * E + Real.log (degreePartitionFunction N (Real.log (1 + N / E)))) ∧
      HasSum (fun k => Real.negMulLog (Q k))
        (Real.log (1 + N / E) * E +
          Real.log (degreePartitionFunction N (Real.log (1 + N / E)))) := by
  intro Q
  set l := Real.log (1 + N / E) with hl
  set Z := degreePartitionFunction N l with hZdef
  obtain ⟨hQ0, hQ1, hQE⟩ := equationA2 hN hE
  have hl0 : 0 < l := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have hZ : 0 < Z := by
    rw [hZdef, appendixA_partition_eq]
    exact pow_pos (inv_pos.2 (by linarith [(appendixA_exp_neg_mem hl0).2])) N
  have hQpos : ∀ k, 0 < Q k := fun k => div_pos (Real.exp_pos _) hZ
  have hlogQ : ∀ k, Real.log (Q k) = -(l * ∑ i, (k i : ℝ)) - Real.log Z := by
    intro k
    show Real.log (Real.exp (-l * ∑ i, (k i : ℝ)) / Z) = _
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  refine ⟨hQpos, ?_, ?_⟩
  · have h := ((hPE.mul_left l).add (hP1.mul_left (Real.log Z))).add (hQ1.sub hP1)
    rw [mul_one, sub_self, add_zero] at h
    convert h using 1
    funext k
    rw [hlogQ]
    ring
  · have h := (hQE.mul_left l).add (hQ1.mul_left (Real.log Z))
    rw [mul_one] at h
    convert h using 1
    funext k
    rw [Real.negMulLog, hlogQ]
    ring

/-- **Eqs. (A1)-(A2)** (`peixoto2017:eqA1`). Maximum entropy: among the probability
distributions `P` on `ℕ^N` with mean number of half-edges `∑_k P(k) ∑_i k_i = E`, the canonical
distribution at `λ = ln(1 + N/E)` has the largest entropy `-∑_k P(k) ln P(k)` (`N ≥ 1`,
`E > 0`). Departure from the paper: the paper finds the canonical distribution as the saddle point
of the Lagrangian of Eq. (A1), which identifies it but does not show that it is the maximum; the
proof is the Gibbs inequality `-x ln x ≤ -x ln y + y - x` (`y > 0`) at `x = P(k)`,
`y = P_λ(k)`, summed with the constraints, which gives `H(P) ≤ λE + ln Z = H(P_λ)`. -/
theorem equationA1_maxEntropy {N : ℕ} (hN : 0 < N) {E : ℝ} (hE : 0 < E)
    (P : (Fin N → ℕ) → ℝ) (hP0 : ∀ k, 0 ≤ P k) (hP1 : HasSum P 1)
    (hPE : HasSum (fun k => P k * ∑ i, (k i : ℝ)) E) :
    ∑' k, Real.negMulLog (P k) ≤
      ∑' k, Real.negMulLog (maxEntDegreeLaw N (Real.log (1 + N / E)) k) := by
  -- the Gibbs inequality `-P ln P ≤ -P ln Q + Q - P`, summed with the constraints of Eq. (A1)
  obtain ⟨hQ, hB, hHQ⟩ := appendixA_gibbs_data hN hE P hP1 hPE
  have hle : ∀ k, P k ≤ 1 := fun k => le_hasSum hP1 k fun j _ => hP0 j
  have hlow : ∀ k, 0 ≤ Real.negMulLog (P k) := fun k => Real.negMulLog_nonneg (hP0 k) (hle k)
  have hup := fun k => appendixA_gibbs (hP0 k) (hQ k)
  rw [hHQ.tsum_eq]
  exact hasSum_le hup (Summable.of_nonneg_of_le hlow hup hB.summable).hasSum hB

/-- **Eqs. (A1)-(A2)** (`peixoto2017:eqA1`). The maximum of the entropy under the constraints of
Eq. (A1) is attained only at the canonical distribution: equality in the summed Gibbs inequality
of `equationA1_maxEntropy` forces equality in each term, which holds only for
`P(k) = P_λ(k)`. -/
theorem equationA1_maxEntropy_unique {N : ℕ} (hN : 0 < N) {E : ℝ} (hE : 0 < E)
    (P : (Fin N → ℕ) → ℝ) (hP0 : ∀ k, 0 ≤ P k) (hP1 : HasSum P 1)
    (hPE : HasSum (fun k => P k * ∑ i, (k i : ℝ)) E)
    (hH : ∑' k, Real.negMulLog (P k) =
      ∑' k, Real.negMulLog (maxEntDegreeLaw N (Real.log (1 + N / E)) k)) :
    P = maxEntDegreeLaw N (Real.log (1 + N / E)) := by
  -- equality in the summed Gibbs inequality forces equality in each term
  obtain ⟨hQ, hB, hHQ⟩ := appendixA_gibbs_data hN hE P hP1 hPE
  have hle : ∀ k, P k ≤ 1 := fun k => le_hasSum hP1 k fun j _ => hP0 j
  have hlow : ∀ k, 0 ≤ Real.negMulLog (P k) := fun k => Real.negMulLog_nonneg (hP0 k) (hle k)
  have hup := fun k => appendixA_gibbs (hP0 k) (hQ k)
  have hHP := (Summable.of_nonneg_of_le hlow hup hB.summable).hasSum
  rw [hH, hHQ.tsum_eq] at hHP
  have hgap := hB.sub hHP
  rw [sub_self] at hgap
  have hzero := (hasSum_zero_iff_of_nonneg fun k => sub_nonneg.2 (hup k)).1 hgap
  funext k
  exact appendixA_gibbs_eq (hP0 k) (hQ k) (sub_eq_zero.1 (congr_fun hzero k)).symm

/-- **Eq. (A4)** (`peixoto2017:eqA4`). Under the canonical distribution with `λ > 0`, the degree
of node `i` is `d` with probability `(1 - e^{-λ}) e^{-λd}`. -/
theorem equationA4 {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (i : Fin N) (d : ℕ) :
    HasSum (fun k : Fin N → ℕ => if k i = d then maxEntDegreeLaw N lam k else 0)
      ((1 - Real.exp (-lam)) * Real.exp (-lam * d)) := by
  -- `P(k_i = d) = e^{-λd} ∑_{k_j, j ≠ i} e^{-λ ∑_{j ≠ i} k_j} / Z = e^{-λd} Z_{N-1}/Z_N`
  obtain ⟨hp0, hp1⟩ := appendixA_exp_neg_mem hlam
  set p := Real.exp (-lam)
  have hg : HasSum (fun m : ℕ => if m = d then p ^ d else 0) (p ^ d) := hasSum_ite_eq d _
  have h := (appendixA_hasSum_coord i hp0.le hp1 (fun m => by split_ifs <;> positivity)
    hg).div_const
    (degreePartitionFunction N lam)
  convert h using 1
  · funext k
    rw [appendixA_law_coord lam i k]
    split_ifs with hk
    · rw [hk]
    · rw [zero_mul, zero_div]
  · rw [mul_div_assoc, appendixA_partition_eq, appendixA_ratio i hp1, ← Real.exp_mul_natCast]
    ring_nf

/-- **Eq. (A5)** (`peixoto2017:eqA5`). The geometric law `(1 - p) p^k`, `0 ≤ p < 1`, has mean
`p/(1 - p)`. The paper prints the mean `(1 - p)/p`, which is false (`equationA5_printed_false`);
this is the correct form. -/
theorem equationA5_mean {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    HasSum (fun d : ℕ => (d : ℝ) * ((1 - p) * p ^ d)) (p / (1 - p)) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rw [Real.norm_eq_abs, abs_of_nonneg hp0]; exact hp1)).mul_left (1 - p)
  have h1 : 1 - p ≠ 0 := by linarith
  convert h using 1
  · funext d; ring
  · field_simp

/-- **Eq. (A5)** (`peixoto2017:eqA5`). With `p = e^{-λ}` and `λ = ln(1 + N/E)`, the marginal
`(1 - p) p^k` of Eq. (A4) has mean `E/N` (`N ≥ 1`, `E > 0`). -/
theorem equationA5 {N : ℕ} (hN : 0 < N) {E : ℝ} (hE : 0 < E) :
    let p := Real.exp (-Real.log (1 + N / E))
    HasSum (fun d : ℕ => (d : ℝ) * ((1 - p) * p ^ d)) (E / N) := by
  -- the mean `p/(1 - p)` of the marginal of Eq. (A4), at `λ = ln(1 + N/E)`
  intro p
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hl0 : 0 < Real.log (1 + N / E) := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  obtain ⟨hp0, hp1⟩ := appendixA_exp_neg_mem hl0
  convert equationA5_mean hp0.le hp1 using 1
  rw [div_eq_iff hN'.ne', mul_comm]
  exact (appendixA_mean_eq hN hE).symm

/-- **Eq. (A5)** (`peixoto2017:eqA5`). The printed mean `(1 - p)/p` of the geometric law is
wrong: at `p = 1/3` the mean is `1/2`, not `2`. -/
theorem equationA5_printed_false :
    ¬ HasSum (fun d : ℕ => (d : ℝ) * ((1 - 1 / 3) * (1 / 3 : ℝ) ^ d)) ((1 - 1 / 3) / (1 / 3)) := by
  intro h
  have h' := equationA5_mean (p := 1 / 3) (by norm_num) (by norm_num)
  have := h.unique h'
  norm_num at this

/-! ## Eqs. (A6)-(A8): the canonical hyperprior of the degree counts -/

/-- The Boltzmann weight `e^{-λ ∑_k n_k - μ ∑_k k n_k}` of the degree counts `{n_k}` (Peixoto 2017,
Eq. (A6)), a finitely supported sequence `n : ℕ →₀ ℕ` (`n k` nodes of degree `k`). -/
noncomputable def degreeCountWeight (lam μ : ℝ) (n : ℕ →₀ ℕ) : ℝ :=
  Real.exp (-lam * (n.sum fun _ m => (m : ℝ)) - μ * (n.sum fun k m => (k : ℝ) * m))

/-- The factor `Z_k = 1/(1 - e^{-λ - μk})` of the partition function of the degree counts
(Peixoto 2017, Eq. (A7)). -/
noncomputable def degreeCountFactor (lam μ : ℝ) (k : ℕ) : ℝ :=
  (1 - Real.exp (-lam - μ * k))⁻¹

/-- For `λ > 0`, `μ ≥ 0`, `x_k = e^{-λ - μk}` lies in `(0, 1)`. -/
private theorem appendixA_x_mem {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) (k : ℕ) :
    0 < Real.exp (-lam - μ * k) ∧ Real.exp (-lam - μ * k) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])⟩

/-- The finitely supported sequence with the values `m` on `0, …, K - 1` and zero after. -/
private noncomputable def appendixA_ext (K : ℕ) (m : Fin K → ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range K) (fun j => if h : j < K then m ⟨j, h⟩ else 0) (by
    intro j hj
    rw [Finset.mem_range]
    by_contra h
    exact hj (dite_eq_right h))

private theorem appendixA_ext_apply (K : ℕ) (m : Fin K → ℕ) (j : ℕ) :
    appendixA_ext K m j = if h : j < K then m ⟨j, h⟩ else 0 := rfl

private theorem appendixA_ext_injective (K : ℕ) : Function.Injective (appendixA_ext K) := by
  intro m m' h
  funext j
  have := DFunLike.congr_fun h (j : ℕ)
  simpa [appendixA_ext_apply, j.2] using this

/-- A sequence vanishing from `K` on is the extension of its first `K` values. -/
private theorem appendixA_ext_restrict {K : ℕ} {n : ℕ →₀ ℕ} (h : ∀ j, K ≤ j → n j = 0) :
    appendixA_ext K (fun j => n j) = n := by
  ext j
  rw [appendixA_ext_apply]
  split_ifs with hj
  · rfl
  · exact (h j (not_lt.mp hj)).symm

/-- Exhaustion of the finitely supported sequences by those supported in `{0, …, K - 1}`: a
nonnegative `f` whose sums over these (for `K ≥ K₀`) tend to `A` has sum `A`. -/
private theorem appendixA_hasSum_of_exhaust {f : (ℕ →₀ ℕ) → ℝ} (hf : ∀ n, 0 ≤ f n)
    {a : ℕ → ℝ} {A : ℝ} {K₀ : ℕ}
    (hK : ∀ K, K₀ ≤ K → HasSum (fun m : Fin K → ℕ => f (appendixA_ext K m)) (a K))
    (ha : Filter.Tendsto a Filter.atTop (nhds A)) : HasSum f A := by
  refine hasSum_of_isLUB_of_nonneg A hf ⟨?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨K₁, hK₁⟩ : ∃ K₁, ∀ n ∈ s, ∀ j, K₁ ≤ j → n j = 0 := by
      refine ⟨s.sup fun n => n.support.sup id + 1, fun n hn j hj => ?_⟩
      by_contra hne
      have h1 : j ≤ n.support.sup id :=
        Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
      have h2 : n.support.sup id + 1 ≤ s.sup fun n => n.support.sup id + 1 :=
        Finset.le_sup (f := fun n : ℕ →₀ ℕ => n.support.sup id + 1) hn
      omega
    refine ge_of_tendsto ha (Filter.eventually_atTop.2 ⟨max K₀ K₁, fun K hKK => ?_⟩)
    have hK0 : K₀ ≤ K := le_of_max_le_left hKK
    have hK1 : K₁ ≤ K := le_of_max_le_right hKK
    have hinj : Set.InjOn (fun (n : ℕ →₀ ℕ) (j : Fin K) => n j) s := by
      intro n hn n' hn' h
      rw [← appendixA_ext_restrict fun j hj => hK₁ n hn j (hK1.trans hj),
        ← appendixA_ext_restrict fun j hj => hK₁ n' hn' j (hK1.trans hj)]
      exact congrArg (appendixA_ext K) h
    calc ∑ n ∈ s, f n
        = ∑ n ∈ s, f (appendixA_ext K fun j => n j) :=
          Finset.sum_congr rfl fun n hn => by
            rw [appendixA_ext_restrict fun j hj => hK₁ n hn j (hK1.trans hj)]
      _ = ∑ m ∈ s.image (fun (n : ℕ →₀ ℕ) (j : Fin K) => n j), f (appendixA_ext K m) :=
          (Finset.sum_image (f := fun m => f (appendixA_ext K m)) hinj).symm
      _ ≤ a K := sum_le_hasSum _ (fun _ _ => hf _) (hK K hK0)
  · intro b hb
    refine le_of_tendsto ha (Filter.eventually_atTop.2 ⟨K₀, fun K hKK => ?_⟩)
    refine (isLUB_hasSum (fun m => hf _) (hK K hKK)).2 ?_
    rintro _ ⟨t, rfl⟩
    have := hb ⟨t.map ⟨appendixA_ext K, appendixA_ext_injective K⟩, rfl⟩
    simpa [Finset.sum_map] using this

/-- The Boltzmann weight of the extension of `m`: `∏_{j < K} x_j^{m_j}`, `x_j = e^{-λ - μj}`. -/
private theorem appendixA_weight_ext (lam μ : ℝ) (K : ℕ) (m : Fin K → ℕ) :
    degreeCountWeight lam μ (appendixA_ext K m) =
      ∏ j : Fin K, Real.exp (-lam - μ * (j : ℕ)) ^ m j := by
  have hsum : ∀ g : ℕ → ℕ → ℝ, (∀ j, g j 0 = 0) →
      (appendixA_ext K m).sum g = ∑ j : Fin K, g j (m j) := by
    intro g hg
    rw [appendixA_ext, Finsupp.onFinset_sum _ hg, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dite_eq_left j.2]
  rw [degreeCountWeight, hsum _ (fun _ => by simp), hsum _ (fun _ => by simp), Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Real.exp_mul_natCast]
  ring_nf

/-- **Eq. (A7)** (`peixoto2017:eqA7`). `Z_k = ∑_{m ≥ 0} e^{-(λ + μk) m} = 1/(1 - e^{-λ - μk})`,
for `λ > 0`, `μ ≥ 0`. -/
theorem equationA7 {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) (k : ℕ) :
    HasSum (fun m : ℕ => Real.exp (-(lam + μ * k) * m)) (degreeCountFactor lam μ k) := by
  obtain ⟨hx0, hx1⟩ := appendixA_x_mem hlam hμ k
  rw [degreeCountFactor]
  convert hasSum_geometric_of_lt_one hx0.le hx1 using 1
  funext m
  rw [← Real.exp_mul_natCast]
  ring_nf

/-- The two parts of Eq. (A6): the product `∏_k Z_k` converges (`∑_k x_k < ∞`), and the sum of the
weights over the sequences supported in `{0, …, K - 1}` is `∏_{k < K} Z_k`, a finite product of
the geometric series of Eq. (A7). -/
private theorem appendixA_partial (lam : ℝ) {μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    Multipliable (degreeCountFactor lam μ) ∧
      ∀ K, HasSum (fun m : Fin K → ℕ => degreeCountWeight lam μ (appendixA_ext K m))
        (∏ j ∈ Finset.range K, degreeCountFactor lam μ j) := by
  refine ⟨?_, fun K => ?_⟩
  · -- `Z_k = 1 + x_k/(1 - x_k)` with `x_k/(1 - x_k) ≤ e^{-λ} e^{-μk}/(1 - e^{-λ})`
    obtain ⟨hp0, hp1⟩ := appendixA_exp_neg_mem hlam
    have hq : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hsum : Summable fun j : ℕ =>
        Real.exp (-lam - μ * j) / (1 - Real.exp (-lam - μ * j)) := by
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
        ((summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left
          (Real.exp (-lam) / (1 - Real.exp (-lam))))
      · obtain ⟨hx0, hx1⟩ := appendixA_x_mem hlam hμ.le j
        exact div_nonneg hx0.le (by linarith)
      · obtain ⟨hx0, hx1⟩ := appendixA_x_mem hlam hμ.le j
        have hxle : Real.exp (-lam - μ * j) ≤ Real.exp (-lam) :=
          Real.exp_le_exp.2 (by nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
        have hxeq : Real.exp (-lam - μ * j) = Real.exp (-lam) * Real.exp (-μ) ^ j := by
          rw [← Real.exp_mul_natCast, ← Real.exp_add]; ring_nf
        rw [div_mul_eq_mul_div, ← hxeq]
        exact div_le_div_of_nonneg_left hx0.le (by linarith) (by linarith)
    convert Real.multipliable_one_add_of_summable hsum using 1
    funext j
    obtain ⟨hx0, hx1⟩ := appendixA_x_mem hlam hμ.le j
    have : 1 - Real.exp (-lam - μ * j) ≠ 0 := by linarith
    rw [degreeCountFactor]
    field_simp
    ring
  · have h := appendixA_hasSum_pi_prod (X := fun _ : Fin K => ℕ)
      (fun j m => Real.exp (-lam - μ * (j : ℕ)) ^ m) (fun j => degreeCountFactor lam μ j)
      (fun j m => by positivity) (fun j => ?_)
    · rw [← Fin.prod_univ_eq_prod_range]
      simpa only [appendixA_weight_ext] using h
    · convert equationA7 hlam hμ.le j using 1
      funext m
      rw [← Real.exp_mul_natCast]
      ring_nf

/-- **Eq. (A6)** (`peixoto2017:eqA6`). For `λ > 0`, `μ > 0`, the partition function of the degree
counts factorizes: the product `∏_k Z_k` converges and
`Z = ∑_n e^{-λ ∑_k n_k - μ ∑_k k n_k} = ∏_k Z_k`, the sum running over the finitely supported
count sequences `n`. The product converges since `Z_k = 1 + x_k/(1 - x_k)` with
`∑_k x_k < ∞`, `x_k = e^{-λ - μk}`; the weights of the sequences supported in `{0, …, K - 1}` sum
to `∏_{k < K} Z_k`, the geometric series of Eq. (A7), and these sequences exhaust the finitely
supported ones. -/
theorem equationA6 {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    Multipliable (degreeCountFactor lam μ) ∧
      HasSum (degreeCountWeight lam μ) (∏' k, degreeCountFactor lam μ k) := by
  obtain ⟨hmult, hK⟩ := appendixA_partial lam hlam hμ
  exact ⟨hmult, appendixA_hasSum_of_exhaust (fun n => (Real.exp_pos _).le) (K₀ := 0)
    (fun K _ => hK K) hmult.hasProd.tendsto_prod_nat⟩

/-- **Eq. (A8)** (`peixoto2017:eqA8`). Under the canonical distribution of the degree counts,
`P(n) = e^{-λ ∑ n_k - μ ∑ k n_k} / Z` with `λ > 0`, `μ > 0`, the count `n_k` is geometric
with parameter `x = e^{-λ - μk}`: `P(n_k = m) = (1 - x) x^m`. -/
theorem equationA8_marginal {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (k m : ℕ) :
    HasSum (fun n : ℕ →₀ ℕ =>
        if n k = m then degreeCountWeight lam μ n / ∏' j, degreeCountFactor lam μ j else 0)
      ((1 - Real.exp (-lam - μ * k)) * Real.exp (-lam - μ * k) ^ m) := by
  -- the factor `k` of `Z = ∏_j Z_j` (Eq. (A6)) is replaced by its term `x_k^m`, the others being
  -- the geometric series of Eq. (A7): `P(n_k = m) = x_k^m ∏_{j ≠ k} Z_j / ∏_j Z_j`
  obtain ⟨hmult, -⟩ := equationA6 hlam hμ
  have hZ1 : ∀ j, 1 ≤ degreeCountFactor lam μ j := fun j => by
    obtain ⟨hx0, hx1⟩ := appendixA_x_mem hlam hμ.le j
    exact (one_le_inv₀ (by linarith)).2 (by linarith)
  have htend := hmult.hasProd.tendsto_prod_nat
  have hP1 : 1 ≤ ∏' j, degreeCountFactor lam μ j :=
    ge_of_tendsto' htend fun K => Finset.one_le_prod₀ fun j _ => hZ1 j
  have hP0 : (∏' j, degreeCountFactor lam μ j) ≠ 0 := by linarith
  have hxk := appendixA_x_mem hlam hμ.le k
  refine appendixA_hasSum_of_exhaust (K₀ := k + 1)
    (a := fun K => (1 - Real.exp (-lam - μ * k)) * Real.exp (-lam - μ * k) ^ m *
      ((∏ j ∈ Finset.range K, degreeCountFactor lam μ j) / ∏' j, degreeCountFactor lam μ j))
    (fun n => by split_ifs; exacts [div_nonneg (Real.exp_pos _).le (by linarith), le_rfl])
    (fun K hK => ?_) ?_
  · have hkK : k < K := by omega
    have h := (appendixA_hasSum_pi_prod (X := fun _ : Fin K => ℕ)
      (fun j t => if (j : ℕ) = k then (if t = m then Real.exp (-lam - μ * (j : ℕ)) ^ m else 0)
        else Real.exp (-lam - μ * (j : ℕ)) ^ t)
      (fun j => if (j : ℕ) = k then Real.exp (-lam - μ * (j : ℕ)) ^ m
        else degreeCountFactor lam μ j)
      (fun j t => by split_ifs <;> positivity) (fun j => by
        split_ifs with hj
        · exact hasSum_ite_eq m _
        · convert equationA7 hlam hμ.le j using 1
          funext t
          rw [← Real.exp_mul_natCast]
          ring_nf)).div_const (∏' j, degreeCountFactor lam μ j)
    convert h using 1
    · funext m'
      have hk : appendixA_ext K m' k = m' ⟨k, hkK⟩ := by
        rw [appendixA_ext_apply, dite_eq_left hkK]
      rw [hk, appendixA_weight_ext]
      by_cases hm : m' ⟨k, hkK⟩ = m
      · rw [ite_eq_left hm]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : (j : ℕ) = k
        · have hmj : m' j = m := by
            have : j = ⟨k, hkK⟩ := Fin.ext hj
            rw [this]; exact hm
          rw [ite_eq_left hj, ite_eq_left hmj, hmj]
        · rw [ite_eq_right hj]
      · rw [ite_eq_right hm, Finset.prod_eq_zero (Finset.mem_univ ⟨k, hkK⟩), zero_div]
        simp [hm]
    · have hprod : ∏ j : Fin K, (if (j : ℕ) = k then Real.exp (-lam - μ * (j : ℕ)) ^ m
          else degreeCountFactor lam μ j) =
          (1 - Real.exp (-lam - μ * k)) * Real.exp (-lam - μ * k) ^ m *
            ∏ j : Fin K, degreeCountFactor lam μ j := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hkK⟩ : Fin K)),
          ← Finset.mul_prod_erase Finset.univ (fun j : Fin K => degreeCountFactor lam μ j)
            (Finset.mem_univ (⟨k, hkK⟩ : Fin K)),
          Finset.prod_congr rfl fun j hj =>
            ite_eq_right (fun h => Finset.ne_of_mem_erase hj (Fin.ext h))]
        simp only [ite_true]
        have : (1 - Real.exp (-lam - μ * k)) * degreeCountFactor lam μ k = 1 :=
          mul_inv_cancel₀ (by linarith [hxk.2])
        linear_combination (-(Real.exp (-lam - μ * k) ^ m *
          ∏ x ∈ (Finset.univ : Finset (Fin K)).erase ⟨k, hkK⟩, degreeCountFactor lam μ (x : ℕ))) *
            this
      rw [hprod, ← Fin.prod_univ_eq_prod_range (fun j => degreeCountFactor lam μ j)]
      ring
  · have := (htend.div_const (∏' j, degreeCountFactor lam μ j)).const_mul
      ((1 - Real.exp (-lam - μ * k)) * Real.exp (-lam - μ * k) ^ m)
    rwa [div_self hP0, mul_one] at this

/-- **Eq. (A8)** (`peixoto2017:eqA8`). The mean of the geometric variable `n_k` of parameter
`x = e^{-λ - μk}` is the Bose-Einstein occupation `⟨n_k⟩ = 1/(e^{λ + μk} - 1)`, for `λ > 0`,
`μ ≥ 0`. The mean is `-∂ ln Z_k/∂λ` (`appendixA_hasSum_mean_of_hasDerivAt`), with
`Z_k = ∑_m e^{-(λ + μk) m} = 1/(1 - e^{-λ - μk})` of Eq. (A7). -/
theorem equationA8 {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) (k : ℕ) :
    HasSum (fun m : ℕ => (m : ℝ) *
        ((1 - Real.exp (-lam - μ * k)) * Real.exp (-lam - μ * k) ^ m))
      (1 / (Real.exp (lam + μ * k) - 1)) := by
  -- `⟨n_k⟩ = -∂ ln Z_k/∂λ`, with `ln Z_k = -ln(1 - e^{-λ - μk})` (Eq. (A7))
  obtain ⟨hx0, hx1⟩ := appendixA_x_mem hlam hμ k
  have hne : 1 - Real.exp (-lam - μ * k) ≠ 0 := by linarith
  have hZ0 : degreeCountFactor lam μ k ≠ 0 := inv_ne_zero hne
  have hD : HasDerivAt (fun l => Real.log (degreeCountFactor l μ k))
      (-(1 / (Real.exp (lam + μ * k) - 1))) lam := by
    have hfun : (fun l => Real.log (degreeCountFactor l μ k)) =
        fun l => -Real.log (1 - Real.exp (-l - μ * k)) := by
      funext l
      rw [degreeCountFactor, Real.log_inv]
    have hd : HasDerivAt (fun l => 1 - Real.exp (-l - μ * k)) (Real.exp (-lam - μ * k)) lam := by
      simpa using ((Real.hasDerivAt_exp (-lam - μ * k)).comp lam
        ((hasDerivAt_neg lam).sub_const (μ * k))).const_sub 1
    rw [hfun]
    convert (hd.log hne).neg using 1
    have hE : 1 < Real.exp (lam + μ * k) :=
      Real.one_lt_exp_iff.2 (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    have h1 : Real.exp (lam + μ * k) - 1 ≠ 0 := by linarith
    have h0 : Real.exp (lam + μ * k) ≠ 0 := (Real.exp_pos _).ne'
    rw [show -lam - μ * k = -(lam + μ * k) by ring, Real.exp_neg]
    field_simp
  have h := appendixA_hasSum_mean_of_hasDerivAt (fun m : ℕ => (m : ℝ)) (fun m => Nat.cast_nonneg m)
    (s := μ * k) (fun l => degreeCountFactor l μ k)
    (fun l hl => equationA7 hl hμ k) hlam hZ0 hD
  rw [neg_neg] at h
  convert h using 1
  funext m
  rw [show -(lam + μ * k) * (m : ℝ) = (-lam - μ * k) * m by ring, Real.exp_mul_natCast,
    degreeCountFactor, div_inv_eq_mul]
  ring

/-! ## Eqs. (A11)-(A14): the integrals -/

/-- The integrals of Eqs. (A11), (A12) and (A14) in general: for `s, λ, μ > 0`,
`∫_0^∞ k^{s-1} dk/(e^{λ + μk} - 1) = Γ(s) Li_s(e^{-λ})/μ^s`, from the integral representation of
the polylogarithm (`polylog_eq_integral`) at `z = e^{-λ}`, with the substitution `t = μk`. -/
theorem appendixA_integral_bose {s lam μ : ℝ} (hs : 0 < s) (hlam : 0 < lam) (hμ : 0 < μ) :
    ∫ k in Set.Ioi (0 : ℝ), k ^ (s - 1) / (Real.exp (lam + μ * k) - 1) =
      Real.Gamma s * polylog s (Real.exp (-lam)) / μ ^ s := by
  obtain ⟨hz0, hz1⟩ := appendixA_exp_neg_mem hlam
  have hz : |Real.exp (-lam)| < 1 := by rw [abs_of_pos hz0]; exact hz1
  have hP := polylog_eq_integral hs hz
  have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  set I := ∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t / Real.exp (-lam) - 1) with hI
  set g : ℝ → ℝ := fun t => (t / μ) ^ (s - 1) / (Real.exp t / Real.exp (-lam) - 1) with hg
  have hcomp : (fun k : ℝ => k ^ (s - 1) / (Real.exp (lam + μ * k) - 1)) = fun k => g (μ * k) := by
    funext k
    rw [hg]
    dsimp only
    rw [mul_div_cancel_left₀ k hμ.ne', ← Real.exp_sub]
    ring_nf
  have hsub := integral_comp_mul_left_Ioi g 0 hμ
  rw [mul_zero, smul_eq_mul] at hsub
  have hgI : ∫ t in Set.Ioi (0 : ℝ), g t = (μ ^ (s - 1))⁻¹ * I := by
    rw [hI, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hg]
    dsimp only
    rw [Real.div_rpow (le_of_lt ht) hμ.le]
    ring
  rw [hcomp, hsub, hgI]
  have hIval : I = Real.Gamma s * polylog s (Real.exp (-lam)) := by
    rw [hP, ← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul]
  rw [hIval, Real.rpow_sub_one hμ.ne']
  have : μ ^ s ≠ 0 := (Real.rpow_pos_of_pos hμ s).ne'
  field_simp

/-- **Eq. (A11)** (`peixoto2017:eq:lambda`).
`∫_0^∞ dk / (e^{λ + μk} - 1) = Li_1(e^{-λ}) / μ`, for `λ, μ > 0`. -/
theorem equationA11 {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    ∫ k in Set.Ioi (0 : ℝ), 1 / (Real.exp (lam + μ * k) - 1) =
      polylog 1 (Real.exp (-lam)) / μ := by
  have h := appendixA_integral_bose one_pos hlam hμ
  simp only [sub_self, Real.rpow_zero, Real.Gamma_one, Real.rpow_one, one_mul] at h
  exact h

/-- **Eq. (A12)** (`peixoto2017:eq:mu`).
`∫_0^∞ k dk / (e^{λ + μk} - 1) = Li_2(e^{-λ}) / μ²`, for `λ, μ > 0`. -/
theorem equationA12 {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    ∫ k in Set.Ioi (0 : ℝ), k / (Real.exp (lam + μ * k) - 1) =
      polylog 2 (Real.exp (-lam)) / μ ^ 2 := by
  have h := appendixA_integral_bose two_pos hlam hμ
  have hG : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [show (2 : ℝ) - 1 = 1 by norm_num, hG, one_mul, Real.rpow_two] at h
  simpa only [Real.rpow_one] using h

/-- **Eq. (A14)** (`peixoto2017:eqA14`).
`∫_0^∞ k² dk / (e^{λ + μk} - 1) = 2 Li_3(e^{-λ}) / μ³`, for `λ, μ > 0`. The paper prints
`Li_3(e^{-λ}) / (2μ³)`, which is false (`equationA14_printed_false`); this is the correct form
(the factor is `Γ(3) = 2`). -/
theorem equationA14 {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    ∫ k in Set.Ioi (0 : ℝ), k ^ 2 / (Real.exp (lam + μ * k) - 1) =
      2 * polylog 3 (Real.exp (-lam)) / μ ^ 3 := by
  have h := appendixA_integral_bose (s := 3) (by norm_num) hlam hμ
  have hG : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hμ3 : μ ^ (3 : ℝ) = μ ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [show (3 : ℝ) - 1 = 2 by norm_num, hG, hμ3] at h
  simpa only [Real.rpow_two] using h

/-- `Li_s(z) > 0` for `s ≥ 0` and `0 < z < 1`: a convergent series of positive terms. -/
private theorem appendixA_polylog_pos {s z : ℝ} (hs : 0 ≤ s) (hz0 : 0 < z) (hz1 : z < 1) :
    0 < polylog s z := by
  have hterm : ∀ n : ℕ, 0 < z ^ (n + 1) / ((n : ℝ) + 1) ^ s := fun n => by positivity
  have hsum : Summable fun n : ℕ => z ^ (n + 1) / ((n : ℝ) + 1) ^ s := by
    refine Summable.of_nonneg_of_le (fun n => (hterm n).le) (fun n => ?_)
      ((summable_geometric_of_lt_one hz0.le hz1).mul_left z)
    rw [pow_succ', div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ ((n : ℝ) + 1) ^ s :=
      Real.one_le_rpow (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) hs
    have h2 : 0 ≤ z * z ^ n := by positivity
    nlinarith
  exact hsum.tsum_pos (fun n => (hterm n).le) 0 (hterm 0)

/-- **Eq. (A14)** (`peixoto2017:eqA14`). The printed value `Li_3(e^{-λ}) / (2μ³)` of the integral
of `k² / (e^{λ + μk} - 1)` is wrong for every `λ, μ > 0`. -/
theorem equationA14_printed_false {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    ∫ k in Set.Ioi (0 : ℝ), k ^ 2 / (Real.exp (lam + μ * k) - 1) ≠
      polylog 3 (Real.exp (-lam)) / (2 * μ ^ 3) := by
  rw [equationA14 hlam hμ]
  have hL := appendixA_polylog_pos (s := 3) (by norm_num) (appendixA_exp_neg_mem hlam).1
    (appendixA_exp_neg_mem hlam).2
  have hμ3 : 0 < μ ^ 3 := by positivity
  intro h
  field_simp at h
  linarith

/-- **Appendix A** (`peixoto2017:appA:solve`). For `λ, μ > 0`, Eq. (A11),
`Li_1(e^{-λ}) / μ = N`, holds exactly when `e^{-λ} = 1 - e^{-Nμ}`. The paper prints the solution
`e^{-λ} = 1 - exp(-N/μ)`, which is false (`appA_solve_printed_false`); this is the correct
form. -/
theorem appA_solve {lam μ N : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    polylog 1 (Real.exp (-lam)) / μ = N ↔ Real.exp (-lam) = 1 - Real.exp (-(N * μ)) := by
  -- with `Li_1(z) = -ln(1 - z)` (Eq. (A11)), the equation is `ln(1 - e^{-λ}) = -Nμ`
  obtain ⟨hz0, hz1⟩ := appendixA_exp_neg_mem hlam
  have hz : |Real.exp (-lam)| < 1 := by rw [abs_of_pos hz0]; exact hz1
  have ha : 0 < 1 - Real.exp (-lam) := by linarith
  rw [polylog_one hz, div_eq_iff hμ.ne']
  constructor
  · intro h
    have : Real.log (1 - Real.exp (-lam)) = -(N * μ) := by linarith
    rw [← this, Real.exp_log ha]
    ring
  · intro h
    have : 1 - Real.exp (-lam) = Real.exp (-(N * μ)) := by linarith
    rw [this, Real.log_exp]
    ring

/-- **Appendix A** (`peixoto2017:appA:solve`). The printed solution `e^{-λ} = 1 - exp(-N/μ)` of
Eq. (A11) is wrong: for `μ = 2`, `N = 1` and `e^{-λ} = 1 - e^{-2}`, Eq. (A11) holds and
`1 - e^{-N/μ} = 1 - e^{-1/2} ≠ e^{-λ}`. -/
theorem appA_solve_printed_false :
    ∃ lam μ N : ℝ, 0 < lam ∧ 0 < μ ∧ polylog 1 (Real.exp (-lam)) / μ = N ∧
      Real.exp (-lam) ≠ 1 - Real.exp (-(N / μ)) := by
  have h2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have ha : 0 < 1 - Real.exp (-2) := by linarith
  have ha1 : 1 - Real.exp (-2) < 1 := by linarith [Real.exp_pos (-2)]
  have hlam : 0 < -Real.log (1 - Real.exp (-2)) := neg_pos.2 (Real.log_neg ha ha1)
  have hz : Real.exp (-(-Real.log (1 - Real.exp (-2)))) = 1 - Real.exp (-2) := by
    rw [neg_neg, Real.exp_log ha]
  refine ⟨-Real.log (1 - Real.exp (-2)), 2, 1, hlam, two_pos, ?_, ?_⟩
  · rw [appA_solve hlam two_pos, hz]
    norm_num
  · rw [hz]
    intro h
    have := Real.exp_injective (sub_right_injective h)
    norm_num at this

end Peixoto2017
