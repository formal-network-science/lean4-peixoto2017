module

public import Peixoto2017.Defs
public import Peixoto2017.Equivalence
public import Peixoto2017.External.Szekeres1951.Basic
public import Peixoto2017.External.ErdosLehner1941.Basic
public import Peixoto2017.External.HardyRamanujan1918.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.ZetaValues
import IntegerPartitions.Conjugation.Basic
import IntegerPartitions.Recurrence.Basic
import NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import Peixoto2017.Bridges

/-! # Peixoto 2017: the asymptotic claims of Sec. IV, the cost of the edge prior in Sec. V, and
the cited asymptotics of `q(m, n)` and `p(m)` in Sec. III C

**Sec. III C.** The asymptotic formulas that the paper cites for the number `q(m, n)` of
partitions of `m` into at most `n` parts (Eq. (29)) and the number `p(m) = q(m, m)` of partitions
of `m`: Szekeres's formula (Eqs. (31)-(34)), the formula of Erdős and Lehner for few parts
(Eq. (35), with its misprint corrected), their limit law near `n = (√(6m)/(2π)) ln m` (Eq. (36))
and the Hardy-Ramanujan formula (Eq. (38)). Each is the restatement, in the paper's notation, of
the source's theorem in `Peixoto2017.External`.

**Sec. IV.** Replacing `ln m!` by Stirling's `m ln m - m` turns the logarithm of the
microcanonical likelihood (3) into that of the canonical likelihood (46) at `θ_i = k_i/e_{b_i}`,
`λ_rs = e_rs` (`sec4_stirling`); the difference of the true logarithms is the signed sum of the
remainders `R(m) = ln m! - (m ln m - m)` of Stirling's formula, with
`R(m) = ½ ln(2πm) + O(1/m)`. The approximation of Eq. (60) of the log-ratio `ln Λ` of the marginal
likelihoods of the canonical models, with an explicit bound on its error; and the limits behind
the threshold `c > (2 ln 2)/B` and the order `B²` of Eq. (62).

**Sec. V.** The cost `-ln P(e) = ln ((B(B+1)/2  E))` of the uniform edge prior (40) in its regimes:
`(B²/2) ln E` when `ln B = o(ln E)`, and `E ln(B²/(2E))` when `B² ≫ E` (the paper prints the
first with the condition `B² ≫ E`).

Conventions are those of `Peixoto2017.Defs` and `Peixoto2017.Equivalence`; `Real.log 0 = 0`. -/

@[expose] public section

namespace Peixoto2017

open Finset Filter Real Asymptotics Topology
open scoped Nat

variable {N B : ℕ}

/-! ## Sec. III C: the asymptotics of `q(m, n)` and `p(m)` -/

/-- The package's `v(u)` is positive and solves the equation of Eq. (34). -/
private theorem szekeresV_spec {u : ℝ} (hu : 0 < u) :
    0 < Nat.szekeresV u ∧ Nat.szekeresV u =
      u * √(-Nat.szekeresV u ^ 2 / 2 - Real.dilog (1 - Real.exp (Nat.szekeresV u))) :=
  ⟨Nat.szekeresV_pos hu, Nat.szekeresV_eq_mul_sqrt_dilog_one_sub_exp hu⟩

/-- **Eq. (34)** (`peixoto2017:eq:v`). For every `u > 0`, the equation
`v = u √(-v²/2 - Li₂(1 - e^v))`, with the dilogarithm `Li₂(z) = -∫₀^z ln(1 - t)/t dt`
(`Real.dilog`, defined by this integral), has exactly one positive solution, `v(u)`: the package's
`Nat.szekeresV u` (External.Szekeres1951, `existsUnique_v`). -/
theorem equation34 {u : ℝ} (hu : 0 < u) :
    (0 < Nat.szekeresV u ∧ Nat.szekeresV u =
        u * √(-Nat.szekeresV u ^ 2 / 2 - Real.dilog (1 - Real.exp (Nat.szekeresV u)))) ∧
      ∀ v : ℝ, 0 < v → v = u * √(-v ^ 2 / 2 - Real.dilog (1 - Real.exp v)) →
        v = Nat.szekeresV u :=
  ⟨szekeresV_spec hu, fun _ hv hveq =>
    (External.Szekeres1951.existsUnique_v hu).unique ⟨hv, hveq⟩ (szekeresV_spec hu)⟩

/-- **Eq. (32)** (`peixoto2017:eq32`). Szekeres's
`f(u) = v/(2^{3/2} π u) [1 - (1 + u²/2) e^{-v}]^{-1/2}`, with `v` the solution of Eq. (34) at
`u > 0`, is the package's `Nat.szekeresF u`. -/
theorem equation32 {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hveq : v = u * √(-v ^ 2 / 2 - Real.dilog (1 - Real.exp v))) :
    Nat.szekeresF u =
      v / (2 ^ (3 / 2 : ℝ) * π * u) * (1 - (1 + u ^ 2 / 2) * Real.exp (-v)) ^ (-1 / 2 : ℝ) := by
  rw [(equation34 hu).2 v hv hveq]
  rfl

/-- **Eq. (33)** (`peixoto2017:eq33`). Szekeres's `g(u) = 2v/u - u ln(1 - e^{-v})`, with `v` the
solution of Eq. (34) at `u > 0`, is the package's `Nat.szekeresG u`. -/
theorem equation33 {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hveq : v = u * √(-v ^ 2 / 2 - Real.dilog (1 - Real.exp v))) :
    Nat.szekeresG u = 2 * v / u - u * Real.log (1 - Real.exp (-v)) := by
  rw [(equation34 hu).2 v hv hveq]
  rfl

/-- **Eq. (31)** (`peixoto2017:eq:q-approx`). Szekeres's formula
`q(m, n) ≈ (f(u)/m) exp(√m g(u))`, `u = n/√m`, "for large values of `m`" and "for values of
`n ≥ m^{1/6}`", in the precise form of its sources (Szekeres 1951, 1953; Canfield 1997,
External.Szekeres1951, `szekeres`): for every `ε > 0`, uniformly for `n ≥ m^{1/6}`, the exponent
is exact up to an error `O(m^{-1/6+ε})`. In particular the ratio of `q(m, n)` to the formula tends
to `1` as `m → ∞`, uniformly in `n ≥ m^{1/6}`. `f` and `g` are those of Eqs. (32)-(33) with the
`v` of Eq. (34).

Proof: the cited formula, proved by Canfield's argument (from the recurrence of `q(m, n)`, an
induction on `m` that controls the error of the formula), with the package's `v` solving Eq. (34)
(`External.Szekeres1951.szekeres`). -/
theorem equation31 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → (m : ℝ) ^ (1 / 6 : ℝ) ≤ n →
      ∃ E : ℝ, |E| ≤ C * (m : ℝ) ^ (-1 / 6 + ε) ∧
        (restrictedPartitionCount m n : ℝ) =
          Nat.szekeresF (n / √m) / m * Real.exp (√m * Nat.szekeresG (n / √m) + E) :=
  External.Szekeres1951.szekeres (fun _ hu => szekeresV_spec hu) hε

/-- **Eq. (35)** (`peixoto2017:eq:erdos-lehner`). For few parts, `q(m, n) ≈ C(m - 1, n - 1)/n!`
uniformly for `n ≪ m^{1/3}`, in the precise form of Erdős and Lehner (1941, Theorem 4.1;
External.ErdosLehner1941, `fewParts`): for every `ε > 0` the ratio is within `ε` of `1` once `m`
is large and `n³/m` is small. Correction of a misprint: the paper prints `C(m - 1, n - 1)/m!`;
the denominator is `n!`, the number of orders of `n` distinct parts (`equation35_printed`).

Proof: the cited theorem, proved by Erdős and Lehner's argument (their Lemmas 4.2 to 4.5), with
Canfield's count of the compositions with a repeated part (`External.ErdosLehner1941.fewParts`). -/
theorem equation35 {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → 1 ≤ n → (n : ℝ) ^ 3 ≤ δ * m →
      |(restrictedPartitionCount m n : ℝ) / ((m - 1).choose (n - 1) / (n ! : ℝ)) - 1| ≤ ε :=
  External.ErdosLehner1941.fewParts hε

/-- **Eq. (35)** (`peixoto2017:eq:erdos-lehner`). The paper prints `q(m, n) ≈ C(m - 1, n - 1)/m!`,
which is false: at `n = 1`, `q(m, 1) = 1` while `C(m - 1, 0)/m! = 1/m!`, so that the ratio is `m!`,
which tends to infinity. -/
theorem equation35_printed :
    Tendsto (fun m : ℕ => (restrictedPartitionCount m 1 : ℝ) /
      ((m - 1).choose (1 - 1) / (m ! : ℝ))) atTop atTop := by
  have h : ∀ m : ℕ, (restrictedPartitionCount m 1 : ℝ) / ((m - 1).choose (1 - 1) / (m ! : ℝ)) =
      (m ! : ℝ) := fun m => by
    rw [restrictedPartitionCount_eq, Nat.partitionNumberAtMost_one_right]
    simp
  simp only [h]
  refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast Nat.self_le_factorial m

/-- **Eq. (36)** (`peixoto2017:eq36`). `q(m, n) ≈ p(m) exp(-(√(6m)/π) e^{-π n/√(6m)})`, with
`p(m) = q(m, m)`, in the precise form that its source proves (Erdős and Lehner 1941, Theorem 1.1;
External.ErdosLehner1941, `limitLaw`): along any `n(m)` with
`(n(m) - (√(6m)/(2π)) ln m)/√m → x`, the ratio of the two sides tends to `1` (both `q(m, n)/p(m)`
and the exponential factor tend to `exp(-(√6/π) e^{-π x/√6})`).

The paper states the approximation "as long as `n ≫ √m`". No fixed multiple of `√m` suffices:
at `n = c√m`, by Eqs. (31) and (38), the logarithm of the ratio is
`√m D(c) + ln(4√3 f(c)) + o(1)` with `D(c) = g(c) - π √(2/3) + (√6/π) e^{-π c/√6}`, and
numerically `D(c) < 0` for every `c > 0` (`D(1) ≈ -0.135`, `D(2) ≈ -0.0143`,
`D(4) ≈ -1.7 ⋅ 10⁻⁴`, `D(8) ≈ -1.9 ⋅ 10⁻⁸`), so that the ratio tends to `0` (exact values at
`n = ⌊√m⌋`: log-ratio `-4.36, -8.505, -13.38` at `m = 10³, 4 ⋅ 10³, 10⁴`; `equation36_printed`).
In the paper's use, Eq. (39), `n` is proportional to `m`, far above the window of the source,
where the ratio tends to `1`.

Proof: the cited limit law, proved by Erdős and Lehner's argument (the sieve over the distinct
parts larger than `n`, with Bonferroni's inequalities and the Hardy-Ramanujan formula;
`External.ErdosLehner1941.limitLaw`), with `C = π √(2/3)`, `2/C = √6/π`, `C/2 = π/√6` and
`p(m) = q(m, m)`; the exponential factor tends to the same limit. -/
theorem equation36 {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun m : ℕ => ((k m : ℝ) - √(6 * m) / (2 * π) * Real.log m) / √m) atTop
      (𝓝 x)) :
    Tendsto (fun m : ℕ => (restrictedPartitionCount m (k m) : ℝ) /
        ((restrictedPartitionCount m m : ℝ) *
          Real.exp (-(√(6 * m) / π) * Real.exp (-(π * k m / √(6 * m)))))) atTop (𝓝 1) := by
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = π * √(2 / 3) := ⟨_, rfl⟩
  have hC : 0 < C := hCdef ▸ mul_pos pi_pos (Real.sqrt_pos.2 (by norm_num))
  have key : C * √6 = 2 * π := by
    rw [hCdef, mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
      show (2 / 3 : ℝ) * 6 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have h6 : (0 : ℝ) < √6 := Real.sqrt_pos.2 (by norm_num)
  set y : ℕ → ℝ := fun m => ((k m : ℝ) - C⁻¹ * √m * Real.log m) / √m with hy
  have hky : Tendsto y atTop (𝓝 x) := by
    refine hk.congr fun m => ?_
    simp only [hy]
    congr 2
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    field_simp
    linear_combination (√(m : ℝ) * Real.log m) * key
  have hq := External.ErdosLehner1941.limitLaw (k := k) (x := x) (hCdef ▸ hky)
  rw [← hCdef] at hq
  have hF : Tendsto (fun m : ℕ => Real.exp (-(2 / C) * Real.exp (-C * y m / 2))) atTop
      (𝓝 (Real.exp (-(2 / C) * Real.exp (-C * x / 2)))) :=
    (Real.continuous_exp.tendsto _).comp
      ((((Real.continuous_exp.tendsto _).comp ((hky.const_mul (-C)).div_const 2)).const_mul
        (-(2 / C))))
  have hFeq : ∀ᶠ m : ℕ in atTop, Real.exp (-(2 / C) * Real.exp (-C * y m / 2)) =
      Real.exp (-(√(6 * m) / π) * Real.exp (-(π * k m / √(6 * m)))) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm'
    have hlog : Real.log m = 2 * Real.log √(m : ℝ) := by
      rw [Real.log_sqrt hm'.le]; ring
    have hexp : -C * y m / 2 = -(π * k m / √(6 * m)) + Real.log √(m : ℝ) := by
      simp only [hy]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), hlog]
      field_simp
      linear_combination (-(k m : ℝ)) * key
    rw [hexp, Real.exp_add, Real.exp_log hs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    congr 1
    field_simp
    linear_combination key
  have hL : Real.exp (-(2 / C) * Real.exp (-C * x / 2)) ≠ 0 := (Real.exp_pos _).ne'
  have hlim := hq.div (hF.congr' hFeq) hL
  rw [div_self hL] at hlim
  refine hlim.congr fun m => ?_
  simp only [Pi.div_apply]
  rw [restrictedPartitionCount_eq, restrictedPartitionCount_eq, Nat.partitionNumberAtMost_self,
    div_div]

/-- The multiplicities of the parts `1, …, n` determine a partition of `m` whose parts are all at
most `n`. -/
private theorem eq36_count_injOn (m n : ℕ) :
    Set.InjOn (fun (p : m.Partition) (i : Fin n) ↦ p.parts.count ((i : ℕ) + 1))
      (Nat.Partition.restricted m (· ≤ n) : Set m.Partition) := by
  intro p hp q hq h
  have hp' : ∀ a ∈ p.parts, a ≤ n := by
    simpa [Nat.Partition.restricted] using hp
  have hq' : ∀ a ∈ q.parts, a ≤ n := by
    simpa [Nat.Partition.restricted] using hq
  ext1
  refine Multiset.ext.2 fun a ↦ ?_
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Multiset.count_eq_zero.2 fun h ↦ (p.parts_pos h).ne' rfl,
      Multiset.count_eq_zero.2 fun h ↦ (q.parts_pos h).ne' rfl]
  rcases le_or_gt a n with han | han
  · have := congrFun h ⟨a - 1, by omega⟩
    simp only [Nat.sub_add_cancel ha] at this
    exact this
  · rw [Multiset.count_eq_zero.2 fun h ↦ (hp' _ h).not_gt han,
      Multiset.count_eq_zero.2 fun h ↦ (hq' _ h).not_gt han]

/-- A partition of `m` whose parts are all at most `n` is the sum of its parts `i + 1`, `i < n`,
each counted with its multiplicity. -/
private theorem eq36_sum_count {m n : ℕ} {p : m.Partition} (hp : ∀ a ∈ p.parts, a ≤ n) :
    ∑ i : Fin n, ((i : ℕ) + 1) * p.parts.count ((i : ℕ) + 1) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i + 1) * p.parts.count (i + 1)) n]
  have h := Finset.sum_multiset_count_of_subset p.parts (range (n + 1)) fun a ha ↦
    mem_range.2 (Nat.lt_succ_of_le (hp a (Multiset.mem_toFinset.1 ha)))
  rw [sum_range_succ', p.parts_sum] at h
  simpa [mul_comm] using h.symm

/-- `q(m, n) x^m ≤ ∏_{k=1}^{n} (1 - x^k)⁻¹` for `0 ≤ x < 1`: by conjugation, `q(m, n)` counts the
partitions of `m` whose parts are all at most `n`; each factor is at least `∑_{j ≤ m} x^(kj)`, and
the expanded product of these sums has nonnegative terms, among them a term `x^m` for each such
partition, indexed by the multiplicities of its parts `1, …, n`. -/
private theorem eq36_partitionNumberAtMost_mul_pow_le_prod {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (m n : ℕ) :
    (Nat.partitionNumberAtMost m n : ℝ) * x ^ m ≤ ∏ k ∈ Icc 1 n, (1 - x ^ k)⁻¹ := by
  have hgeom : ∀ k ∈ Icc 1 n, ∑ j ∈ range (m + 1), (x ^ k) ^ j ≤ (1 - x ^ k)⁻¹ := fun k hk ↦
    sum_le_hasSum _ (fun j _ ↦ by positivity) (hasSum_geometric_of_lt_one (by positivity)
      (pow_lt_one₀ hx0 hx1 (by have := (mem_Icc.1 hk).1; omega)))
  refine le_trans ?_ (prod_le_prod₀ (fun k _ ↦ by positivity) hgeom)
  rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    ← Fin.prod_univ_eq_prod_range (fun i ↦ ∑ j ∈ range (m + 1), (x ^ (1 + i)) ^ j), prod_univ_sum]
  set R := Nat.Partition.restricted m (· ≤ n)
  set mult : m.Partition → Fin n → ℕ := fun p i ↦ p.parts.count ((i : ℕ) + 1)
  have hR : ∀ p ∈ R, ∀ a ∈ p.parts, a ≤ n := fun p hp ↦ by
    simpa [R, Nat.Partition.restricted] using hp
  have hmem : ∀ p, mult p ∈ Fintype.piFinset fun _ : Fin n ↦ range (m + 1) := fun p ↦ by
    refine Fintype.mem_piFinset.2 fun i ↦ mem_range.2 (Nat.lt_succ_of_le ?_)
    refine (Multiset.count_le_card _ _).trans ?_
    have h := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun x hx ↦ p.parts_pos hx
    simpa [p.parts_sum] using h
  have hval : ∀ p ∈ R, ∏ i : Fin n, (x ^ (1 + (i : ℕ))) ^ mult p i = x ^ m := fun p hp ↦ by
    simp_rw [← pow_mul]
    rw [prod_pow_eq_pow_sum]
    congr 1
    simpa [mult, add_comm 1] using eq36_sum_count (hR p hp)
  rw [Nat.partitionNumberAtMost_eq_card_restricted]
  calc (#R : ℝ) * x ^ m = ∑ p ∈ R, x ^ m := by
        rw [sum_const, nsmul_eq_mul]
    _ = ∑ f ∈ R.image mult, ∏ i : Fin n, (x ^ (1 + (i : ℕ))) ^ f i := by
        rw [sum_image fun p hp q hq h ↦ eq36_count_injOn m n hp hq h]
        exact sum_congr rfl fun p hp ↦ (hval p hp).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun p _ ↦ hmem p)
        fun _ _ _ ↦ by positivity

/-- `∑_{k=1}^{n} e^{-ak} ≤ (1 - e^{-an})/a` for `a > 0`: the sum is `y (1 - y^n)/(1 - y)` with
`y = e^{-a}`, and `y/(1 - y) = 1/(e^a - 1) ≤ 1/a`. -/
private theorem eq36_sum_exp_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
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

/-- `ln ∏_{k=1}^{n} (1 - e^{-δk})⁻¹ ≤ (π²/6 - ∑_{j=1}^{3} e^{-j}/j²)/δ` for `δ > 0` and
`n δ ≤ 1`: the logarithm is `∑_{j ≥ 1} (1/j) ∑_{k=1}^{n} e^{-jδk}`, the inner sums are at most
`(1 - e^{-j})/(jδ)` (`eq36_sum_exp_le`, with `jδn ≤ j`), and
`∑_{j ≥ 1} (1 - e^{-j})/j² = π²/6 - ∑_{j ≥ 1} e^{-j}/j²` (`hasSum_zeta_two`). -/
private theorem eq36_log_prod_le {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : n * δ ≤ 1) :
    Real.log (∏ k ∈ Icc 1 n, (1 - Real.exp (-δ) ^ k)⁻¹) ≤
      (π ^ 2 / 6 - ∑ j ∈ range 3, Real.exp (-((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2) / δ := by
  set x := Real.exp (-δ) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hxk : ∀ k ∈ Icc 1 n, x ^ k < 1 := fun k hk ↦
    pow_lt_one₀ hx0.le hx1 (by have := (mem_Icc.1 hk).1; omega)
  rw [Real.log_prod fun k hk ↦ inv_ne_zero (by linarith [hxk k hk])]
  simp_rw [Real.log_inv]
  have hlog : ∀ k ∈ Icc 1 n,
      HasSum (fun j : ℕ ↦ (x ^ k) ^ (j + 1) / (j + 1)) (-Real.log (1 - x ^ k)) := fun k hk ↦
    Real.hasSum_pow_div_log_of_abs_lt_one
      (by rw [abs_of_nonneg (by positivity)]; exact hxk k hk)
  have hzeta : HasSum (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using h
  set h : ℕ → ℝ := fun j ↦ Real.exp (-((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 with hh
  have hh0 : ∀ j, 0 ≤ h j := fun j ↦ by positivity
  have hhs : Summable h := Summable.of_nonneg_of_le hh0 (fun j ↦ by
    simp only [hh]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      (by positivity))
    hzeta.summable
  have hg : HasSum (fun j : ℕ ↦ (1 / ((j : ℝ) + 1) ^ 2 - h j) / δ)
      ((π ^ 2 / 6 - ∑' j, h j) / δ) := (hzeta.sub hhs.hasSum).div_const δ
  have hL : ∑ j ∈ range 3, h j ≤ ∑' j, h j := hhs.sum_le_tsum _ fun j _ ↦ hh0 j
  refine (hasSum_le (fun j ↦ ?_) (hasSum_sum hlog) hg).trans
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  -- the term `j`: `∑_k (x^k)^(j+1)/(j+1) ≤ (1 - e^{-(j+1)})/((j+1)² δ)`
  have hj : (0 : ℝ) < j + 1 := by positivity
  set a := ((j : ℝ) + 1) * δ with ha
  have ha0 : 0 < a := mul_pos hj hδ
  have hxa : ∀ k : ℕ, (x ^ k) ^ (j + 1) = Real.exp (-a) ^ k := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hx, ← Real.exp_natCast_mul, ha]
    push_cast
    ring_nf
  have hS := eq36_sum_exp_le ha0 n
  have hn' : Real.exp (-((j : ℝ) + 1)) ≤ Real.exp (-a) ^ n := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    rw [ha]
    nlinarith
  calc ∑ k ∈ Icc 1 n, (x ^ k) ^ (j + 1) / ((j : ℝ) + 1)
      = (∑ k ∈ Icc 1 n, Real.exp (-a) ^ k * a) / (a * ((j : ℝ) + 1)) := by
        rw [sum_div]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [hxa]
        field_simp
    _ ≤ (1 - Real.exp (-((j : ℝ) + 1))) / (a * ((j : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (1 / ((j : ℝ) + 1) ^ 2 - h j) / δ := by
        simp only [hh, ha]
        field_simp

/-- `q(m, n) ≤ exp((1 + π²/6 - ∑_{j=1}^{3} e^{-j}/j²) √m)` for `m ≥ 1` and `n ≤ √m`: the
generating-function bound at `x = e^{-1/√m}` (`eq36_partitionNumberAtMost_mul_pow_le_prod`,
`eq36_log_prod_le`), with `x^m = e^{-√m}`. -/
private theorem eq36_partitionNumberAtMost_le {m n : ℕ} (hm : 0 < m) (hn : (n : ℝ) ≤ √m) :
    (Nat.partitionNumberAtMost m n : ℝ) ≤ Real.exp ((1 + π ^ 2 / 6 -
      ∑ j ∈ range 3, Real.exp (-((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2) * √m) := by
  set K := π ^ 2 / 6 - ∑ j ∈ range 3, Real.exp (-((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 with hK
  set s := √(m : ℝ) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hs2 : s * s = m := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hδ : 0 < 1 / s := by positivity
  have hnδ : n * (1 / s) ≤ 1 := by rwa [mul_one_div, div_le_one hs]
  set x := Real.exp (-(1 / s)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hprod : 0 < ∏ k ∈ Icc 1 n, (1 - x ^ k)⁻¹ := prod_pos fun k hk ↦
    inv_pos.2 (by linarith [pow_lt_one₀ (n := k) hx0.le hx1 (by have := (mem_Icc.1 hk).1; omega)])
  have h1 := eq36_partitionNumberAtMost_mul_pow_le_prod hx0.le hx1 m n
  have h2 := (Real.log_le_iff_le_exp hprod).1 (eq36_log_prod_le hδ hnδ)
  have hxm : x ^ m * Real.exp s = 1 := by
    rw [hx, ← Real.exp_natCast_mul, ← Real.exp_add, ← hs2]
    rw [show s * s * -(1 / s) + s = 0 by field_simp; ring, Real.exp_zero]
  have hKs : K / (1 / s) = K * s := by field_simp
  calc (Nat.partitionNumberAtMost m n : ℝ)
      = (Nat.partitionNumberAtMost m n : ℝ) * x ^ m * Real.exp s := by
        rw [mul_assoc, hxm, mul_one]
    _ ≤ Real.exp (K / (1 / s)) * Real.exp s :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_add, hKs, hK]
        ring_nf

/-- The numerical constants of `equation36_printed`:
`1 + π²/6 - (e^{-1} + e^{-2}/4 + e^{-3}/9) + (√6/π)/3.52 - π √6/3 ≤ -1/10` (the left side is
about `-0.1059`). -/
private theorem eq36_constants :
    1 + π ^ 2 / 6 - ∑ j ∈ range 3, Real.exp (-((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 +
      √6 / π / 3.52 - π * √6 / 3 ≤ -1 / 10 := by
  set u := Real.exp (-1) with hu
  have hsum : ∑ j ∈ range 3, Real.exp (-((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 =
      u + u ^ 2 / 4 + u ^ 3 / 9 := by
    simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [hu, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    norm_num
  have hu1 : u * Real.exp 1 = 1 := by rw [hu, ← Real.exp_add]; norm_num
  have hu0 : 0 < u := Real.exp_pos _
  have hu2 : (0.3678794 : ℝ) ≤ u := by nlinarith [Real.exp_one_lt_d9]
  have hL : (0.407245 : ℝ) ≤ u + u ^ 2 / 4 + u ^ 3 / 9 := by nlinarith
  have hπ2 : π ^ 2 / 6 ≤ 1.6449345 := by nlinarith [Real.pi_lt_d6, Real.pi_pos]
  have h6l : (2.449489 : ℝ) < √6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h6u : √6 < 2.44949 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hq : √6 / π / 3.52 ≤ 0.221505 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d6]
  have hp : (2.565098 : ℝ) ≤ π * √6 / 3 := by
    nlinarith [Real.pi_gt_d6]
  rw [hsum]
  linarith

/-- `T = (√(6m)/π) e^{-π n/√(6m)} ≤ ((√6/π)/3.52) √m` for `√m ≥ 200` and `n > √m - 1`: then
`π n/√(6m) ≥ 1.2697` and `e^{1.2697} ≥ 3.52`. -/
private theorem eq36_exponent_le {m n : ℕ} (hs : 200 ≤ √(m : ℝ)) (hn : √(m : ℝ) < n + 1) :
    √(6 * m) / π * Real.exp (-(π * n / √(6 * m))) ≤ √6 / π / 3.52 * √(m : ℝ) := by
  set s := √(m : ℝ)
  have h6 : √(6 * (m : ℝ)) = √6 * s := Real.sqrt_mul (by norm_num) _
  have h6l : (2.449489 : ℝ) < √6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h6u : √6 < 2.44949 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 < s := by linarith
  have hy : (1.2697 : ℝ) ≤ π * n / √(6 * m) := by
    rw [h6, le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d6, Real.pi_pos]
  have hexp : (3.52 : ℝ) ≤ Real.exp 1.2697 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have hE : Real.exp (-(π * n / √(6 * m))) ≤ 1 / 3.52 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) (hexp.trans (Real.exp_le_exp.2 hy))
  rw [h6]
  calc √6 * s / π * Real.exp (-(π * n / (√6 * s))) ≤ √6 * s / π * (1 / 3.52) := by
        rw [← h6]
        exact mul_le_mul_of_nonneg_left hE (by positivity)
    _ = √6 / π / 3.52 * s := by ring

/-- **Eq. (36)** (`peixoto2017:eq36`), counterexample to the printed range "as long as
`n ≫ √m`". At `n = ⌊√m⌋` the ratio of `q(m, n)` to the right-hand side
`p(m) exp(-(√(6m)/π) e^{-π n/√(6m)})` of Eq. (36) tends to `0`. By Eqs. (31) and (38), the
logarithm of the ratio at `n = u√m` is `√m D(u) + ln(4√3 f(u)) + o(1)`, uniformly for `u` in a
compact subset of `(0, ∞)`, with `D(u) = g(u) - π √(2/3) + (√6/π) e^{-π u/√6}` and `f`, `g` those
of Eqs. (32)-(33); here `u → 1` and `D(1) ≈ -0.1347`. Exact values of the log-ratio:
`-4.36, -8.505, -13.38, -19.09, -26.86` at `m = 10³, 4 ⋅ 10³, 10⁴, 2 ⋅ 10⁴, 4 ⋅ 10⁴`, about
`-0.134 √m`.

No multiple of `√m` suffices (`D(c) < 0` for every `c` tested, `equation36`), and numerically
`|D(u)|` decreases only like `e^{-2πu/√6}` times a factor of order `u²` (`D(12) ≈ -1.4 ⋅ 10⁻¹²`),
so that the ratio tends to `0` also when `n/√m → ∞` more slowly than `(√6/(4π)) ln m`.

Proof (an elementary saddle-point bound, in place of Szekeres's formula): by conjugation,
`q(m, n)` counts the partitions of `m` into parts at most `n`, so that
`q(m, n) x^m ≤ ∏_{k=1}^{n} (1 - x^k)⁻¹` for `0 ≤ x < 1`. At `x = e^{-1/√m}`, expanding
`-ln(1 - x^k) = ∑_{j ≥ 1} x^{jk}/j` and summing the geometric series in `k` gives, for `n ≤ √m`,
`∑_{k ≤ n} -ln(1 - x^k) ≤ √m ∑_{j ≥ 1} (1 - e^{-j})/j² ≤ √m (π²/6 - e^{-1} - e^{-2}/4 - e^{-3}/9)`,
so that `ln q(m, ⌊√m⌋) ≤ c₁ √m` with `c₁ = 1 + π²/6 - e^{-1} - e^{-2}/4 - e^{-3}/9 < 2.2377`.
In the denominator, `p(m) ≥ c e^{π √(2m/3)}/(4√3 m)` for large `m` by the Hardy-Ramanujan
formula (Eq. (38)), and `⌊√m⌋ > √m - 1` gives
`(√(6m)/π) e^{-π ⌊√m⌋/√(6m)} ≤ ((√6/π)/3.52) √m` once `√m ≥ 200`. As
`π √(2/3) - (√6/π)/3.52 > 2.3435`, the ratio is at most `C m e^{-√m/10}`. -/
theorem equation36_printed :
    Tendsto (fun m : ℕ => (restrictedPartitionCount m ⌊√(m : ℝ)⌋₊ : ℝ) /
        ((restrictedPartitionCount m m : ℝ) *
          Real.exp (-(√(6 * m) / π) * Real.exp (-(π * ⌊√(m : ℝ)⌋₊ / √(6 * m)))))) atTop
      (𝓝 0) := by
  obtain ⟨C, hC, hCw⟩ :=
    External.HardyRamanujan1918.partitionNumber_isEquivalent.isBigO_symm.exists_pos
  set c₁ := 1 + π ^ 2 / 6 - ∑ j ∈ range 3, Real.exp (-((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2
    with hc₁
  set c₂ := √6 / π / 3.52 with hc₂
  have hconst : c₁ + c₂ - π * √6 / 3 ≤ -1 / 10 := eq36_constants
  set K := 4 * √3 * C with hK
  have hsqrt : Tendsto (fun m : ℕ => √(m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun m : ℕ => K * ((m : ℝ) * Real.exp (-(√(m : ℝ) / 10)))) atTop
      (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (hsqrt.atTop_div_const (by norm_num : (0 : ℝ) < 10))).const_mul (100 * K)
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ hlim
  filter_upwards [hCw.bound, hsqrt.eventually_ge_atTop 200] with m hHR hs
  set s := √(m : ℝ) with hs_def
  set n := ⌊s⌋₊ with hn_def
  have hs0 : 0 < s := by linarith
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [s, h] at hs0
    · exact h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn_le : (n : ℝ) ≤ s := Nat.floor_le hs0.le
  have hn_gt : s < n + 1 := Nat.lt_floor_add_one s
  have hq : (restrictedPartitionCount m n : ℝ) ≤ Real.exp (c₁ * s) := by
    rw [restrictedPartitionCount_eq]
    exact eq36_partitionNumberAtMost_le hm hn_le
  have hT := eq36_exponent_le (m := m) (n := n) hs hn_gt
  set T := √(6 * m) / π * Real.exp (-(π * n / √(6 * m))) with hT_def
  set HR := Real.exp (π * √(2 * m / 3)) / (4 * √3 * m) with hHR_def
  have hHR0 : 0 < HR := by positivity
  have hpp : (restrictedPartitionCount m m : ℝ) = Nat.partitionNumber m := by
    rw [restrictedPartitionCount_eq, Nat.partitionNumberAtMost_self]
  have hHRp : HR ≤ C * (restrictedPartitionCount m m : ℝ) := by
    rw [hpp]
    simpa [Real.norm_eq_abs, abs_of_pos hHR0] using hHR
  have hp0 : 0 < (restrictedPartitionCount m m : ℝ) := by
    by_contra h
    push Not at h
    nlinarith
  have h23 : √(2 * (m : ℝ) / 3) = √6 / 3 * s := by
    rw [show 2 * (m : ℝ) / 3 = (√6 / 3) ^ 2 * m by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hinv : 1 / (restrictedPartitionCount m m : ℝ) ≤ C / HR := by
    rw [div_le_div_iff₀ hp0 hHR0]
    linarith
  calc (restrictedPartitionCount m n : ℝ) / ((restrictedPartitionCount m m : ℝ) *
        Real.exp (-(√(6 * m) / π) * Real.exp (-(π * n / √(6 * m)))))
      = (restrictedPartitionCount m n : ℝ) * Real.exp T *
          (1 / (restrictedPartitionCount m m : ℝ)) := by
        rw [neg_mul, ← hT_def, Real.exp_neg]
        field_simp
    _ ≤ Real.exp (c₁ * s) * Real.exp (c₂ * s) * (C / HR) := by
        refine mul_le_mul (mul_le_mul hq (Real.exp_le_exp.2 hT) (by positivity) (by positivity))
          hinv (by positivity) (by positivity)
    _ = K * (m * Real.exp ((c₁ + c₂ - π * √6 / 3) * s)) := by
        rw [hHR_def, h23, hK]
        rw [show (c₁ + c₂ - π * √6 / 3) * s = c₁ * s + c₂ * s - π * (√6 / 3 * s) by ring,
          Real.exp_sub, Real.exp_add]
        field_simp
    _ ≤ K * (m * Real.exp (-(s / 10))) := by
        gcongr
        nlinarith

/-- **Eq. (38)** (`peixoto2017:eq:hardy-ramanujan`). The Hardy-Ramanujan formula
`p(m) ≈ (1/(4√3 m)) exp(π √(2m/3))`, `p(m) = q(m, m)`, as an asymptotic equivalence
(Hardy and Ramanujan 1918, (1.41); External.HardyRamanujan1918, `partitionNumber_isEquivalent`).

Proof: the cited formula, proved by the saddle-point method of Flajolet and Sedgewick (2009,
Section VIII.6) with the bound of Brassesco and Meyroneinc (2020) off the central arc, not by Hardy
and Ramanujan's argument (`External.HardyRamanujan1918.partitionNumber_isEquivalent`), with
`q(m, m) = p(m)`. -/
theorem equation38 :
    (fun m : ℕ => (restrictedPartitionCount m m : ℝ)) ~[atTop]
      fun m => 1 / (4 * √3 * m) * Real.exp (π * √(2 * m / 3)) := by
  have h : (fun m : ℕ => (restrictedPartitionCount m m : ℝ)) =
      fun m => (Nat.partitionNumber m : ℝ) := by
    funext m
    rw [restrictedPartitionCount_eq, Nat.partitionNumberAtMost_self]
  rw [h]
  convert External.HardyRamanujan1918.partitionNumber_isEquivalent using 2 with m
  rw [one_div_mul_eq_div]

/-! ## Sec. IV: the remainder of Stirling's formula -/

/-- The remainder of Stirling's formula, `R(m) = ln m! - (m ln m - m)`. -/
noncomputable def stirlingRemainder (m : ℕ) : ℝ :=
  Real.log (m ! : ℝ) - stirlingLog m

/-- **Sec. IV** (`peixoto2017:sec4:stirling`). The difference between the logarithm of the
microcanonical likelihood of Eq. (3) and that of the canonical likelihood of Eq. (46) at
`θ_i = k_i/e_{b_i}`, `λ_rs = e_rs` is the signed sum of the remainders of Stirling's formula at
the counts whose factorials `sec4_stirling` replaces:
`∑_i R(k_i) - ∑_r R(e_r) + ∑_{r<s} R(e_rs) + ∑_r R(e_rr/2)`.

The paper says that the first likelihood "approaches" the second, which "only holds if the edge
counts between groups as well as the degrees of the nodes become sufficiently large". Precisely:
`R(m) = ½ ln(2πm) + O(1/m)` for `m ≥ 1` (`stirlingRemainder_bounds`), negligible against the
term `m ln m - m` that it corrects only when `m` is large (`stirlingRemainder_isLittleO`;
`R(1) = 1 = -(1 ln 1 - 1)`). The difference itself does not vanish: it is of the order of the sum
of the logarithms of the counts. What agrees for large counts is the leading order of the two
log-likelihoods, of the order of the sum of `m ln m` over the counts; their ratio is the
exponential of this sum of remainders. -/
theorem sec4_stirling_remainder (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B) :
    Real.log (likelihood (degree A) (blockEdges A b) b A) -
        Real.log (canonicalLikelihood A b
          (fun i => (degree A i : ℝ) / (edgeTotal (blockEdges A b) (b i) : ℝ))
          (fun r s => (blockEdges A b r s : ℝ))) =
      ∑ i, stirlingRemainder (degree A i) -
          ∑ r, stirlingRemainder (edgeTotal (blockEdges A b) r) +
        ∑ r, ∑ s ∈ Ioi r, stirlingRemainder (blockEdges A b r s) +
        ∑ r, stirlingRemainder (blockEdges A b r r / 2) := by
  rw [← logLikelihoodWith_logFactorial A hA b, ← sec4_stirling A hA b]
  unfold logLikelihoodWith stirlingRemainder
  simp only [sum_sub_distrib, sum_add_distrib]
  ring

/-- **Sec. IV** (`peixoto2017:sec4:stirling`). Stirling's formula with Robbins's bound on its
remainder: for `m ≥ 1`, `0 ≤ R(m) - ½ ln(2πm) ≤ 1/(12m)`. -/
theorem stirlingRemainder_bounds {m : ℕ} (hm : m ≠ 0) :
    0 ≤ stirlingRemainder m - Real.log (2 * π * m) / 2 ∧
      stirlingRemainder m - Real.log (2 * π * m) / 2 ≤ 1 / (12 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hsplit : Real.log (2 * π * m) = Real.log (2 * π) + Real.log m :=
    Real.log_mul (by positivity) hm'.ne'
  refine ⟨?_, ?_⟩
  · have h := Stirling.le_log_factorial_stirling hm
    unfold stirlingRemainder stirlingLog
    rw [hsplit]
    linarith
  -- `R(m) - ½ ln(2πm) = ln s_m - ln √π`, `s` Mathlib's Stirling sequence, and Robbins's bound
  -- `ln s_j - ln s_{j+1} ≤ 1/(12 j (j+1))` telescopes to `ln s_m - ln s_{m+j} ≤ 1/(12m)`.
  have hform : stirlingRemainder m - Real.log (2 * π * m) / 2 =
      Real.log (Stirling.stirlingSeq m) - Real.log √π := by
    rw [Stirling.log_stirlingSeq_formula, Real.log_sqrt pi_pos.le, hsplit,
      Real.log_div hm'.ne' (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hm'.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) pi_pos.ne']
    unfold stirlingRemainder stirlingLog
    ring
  have htel : ∀ j : ℕ, Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + j)) ≤
      1 / (12 * m) - 1 / (12 * (m + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := Stirling.log_stirlingSeq_sdiff_le (m + j)
      have hmj : (0 : ℝ) < m + j := by positivity
      have htele : (1 : ℝ) / (12 * ((m + j : ℕ) : ℝ) * (((m + j : ℕ) : ℝ) + 1)) =
          1 / (12 * ((m : ℝ) + j)) - 1 / (12 * ((m : ℝ) + (j + 1 : ℕ))) := by
        push_cast
        field_simp
        ring
      rw [htele] at h
      rw [← add_assoc]
      linarith
  have hlim : Tendsto (fun j : ℕ => Real.log (Stirling.stirlingSeq m) -
      Real.log (Stirling.stirlingSeq (m + j))) atTop
      (𝓝 (Real.log (Stirling.stirlingSeq m) - Real.log √π)) :=
    tendsto_const_nhds.sub (((continuousAt_log (Real.sqrt_pos.2 pi_pos).ne').tendsto).comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat m |>.congr
        fun j => add_comm j m)))
  rw [hform]
  refine le_of_tendsto' hlim fun j => (htel j).trans ?_
  have : (0 : ℝ) ≤ 1 / (12 * ((m : ℝ) + j)) := by positivity
  linarith

/-- **Sec. IV** (`peixoto2017:sec4:stirling`). The remainder `R(m)` of Stirling's formula is
negligible against `m ln m - m` as `m → ∞`. -/
theorem stirlingRemainder_isLittleO :
    (fun m : ℕ => stirlingRemainder m) =o[atTop] fun m => stirlingLog m := by
  -- For `m ≥ 8`, `ln m ≥ 2`, so `m ln m - m ≥ m`, and `0 ≤ R(m) ≤ ½ ln(2π) + ½ ln m + 1/12`.
  have hexp2 : Real.exp 2 ≤ 8 := by
    have h := Real.exp_one_lt_d9
    have h0 := (Real.exp_pos 1).le
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hbig : ∀ m : ℕ, 8 ≤ m → 2 ≤ Real.log m ∧ (m : ℝ) ≤ stirlingLog m ∧
      0 ≤ stirlingRemainder m ∧
        stirlingRemainder m ≤ Real.log (2 * π) / 2 + Real.log m / 2 + 1 / 12 := by
    intro m hm
    have hm8 : (8 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    have hlog : 2 ≤ Real.log m := (Real.le_log_iff_exp_le hm0).2 (hexp2.trans hm8)
    have hsplit : Real.log (2 * π * m) = Real.log (2 * π) + Real.log m :=
      Real.log_mul (by positivity) hm0.ne'
    obtain ⟨h1, h2⟩ := stirlingRemainder_bounds (m := m) (by omega)
    have hlog2π : 0 ≤ Real.log (2 * π * m) :=
      Real.log_nonneg (by nlinarith [pi_gt_three])
    have h12 : 1 / (12 * (m : ℝ)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    refine ⟨hlog, ?_, by linarith, by linarith⟩
    unfold stirlingLog
    nlinarith
  rw [isLittleO_iff_tendsto']
  · have hlx : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      exact h.congr fun m => by simp
    have hU : Tendsto (fun m : ℕ => (Real.log (2 * π) / 2 + 1 / 12) * (1 / (m : ℝ)) +
        1 / 2 * (Real.log m / m)) atTop (𝓝 0) := by
      have h := ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_mul
        (Real.log (2 * π) / 2 + 1 / 12)).add (hlx.const_mul (1 / 2))
      rwa [mul_zero, mul_zero, add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
    · filter_upwards [eventually_ge_atTop 8] with m hm
      obtain ⟨-, hS, hR, -⟩ := hbig m hm
      exact div_nonneg hR (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    · filter_upwards [eventually_ge_atTop 8] with m hm
      obtain ⟨-, hS, hR, hR'⟩ := hbig m hm
      have hm0 : (0 : ℝ) < m := by
        have : (8 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      calc stirlingRemainder m / stirlingLog m ≤ stirlingRemainder m / m :=
            div_le_div_of_nonneg_left hR hm0 hS
        _ ≤ (Real.log (2 * π) / 2 + Real.log m / 2 + 1 / 12) / m :=
            div_le_div_of_nonneg_right hR' hm0.le
        _ = _ := by field_simp; ring
  · filter_upwards [eventually_ge_atTop 8] with m hm h
    obtain ⟨-, hS, -, -⟩ := hbig m hm
    have : (8 : ℝ) ≤ m := by exact_mod_cast hm
    linarith

/-! ## Sec. IV: Eq. (60) with an explicit error -/

/-- `t - t²/2 ≤ ln(1 + t) ≤ t` for `t ≥ 0`. -/
private theorem eq60_log_one_add_bounds {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t := by
  refine ⟨le_trans ?_ (Real.le_log_one_add_of_nonneg ht), ?_⟩
  · rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg ht 3]
  · have h := Real.log_le_sub_one_of_pos (x := 1 + t) (by linarith)
    linarith

/-- A sum over the pairs `s ≤ r` of a symmetric function: the pairs `r < s` and the diagonal. -/
private theorem eq60_sum_Iic_eq (f : Fin B → Fin B → ℝ) (hf : ∀ r s, f r s = f s r) :
    ∑ r, ∑ s ∈ Iic r, f r s = (∑ r, ∑ s ∈ Ioi r, f r s) + ∑ r, f r r := by
  have h1 : ∀ r, ∑ s ∈ Iic r, f r s = ∑ s ∈ Iio r, f r s + f r r := by
    intro r
    rw [← Finset.insert_Iio, sum_insert (by simp), add_comm]
  simp only [h1, sum_add_distrib]
  congr 1
  rw [Finset.sum_comm' (t' := univ) (s' := fun s => Ioi s)]
  · exact sum_congr rfl fun s _ => sum_congr rfl fun r _ => hf r s
  · intro r s
    simp

/-- The number of pairs of groups `s ≤ r` is `B(B+1)/2`. -/
private theorem eq60_sum_Iic_one (B : ℕ) :
    ∑ r : Fin B, ∑ _s ∈ Iic r, (1 : ℝ) = (B : ℝ) * (B + 1) / 2 := by
  simp only [sum_const, Fin.card_Iic, nsmul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i + 1 : ℕ) : ℝ)) B]
  induction B with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- `∑_{r ≥ s} e_rs/(1 + δ_rs) = E`: the edge counts between groups count each edge once. -/
private theorem eq60_sum_Iic_blockEdges {A : Fin N → Fin N → ℕ} (hA : IsAdj A)
    (b : Fin N → Fin B) :
    ∑ r, ∑ s ∈ Iic r, (blockEdges A b r s : ℝ) / (if r = s then 2 else 1) =
      (numEdges A : ℝ) := by
  have hsym : ∀ r s, blockEdges A b r s = blockEdges A b s r := fun r s => by
    rw [blockEdges_eq_ofAdj hA, blockEdges_eq_ofAdj hA]
    exact NetworkScience.Multigraph.blockEdges_comm _ _ _ _
  rw [eq60_sum_Iic_eq _ (fun r s => by rw [hsym r s]; simp only [eq_comm (a := r)])]
  simp only [ite_true]
  have hIoi : ∀ r : Fin B, ∑ s ∈ Ioi r, (blockEdges A b r s : ℝ) / (if r = s then 2 else 1) =
      ∑ s ∈ Ioi r, (blockEdges A b r s : ℝ) := fun r =>
    sum_congr rfl fun s hs => by simp [(mem_Ioi.mp hs).ne]
  simp only [hIoi]
  have h := Fin.sum_lt_add_half_diag (F := fun r s => (blockEdges A b r s : ℝ))
    (fun r s => by rw [hsym])
  simp only [filter_lt_eq_Ioi] at h
  rw [h]
  have htot : ∑ r, ∑ s, blockEdges A b r s = 2 * numEdges A := by
    have := (NetworkScience.Multigraph.ofAdj A).sum_blockDegree b
    simp only [← edgeTotal_blockEdges_eq_ofAdj hA, ← numEdges_eq_ofAdj hA] at this
    exact this
  have htot' : ∑ r, ∑ s, (blockEdges A b r s : ℝ) = 2 * numEdges A := by exact_mod_cast htot
  rw [htot']
  ring

/-- **Eq. (60)** (`peixoto2017:eq60`). For a multigraph with at least one edge and a partition
into nonempty groups, the log-ratio `ln Λ = ln P_2(A | b) - ln P_1(A | b)` of the marginal
likelihoods of Eqs. (55) and (51) differs from the right-hand side of Eq. (60),
`∑_{r ≥ s} [e_rs/(p n_r n_s) - ln((1 + δ_rs) N²/(B(B+1) n_r n_s)) - 1]`, by at most
`∑_{r ≥ s} (ε_rs/(2 x_rs²) + 1/x_rs + 1/λ̄) + E/(2λ̄²)`, with `x_rs = p n_r n_s/(1 + δ_rs)`,
`ε_rs = e_rs/(1 + δ_rs)`, `p = 2E/N²` and `λ̄ = 2E/(B(B+1))`.

This makes the "≈" of Eq. (60) precise: by the exact identity `equation60_exact`, the error is
`∑_{r ≥ s} [ε_rs (ln(1 + 1/x_rs) - 1/x_rs) - ε_rs (ln(1 + 1/λ̄) - 1/λ̄) + ln(1 + 1/x_rs) -
ln(1 + 1/λ̄)]`, of second order in `1/x_rs` and `1/λ̄`. For the planted partition of Eq. (61)
with `B` equal groups the bound is `O(B⁴/E)` and the error is about `-3cB⁴/(8E)`, while the
right-hand side is of order `B²`: the relative error is about `(3/4) B²/E`, small when `B² ≪ E`,
the paper's condition `N ≫ B²` at fixed average degree (for `N = 10⁶`, `⟨k⟩ = 10`, `B = 200`,
`c = 0.9`: `ln Λ = 17755.08`, right-hand side `17861.62`, bound `350.4`).

Proof: in the difference of `equation60_exact` and the right-hand side, the terms `-1` cancel
against `∑_{r ≥ s} ε_rs/λ̄ = E/λ̄ = B(B+1)/2`, and each remaining term is bounded with
`t - t²/2 ≤ ln(1 + t) ≤ t` for `t ≥ 0`. -/
theorem equation60 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) :
    let p : ℝ := 2 * numEdges A / (N : ℝ) ^ 2
    let lb : ℝ := 2 * numEdges A / ((B : ℝ) * (B + 1))
    let x : Fin B → Fin B → ℝ := fun r s =>
      p * blockSize b r * blockSize b s / (if r = s then 2 else 1)
    let ε : Fin B → Fin B → ℝ := fun r s => (blockEdges A b r s : ℝ) / (if r = s then 2 else 1)
    |Real.log (lambdaRatio A b) - lnLambdaApprox N (numEdges A) (fun r => (blockSize b r : ℝ))
        (fun r s => (blockEdges A b r s : ℝ))| ≤
      ∑ r, ∑ s ∈ Iic r, (ε r s / (2 * x r s ^ 2) + 1 / x r s + 1 / lb) +
        (numEdges A : ℝ) / (2 * lb ^ 2) := by
  intro p lb x ε
  have hex : Real.log (lambdaRatio A b) = ∑ r, ∑ s ∈ Iic r, (ε r s * (Real.log (1 + 1 / x r s) -
      Real.log (1 + 1 / lb)) + Real.log ((1 + x r s) / (1 + lb))) :=
    equation60_exact A hA b hb hE
  have hN : (0 : ℝ) < N := by
    rcases N.eq_zero_or_pos with rfl | hN
    · simp [numEdges] at hE
    · exact_mod_cast hN
  have hE' : (0 : ℝ) < numEdges A := by exact_mod_cast hE
  have hB : (0 : ℝ) < B := by
    have : 0 < B := Fin.pos (b ⟨0, by exact_mod_cast hN⟩)
    exact_mod_cast this
  have hp : 0 < p := by simp only [p]; positivity
  have hlb : 0 < lb := by simp only [lb]; positivity
  have hn : ∀ r, (0 : ℝ) < blockSize b r := fun r => by
    obtain ⟨i, rfl⟩ := hb r
    exact_mod_cast card_pos.mpr ⟨i, by simp⟩
  have hc : ∀ r s : Fin B, (0 : ℝ) < if r = s then 2 else 1 := fun r s => by
    split_ifs <;> norm_num
  have hx : ∀ r s, 0 < x r s := fun r s =>
    div_pos (mul_pos (mul_pos hp (hn r)) (hn s)) (hc r s)
  have hε : ∀ r s, 0 ≤ ε r s := fun r s => div_nonneg (Nat.cast_nonneg _) (hc r s).le
  -- the right-hand side of Eq. (60), pair by pair
  have hap : lnLambdaApprox N (numEdges A) (fun r => (blockSize b r : ℝ))
      (fun r s => (blockEdges A b r s : ℝ)) =
      ∑ r, ∑ s ∈ Iic r, (ε r s / x r s + Real.log (x r s) - Real.log lb - 1) := by
    unfold lnLambdaApprox
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    have h1 : (blockEdges A b r s : ℝ) / (2 * (numEdges A : ℝ) / (N : ℝ) ^ 2 *
        blockSize b r * blockSize b s) = ε r s / x r s := by
      simp only [ε, x, p]
      have := hc r s
      have := hn r
      have := hn s
      field_simp
    have h2 : (if r = s then (2 : ℝ) else 1) * (N : ℝ) ^ 2 /
        ((B : ℝ) * (B + 1) * blockSize b r * blockSize b s) = lb / x r s := by
      simp only [lb, x, p]
      have := hc r s
      have := hn r
      have := hn s
      field_simp
    rw [h1, h2, Real.log_div hlb.ne' (hx r s).ne']
    ring
  -- the difference, pair by pair
  set D : Fin B → Fin B → ℝ := fun r s =>
    ε r s * (Real.log (1 + 1 / x r s) - 1 / x r s) -
      ε r s * (Real.log (1 + 1 / lb) - 1 / lb) +
        (Real.log (1 + 1 / x r s) - Real.log (1 + 1 / lb)) with hD
  have hlog1 : ∀ y : ℝ, 0 < y → Real.log (1 + y) = Real.log y + Real.log (1 + 1 / y) := by
    intro y hy
    rw [← Real.log_mul hy.ne' (by positivity)]
    congr 1
    field_simp
    ring
  have hdiff : Real.log (lambdaRatio A b) - lnLambdaApprox N (numEdges A)
      (fun r => (blockSize b r : ℝ)) (fun r s => (blockEdges A b r s : ℝ)) =
      ∑ r, ∑ s ∈ Iic r, D r s := by
    rw [hex, hap, ← sum_sub_distrib]
    have hpair : ∀ r s, (ε r s * (Real.log (1 + 1 / x r s) - Real.log (1 + 1 / lb)) +
        Real.log ((1 + x r s) / (1 + lb))) -
        (ε r s / x r s + Real.log (x r s) - Real.log lb - 1) = D r s + (1 - ε r s / lb) := by
      intro r s
      rw [Real.log_div (by linarith [hx r s]) (by linarith), hlog1 _ (hx r s), hlog1 _ hlb]
      simp only [hD]
      ring
    rw [sum_congr rfl fun r _ => (sum_sub_distrib _ _).symm.trans
      (sum_congr rfl fun s _ => hpair r s)]
    simp only [sum_add_distrib]
    have hzero : ∑ r, ∑ s ∈ Iic r, (1 - ε r s / lb) = 0 := by
      simp only [sum_sub_distrib, ← sum_div]
      rw [eq60_sum_Iic_one, eq60_sum_Iic_blockEdges hA b]
      simp only [lb]
      field_simp
      ring
    rw [hzero, add_zero]
  -- each pair is bounded by the second-order terms
  have hbound : ∀ r s, |D r s| ≤ ε r s / (2 * x r s ^ 2) + ε r s / (2 * lb ^ 2) +
      (1 / x r s + 1 / lb) := by
    intro r s
    have hxs := hx r s
    obtain ⟨hx1, hx2⟩ := eq60_log_one_add_bounds (t := 1 / x r s) (by positivity)
    obtain ⟨hl1, hl2⟩ := eq60_log_one_add_bounds (t := 1 / lb) (by positivity)
    have hl0 : 0 ≤ Real.log (1 + 1 / lb) := Real.log_nonneg (by linarith [one_div_pos.mpr hlb])
    have hx0 : 0 ≤ Real.log (1 + 1 / x r s) :=
      Real.log_nonneg (by linarith [one_div_pos.mpr hxs])
    have he := hε r s
    have e1 : ε r s / (2 * x r s ^ 2) = ε r s * ((1 / x r s) ^ 2 / 2) := by field_simp
    have e2 : ε r s / (2 * lb ^ 2) = ε r s * ((1 / lb) ^ 2 / 2) := by field_simp
    rw [e1, e2, abs_le]
    simp only [hD]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hx1 he, mul_le_mul_of_nonneg_left hl2 he]
    · nlinarith [mul_le_mul_of_nonneg_left hx2 he, mul_le_mul_of_nonneg_left hl1 he]
  rw [hdiff]
  calc |∑ r, ∑ s ∈ Iic r, D r s| ≤ ∑ r, ∑ s ∈ Iic r, |D r s| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ r, ∑ s ∈ Iic r, (ε r s / (2 * x r s ^ 2) + ε r s / (2 * lb ^ 2) +
        (1 / x r s + 1 / lb)) := sum_le_sum fun r _ => sum_le_sum fun s _ => hbound r s
    _ = ∑ r, ∑ s ∈ Iic r, (ε r s / (2 * x r s ^ 2) + 1 / x r s + 1 / lb) +
        (numEdges A : ℝ) / (2 * lb ^ 2) := by
      rw [← eq60_sum_Iic_blockEdges hA b, sum_div]
      simp only [sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      ring

/-! ## Sec. IV: the limits of Eq. (62) -/

/-- `1/(B + 1) ≤ ln(1 + 1/B) ≤ 1/B` for `B ≥ 1`. -/
private theorem log_one_add_inv_le {B : ℕ} (hB : 1 ≤ B) :
    1 / ((B : ℝ) + 1) ≤ Real.log (1 + 1 / B) ∧ Real.log (1 + 1 / B) ≤ 1 / B := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨?_, ?_⟩
  · have h := Real.log_le_sub_one_of_pos (x := (1 + 1 / (B : ℝ))⁻¹) (by positivity)
    rw [Real.log_inv] at h
    have : (1 + 1 / (B : ℝ))⁻¹ - 1 = -(1 / ((B : ℝ) + 1)) := by field_simp; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (x := 1 + 1 / (B : ℝ)) (by positivity)
    linarith

/-- **Sec. IV** (`peixoto2017:sec4:threshold`). The threshold `c*(B)` of the assortativity above
which the right-hand side of Eq. (62) is positive (`sec4_threshold`) satisfies
`B c*(B) → 2 ln 2`: "for `B ≫ 1`, `ln Λ > 0` if `c > (2 ln 2)/B`". -/
theorem sec4_threshold_limit :
    Tendsto (fun B : ℕ => (B : ℝ) * cStar B) atTop (𝓝 (2 * Real.log 2)) := by
  have heq : ∀ᶠ B : ℕ in atTop, (B : ℝ) * cStar B =
      1 + 2 * Real.log 2 - ((B : ℝ) + 1) * Real.log (1 + 1 / B) := by
    filter_upwards [eventually_ge_atTop 1] with B hB
    have hB' : (B : ℝ) ≠ 0 := by positivity
    unfold cStar
    field_simp
  have hlim : Tendsto (fun B : ℕ => ((B : ℝ) + 1) * Real.log (1 + 1 / B)) atTop (𝓝 1) := by
    have hup : Tendsto (fun B : ℕ => 1 + 1 / (B : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with B hB
      have hB' : (0 : ℝ) < B := by exact_mod_cast hB
      have h := (log_one_add_inv_le hB).1
      rw [div_le_iff₀ (by positivity)] at h
      linarith [mul_comm (Real.log (1 + 1 / B)) ((B : ℝ) + 1)]
    · filter_upwards [eventually_ge_atTop 1] with B hB
      have hB' : (0 : ℝ) < B := by exact_mod_cast hB
      have h := mul_le_mul_of_nonneg_left (log_one_add_inv_le hB).2
        (by positivity : (0 : ℝ) ≤ (B : ℝ) + 1)
      have : ((B : ℝ) + 1) * (1 / B) = 1 + 1 / B := by field_simp
      linarith
  have := (tendsto_const_nhds (x := 1 + 2 * Real.log 2)).sub hlim
  rw [show 1 + 2 * Real.log 2 - 1 = 2 * Real.log 2 by ring] at this
  exact this.congr' (heq.mono fun B hB => hB.symm)

/-- **Sec. IV** (`peixoto2017:sec4:orderB2`). For a fixed assortativity `c`, the right-hand side
of Eq. (62) divided by `B²` tends to `c/2`: for `c > 0`, "`ln Λ = O(B²)`" with the exact order
`c B²/2`. -/
theorem sec4_orderB2_limit (c : ℝ) :
    Tendsto (fun B : ℕ => lnLambdaPlanted B c / (B : ℝ) ^ 2) atTop (𝓝 (c / 2)) := by
  have heq : ∀ᶠ B : ℕ in atTop, lnLambdaPlanted B c / (B : ℝ) ^ 2 =
      (c + 1) / 2 - (1 + 1 / (B : ℝ)) / 2 * Real.log (Real.exp 1 * (B / (B + 1))) -
        Real.log 2 * (1 / (B : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with B hB
    have hB' : (B : ℝ) ≠ 0 := by positivity
    unfold lnLambdaPlanted
    rw [mul_div_assoc]
    field_simp
  have hinv : Tendsto (fun B : ℕ => 1 / (B : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hfrac : Tendsto (fun B : ℕ => (B : ℝ) / (B + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hlog : Tendsto (fun B : ℕ => Real.log (Real.exp 1 * (B / (B + 1)))) atTop (𝓝 1) := by
    have h := ((continuousAt_log (by positivity : Real.exp 1 * 1 ≠ 0)).tendsto).comp
      (hfrac.const_mul (Real.exp 1))
    rwa [mul_one, Real.log_exp] at h
  have hlim := ((tendsto_const_nhds (x := (c + 1) / 2)).sub
    (((hinv.const_add 1).div_const 2).mul hlog)).sub (hinv.const_mul (Real.log 2))
  rw [show (c + 1) / 2 - (1 + 0) / 2 * 1 - Real.log 2 * 0 = c / 2 by ring] at hlim
  exact hlim.congr' (heq.mono fun B hB => hB.symm)

/-! ## Sec. V: the cost of the uniform edge prior -/

/-- **Sec. V** (`peixoto2017:sec5:costPe`). The description length of the edge counts under the
uniform prior of Eq. (40) is `-ln P(e) = ln ((B(B+1)/2  E))`. -/
theorem neg_log_edgePriorUniform (E : ℕ) (e : Fin B → Fin B → ℕ) (he : IsAdj e)
    (hsum : ∑ r, ∑ s, e r s = 2 * E) :
    -Real.log (edgePriorUniform E e) =
      Real.log ((Nat.multichoose (B * (B + 1) / 2) E : ℕ) : ℝ) := by
  rw [edgePriorUniform, ite_eq_left ⟨he, hsum⟩, Real.log_inv, neg_neg]

/-- `E ln m - ln E! ≤ ln ((m  E))` for `m ≥ 1`. -/
private theorem costPe_log_ge_left {m E : ℕ} (hm : 1 ≤ m) :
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
private theorem costPe_log_le_left {m E : ℕ} (hm : 1 ≤ m) :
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
private theorem costPe_log_ge_right {m E : ℕ} (hm : 1 ≤ m) :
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
private theorem costPe_log_le_right {m E : ℕ} (hm : 1 ≤ m) :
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
private theorem costPe_log_le_many {m E : ℕ} (hm : 1 ≤ m) (hE : 1 ≤ E) :
    Real.log (Nat.multichoose m E : ℝ) ≤ E * (Real.log (((m : ℝ) + E) / E) + 1) := by
  have h1 := costPe_log_le_left (E := E) hm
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

/-- `ln n! ≤ n ln n`. -/
private theorem costPe_log_factorial_le (n : ℕ) :
    Real.log (n ! : ℝ) ≤ n * Real.log n := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)

/-- The number `B(B+1)/2` of pairs of groups `r ≤ s`, as a real number. -/
private theorem costPe_cast_pairs (B : ℕ) :
    ((B * (B + 1) / 2 : ℕ) : ℝ) = (B : ℝ) * (B + 1) / 2 := by
  rw [Nat.cast_div (Nat.even_mul_succ_self B).two_dvd (by norm_num)]
  push_cast
  ring

/-- **Sec. V** (`peixoto2017:sec5:costPe`), fixed number of groups. For `B ≥ 2` and
`m = B(B+1)/2`, `ln ((m  E)) / ((m - 1) ln E) → 1` as `E → ∞`: the description length of the edge
counts grows like `(m - 1) ln E`, which is `(B²/2) ln E` to leading order in `B`.

The paper states `-ln P(e) ∼ (B²/2) ln E` "for `B² ≫ E`"; the regime is reversed. The
`(B²/2) ln E` law holds when `ln B = o(ln E)` (`sec5_costPe_largeB`), in particular for fixed `B`,
and fails for `B² ≫ E` (`sec5_costPe_printed`), where `-ln P(e) ∼ E ln(B(B+1)/(2E))`
(`sec5_costPe_manyGroups`). Numbers: at `B = 5`, the ratio is `0.741, 0.870, 0.935, 0.967` at
`E = 10³, 10⁶, 10¹², 10²⁴`.

Proof (the paper gives no derivation): `((m  E)) = C(E + m - 1, m - 1)` lies between
`(E + 1)^{m-1}/(m - 1)!` and `(E + m - 1)^{m-1}` (`Nat.pow_le_choose`, `Nat.choose_le_pow_div`),
and `E + m - 1 ≤ m E`, so that the ratio lies between `1 - ln((m - 1)!)/((m - 1) ln E)` and
`1 + ln m/ln E`. -/
theorem sec5_costPe {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun E : ℕ => Real.log ((Nat.multichoose (B * (B + 1) / 2) E : ℕ) : ℝ) /
      ((((B * (B + 1) / 2 : ℕ) : ℝ) - 1) * Real.log E)) atTop (𝓝 1) := by
  set m := B * (B + 1) / 2 with hm_def
  have hm3 : 3 ≤ m := by
    have : 6 ≤ B * (B + 1) := by nlinarith
    omega
  have hm1 : 1 ≤ m := by omega
  have ha : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1]; simp
  have ha_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    linarith
  set a := (m : ℝ) - 1
  set c := Real.log ((m - 1)! : ℝ)
  have hinv : Tendsto (fun E : ℕ => (Real.log (E : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hlow : Tendsto (fun E : ℕ => 1 - c / a * (Real.log (E : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using (hinv.const_mul (c / a)).const_sub 1
  have hup : Tendsto (fun E : ℕ => 1 + Real.log m * (Real.log (E : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using (hinv.const_mul (Real.log m)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with E hE
    have hE' : (2 : ℝ) ≤ E := by exact_mod_cast hE
    have hlog : 0 < Real.log (E : ℝ) := Real.log_pos (by linarith)
    have h1 := costPe_log_ge_right (E := E) hm1
    rw [ha] at h1
    have h2 : Real.log (E : ℝ) ≤ Real.log ((E + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    rw [le_div_iff₀ (mul_pos ha_pos hlog)]
    have : (1 - c / a * (Real.log E)⁻¹) * (a * Real.log E) = a * Real.log E - c := by
      field_simp
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h2 ha_pos.le]
  · filter_upwards [eventually_ge_atTop 2] with E hE
    have hE' : (2 : ℝ) ≤ E := by exact_mod_cast hE
    have hlog : 0 < Real.log (E : ℝ) := Real.log_pos (by linarith)
    have h1 := costPe_log_le_right (E := E) hm1
    rw [ha] at h1
    have h2 : Real.log ((m + E - 1 : ℕ) : ℝ) ≤ Real.log m + Real.log E := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by exact_mod_cast (by omega : 0 < m + E - 1)) ?_
      have : m + E ≤ m * E + 1 := by nlinarith
      exact_mod_cast (by omega : m + E - 1 ≤ m * E)
    rw [div_le_iff₀ (mul_pos ha_pos hlog)]
    have : (1 + Real.log m * (Real.log E)⁻¹) * (a * Real.log E) =
        a * Real.log E + a * Real.log m := by
      field_simp
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h2 ha_pos.le]

/-- **Sec. V** (`peixoto2017:sec5:costPe`), many groups with `ln B = o(ln E)`. Along any filter
on which `B → ∞`, `E → ∞` and `ln B / ln E → 0`, `ln ((B(B+1)/2  E)) / ((B²/2) ln E) → 1`: the
regime where the description length of the edge counts is `(B²/2) ln E`, as the paper states.
The condition `B² ≪ E` alone does not suffice: at `B² = E/ln E` the ratio tends to `0`, as
`(ln(2 ln E) + 1)/ln E` (`0.315, 0.251, 0.210, 0.182` at `E = 10⁶, 10⁸, 10¹⁰, 10¹²`).

Proof: the bounds of `sec5_costPe`, with `(m - 1)! ≤ (m - 1)^{m-1}` and `m ≤ B²`, put
`ln ((m  E))` between `(m - 1)(ln E - 2 ln B)` and `(m - 1)(ln E + 2 ln B)`, and
`(m - 1)/(B²/2) = 1 + 1/B - 2/B² → 1`. -/
theorem sec5_costPe_largeB {ι : Type*} {l : Filter ι} {B E : ι → ℕ}
    (hB : Tendsto (fun i => (B i : ℝ)) l atTop) (hE : Tendsto (fun i => (E i : ℝ)) l atTop)
    (hBE : Tendsto (fun i => Real.log (B i) / Real.log (E i)) l (𝓝 0)) :
    Tendsto (fun i => Real.log ((Nat.multichoose (B i * (B i + 1) / 2) (E i) : ℕ) : ℝ) /
      ((B i : ℝ) ^ 2 / 2 * Real.log (E i))) l (𝓝 1) := by
  set r : ι → ℝ := fun i => 1 + (B i : ℝ)⁻¹ - 2 * ((B i : ℝ)⁻¹) ^ 2 with hr
  have hinv : Tendsto (fun i => (B i : ℝ)⁻¹) l (𝓝 0) := hB.inv_tendsto_atTop
  have hr1 : Tendsto r l (𝓝 1) := by
    have h := ((hinv.const_add 1).sub ((hinv.pow 2).const_mul 2))
    simpa [hr] using h
  have hlow : Tendsto (fun i => r i * (1 - 2 * (Real.log (B i) / Real.log (E i)))) l (𝓝 1) := by
    simpa using hr1.mul ((hBE.const_mul 2).const_sub 1)
  have hup : Tendsto (fun i => r i * (1 + 2 * (Real.log (B i) / Real.log (E i)))) l (𝓝 1) := by
    simpa using hr1.mul ((hBE.const_mul 2).const_add 1)
  have hev : ∀ᶠ i in l, (2 : ℝ) ≤ B i ∧ (2 : ℝ) ≤ E i :=
    (hB.eventually_ge_atTop 2).and (hE.eventually_ge_atTop 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hev] with i ⟨hb, he⟩
    simp only [hr]
    set b := B i
    set e := E i
    set m := b * (b + 1) / 2 with hm_def
    have hb1 : 2 ≤ b := by exact_mod_cast hb
    have hm3 : 3 ≤ m := by
      have : 6 ≤ b * (b + 1) := by nlinarith
      omega
    have hm1 : 1 ≤ m := by omega
    have hmR : (m : ℝ) = (b : ℝ) * (b + 1) / 2 := costPe_cast_pairs b
    have ha : ((m - 1 : ℕ) : ℝ) = (b : ℝ) * (b + 1) / 2 - 1 := by
      rw [Nat.cast_sub hm1, hmR]; simp
    have hlog : 0 < Real.log (e : ℝ) := Real.log_pos (by linarith)
    have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
    have h1 := costPe_log_ge_right (E := e) hm1
    have h2 : Real.log (e : ℝ) ≤ Real.log ((e + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have h3 := costPe_log_factorial_le (m - 1)
    have hlog2 : 2 * Real.log (b : ℝ) = Real.log ((b : ℝ) ^ 2) := by
      rw [Real.log_pow]; norm_num
    have h4 : Real.log ((m - 1 : ℕ) : ℝ) ≤ 2 * Real.log b := by
      rw [hlog2]
      refine Real.log_le_log (by rw [ha]; nlinarith) ?_
      rw [ha]
      nlinarith
    have hA : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have key : ((m - 1 : ℕ) : ℝ) * (Real.log e - 2 * Real.log b) ≤
        Real.log (Nat.multichoose m e : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hA, mul_le_mul_of_nonneg_left h4 hA]
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) key
    rw [ha]
    field_simp
  · filter_upwards [hev] with i ⟨hb, he⟩
    simp only [hr]
    set b := B i
    set e := E i
    set m := b * (b + 1) / 2 with hm_def
    have hb1 : 2 ≤ b := by exact_mod_cast hb
    have hm3 : 3 ≤ m := by
      have : 6 ≤ b * (b + 1) := by nlinarith
      omega
    have hm1 : 1 ≤ m := by omega
    have he1 : 1 ≤ e := by exact_mod_cast (by linarith : (1 : ℝ) ≤ e)
    have hmR : (m : ℝ) = (b : ℝ) * (b + 1) / 2 := costPe_cast_pairs b
    have ha : ((m - 1 : ℕ) : ℝ) = (b : ℝ) * (b + 1) / 2 - 1 := by
      rw [Nat.cast_sub hm1, hmR]; simp
    have hlog : 0 < Real.log (e : ℝ) := Real.log_pos (by linarith)
    have h1 := costPe_log_le_right (E := e) hm1
    have hlog2 : 2 * Real.log (b : ℝ) = Real.log ((b : ℝ) ^ 2) := by
      rw [Real.log_pow]; norm_num
    have h2 : Real.log ((m + e - 1 : ℕ) : ℝ) ≤ 2 * Real.log b + Real.log e := by
      rw [hlog2, ← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by exact_mod_cast (by omega : 0 < m + e - 1)) ?_
      rw [Nat.cast_sub (by omega)]
      push_cast
      rw [hmR]
      have he' : (1 : ℝ) ≤ e := by linarith
      nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (b : ℝ) ^ 2 - 1)
        (by linarith : (0 : ℝ) ≤ (e : ℝ) - 1)]
    have hA : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have key : Real.log (Nat.multichoose m e : ℝ) ≤
        ((m - 1 : ℕ) : ℝ) * (Real.log e + 2 * Real.log b) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hA]
    rw [div_le_iff₀ (by positivity)]
    refine key.trans (le_of_eq ?_)
    rw [ha]
    field_simp

/-- **Sec. V** (`peixoto2017:sec5:costPe`), more groups than edges can fill: along any filter on
which `B²/E → ∞`, with `E ≥ 1`, the description length of the edge counts is
`ln ((m  E)) = E ln(m/E) (1 + o(1))`, `m = B(B+1)/2`. This is the regime `B² ≫ E` that the paper
attaches to the `(B²/2) ln E` law; there the law fails (`sec5_costPe_printed`). Numbers: at
`E = 10³`, the ratio is `1.453, 1.144, 1.072, 1.036` at `m/E = 10, 10³, 10⁶, 10¹²` (it is about
`1 + 1/ln(m/E)`).

Proof: `((m  E)) = C(m + E - 1, E)` lies between `m^E/E!` and `(m + E - 1)^E/E!`
(`Nat.pow_le_choose`, `Nat.choose_le_pow_div`); with `E! ≤ E^E` below and Stirling's lower bound
`ln E! ≥ E ln E - E` above, the ratio lies between `1` and `1 + (1 + ln 2)/ln(m/E)` once
`m ≥ 2E`. -/
theorem sec5_costPe_manyGroups {ι : Type*} {l : Filter ι} {B E : ι → ℕ} (hE : ∀ i, 1 ≤ E i)
    (hBE : Tendsto (fun i => (B i : ℝ) ^ 2 / E i) l atTop) :
    Tendsto (fun i => Real.log ((Nat.multichoose (B i * (B i + 1) / 2) (E i) : ℕ) : ℝ) /
      (E i * Real.log (((B i * (B i + 1) / 2 : ℕ) : ℝ) / E i))) l (𝓝 1) := by
  set t : ι → ℝ := fun i => ((B i * (B i + 1) / 2 : ℕ) : ℝ) / E i with ht
  have hle : ∀ i, (1 / 2 : ℝ) * ((B i : ℝ) ^ 2 / E i) ≤ t i := by
    intro i
    simp only [ht, costPe_cast_pairs]
    have : (0 : ℝ) < E i := by exact_mod_cast hE i
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (B i) : (0 : ℝ) ≤ B i)])
      this.le
  have htt : Tendsto t l atTop := tendsto_atTop_mono hle (hBE.const_mul_atTop (by norm_num))
  have hinv : Tendsto (fun i => (Real.log (t i))⁻¹) l (𝓝 0) :=
    (Real.tendsto_log_atTop.comp htt).inv_tendsto_atTop
  have hup : Tendsto (fun i => 1 + (1 + Real.log 2) * (Real.log (t i))⁻¹) l (𝓝 1) := by
    simpa using (hinv.const_mul (1 + Real.log 2)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [htt.eventually_ge_atTop 2] with i hti
    have hE' : (1 : ℝ) ≤ E i := by exact_mod_cast hE i
    have hlt : 0 < Real.log (t i) := Real.log_pos (by linarith)
    have hm : (2 : ℝ) * E i ≤ ((B i * (B i + 1) / 2 : ℕ) : ℝ) := by
      have := hti
      simp only [ht] at this
      rwa [le_div_iff₀ (by linarith)] at this
    have hm1 : 1 ≤ B i * (B i + 1) / 2 := by
      have : (1 : ℝ) ≤ ((B i * (B i + 1) / 2 : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have h1 := costPe_log_ge_left (E := E i) hm1
    have h2 := costPe_log_factorial_le (E i)
    rw [le_div_iff₀ (by positivity), one_mul]
    simp only [ht] at hlt ⊢
    rw [Real.log_div (by positivity) (by positivity)]
    linarith
  · filter_upwards [htt.eventually_ge_atTop 2] with i hti
    have hE' : (1 : ℝ) ≤ E i := by exact_mod_cast hE i
    have hlt : 0 < Real.log (t i) := Real.log_pos (by linarith)
    have hm : (2 : ℝ) * E i ≤ ((B i * (B i + 1) / 2 : ℕ) : ℝ) := by
      have := hti
      simp only [ht] at this
      rwa [le_div_iff₀ (by linarith)] at this
    have hm1 : 1 ≤ B i * (B i + 1) / 2 := by
      have : (1 : ℝ) ≤ ((B i * (B i + 1) / 2 : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have h1 := costPe_log_le_many hm1 (hE i)
    have h2 : Real.log ((((B i * (B i + 1) / 2 : ℕ) : ℝ) + E i) / E i) ≤
        Real.log (t i) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      refine Real.log_le_log (by positivity) ?_
      simp only [ht]
      rw [add_div, div_self (by positivity)]
      linarith
    rw [div_le_iff₀ (by positivity)]
    have : (1 + (1 + Real.log 2) * (Real.log (t i))⁻¹) * (E i * Real.log (t i)) =
        E i * (Real.log (t i) + Real.log 2 + 1) := by
      field_simp
      ring
    simp only [ht] at this ⊢
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ E i)]

/-- **Sec. V** (`peixoto2017:sec5:costPe`). The paper states `-ln P(e) ∼ (B²/2) ln E` "for
`B² ≫ E`", which is false: along any filter on which `B²/E → ∞`, with `E ≥ 2`,
`ln ((B(B+1)/2  E)) / ((B²/2) ln E) → 0` (for `B = 10³`, `E = 10⁴`: `-ln P(e) = 4.92 ⋅ 10⁴`
against `(B²/2) ln E = 4.61 ⋅ 10⁶`).

Proof: the upper bound `ln ((m  E)) ≤ E (ln((m + E)/E) + 1)` of `sec5_costPe_manyGroups`, with
`m ≤ B²`, `E ≤ B²` and `ln E ≥ ln 2`, bounds the ratio by `2 (ln u + ln 2 + 1)/(u ln 2)`,
`u = B²/E`. -/
theorem sec5_costPe_printed {ι : Type*} {l : Filter ι} {B E : ι → ℕ} (hE : ∀ i, 2 ≤ E i)
    (hBE : Tendsto (fun i => (B i : ℝ) ^ 2 / E i) l atTop) :
    Tendsto (fun i => Real.log ((Nat.multichoose (B i * (B i + 1) / 2) (E i) : ℕ) : ℝ) /
      ((B i : ℝ) ^ 2 / 2 * Real.log (E i))) l (𝓝 0) := by
  set u : ι → ℝ := fun i => (B i : ℝ) ^ 2 / E i with hu
  have hlu : Tendsto (fun i => Real.log (u i) / (1 * u i + 0)) l (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hBE).congr fun i => by
      simp
  have hiu : Tendsto (fun i => (u i)⁻¹) l (𝓝 0) := hBE.inv_tendsto_atTop
  have hup : Tendsto (fun i => 2 / Real.log 2 *
      (Real.log (u i) / (1 * u i + 0) + (Real.log 2 + 1) * (u i)⁻¹)) l (𝓝 0) := by
    simpa using (hlu.add (hiu.const_mul (Real.log 2 + 1))).const_mul (2 / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Eventually.of_forall fun i => div_nonneg (Real.log_natCast_nonneg _)
      (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
  · filter_upwards [hBE.eventually_ge_atTop 1] with i hui
    have hE2 : (2 : ℝ) ≤ E i := by exact_mod_cast hE i
    have hE0 : (0 : ℝ) < E i := by linarith
    have hB2 : (E i : ℝ) ≤ (B i : ℝ) ^ 2 := by rwa [le_div_iff₀ hE0, one_mul] at hui
    have hB1 : (1 : ℝ) ≤ B i := by
      by_contra h
      push Not at h
      nlinarith [(Nat.cast_nonneg (B i) : (0 : ℝ) ≤ B i)]
    have hm1 : 1 ≤ B i * (B i + 1) / 2 := by
      have : (1 : ℝ) ≤ ((B i * (B i + 1) / 2 : ℕ) : ℝ) := by
        rw [costPe_cast_pairs]; nlinarith
      exact_mod_cast this
    have h1 := costPe_log_le_many (E := E i) hm1 (by have := hE i; omega)
    have hu1 : (1 : ℝ) ≤ u i := hui
    have hBu : (B i : ℝ) ^ 2 = u i * E i := by simp only [hu]; field_simp
    have hmB : ((B i * (B i + 1) / 2 : ℕ) : ℝ) ≤ (B i : ℝ) ^ 2 := by
      rw [costPe_cast_pairs]; nlinarith
    have h2 : Real.log ((((B i * (B i + 1) / 2 : ℕ) : ℝ) + E i) / E i) ≤
        Real.log (u i) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hE0]
      have : u i * 2 * E i = 2 * (B i : ℝ) ^ 2 := by rw [hBu]; ring
      linarith
    have hK : Real.log ((Nat.multichoose (B i * (B i + 1) / 2) (E i) : ℕ) : ℝ) ≤
        E i * (Real.log (u i) + Real.log 2 + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hE0.le]
    have hlogE : Real.log 2 ≤ Real.log (E i) := Real.log_le_log (by norm_num) hE2
    have hupos : 0 < u i := by linarith
    calc Real.log ((Nat.multichoose (B i * (B i + 1) / 2) (E i) : ℕ) : ℝ) /
          ((B i : ℝ) ^ 2 / 2 * Real.log (E i))
        ≤ E i * (Real.log (u i) + Real.log 2 + 1) / ((B i : ℝ) ^ 2 / 2 * Real.log 2) := by
          refine div_le_div₀ (by nlinarith [Real.log_nonneg hu1]) hK (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hlogE (by positivity)
      _ = _ := by
          rw [hBu]
          field_simp
          ring

end Peixoto2017
