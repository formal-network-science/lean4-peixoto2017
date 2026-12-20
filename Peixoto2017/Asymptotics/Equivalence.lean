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
import IntegerPartitions.Recurrence.Basic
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
`v` of Eq. (34). -/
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
the denominator is `n!`, the number of orders of `n` distinct parts (`equation35_printed`). -/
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
where the ratio tends to `1`. -/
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
so that the ratio tends to `0` also when `n/√m → ∞` more slowly than `(√6/(4π)) ln m`. -/
theorem equation36_printed :
    Tendsto (fun m : ℕ => (restrictedPartitionCount m ⌊√(m : ℝ)⌋₊ : ℝ) /
        ((restrictedPartitionCount m m : ℝ) *
          Real.exp (-(√(6 * m) / π) * Real.exp (-(π * ⌊√(m : ℝ)⌋₊ / √(6 * m)))))) atTop
      (𝓝 0) := by
  sorry

/-- **Eq. (38)** (`peixoto2017:eq:hardy-ramanujan`). The Hardy-Ramanujan formula
`p(m) ≈ (1/(4√3 m)) exp(π √(2m/3))`, `p(m) = q(m, m)`, as an asymptotic equivalence
(Hardy and Ramanujan 1918, (1.41); External.HardyRamanujan1918, `partitionNumber_isEquivalent`). -/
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
`c = 0.9`: `ln Λ = 17755.08`, right-hand side `17861.62`, bound `350.4`). -/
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
  sorry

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

/-- **Sec. V** (`peixoto2017:sec5:costPe`), fixed number of groups. For `B ≥ 2` and
`m = B(B+1)/2`, `ln ((m  E)) / ((m - 1) ln E) → 1` as `E → ∞`: the description length of the edge
counts grows like `(m - 1) ln E`, which is `(B²/2) ln E` to leading order in `B`.

The paper states `-ln P(e) ∼ (B²/2) ln E` "for `B² ≫ E`"; the regime is reversed. The
`(B²/2) ln E` law holds when `ln B = o(ln E)` (`sec5_costPe_largeB`), in particular for fixed `B`,
and fails for `B² ≫ E` (`sec5_costPe_printed`), where `-ln P(e) ∼ E ln(B(B+1)/(2E))`
(`sec5_costPe_manyGroups`). Numbers: at `B = 5`, the ratio is `0.741, 0.870, 0.935, 0.967` at
`E = 10³, 10⁶, 10¹², 10²⁴`. -/
theorem sec5_costPe {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun E : ℕ => Real.log ((Nat.multichoose (B * (B + 1) / 2) E : ℕ) : ℝ) /
      ((((B * (B + 1) / 2 : ℕ) : ℝ) - 1) * Real.log E)) atTop (𝓝 1) := by
  sorry

/-- **Sec. V** (`peixoto2017:sec5:costPe`), many groups with `ln B = o(ln E)`. Along any filter
on which `B → ∞`, `E → ∞` and `ln B / ln E → 0`, `ln ((B(B+1)/2  E)) / ((B²/2) ln E) → 1`: the
regime where the description length of the edge counts is `(B²/2) ln E`, as the paper states.
The condition `B² ≪ E` alone does not suffice: at `B² = E/ln E` the ratio tends to `0`, as
`(ln(2 ln E) + 1)/ln E` (`0.315, 0.251, 0.210, 0.182` at `E = 10⁶, 10⁸, 10¹⁰, 10¹²`). -/
theorem sec5_costPe_largeB {ι : Type*} {l : Filter ι} {B E : ι → ℕ}
    (hB : Tendsto (fun i => (B i : ℝ)) l atTop) (hE : Tendsto (fun i => (E i : ℝ)) l atTop)
    (hBE : Tendsto (fun i => Real.log (B i) / Real.log (E i)) l (𝓝 0)) :
    Tendsto (fun i => Real.log ((Nat.multichoose (B i * (B i + 1) / 2) (E i) : ℕ) : ℝ) /
      ((B i : ℝ) ^ 2 / 2 * Real.log (E i))) l (𝓝 1) := by
  sorry

/-- **Sec. V** (`peixoto2017:sec5:costPe`), more groups than edges can fill: along any filter on
which `B²/E → ∞`, with `E ≥ 1`, the description length of the edge counts is
`ln ((m  E)) = E ln(m/E) (1 + o(1))`, `m = B(B+1)/2`. This is the regime `B² ≫ E` that the paper
attaches to the `(B²/2) ln E` law; there the law fails (`sec5_costPe_printed`). Numbers: at
`E = 10³`, the ratio is `1.453, 1.144, 1.072, 1.036` at `m/E = 10, 10³, 10⁶, 10¹²` (it is about
`1 + 1/ln(m/E)`). -/
theorem sec5_costPe_manyGroups {ι : Type*} {l : Filter ι} {B E : ι → ℕ} (hE : ∀ i, 1 ≤ E i)
    (hBE : Tendsto (fun i => (B i : ℝ) ^ 2 / E i) l atTop) :
    Tendsto (fun i => Real.log ((Nat.multichoose (B i * (B i + 1) / 2) (E i) : ℕ) : ℝ) /
      (E i * Real.log (((B i * (B i + 1) / 2 : ℕ) : ℝ) / E i))) l (𝓝 1) := by
  sorry

/-- **Sec. V** (`peixoto2017:sec5:costPe`). The paper states `-ln P(e) ∼ (B²/2) ln E` "for
`B² ≫ E`", which is false: along any filter on which `B²/E → ∞`, with `E ≥ 2`,
`ln ((B(B+1)/2  E)) / ((B²/2) ln E) → 0` (for `B = 10³`, `E = 10⁴`: `-ln P(e) = 4.92 ⋅ 10⁴`
against `(B²/2) ln E = 4.61 ⋅ 10⁶`). -/
theorem sec5_costPe_printed {ι : Type*} {l : Filter ι} {B E : ι → ℕ} (hE : ∀ i, 2 ≤ E i)
    (hBE : Tendsto (fun i => (B i : ℝ) ^ 2 / E i) l atTop) :
    Tendsto (fun i => Real.log ((Nat.multichoose (B i * (B i + 1) / 2) (E i) : ℕ) : ℝ) /
      ((B i : ℝ) ^ 2 / 2 * Real.log (E i))) l (𝓝 0) := by
  sorry

end Peixoto2017
