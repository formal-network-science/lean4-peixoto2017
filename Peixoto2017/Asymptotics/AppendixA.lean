module

public import Peixoto2017.AppendixA
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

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
`E`. Here `ζ(2) = π²/6` (Mathlib's `hasSum_zeta_two`) and `ζ(3) = Li_3(1) = polylog 3 1`. -/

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

/-! ## Eqs. (A9)-(A10): the multipliers -/

/-- **Eqs. (A9)-(A10)** (`peixoto2017:eqA9`). For every `N, E > 0`, the constraints
`∑_{k ≥ 0} 1/(e^{λ + μk} - 1) = N` and `∑_{k ≥ 0} k/(e^{λ + μk} - 1) = E` have exactly one
solution `(λ, μ)` with `λ, μ > 0`. The map `(λ, μ) ↦ (∑_k ⟨n_k⟩, ∑_k k ⟨n_k⟩)` is minus the
gradient of the log partition function `ln Z = -∑_k ln(1 - e^{-λ - μk})` of Eqs. (A6)-(A7), which
is strictly convex on the open quadrant `λ, μ > 0` where `Z` is finite; the range of the map is the
whole quadrant `N, E > 0`. -/
theorem appA_constraints_existsUnique {N E : ℝ} (hN : 0 < N) (hE : 0 < E) :
    ∃! p : ℝ × ℝ, BoseConstraints N E p.1 p.2 := by
  sorry

/-! ## The limit of many nodes -/

/-- **Appendix A** (`peixoto2017:appA:solve`). The paper's `μ ≈ sqrt(ζ(2)/E)`, read as the limit
`μ sqrt E → sqrt ζ(2)`, `ζ(2) = π²/6`, in the thermodynamic limit at a fixed mean degree. The paper
derives it from the integral of Eq. (A12) with `λ → 0`; it holds for the exact constraints of
Eqs. (A9)-(A10), since the term `k = 0` does not enter `∑_k k ⟨n_k⟩` and `λ` is small against `μ`
(`λ ~ 1/N`, `appA_lam_mul_tendsto`, while `μ ~ sqrt(ζ(2)/(cN))`). -/
theorem appA_mu_sqrt_tendsto {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => μ i * Real.sqrt (E i)) l (𝓝 (Real.sqrt (Real.pi ^ 2 / 6))) := by
  sorry

/-- **Appendix A** (`peixoto2017:appA:solve`): condensation at degree `0`. The paper replaces the
sum of Eq. (A9) by the integral of Eq. (A11), which drops the term `k = 0`,
`⟨n_0⟩ = 1/(e^λ - 1)`. In the thermodynamic limit that term carries almost all of the nodes:
`⟨n_0⟩/N → 1`. The paper's `λ → 0` holds, at the rate of `appA_lam_mul_tendsto`. -/
theorem appA_condensation {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => boseOccupation (lam i) (μ i) 0 / N i) l (𝓝 1) := by
  sorry

/-- **Appendix A** (`peixoto2017:appA:solve`). The multiplier `λ` of the exact constraints of
Eqs. (A9)-(A10) satisfies `λ N → 1` in the thermodynamic limit: `λ → 0` as the paper says, with
`λ ~ 1/N`, since the nodes of degree `0` number `⟨n_0⟩ = 1/(e^λ - 1) ~ N`
(`appA_condensation`). -/
theorem appA_lam_mul_tendsto {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => lam i * N i) l (𝓝 1) := by
  sorry

/-- **Appendix A** (`peixoto2017:appA:solve`) and **Eq. (A11)** (`peixoto2017:eq:lambda`): the
integral route gives the wrong `λ`. Eq. (A11) holds exactly when `e^{-λ} = 1 - e^{-Nμ}`
(`appA_solve`), that is `λ = -ln(1 - e^{-Nμ}) ≈ e^{-Nμ}`, exponentially small in `sqrt N`. The
`λ` of the exact constraints of Eqs. (A9)-(A10) is larger than that value by a factor that tends to
infinity in the thermodynamic limit (it is `~ 1/N`, `appA_lam_mul_tendsto`). -/
theorem appA_integral_route_false {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => lam i / -Real.log (1 - Real.exp (-(N i * μ i)))) l atTop := by
  sorry

/-- **Eq. (A11)** (`peixoto2017:eq:lambda`). At the solution of the exact constraints of
Eqs. (A9)-(A10), the integral `Li_1(e^{-λ})/μ` of Eq. (A11), which the paper equates to `N`, is a
vanishing fraction of `N` in the thermodynamic limit: the integral misses the nodes of degree `0`
(`appA_condensation`). -/
theorem appA_integral_count_false {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => polylog 1 (Real.exp (-lam i)) / μ i / N i) l (𝓝 0) := by
  sorry

/-! ## Eq. (A13): the profile of the degree counts -/

/-- **Eq. (A13)** (`peixoto2017:eq:bose-einstein`). `⟨n_k⟩ ≈ 1/(exp(k sqrt(ζ(2)/E)) - 1)`,
`ζ(2) = π²/6`, read as the ratio of the two sides tending to `1` in the thermodynamic limit,
uniformly in the degrees `1 ≤ k = o(E)`: along every sequence of degrees `k_i ≥ 1` with
`k_i/E_i → 0`, `⟨n_{k_i}⟩ (exp(k_i sqrt(ζ(2)/E_i)) - 1) → 1`. A constant degree `k ≥ 1` is the
case of a constant sequence. The degree `0` is excluded: there the profile is singular, and
`⟨n_0⟩ ~ N` (`appA_condensation`).

The range `k = o(E)` cannot be widened: `(μ - sqrt(ζ(2)/E)) E → -1/4`, so that along `k/E → t > 0`
the ratio tends to `e^{t/4}`, and at `k = E` to `e^{1/4} ≈ 1.284`. Numbers, at `E = 10N`:
`(μ - sqrt(ζ(2)/E)) E = -0.607, -0.352, -0.284, -0.262` and the ratio at `k = E` is
`1.83, 1.42, 1.33, 1.30` at `N = 10³, 10⁴, 10⁵, 10⁶`; at `N = 10⁶` the ratio is
`0.9976, 1.0000, 1.0001, 1.0047, 1.0164` at `k = 1, E^{1/4}, E^{1/2}, E^{3/4}, E/ln E`. -/
theorem equationA13 {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) {k : ι → ℕ} (hk : ∀ᶠ i in l, 1 ≤ k i)
    (hkE : Tendsto (fun i => (k i : ℝ) / E i) l (𝓝 0)) :
    Tendsto (fun i => boseOccupation (lam i) (μ i) (k i) *
      (Real.exp (k i * Real.sqrt (Real.pi ^ 2 / 6 / E i)) - 1)) l (𝓝 1) := by
  sorry

/-! ## Eqs. (A14)-(A15): the second moment -/

/-- **Eq. (A14)** (`peixoto2017:eqA14`), for the sum. In the thermodynamic limit,
`N⟨k²⟩ = ∑_k k² ⟨n_k⟩ ~ 2ζ(3)/μ³`, `ζ(3) = Li_3(1)`: the sum is asymptotic to the integral
`2 Li_3(e^{-λ})/μ³` of Eq. (A14) (`equationA14`), with `λ → 0`. The term `k = 0` does not enter
the sum. The paper prints `Li_3(e^{-λ})/(2μ³)` for the integral, which is false
(`equationA14_printed_false`). -/
theorem appA_secondMoment_isEquivalent {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    (fun i => ∑' k : ℕ, (k : ℝ) ^ 2 * boseOccupation (lam i) (μ i) k) ~[l]
      fun i => 2 * polylog 3 1 / μ i ^ 3 := by
  sorry

/-- **Eq. (A15)** (`peixoto2017:eqA15`). In the thermodynamic limit, the second moment
`⟨k²⟩ = N⁻¹ ∑_k k² ⟨n_k⟩` satisfies `⟨k²⟩ ~ 2ζ(3)(⟨k⟩/ζ(2))^{3/2} sqrt N`, with `⟨k⟩ = E/N`,
`ζ(2) = π²/6` and `ζ(3) = Li_3(1)`. The paper prints the factor `ζ(3)/2`, which is false
(`equationA15_printed_false`); this is the correct form: the factor `Γ(3) = 2` of the integral of
Eq. (A14) multiplies. -/
theorem equationA15 {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    (fun i => (∑' k : ℕ, (k : ℝ) ^ 2 * boseOccupation (lam i) (μ i) k) / N i) ~[l]
      fun i => 2 * polylog 3 1 * (E i / N i / (Real.pi ^ 2 / 6)) ^ ((3 : ℝ) / 2) *
        Real.sqrt (N i) := by
  sorry

/-- **Eq. (A15)** (`peixoto2017:eqA15`). The second moment `⟨k²⟩ = N⁻¹ ∑_k k² ⟨n_k⟩` diverges in
the thermodynamic limit. -/
theorem equationA15_tendsto_atTop {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => (∑' k : ℕ, (k : ℝ) ^ 2 * boseOccupation (lam i) (μ i) k) / N i) l
      atTop := by
  sorry

/-- **Eq. (A15)** (`peixoto2017:eqA15`). The printed form `⟨k²⟩ = (ζ(3)/2)(⟨k⟩/ζ(2))^{3/2} sqrt N`
is wrong by a factor `4`: in the thermodynamic limit, the ratio of `⟨k²⟩` to it tends to `4`. -/
theorem equationA15_printed_false {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) :
    Tendsto (fun i => (∑' k : ℕ, (k : ℝ) ^ 2 * boseOccupation (lam i) (μ i) k) / N i /
      (polylog 3 1 / 2 * (E i / N i / (Real.pi ^ 2 / 6)) ^ ((3 : ℝ) / 2) * Real.sqrt (N i))) l
      (𝓝 4) := by
  sorry

/-! ## Eq. (A16): the limit forms of the profile -/

/-- **Eq. (A16)** (`peixoto2017:eqA16`), for `k ≪ sqrt E`. The profile
`1/(exp(k sqrt(ζ(2)/E)) - 1)` of Eq. (A13), `ζ(2) = π²/6`, is asymptotic to the power law
`sqrt(E/ζ(2))/k` when `k/sqrt E → 0`, along any filter. The paper's degrees are `k ≥ 1` and
`E > 0`; the statement needs no sign condition (where `k = 0` or `E ≤ 0` both sides are `0` in
Lean, and the profile is `~ 1/x` as its argument `x` tends to `0` from either side). -/
theorem equationA16_small {ι : Type*} {l : Filter ι} {k E : ι → ℝ}
    (h : Tendsto (fun i => k i / Real.sqrt (E i)) l (𝓝 0)) :
    (fun i => 1 / (Real.exp (k i * Real.sqrt (Real.pi ^ 2 / 6 / E i)) - 1)) ~[l]
      fun i => Real.sqrt (E i / (Real.pi ^ 2 / 6)) / k i := by
  sorry

/-- **Eq. (A16)** (`peixoto2017:eqA16`), for `k ≫ sqrt E`. The profile
`1/(exp(k sqrt(ζ(2)/E)) - 1)` of Eq. (A13), `ζ(2) = π²/6`, is asymptotic to the exponential
`exp(-k sqrt(ζ(2)/E))` when `k/sqrt E → ∞`, along any filter. -/
theorem equationA16_large {ι : Type*} {l : Filter ι} {k E : ι → ℝ}
    (h : Tendsto (fun i => k i / Real.sqrt (E i)) l atTop) :
    (fun i => 1 / (Real.exp (k i * Real.sqrt (Real.pi ^ 2 / 6 / E i)) - 1)) ~[l]
      fun i => Real.exp (-(k i * Real.sqrt (Real.pi ^ 2 / 6 / E i))) := by
  sorry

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
  sorry

/-- **Eq. (A16)** (`peixoto2017:eqA16`), for `k ≫ sqrt E`, for the occupations `⟨n_k⟩`
themselves. In the thermodynamic limit, along every sequence of degrees `k_i` with
`k_i/sqrt E_i → ∞` and `k_i/E_i → 0`, `⟨n_{k_i}⟩ ~ exp(-k_i sqrt(ζ(2)/E_i))`, `ζ(2) = π²/6`: the
degree counts decrease exponentially. It follows from Eq. (A13) (`equationA13`) and the limit
form of its profile (`equationA16_large`).

The condition `k/E → 0` is needed for the ratio: `(μ - sqrt(ζ(2)/E)) E → -1/4`, so that at `k = E`
the ratio of the two sides tends to `e^{1/4} ≈ 1.284` (`1.83, 1.42, 1.33, 1.30` at
`N = 10³, 10⁴, 10⁵, 10⁶`, `E = 10N`). Numbers, at `N = 10⁶`, `E = 10N`: the ratio is
`1.0047, 1.0164` at `k = E^{3/4}, E/ln E`. -/
theorem equationA16_occupation_large {ι : Type*} {l : Filter ι} {N E lam μ : ι → ℝ} {c : ℝ}
    (h : BoseLimit l N E lam μ c) {k : ι → ℕ}
    (hkE : Tendsto (fun i => (k i : ℝ) / Real.sqrt (E i)) l atTop)
    (hkE' : Tendsto (fun i => (k i : ℝ) / E i) l (𝓝 0)) :
    (fun i => boseOccupation (lam i) (μ i) (k i)) ~[l]
      fun i => Real.exp (-(k i * Real.sqrt (Real.pi ^ 2 / 6 / E i))) := by
  sorry

end Peixoto2017
