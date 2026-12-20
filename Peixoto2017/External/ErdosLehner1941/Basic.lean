module

public import IntegerPartitions.ErdosLehner.FewParts
public import IntegerPartitions.ErdosLehner.LimitLaw

/-! # Erdős and Lehner: the number of parts of the partitions of an integer

P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
integer*, Duke Math. J. 8 (1941), 335-345.

Let `q(m, n)` be the number of partitions of `m` into at most `n` parts and `p(m)` the number of
partitions of `m`.

* Theorem 4.1: `q(m, n) ~ C(m - 1, n - 1)/n!` uniformly for `n = o(m^(1/3))`.
* Theorem 1.1: with `C = π √(2/3)`, if `n = C⁻¹ √m log m + x √m`, then
  `q(m, n)/p(m) → exp(-(2/C) e^{-C x/2})`.

Both are proved from the package IntegerPartitions, `Nat.erdosLehner_fewParts` and
`Nat.tendsto_partitionNumberAtMost_div_partitionNumber`, by the arguments of the source, with the
departures that the package records: for few parts, their Lemmas 4.2 to 4.5, with Canfield's count
of the compositions with a repeated part; for the limit law, the sieve over the distinct parts
larger than `n`, with Bonferroni's inequalities, the sieve sums estimated by the Hardy-Ramanujan
formula, and the partial sums of the exponential series. -/

@[expose] public section

open Filter Real Topology
open scoped Nat

namespace External.ErdosLehner1941

/-- **Erdős-Lehner, Theorem 4.1**: `q(m, n) ~ C(m - 1, n - 1)/n!` uniformly for `n = o(m^(1/3))`.
For every `ε > 0` there are `δ > 0` and `M` such that `q(m, n)/(C(m - 1, n - 1)/n!)` is within
`ε` of `1` for all `m ≥ M` and `n ≥ 1` with `n³ ≤ δ m`.

Proof: the package's `Nat.erdosLehner_fewParts`, by Erdős and Lehner's argument (their Lemmas 4.2
to 4.5), with Canfield's count of the compositions with a repeated part (Canfield 1997, Comment 5)
and the departures that the package records. -/
theorem fewParts {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → 1 ≤ n → (n : ℝ) ^ 3 ≤ δ * m →
      |(Nat.partitionNumberAtMost m n : ℝ) / ((m - 1).choose (n - 1) / (n ! : ℝ)) - 1| ≤ ε :=
  Nat.erdosLehner_fewParts hε

/-- **Erdős-Lehner, Theorem 1.1**: with `C = π √(2/3)`, along any `n(m)` with
`(n(m) - C⁻¹ √m log m)/√m → x`, `q(m, n(m))/p(m) → exp(-(2/C) e^{-C x/2})`, Gumbel's distribution
function of the number of parts of a uniformly random partition of `m`.

Proof: the package's `Nat.tendsto_partitionNumberAtMost_div_partitionNumber`, by Erdős and
Lehner's argument: the sieve over the distinct parts larger than `n`, with Bonferroni's
inequalities, the sieve sums estimated by the Hardy-Ramanujan formula (proved by Flajolet and
Sedgewick's saddle-point method, `External.HardyRamanujan1918`), and the partial sums of the
exponential series; with the departures that the package records. -/
theorem limitLaw {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun m : ℕ ↦ ((k m : ℝ) - (π * √(2 / 3))⁻¹ * √m * Real.log m) / √m) atTop
      (𝓝 x)) :
    Tendsto (fun m ↦ (Nat.partitionNumberAtMost m (k m) : ℝ) / Nat.partitionNumber m) atTop
      (𝓝 (Real.exp (-(2 / (π * √(2 / 3))) * Real.exp (-(π * √(2 / 3)) * x / 2)))) :=
  Nat.tendsto_partitionNumberAtMost_div_partitionNumber hk

end External.ErdosLehner1941
