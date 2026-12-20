# Erdős and Lehner: the number of parts of the partitions of an integer

## Source

P. Erdős, J. Lehner, *The distribution of the number of summands in the partitions of a positive
integer*, Duke Math. J. 8 (1941), 335-345.

## Statement

Let `q(m, n)` be the number of partitions of `m` into at most `n` parts and `p(m)` the number of
partitions of `m`.

* Theorem 4.1 ([`External.ErdosLehner1941.fewParts`](Basic.lean#L39)): `q(m, n) ~ C(m - 1, n - 1)/n!` uniformly for
  `n = o(m^(1/3))`: for every `ε > 0` there are `δ > 0` and `M` such that the ratio is within `ε`
  of `1` for `m ≥ M`, `n ≥ 1` and `n³ ≤ δ m`.
* Theorem 1.1 ([`External.ErdosLehner1941.limitLaw`](Basic.lean#L53)): with `C = π √(2/3)`, along any `n(m)` with
  `(n(m) - C⁻¹ √m log m)/√m → x`, `q(m, n(m))/p(m) → exp(-(2/C) e^{-C x/2})`.

## Use in Peixoto 2017

Eq. (35) quotes Theorem 4.1 to compute `q(m, n)` for few parts, with a misprint (`m!` for `n!`);
the paper's restatement is [`Peixoto2017.equation35`](../../Asymptotics/Equivalence.lean#L125), with the printed form refuted by
[`Peixoto2017.equation35_printed`](../../Asymptotics/Equivalence.lean#L133). Eq. (36) quotes Theorem 1.1 as
`q(m, n) ≈ p(m) exp(-(√(6m)/π) e^{-π n/√(6m)})` "as long as `n ≫ √m`"; the source proves it at
the scale `n = (√(6m)/(2π)) log m + x √m`, which is the form of the paper's restatement,
[`Peixoto2017.equation36`](../../Asymptotics/Equivalence.lean#L163); at `n = ⌊√m⌋` the ratio of the two sides tends to `0`
([`Peixoto2017.equation36_printed`](../../Asymptotics/Equivalence.lean#L453)). The paper uses Eq. (36), with Eq. (38), to estimate
`log q(e_r, n_r)` in Eq. (39), where `n_r` is proportional to `e_r`, outside the window of
Theorem 1.1. The formalization's Eq. (39) ([`Peixoto2017.equation39_log_q_bigO`](../../Asymptotics/Model.lean#L2432)) uses in its place
`q(m, n) ≤ p(m)`, the inequality that Eq. (36) refines, with Eq. (38); this is its departure from
the paper's derivation.

## Proof

From the package IntegerPartitions: [`Nat.erdosLehner_fewParts`](https://github.com/vltanh/lean4-integer-partitions/blob/ed362c9e3a19951a8ed122e72be3c93212d7e5ed/IntegerPartitions/ErdosLehner/FewParts.lean#L332) and
[`Nat.tendsto_partitionNumberAtMost_div_partitionNumber`](https://github.com/vltanh/lean4-integer-partitions/blob/ed362c9e3a19951a8ed122e72be3c93212d7e5ed/IntegerPartitions/ErdosLehner/LimitLaw.lean#L89), each by the argument of the source. Few
parts: their Lemmas 4.2 to 4.5, with Canfield's count of the compositions with a repeated part
(Canfield 1997, Comment 5). The limit law: the sieve over the distinct parts larger than `n`, with
Bonferroni's inequalities, the sieve sums estimated by the Hardy-Ramanujan formula (proved by
Flajolet and Sedgewick's saddle-point method, `HardyRamanujan1918/`), and the partial sums of the
exponential series. The departures that the package records:

* the limit law splits the sums of the sieve at `⌈√m log² m⌉` instead of the source's `m^(3/4)`,
  where the error of the expansion `√(m - k - r) ≈ √m - (k + r)/(2√m)` is `O(1)`, not `o(1)`; and
  the source's "`S_ν` similarly" is written out for every `ν`;
* in the few-parts theorem, the case `s = n/2` of (4.43), which the source omits, is bounded by
  the injection of (4.44); Lemma 4.2 is stated with the constant its proof gives (`1/4`, not
  `1/2`); and the uniformity of footnote 6 has its own `δ` for `n³/m`.
