# Hardy and Ramanujan: the asymptotic formula for the partition function

## Source

G. H. Hardy, S. Ramanujan, *Asymptotic formulae in combinatory analysis*, Proc. London Math. Soc.
(2) 17 (1918), 75-115, formula (1.41), announced in *Une formule asymptotique pour le nombre des
partitions de n*, C. R. Acad. Sci. Paris 164 (1917), 35-38.

## Statement

`p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞`, where `p(m)` is the number of partitions of `m`
([`External.HardyRamanujan1918.partitionNumber_isEquivalent`](Basic.lean#L32)).

## Use in Peixoto 2017

Eq. (38) quotes the formula; the paper's restatement is [`Peixoto2017.equation38`](../../Asymptotics/Equivalence.lean#L537), with
`p(m) = q(m, m)`. The paper uses it, with Eq. (36), to estimate `log q(e_r, n_r)` in Eq. (39). The
formalization's Eq. (39) uses it with `q(m, n) ≤ q(m, m) = p(m)` in place of Eq. (36)
([`Peixoto2017.equation39_log_q_bigO`](../../Asymptotics/Model.lean#L2386)): for large `m` the formula gives `p(m) ≤ e^{π √(2m/3)}`, and
the finitely many other `m` add a constant that the formula does not make explicit. The forms with
explicit constants ([`Peixoto2017.equation39_log_q`](../../Asymptotics/Model.lean#L2465) and the theorems built on it) use the elementary
bound `p(m) ≤ e^{π √(2m/3)}` for every `m` ([`Nat.partitionNumberAtMost_le_exp`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/UpperBound/Basic.lean#L207)), whose exponent is
that of the formula, in place of the formula: an alternative to the paper's route, which no proof
of a result of the paper uses.

## Proof

From the package IntegerPartitions: [`Nat.isEquivalent_partitionNumber`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/HardyRamanujan/Basic.lean#L160), by the saddle-point method
of P. Flajolet and R. Sedgewick (*Analytic Combinatorics*, Cambridge University Press, 2009,
Section VIII.6): Cauchy's formula on their circle `|z| = 1 - π/√(6m)`; on the central arc, the
expansion (68) of `log P(z)` in `1 - z`, from the Mellin expansion (67) of `log P(e^{-t})` and the
Mellin transform `Γ(s)ζ(s)ζ(s+1)` of their Appendix B.7, and a Gaussian integral; off it, their
step (ii). The package records where it repairs and completes their text: the factor `1/√(2π)` of
(68), which their display before Proposition VIII.6 omits; the expansion (67) on the sectors that
the central arc needs; the growth of the Mellin transform on vertical lines; the analysis of the
central region, written out with a uniform form of their (25); and step (ii) at every angle. Hardy and Ramanujan's own
argument, the Farey dissection of their main theorem, is not followed.
