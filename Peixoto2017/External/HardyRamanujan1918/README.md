# Hardy and Ramanujan: the asymptotic formula for the partition function

## Source

G. H. Hardy, S. Ramanujan, *Asymptotic formulae in combinatory analysis*, Proc. London Math. Soc.
(2) 17 (1918), 75-115, formula (1.41), announced in *Une formule asymptotique pour le nombre des
partitions de n*, C. R. Acad. Sci. Paris 164 (1917), 35-38.

## Statement

`p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞`, where `p(m)` is the number of partitions of `m`
(`External.HardyRamanujan1918.partitionNumber_isEquivalent`).

## Use in Peixoto 2017

Eq. (38) quotes the formula; the paper's restatement is `Peixoto2017.equation38`, with
`p(m) = q(m, m)`. The paper uses it, with Eq. (36), to estimate `log q(e_r, n_r)` in Eq. (39); the
formalization's Eq. (39) uses instead the elementary bound `p(m) ≤ e^{π √(2m/3)}` for every `m`
(`Nat.partitionNumberAtMost_le_exp`, in `Peixoto2017.equation39_log_q`), whose exponent is that of
the formula.

## Proof

From the package IntegerPartitions: `Nat.isEquivalent_partitionNumber`, by the saddle-point method
of P. Flajolet and R. Sedgewick (*Analytic Combinatorics*, Cambridge University Press, 2009,
Section VIII.6): Cauchy's formula on their circle `|z| = 1 - π/√(6m)`; on the central arc, the
Mellin expansion (67) of `log P(e^{-t})`, from the Mellin transform `Γ(s)ζ(s)ζ(s+1)` of their
Appendix B.7, and a Gaussian integral; off it, their step (ii). The package records where it
completes their text: the expansion (67) on the sectors that the central arc needs, the growth of
the Mellin transform on vertical lines, and step (ii) at every angle. Hardy and Ramanujan's own
argument, the Farey dissection of their main theorem, is not followed.
