module

public import IntegerPartitions.HardyRamanujan.Basic

/-! # The Hardy-Ramanujan asymptotic formula for the partition function

G. H. Hardy, S. Ramanujan, *Asymptotic formulae in combinatory analysis*, Proc. London Math. Soc.
(2) 17 (1918), 75-115, formula (1.41) (announced in *Une formule asymptotique pour le nombre des
partitions de n*, C. R. Acad. Sci. Paris 164 (1917), 35-38):

`p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞`,

where `p(m)` is the number of partitions of `m`. Proved from the package IntegerPartitions,
`Nat.isEquivalent_partitionNumber`, by the saddle-point method of P. Flajolet and R. Sedgewick
(*Analytic Combinatorics*, Cambridge University Press, 2009, Section VIII.6), not by Hardy and
Ramanujan's argument: Cauchy's formula on their circle `|z| = 1 - π/√(6m)`, the expansion (68)
of `log P(z)` in `1 - z` on the central arc, from the Mellin expansion (67) of `log P(e^{-t})`, and
their step (ii) off it, with the repair and the completions that the package records. -/

@[expose] public section

open Filter Real Asymptotics

namespace External.HardyRamanujan1918

/-- **Hardy-Ramanujan** (1918, (1.41)): `p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞`.

Proof: the package's `Nat.isEquivalent_partitionNumber`, by the saddle-point method of Flajolet and
Sedgewick (2009, Section VIII.6): Cauchy's formula on their circle `|z| = 1 - π/√(6m)`, the
expansion (68) of `log P(z)` in `1 - z` and a Gaussian integral on the central arc, and their step
(ii) off it; Hardy and Ramanujan's own argument is not followed. -/
theorem partitionNumber_isEquivalent :
    (fun m : ℕ ↦ (Nat.partitionNumber m : ℝ)) ~[atTop]
      fun m ↦ Real.exp (π * √(2 * m / 3)) / (4 * √3 * m) :=
  Nat.isEquivalent_partitionNumber

end External.HardyRamanujan1918
