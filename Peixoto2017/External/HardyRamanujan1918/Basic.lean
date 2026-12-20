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
Ramanujan's argument, with the departures that the package records: Cauchy's formula is taken on
the circle of radius `e^{-π/√(6m)}`, and the bound off the central arc is (4.8) of S. Brassesco and
A. Meyroneinc, *An expansion for the number of partitions of an integer*, Ramanujan J. 51 (2020),
563-592. -/

@[expose] public section

open Filter Real Asymptotics

namespace External.HardyRamanujan1918

/-- **Hardy-Ramanujan** (1918, (1.41)): `p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞`.

Proof: the package's `Nat.isEquivalent_partitionNumber`, by the saddle-point method of Flajolet and
Sedgewick (2009, Section VIII.6): Cauchy's formula on the circle of radius `e^{-π/√(6m)}`, the
modular transformation of the generating function and a Gaussian integral on the central arc, and
the bound (4.8) of Brassesco and Meyroneinc (2020) off it; Hardy and Ramanujan's own argument is
not followed. -/
theorem partitionNumber_isEquivalent :
    (fun m : ℕ ↦ (Nat.partitionNumber m : ℝ)) ~[atTop]
      fun m ↦ Real.exp (π * √(2 * m / 3)) / (4 * √3 * m) :=
  Nat.isEquivalent_partitionNumber

end External.HardyRamanujan1918
