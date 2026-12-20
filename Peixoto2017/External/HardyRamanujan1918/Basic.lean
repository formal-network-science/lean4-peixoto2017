module

public import IntegerPartitions.HardyRamanujan.Basic

/-! # The Hardy-Ramanujan asymptotic formula for the partition function

G. H. Hardy, S. Ramanujan, *Asymptotic formulae in combinatory analysis*, Proc. London Math. Soc.
(2) 17 (1918), 75-115, formula (1.41) (announced in *Une formule asymptotique pour le nombre des
partitions de n*, C. R. Acad. Sci. Paris 164 (1917), 35-38):

`p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞`,

where `p(m)` is the number of partitions of `m`. Proved from the package IntegerPartitions:
`Nat.isEquivalent_partitionNumber`. -/

@[expose] public section

open Filter Real Asymptotics

namespace External.HardyRamanujan1918

/-- **Hardy-Ramanujan** (1918, (1.41)): `p(m) ~ exp(π √(2m/3)) / (4 √3 m)` as `m → ∞`. -/
theorem partitionNumber_isEquivalent :
    (fun m : ℕ ↦ (Nat.partitionNumber m : ℝ)) ~[atTop]
      fun m ↦ Real.exp (π * √(2 * m / 3)) / (4 * √3 * m) :=
  Nat.isEquivalent_partitionNumber

end External.HardyRamanujan1918
