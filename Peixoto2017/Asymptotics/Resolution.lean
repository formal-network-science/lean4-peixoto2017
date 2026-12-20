module

public import Peixoto2017.Resolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semifield
import IntegerPartitions.Recurrence.Basic
import IntegerPartitions.UpperBound.Basic
import Peixoto2017.Equivalence
import NetworkScience.Partition.Basic

/-! # Peixoto 2017, Sec. V: the resolution limit (asymptotic claims)

Sec. V merges the planted groups into `q` equal groups of `N/q` nodes, each with `E/q` edges
(`e_rr = 2E/q`), and treats `q` as a real variable: the factorials of Eqs. (63)-(66) are taken at
non-integer arguments, `x! = Γ(x + 1)`. The log-joints of the planted partition are defined here
as functions of real `N`, `E` and `q`, each with the partition prior (64):

* `plantedFlatLogJoint`: the microcanonical model with the uniform priors of the degrees and of
  the edge counts (Eqs. (63)-(66));
* `plantedNestedLogJoint`: the same model with the hierarchical edge prior of the uniform
  hierarchy `B_l = q/σ^l` (Eq. (71)), whose top level merges the `q/σ^{L-1} ∈ (1, σ]` groups
  left after `L - 1` levels;
* `plantedCanonical1LogJoint`, `plantedCanonical2LogJoint`: the canonical models of Eqs. (51)
  and (55);
* `plantedRegularLogJoint`: the microcanonical model with the prior conditioned on the degree
  counts (Eqs. (27)-(29)), for a network whose nodes all have the same degree; its `q(m, n)` is
  taken at `n = ⌊N/q⌋`.

At integer `q` dividing `N` and `E` (and `q = σ^L` for the hierarchy), each is the logarithm of the
library's joint minus `ln Ξ(A)`, a term that does not depend on the partition.

The claims: the expansion of Eq. (68) with an explicit error, in a coarse and in a sharp form; the
law `B* = min(B, x(⟨k⟩) √N)` of Eqs. (69)-(70) for every maximizer, in each regime of `B/√N`; for
the canonical variants, the same `√N` law with the constant `x₁(⟨k⟩)` of their own leading-order
equation for Eq. (51) and `x(⟨k⟩)` for Eq. (55), where the paper states `√(N/ln N)`; for the prior
conditioned on the degree counts, the law `x(⟨k⟩) √N` of the uniform prior, for regular degree
sequences; for the uniform hierarchy, the `N/ln N` law with the constant `(σ - 1)(⟨k⟩ - 2)/(2σ)`
where Eq. (73) prints `(σ - 1)(⟨k⟩ - 2)/(σ(σ + 1))`, and the expansions of `ln P(e)` that replace
the one stated before Eq. (72): at `q = σ^L` in every regime, and at a real number of groups `q`
with the partition priors of the upper levels as the leading term.

Conventions are those of `Peixoto2017.Defs`; `Real.log 0 = 0`, so that `0 ln 0 = 0`. -/

@[expose] public section

namespace Peixoto2017

open Finset Filter
open scoped Nat Topology

/-! ## The log-joints of the planted partition at a real number of groups -/

/-- `ln x!` for real `x`, as `ln Γ(x + 1)`: the extension of the logarithm of the factorial to
non-integer arguments through which Sec. V treats the number of groups as a real variable. At a
natural number `n` it is `ln n!` (`Real.Gamma_nat_eq_factorial`). -/
noncomputable def realLogFactorial (x : ℝ) : ℝ :=
  Real.log (Real.Gamma (x + 1))

/-- `ln C(n, k) = ln n! - ln k! - ln (n - k)!`, with `realLogFactorial`. -/
noncomputable def realLogChoose (n k : ℝ) : ℝ :=
  realLogFactorial n - realLogFactorial k - realLogFactorial (n - k)

/-- `ln ((n m)) = ln C(n + m - 1, m)`, the logarithm of the number of multisets of `m` elements of
a set of `n`, with `realLogFactorial`. -/
noncomputable def realLogMultichoose (n m : ℝ) : ℝ :=
  realLogChoose (n + m - 1) m

/-- The logarithm of the likelihood of Eq. (63) at `q` groups, without the factor
`Ξ(A) = ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)`, which does not depend on the partition:
`q ln((2E/q)!! / (2E/q)!)`, with `(2m)!! = 2^m m!` at `m = E/q`, the edges inside a group. -/
noncomputable def plantedLogLikelihood (E q : ℝ) : ℝ :=
  q * (E / q * Real.log 2 + realLogFactorial (E / q) - realLogFactorial (2 * E / q))

/-- The logarithm of the uniform degree prior of Eq. (66) at `q` groups:
`-q ln ((N/q  2E/q))`. -/
noncomputable def plantedLogDegreePrior (N E q : ℝ) : ℝ :=
  -(q * realLogMultichoose (N / q) (2 * E / q))

/-- The logarithm of the uniform edge prior of Eq. (65) (with its exponent `-1`) at `q` groups:
`-ln ((q(q+1)/2  E))`. -/
noncomputable def plantedLogEdgePrior (E q : ℝ) : ℝ :=
  -realLogMultichoose (q * (q + 1) / 2) E

/-- The logarithm of the partition prior of Eq. (64) at `q` groups of `N/q` nodes:
`q ln (N/q)! - ln N! - ln C(N - 1, q - 1) - ln N`. -/
noncomputable def plantedLogPartitionPrior (N q : ℝ) : ℝ :=
  q * realLogFactorial (N / q) - realLogFactorial N - realLogChoose (N - 1) (q - 1) - Real.log N

/-- The log-joint `ln P(A, k, e, b(q)) - ln Ξ(A)` of the planted partition merged into `q` equal
groups (Peixoto 2017, Sec. V), for the microcanonical model with the uniform degree prior and the
uniform edge prior: the sum of the logarithms of Eqs. (63)-(66) with `B` replaced by `q`, as a
function of real `N`, `E` and `q` through `x! = Γ(x + 1)`. At integer `q` dividing `N` and `E` it
is `ln flatJoint - ln Ξ(A)` (`log_flatJoint_planted`): `Γ(n + 1) = n!`, `(2m)!! = 2^m m!` and
`((n m)) = C(n + m - 1, m)` turn each factor of Eqs. (63)-(66) into the corresponding term. -/
noncomputable def plantedFlatLogJoint (N E q : ℝ) : ℝ :=
  plantedLogLikelihood E q + plantedLogDegreePrior N E q + plantedLogEdgePrior E q +
    plantedLogPartitionPrior N q

/-- The number of partitions of the uniform hierarchy above `q` groups, `⌈log_σ q⌉`: the levels
`l = 1, …, L` with `σ^{L-1} < q ≤ σ^L`. -/
noncomputable def uniformHierarchyDepth (σ : ℕ) (q : ℝ) : ℕ :=
  ⌈Real.logb σ q⌉₊

/-- The number of groups `B_l = max(q/σ^l, 1)` at level `l` of the uniform hierarchy above `q`
groups: `q/σ^l` below the top level, and `1` at the top (`B_0 = q` for `q ≥ 1`). -/
noncomputable def uniformLevelSize (σ : ℕ) (q : ℝ) (l : ℕ) : ℝ :=
  max (q / (σ : ℝ) ^ l) 1

/-- The logarithm of the factor of one level of Eq. (71), for real sizes: `B` groups, each made of
`n = B'/B` of the `B'` groups of the level below, with `E` edges, all inside the groups:
`-B ln ((n(n + 1)/2  E/B)) + B ln n! - ln B'! - ln C(B' - 1, B - 1) - ln B'`, the multigraph factor
of Eq. (42) and the partition prior of Eq. (23) with `N → B'`. -/
noncomputable def logLevelFactor (E B B' : ℝ) : ℝ :=
  -(B * realLogMultichoose (B' / B * (B' / B + 1) / 2) (E / B)) +
    (B * realLogFactorial (B' / B) - realLogFactorial B' - realLogChoose (B' - 1) (B - 1) -
      Real.log B')

/-- The logarithm of the hierarchical edge prior of the planted edge counts with the uniform
hierarchy above `q` groups (Eq. (71), with the factors `1/B_{l-1}` of Eq. (23) and the second
argument `E/B_l` of the multigraph factor), as a function of real `E` and `q`: the sum of the
factors `logLevelFactor E B_l B_{l-1}` of the levels `l = 1, …, ⌈log_σ q⌉`, with
`B_l = max(q/σ^l, 1)`; the groups of level `l` are made of `σ` groups of the level below, except at
the top level, which merges the `B_{L-1} = q/σ^{L-1} ∈ (1, σ]` remaining groups into one, so that
the function is continuous in `q`. At `q = σ^L` every level merges `σ` groups, and the function is
the logarithm of Eq. (71) (`log_nestedJoint_planted`). -/
noncomputable def logUniformHierarchyPrior (σ : ℕ) (E q : ℝ) : ℝ :=
  ∑ l ∈ Icc 1 (uniformHierarchyDepth σ q),
    logLevelFactor E (uniformLevelSize σ q l) (uniformLevelSize σ q (l - 1))

/-- The log-joint `ln P(A, k, {e_l}, {b_l}) - ln Ξ(A)` of the planted partition merged into `q`
equal groups, for the hierarchical model with the uniform degree prior and the uniform hierarchy
`B_l = q/σ^l` above the `q` groups (Peixoto 2017, Sec. V, Eq. (71)): Eqs. (63), (64), (66) and the
logarithm of Eq. (71), as a function of real `N`, `E` and `q`. -/
noncomputable def plantedNestedLogJoint (σ : ℕ) (N E q : ℝ) : ℝ :=
  plantedLogLikelihood E q + plantedLogDegreePrior N E q + plantedLogPartitionPrior N q +
    logUniformHierarchyPrior σ E q

/-- The log-joint `ln P_1(A | b(q)) + ln P(b(q)) - ln Ξ(A)` of the canonical model of option 1
(Eq. (51)) at the planted partition merged into `q` equal groups, with the partition prior (64),
as a function of real `N`, `E` and `q`. With `p = 2E/N²`, `n = N/q`, `e_rs = 0` for `r ≠ s` and
`e_rr/2 = E/q`, Eq. (51) is the product of `p^E`, `(p n² + 1)^{-q(q-1)/2}`,
`((E/q)! (p n²/2 + 1)^{-(E/q + 1)})^q`, `(n^{2E/q} (n - 1)!/(2E/q + n - 1)!)^q` and `Ξ(A)`. -/
noncomputable def plantedCanonical1LogJoint (N E q : ℝ) : ℝ :=
  E * Real.log (2 * E / N ^ 2) -
      q * (q - 1) / 2 * Real.log (2 * E / N ^ 2 * (N / q) ^ 2 + 1) +
    q * (realLogFactorial (E / q) -
      (E / q + 1) * Real.log (2 * E / N ^ 2 * (N / q) ^ 2 / 2 + 1)) +
    q * (2 * E / q * Real.log (N / q) + realLogFactorial (N / q - 1) -
      realLogFactorial (2 * E / q + N / q - 1)) +
    plantedLogPartitionPrior N q

/-- The log-joint `ln P_2(A | b(q)) + ln P(b(q)) - ln Ξ(A)` of the canonical model of option 2
(Eq. (55)) at the planted partition merged into `q` equal groups, with the partition prior (64),
as a function of real `N`, `E` and `q`. With `λ̄ = 2E/(q(q+1))`, `n = N/q`, `e_rs = 0` for
`r ≠ s` and `e_rr!! = (2E/q)!! = 2^{E/q} (E/q)!`, Eq. (55) is
`λ̄^E (λ̄ + 1)^{-(E + q(q+1)/2)} (2^{E/q} (E/q)!)^q ((n - 1)!/(2E/q + n - 1)!)^q Ξ(A)`. -/
noncomputable def plantedCanonical2LogJoint (N E q : ℝ) : ℝ :=
  E * Real.log (2 * E / (q * (q + 1))) -
      (E + q * (q + 1) / 2) * Real.log (2 * E / (q * (q + 1)) + 1) +
    q * (E / q * Real.log 2 + realLogFactorial (E / q)) +
    q * (realLogFactorial (N / q - 1) - realLogFactorial (2 * E / q + N / q - 1)) +
    plantedLogPartitionPrior N q

/-! ## At integer `q`: the logarithms of the library's joints -/

/-- `realLogFactorial` at a natural number `n` is `ln n!`. -/
private theorem realLogFactorial_natCast (n : ℕ) : realLogFactorial n = Real.log (n ! : ℝ) := by
  rw [realLogFactorial, Real.Gamma_nat_eq_factorial]

/-- `realLogChoose` at natural numbers `k ≤ n` is `ln C(n, k)`. -/
private theorem realLogChoose_natCast {n k : ℕ} (h : k ≤ n) :
    realLogChoose n k = Real.log (n.choose k : ℝ) := by
  rw [realLogChoose, ← Nat.cast_sub h, realLogFactorial_natCast, realLogFactorial_natCast,
    realLogFactorial_natCast, Nat.cast_choose ℝ h, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring

/-- `realLogMultichoose` at natural numbers `n ≥ 1` and `m` is `ln ((n m))`. -/
private theorem realLogMultichoose_natCast {n m : ℕ} (hn : 1 ≤ n) :
    realLogMultichoose n m = Real.log (Nat.multichoose n m : ℝ) := by
  rw [realLogMultichoose, Nat.multichoose_eq, ← realLogChoose_natCast (by omega : m ≤ n + m - 1),
    Nat.cast_sub (by omega : 1 ≤ n + m)]
  push_cast
  rfl

/-- `((n m)) > 0` for `n ≥ 1`. -/
private theorem multichoose_pos {n m : ℕ} (hn : 1 ≤ n) : 0 < Nat.multichoose n m := by
  rw [Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

/-- `Ξ(A) > 0`. -/
private theorem xi_pos {N : ℕ} (A : Fin N → Fin N → ℕ) : 0 < xi A := by
  unfold xi
  refine div_pos (prod_pos fun i _ => by positivity) (mul_pos
    (prod_pos fun i _ => prod_pos fun j _ => by positivity)
    (prod_pos fun i _ => by exact_mod_cast Nat.doubleFactorial_pos _))

/-- The degrees fit the edge counts of their own multigraph: `∑_{i ∈ r} k_i = e_r`. -/
private theorem degreesFit_blockEdges {N B : ℕ} (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    DegreesFit (degree A) b (blockEdges A b) := by
  intro r
  simp only [degreeTotal, edgeTotal, blockEdges, degree]
  exact (sum_comm.trans (sum_congr rfl fun i _ => sum_fiberwise univ b (A i))).symm

/-- The sizes of a partition into `q` groups of `N/q` nodes: `q (N/q) = N`, and `N/q ≥ 1` when
`0 < q ≤ N`. -/
private theorem planted_sizes {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N) (b : Fin N → Fin q)
    (hb : ∀ r, blockSize b r = N / q) : q * (N / q) = N ∧ 1 ≤ N / q := by
  have hsum : ∑ r, blockSize b r = N :=
    (NetworkScience.sum_blockSize b).trans (Fintype.card_fin N)
  have hqn : q * (N / q) = N := by
    have : ∑ r, blockSize b r = q * (N / q) := by simp [hb]
    exact this.symm.trans hsum
  refine ⟨hqn, Nat.pos_of_ne_zero fun h => ?_⟩
  rw [h, mul_zero] at hqn
  omega

/-- A partition into groups of `n ≥ 1` nodes each is onto. -/
private theorem surjective_of_planted_sizes {N q n : ℕ} (hn : 1 ≤ n) (b : Fin N → Fin q)
    (hb : ∀ r, blockSize b r = n) : Function.Surjective b := fun r => by
  obtain ⟨i, hi⟩ := card_pos.1 (by rw [← blockSize, hb r]; omega : 0 < #{i | b i = r})
  exact ⟨i, (mem_filter.1 hi).2⟩

/-- A multigraph with the planted edge counts of `q` groups, `q` dividing `E`, has `E` edges. -/
private theorem numEdges_of_planted {N q : ℕ} (hq : 0 < q) {A : Fin N → Fin N → ℕ}
    (b : Fin N → Fin q) {E : ℕ} (hE : q ∣ E) (he : blockEdges A b = plantedEdges q E) :
    numEdges A = E := by
  have hsumA : ∑ r, ∑ s, blockEdges A b r s = ∑ i, ∑ j, A i j := by
    simp only [blockEdges]
    rw [← sum_fiberwise univ b (fun i => ∑ j, A i j)]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_fiberwise univ b (A i)
  obtain ⟨m, rfl⟩ := hE
  rw [numEdges, ← hsumA, he]
  simp only [plantedEdges, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [mul_left_comm 2 q m, Nat.mul_div_cancel_left _ hq, mul_left_comm,
    Nat.mul_div_cancel_left _ two_pos]

/-- The diagonal of the planted edge counts: `e_rr = 2E/q`. -/
private theorem plantedEdges_self (q E : ℕ) (r : Fin q) : plantedEdges q E r r = 2 * E / q := by
  simp [plantedEdges]

/-- `e_r = 2E/q` for the planted edge counts. -/
private theorem edgeTotal_plantedEdges_eq (q E : ℕ) (r : Fin q) :
    edgeTotal (plantedEdges q E) r = 2 * E / q := by
  simp [edgeTotal, plantedEdges]

/-- The pairs of groups `r < s` are `q(q - 1)/2` in number. -/
private theorem sum_card_Ioi_fin (q : ℕ) : ∑ r : Fin q, #(Ioi r) = q * (q - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => q - 1 - i) q]
  have h1 : ∑ i ∈ range q, (q - 1 - i) = ∑ i ∈ range q, i := sum_range_reflect (fun i => i) q
  rw [h1]
  exact (Nat.div_eq_of_eq_mul_left two_pos (sum_range_id_mul_two q).symm).symm

/-- A product over the pairs of groups `r < s` of a function of the planted edge counts, which
vanish there. -/
private theorem prod_Ioi_plantedEdges {q E : ℕ} (g : ℕ → ℝ) :
    ∏ r : Fin q, ∏ s ∈ Ioi r, g (plantedEdges q E r s) = g 0 ^ (q * (q - 1) / 2) := by
  rw [← sum_card_Ioi_fin, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun r _ => ?_
  rw [← prod_const]
  exact prod_congr rfl fun s hs => by rw [plantedEdges, ite_eq_right (ne_of_lt (mem_Ioi.1 hs))]

/-- The logarithm of the closed forms of Eqs. (63), (66) and (64) at `q` groups of `N/q` nodes
with `2m` half-edges each, the factor `Ξ(A)` of Eq. (63) replaced by any `X > 0`. -/
private theorem log_base_closed {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N) (hqn : q * (N / q) = N)
    (hn : 1 ≤ N / q) (m : ℕ) {X : ℝ} (hX : 0 < X) :
    Real.log (((2 ^ m * m ! : ℕ) : ℝ) ^ q / ((2 * m)! : ℝ) ^ q * X *
        ((Nat.multichoose (N / q) (2 * m) : ℕ) : ℝ)⁻¹ ^ q *
        (((N / q)! : ℝ) ^ q / (N ! : ℝ) * ((N - 1).choose (q - 1) : ℝ)⁻¹ * (N : ℝ)⁻¹)) =
      plantedLogLikelihood ((q * m : ℕ) : ℝ) q + plantedLogDegreePrior N ((q * m : ℕ) : ℝ) q +
        plantedLogPartitionPrior N q + Real.log X := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hE1 : ((q * m : ℕ) : ℝ) / q = m := by push_cast; field_simp
  have hE2 : 2 * ((q * m : ℕ) : ℝ) / q = ((2 * m : ℕ) : ℝ) := by push_cast; field_simp
  have hNq : (N : ℝ) / q = ((N / q : ℕ) : ℝ) := (Nat.cast_div ⟨_, hqn.symm⟩ hqR).symm
  have hN1 : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    simp
  have hq1 : (q : ℝ) - 1 = ((q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    simp
  simp only [plantedLogLikelihood, plantedLogDegreePrior, plantedLogPartitionPrior]
  rw [hE1, hE2, hNq, hN1, hq1, realLogFactorial_natCast, realLogFactorial_natCast,
    realLogFactorial_natCast, realLogFactorial_natCast, realLogMultichoose_natCast hn,
    realLogChoose_natCast (by omega : q - 1 ≤ N - 1)]
  have h1 : (0 : ℝ) < Nat.multichoose (N / q) (2 * m) := by exact_mod_cast multichoose_pos hn
  have h3 : (0 : ℝ) < (N - 1).choose (q - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h4 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Nat.cast_mul (α := ℝ) (2 ^ m) (m !), Nat.cast_pow, Nat.cast_ofNat]
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_inv]
  ring

/-- The number of levels of the uniform hierarchy above `σ^L` groups is `L`. -/
private theorem uniformHierarchyDepth_pow {σ : ℕ} (hσ : 2 ≤ σ) (L : ℕ) :
    uniformHierarchyDepth σ ((σ ^ L : ℕ) : ℝ) = L := by
  have hσ1 : (1 : ℝ) < σ := by exact_mod_cast (by omega : 1 < σ)
  rw [uniformHierarchyDepth, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hσ1, mul_one,
    Nat.ceil_natCast]

/-- The level sizes of the uniform hierarchy above `σ^L` groups are `B_l = σ^{L-l}`. -/
private theorem uniformLevelSize_pow {σ : ℕ} (hσ : 2 ≤ σ) {L l : ℕ} (hl : l ≤ L) :
    uniformLevelSize σ ((σ ^ L : ℕ) : ℝ) l = ((σ ^ (L - l) : ℕ) : ℝ) := by
  have hσ0 : (0 : ℝ) < σ := by exact_mod_cast (by omega : 0 < σ)
  have h : ((σ ^ L : ℕ) : ℝ) / (σ : ℝ) ^ l = ((σ ^ (L - l) : ℕ) : ℝ) := by
    rw [div_eq_iff (by positivity)]
    push_cast
    rw [← pow_add, Nat.sub_add_cancel hl]
  rw [uniformLevelSize, h, max_eq_left]
  exact_mod_cast Nat.one_le_pow _ _ (by omega)

/-- The factor of level `l` of Eq. (71) above `σ^L` groups with `E = σ^L c` edges is positive, and
its logarithm is `logLevelFactor E B_l B_{l-1}`. -/
private theorem eq71_level {σ : ℕ} (hσ : 2 ≤ σ) {L l : ℕ} (c : ℕ) (hl1 : 1 ≤ l) (hlL : l ≤ L) :
    0 < ((Nat.multichoose (σ * (σ + 1) / 2) (σ ^ L * c * σ ^ l / σ ^ L) : ℕ) : ℝ)⁻¹ ^
          (σ ^ L / σ ^ l) *
        ((σ ! : ℝ) ^ (σ ^ L / σ ^ l) / ((σ ^ L / σ ^ (l - 1))! : ℝ) *
          ((σ ^ L / σ ^ (l - 1) - 1).choose (σ ^ L / σ ^ l - 1) : ℝ)⁻¹ *
          ((σ ^ L / σ ^ (l - 1) : ℕ) : ℝ)⁻¹) ∧
    Real.log (((Nat.multichoose (σ * (σ + 1) / 2) (σ ^ L * c * σ ^ l / σ ^ L) : ℕ) : ℝ)⁻¹ ^
          (σ ^ L / σ ^ l) *
        ((σ ! : ℝ) ^ (σ ^ L / σ ^ l) / ((σ ^ L / σ ^ (l - 1))! : ℝ) *
          ((σ ^ L / σ ^ (l - 1) - 1).choose (σ ^ L / σ ^ l - 1) : ℝ)⁻¹ *
          ((σ ^ L / σ ^ (l - 1) : ℕ) : ℝ)⁻¹)) =
      logLevelFactor ((σ ^ L * c : ℕ) : ℝ) (uniformLevelSize σ ((σ ^ L : ℕ) : ℝ) l)
        (uniformLevelSize σ ((σ ^ L : ℕ) : ℝ) (l - 1)) := by
  have hσ0 : 0 < σ := by omega
  have e1 : σ ^ L / σ ^ l = σ ^ (L - l) := Nat.pow_div hlL hσ0
  have e2 : σ ^ L / σ ^ (l - 1) = σ * σ ^ (L - l) := by
    rw [Nat.pow_div (by omega) hσ0, ← pow_succ']
    congr 1
    omega
  have e3 : σ ^ L * c * σ ^ l / σ ^ L = c * σ ^ l := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hσ0 L)]
  have e4 : σ ^ (L - (l - 1)) = σ * σ ^ (L - l) := by
    rw [← pow_succ']
    congr 1
    omega
  have e5 : σ ^ L * c = σ ^ (L - l) * (c * σ ^ l) := by
    have : σ ^ L = σ ^ (L - l) * σ ^ l := by rw [← pow_add, Nat.sub_add_cancel hlL]
    rw [this]
    ring
  rw [uniformLevelSize_pow hσ hlL, uniformLevelSize_pow hσ (by omega : l - 1 ≤ L), e1, e2, e3,
    e4, e5]
  set k := L - l
  set x := c * σ ^ l
  have hk : 1 ≤ σ ^ k := Nat.one_le_pow _ _ hσ0
  have hkk : σ ^ k ≤ σ * σ ^ k := Nat.le_mul_of_pos_left _ hσ0
  have hM1 : 1 ≤ σ * (σ + 1) / 2 := by
    have : 2 ≤ σ * (σ + 1) := by nlinarith
    omega
  have h1 : (0 : ℝ) < Nat.multichoose (σ * (σ + 1) / 2) x := by exact_mod_cast multichoose_pos hM1
  have h2 : (0 : ℝ) < (σ * σ ^ k - 1).choose (σ ^ k - 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h3 : (0 : ℝ) < ((σ * σ ^ k : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < σ * σ ^ k)
  refine ⟨by positivity, ?_⟩
  have hkR : ((σ ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by positivity : σ ^ k ≠ 0)
  have r1 : ((σ * σ ^ k : ℕ) : ℝ) / ((σ ^ k : ℕ) : ℝ) = ((σ : ℕ) : ℝ) := by
    push_cast
    field_simp
  have r2 : ((σ ^ k * x : ℕ) : ℝ) / ((σ ^ k : ℕ) : ℝ) = ((x : ℕ) : ℝ) := by
    push_cast
    field_simp
  have r3 : (σ : ℝ) * ((σ : ℝ) + 1) / 2 = ((σ * (σ + 1) / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_succ_self σ)) two_ne_zero]
    push_cast
    ring
  have r4 : ((σ * σ ^ k : ℕ) : ℝ) - 1 = ((σ * σ ^ k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ σ * σ ^ k)]
    simp
  have r5 : ((σ ^ k : ℕ) : ℝ) - 1 = ((σ ^ k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]
    simp
  simp only [logLevelFactor]
  rw [r1, r2, r3, r4, r5, realLogMultichoose_natCast hM1, realLogFactorial_natCast,
    realLogFactorial_natCast, realLogChoose_natCast (by omega : σ ^ k - 1 ≤ σ * σ ^ k - 1)]
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_inv]
  ring

/-- **Sec. V** (`peixoto2017:sec5:rescale`). At an integer number `q` of groups dividing `N` and
`E`, the log-joint `plantedFlatLogJoint` is the logarithm of the joint `P(A, k, e, b)` of the flat
model with the uniform degree prior (`flatJoint .uniform`), at a partition `b` of `A` into `q`
groups of `N/q` nodes with the planted edge counts `e_rs = 2E δ_rs/q`, minus `ln Ξ(A)`. The factors
are those of Eqs. (63)-(66) (`equation63`, `equation64`, `equation65`, `equation66`), and
`Γ(n + 1) = n!`, `(2m)!! = 2^m m!`, `((n m)) = C(n + m - 1, m)`. -/
theorem log_flatJoint_planted {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N) (E : ℕ) (hE : q ∣ E)
    (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin q)
    (hb : ∀ r, blockSize b r = N / q) (he : blockEdges A b = plantedEdges q E) :
    Real.log (flatJoint .uniform E A b) = plantedFlatLogJoint N E q + Real.log (xi A) := by
  obtain ⟨m, rfl⟩ := hE
  obtain ⟨hqn, hn⟩ := planted_sizes hq hqN b hb
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hfit : DegreesFit (degree A) b (plantedEdges q (q * m)) := he ▸ degreesFit_blockEdges A b
  have h2m : 2 * (q * m) / q = 2 * m := by
    rw [mul_left_comm, Nat.mul_div_cancel_left _ hq]
  have hxi : (∏ i, ((degree A i)! : ℝ)) /
      ((∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ)) = xi A := rfl
  unfold flatJoint
  rw [he, equation63 A hA b (q * m) he, equation66 b (degree A) (q * m) hb hfit,
    equation65 q (q * m) (dvd_mul_right q m), equation64 b hb, hxi, h2m,
    Nat.doubleFactorial_two_mul]
  -- the real arguments of `plantedFlatLogJoint` at natural numbers
  have hE1 : ((q * m : ℕ) : ℝ) / q = m := by push_cast; field_simp
  have hE2 : 2 * ((q * m : ℕ) : ℝ) / q = ((2 * m : ℕ) : ℝ) := by push_cast; field_simp
  have hNq : (N : ℝ) / q = ((N / q : ℕ) : ℝ) :=
    (Nat.cast_div ⟨_, hqn.symm⟩ hqR).symm
  have hM : (q : ℝ) * (q + 1) / 2 = ((q * (q + 1) / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_succ_self q)) two_ne_zero]
    push_cast
    ring
  have hN1 : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    simp
  have hq1 : (q : ℝ) - 1 = ((q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    simp
  have hM1 : 1 ≤ q * (q + 1) / 2 := by
    have : 2 ≤ q * (q + 1) := by nlinarith
    omega
  simp only [plantedFlatLogJoint, plantedLogLikelihood, plantedLogDegreePrior,
    plantedLogEdgePrior, plantedLogPartitionPrior]
  rw [hE1, hE2, hNq, hM, hN1, hq1, realLogFactorial_natCast, realLogFactorial_natCast,
    realLogFactorial_natCast, realLogFactorial_natCast, realLogMultichoose_natCast hn,
    realLogMultichoose_natCast hM1, realLogChoose_natCast (by omega : q - 1 ≤ N - 1)]
  have h1 : (0 : ℝ) < Nat.multichoose (N / q) (2 * m) := by exact_mod_cast multichoose_pos hn
  have h2 : (0 : ℝ) < Nat.multichoose (q * (q + 1) / 2) (q * m) := by
    exact_mod_cast multichoose_pos hM1
  have h3 : (0 : ℝ) < (N - 1).choose (q - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h4 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h5 := xi_pos A
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_inv,
    Real.log_inv, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_inv, Real.log_inv]
  ring

/-- **Sec. V** (`peixoto2017:sec5:rescale`). The joint of the planted partition `b` of `B` groups
merged into `q` groups, `q` dividing `B` (the partition `b(q)` of Eq. (67)), is
`plantedFlatLogJoint N E q + ln Ξ(A)` in logarithm: maximizing the joint over the merged partitions
is maximizing `plantedFlatLogJoint N E` over the divisors `q` of `B`, the reading of "the planted
partition model re-scaled by `B → q`". -/
theorem sec5_rescale_log {N B q : ℕ} [NeZero q] (hB : 0 < B) (hqB : q ∣ B) (hBN : B ≤ N) (E : ℕ)
    (hBE : B ∣ E) (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : ∀ r, blockSize b r = N / B) (he : blockEdges A b = plantedEdges B E) :
    Real.log (flatJoint .uniform E A (mergeGroups B q ∘ b)) =
      plantedFlatLogJoint N E q + Real.log (xi A) := by
  obtain ⟨hsize, hedges⟩ := sec5_rescale A b E q hqB (hBE.trans (dvd_mul_left E 2)) hb he
  exact log_flatJoint_planted (NeZero.pos q) ((Nat.le_of_dvd hB hqB).trans hBN) E
    (hqB.trans hBE) A hA _ hsize hedges

/-- **Eq. (71)** (`peixoto2017:eq71`). At `q = σ^L` groups, `σ^L` dividing `N` and `E`, the
log-joint `plantedNestedLogJoint σ` is the logarithm of the joint of the hierarchical model with
the uniform degree prior (`nestedJoint .uniform`) and the uniform hierarchy above the `σ^L` groups
(`uniformHierarchy`), at a partition `b` of `A` into `σ^L` groups of `N/σ^L` nodes with the planted
edge counts, minus `ln Ξ(A)`: by `equation71`, the levels of `logUniformHierarchyPrior` are those of
Eq. (71), with `n_l = σ` and `B_l = σ^{L-l}`. -/
theorem log_nestedJoint_planted (σ : ℕ) (hσ : 2 ≤ σ) (L : ℕ) {N : ℕ} (hqN : σ ^ L ≤ N) (E : ℕ)
    (hE : σ ^ L ∣ E) (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin (σ ^ L))
    (hb : ∀ r, blockSize b r = N / σ ^ L) (he : blockEdges A b = plantedEdges (σ ^ L) E) :
    Real.log (nestedJoint .uniform E A b (uniformHierarchy σ hσ L)) =
      plantedNestedLogJoint σ N E ((σ ^ L : ℕ) : ℝ) + Real.log (xi A) := by
  obtain ⟨c, rfl⟩ := hE
  have hσ0 : 0 < σ := by omega
  have hB0 : 0 < σ ^ L := pow_pos hσ0 L
  obtain ⟨hqn, hn⟩ := planted_sizes hB0 hqN b hb
  have hfit : DegreesFit (degree A) b (plantedEdges (σ ^ L) (σ ^ L * c)) :=
    he ▸ degreesFit_blockEdges A b
  have h2m : 2 * (σ ^ L * c) / σ ^ L = 2 * c := by
    rw [mul_left_comm, Nat.mul_div_cancel_left _ hB0]
  have hxi : (∏ i, ((degree A i)! : ℝ)) /
      ((∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ)) = xi A := rfl
  have h71 := equation71 σ hσ L (σ ^ L * c) (dvd_mul_right _ _)
  dsimp only at h71
  unfold nestedJoint
  rw [he, equation63 A hA b _ he, equation66 b (degree A) _ hb hfit, equation64 b hb, h71, hxi,
    h2m, Nat.doubleFactorial_two_mul]
  have h1 : (0 : ℝ) < Nat.multichoose (N / σ ^ L) (2 * c) := by
    exact_mod_cast multichoose_pos hn
  have h3 : (0 : ℝ) < (N - 1).choose (σ ^ L - 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h4 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h5 := xi_pos A
  rw [Real.log_mul (by positivity)
      (prod_pos fun l hl => (eq71_level hσ c (mem_Icc.1 hl).1 (mem_Icc.1 hl).2).1).ne',
    Real.log_prod fun l hl => (eq71_level hσ c (mem_Icc.1 hl).1 (mem_Icc.1 hl).2).1.ne',
    log_base_closed hB0 hqN hqn hn c h5,
    sum_congr rfl fun l hl => (eq71_level hσ c (mem_Icc.1 hl).1 (mem_Icc.1 hl).2).2]
  simp only [plantedNestedLogJoint, logUniformHierarchyPrior, uniformHierarchyDepth_pow hσ]
  ring

/-- **Sec. V** (`peixoto2017:sec5:variants`). At an integer number `q` of groups dividing `N` and
`E`, with `E > 0`, the log-joint `plantedCanonical1LogJoint` is the logarithm of the marginal
likelihood of option 1 (Eq. (51), `marginalOption1`) times the partition prior (64), at a partition
`b` of `A` into `q` groups of `N/q` nodes with the planted edge counts, minus `ln Ξ(A)`. -/
theorem log_marginalOption1_planted {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N) (E : ℕ) (hE : q ∣ E)
    (hE0 : 0 < E) (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin q)
    (hb : ∀ r, blockSize b r = N / q) (he : blockEdges A b = plantedEdges q E) :
    Real.log (marginalOption1 A b * partitionPrior b) =
      plantedCanonical1LogJoint N E q + Real.log (xi A) := by
  obtain ⟨hqn, hn⟩ := planted_sizes hq hqN b hb
  have hsurj := surjective_of_planted_sizes hn b hb
  have hnum := numEdges_of_planted hq b hE he
  have h51 := equation51 A hA b hsurj (hnum ▸ hE0)
  dsimp only at h51
  rw [h51, hnum, he, equation64 b hb]
  simp only [hb]
  rw [show (∏ x : Fin q, ∏ x_1 ∈ Ioi x, ((plantedEdges q E x x_1)! : ℝ) /
      (2 * (E : ℝ) / (N : ℝ) ^ 2 * ((N / q : ℕ) : ℝ) * ((N / q : ℕ) : ℝ) + 1) ^
        (plantedEdges q E x x_1 + 1)) = _ from
    prod_Ioi_plantedEdges (fun k => (k ! : ℝ) /
      (2 * (E : ℝ) / (N : ℝ) ^ 2 * ((N / q : ℕ) : ℝ) * ((N / q : ℕ) : ℝ) + 1) ^ (k + 1))]
  simp only [plantedEdges_self, edgeTotal_plantedEdges_eq, prod_const, card_univ,
    Fintype.card_fin]
  obtain ⟨m, rfl⟩ := hE
  have h2m : 2 * (q * m) / q = 2 * m := by
    rw [mul_left_comm, Nat.mul_div_cancel_left _ hq]
  rw [h2m, Nat.mul_div_cancel_left m two_pos]
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, one_div]
  -- the real arguments of `plantedCanonical1LogJoint` at natural numbers
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hE1 : ((q * m : ℕ) : ℝ) / q = m := by push_cast; field_simp
  have hE2 : 2 * ((q * m : ℕ) : ℝ) / q = ((2 * m : ℕ) : ℝ) := by push_cast; field_simp
  have hNq : (N : ℝ) / q = ((N / q : ℕ) : ℝ) := (Nat.cast_div ⟨_, hqn.symm⟩ hqR).symm
  have h3 : ((2 * m : ℕ) : ℝ) + ((N / q : ℕ) : ℝ) - 1 = ((2 * m + N / q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m + N / q)]
    push_cast
    ring
  have hn1 : ((N / q : ℕ) : ℝ) - 1 = ((N / q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn]
    simp
  have hN1 : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    simp
  have hq1 : (q : ℝ) - 1 = ((q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    simp
  have hc : 2 * ((q * m : ℕ) : ℝ) / (N : ℝ) ^ 2 * ((N / q : ℕ) : ℝ) * ((N / q : ℕ) : ℝ) =
      2 * ((q * m : ℕ) : ℝ) / (N : ℝ) ^ 2 * ((N / q : ℕ) : ℝ) ^ 2 := by ring
  rw [hc]
  simp only [plantedCanonical1LogJoint, plantedLogPartitionPrior]
  rw [hE1, hE2, hNq, h3, hn1, hN1, hq1, realLogFactorial_natCast, realLogFactorial_natCast,
    realLogFactorial_natCast, realLogFactorial_natCast, realLogFactorial_natCast,
    realLogChoose_natCast (by omega : q - 1 ≤ N - 1)]
  have h4 : (0 : ℝ) < (N - 1).choose (q - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h5 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h6 := xi_pos A
  have h7 : (0 : ℝ) < ((N / q : ℕ) : ℝ) := by exact_mod_cast hn
  have h8 : (0 : ℝ) < q * m := by exact_mod_cast hE0
  have hK : ((q * (q - 1) / 2 : ℕ) : ℝ) = (q : ℝ) * ((q - 1 : ℕ) : ℝ) / 2 := by
    rw [Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_pred_self q)) two_ne_zero]
    push_cast
    ring
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_inv]
  rw [hK]
  push_cast
  ring

/-- **Sec. V** (`peixoto2017:sec5:variants`). At an integer number `q` of groups dividing `N` and
`E`, with `E > 0`, the log-joint `plantedCanonical2LogJoint` is the logarithm of the marginal
likelihood of option 2 (Eq. (55), `marginalOption2`) times the partition prior (64), at a partition
`b` of `A` into `q` groups of `N/q` nodes with the planted edge counts, minus `ln Ξ(A)`. -/
theorem log_marginalOption2_planted {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N) (E : ℕ) (hE : q ∣ E)
    (hE0 : 0 < E) (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin q)
    (hb : ∀ r, blockSize b r = N / q) (he : blockEdges A b = plantedEdges q E) :
    Real.log (marginalOption2 A b * partitionPrior b) =
      plantedCanonical2LogJoint N E q + Real.log (xi A) := by
  obtain ⟨hqn, hn⟩ := planted_sizes hq hqN b hb
  have hsurj := surjective_of_planted_sizes hn b hb
  have hnum := numEdges_of_planted hq b hE he
  have h55 := equation55 A hA b hsurj (hnum ▸ hE0)
  dsimp only at h55
  rw [h55, hnum, he, equation64 b hb]
  simp only [hb]
  rw [show (∏ x : Fin q, ∏ x_1 ∈ Ioi x, ((plantedEdges q E x x_1)! : ℝ)) = _ from
    prod_Ioi_plantedEdges (fun k => (k ! : ℝ))]
  simp only [plantedEdges_self, edgeTotal_plantedEdges_eq, prod_const, card_univ,
    Fintype.card_fin]
  obtain ⟨m, rfl⟩ := hE
  have h2m : 2 * (q * m) / q = 2 * m := by
    rw [mul_left_comm, Nat.mul_div_cancel_left _ hq]
  rw [h2m, Nat.doubleFactorial_two_mul]
  simp only [Nat.factorial_zero, Nat.cast_one, one_pow, one_mul]
  -- the real arguments of `plantedCanonical2LogJoint` at natural numbers
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hE1 : ((q * m : ℕ) : ℝ) / q = m := by push_cast; field_simp
  have hE2 : 2 * ((q * m : ℕ) : ℝ) / q = ((2 * m : ℕ) : ℝ) := by push_cast; field_simp
  have hNq : (N : ℝ) / q = ((N / q : ℕ) : ℝ) := (Nat.cast_div ⟨_, hqn.symm⟩ hqR).symm
  have h3 : ((2 * m : ℕ) : ℝ) + ((N / q : ℕ) : ℝ) - 1 = ((2 * m + N / q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m + N / q)]
    push_cast
    ring
  have hn1 : ((N / q : ℕ) : ℝ) - 1 = ((N / q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn]
    simp
  have hN1 : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    simp
  have hq1 : (q : ℝ) - 1 = ((q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    simp
  have hM : ((q * (q + 1) / 2 : ℕ) : ℝ) = (q : ℝ) * (q + 1) / 2 := by
    rw [Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_succ_self q)) two_ne_zero]
    push_cast
    ring
  simp only [plantedCanonical2LogJoint, plantedLogPartitionPrior, xi]
  rw [hE1, hE2, hNq, h3, hn1, hN1, hq1, realLogFactorial_natCast, realLogFactorial_natCast,
    realLogFactorial_natCast, realLogFactorial_natCast, realLogFactorial_natCast,
    realLogChoose_natCast (by omega : q - 1 ≤ N - 1)]
  have h4 : (0 : ℝ) < (N - 1).choose (q - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h5 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h6 : (0 : ℝ) < ∏ i, ((A i i)‼ : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast Nat.doubleFactorial_pos _
  have h8 : (0 : ℝ) < q * m := by exact_mod_cast hE0
  rw [Nat.cast_mul (α := ℝ) (2 ^ m) (m !), Nat.cast_pow, Nat.cast_ofNat]
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_inv]
  rw [Nat.cast_add, hM]
  push_cast
  ring

/-! ## Stirling's formula at real arguments -/

/-- `S(x) = x ln x - x`, the leading terms of Stirling's formula for `ln x!`. -/
private noncomputable def stirlingLead (x : ℝ) : ℝ := x * Real.log x - x

/-- `S` is continuous. -/
private theorem continuous_stirlingLead : Continuous stirlingLead :=
  Real.continuous_mul_log.sub continuous_id

/-- For `0 ≤ x ≤ y`, `(y - x)(ln y - 1) ≤ S(y) - S(x) ≤ (y - x) ln y`: the slope of `S`, `ln t`,
is at most `ln y` on `[x, y]`, and `x ln(y/x) ≤ y - x`. -/
private theorem stirlingLead_sub_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) * (Real.log y - 1) ≤ stirlingLead y - stirlingLead x ∧
      stirlingLead y - stirlingLead x ≤ (y - x) * Real.log y := by
  unfold stirlingLead
  rcases hx.eq_or_lt with rfl | hx0
  · simp only [Real.log_zero, mul_zero, sub_zero, sub_self]
    constructor <;> nlinarith [hxy]
  have hy0 : 0 < y := hx0.trans_le hxy
  have h1 : 0 ≤ x * (Real.log y - Real.log x) :=
    mul_nonneg hx (sub_nonneg.2 (Real.log_le_log hx0 hxy))
  have h2 : x * (Real.log y - Real.log x) ≤ y - x := by
    rw [← Real.log_div hy0.ne' hx0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    have e : x * (y / x - 1) = y - x := by field_simp
    nlinarith
  constructor <;> nlinarith

/-- `|S(y) - S(x)| ≤ |y - x| (|ln x| + |ln y| + 1)` for `x, y ≥ 0`. -/
private theorem abs_stirlingLead_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |stirlingLead y - stirlingLead x| ≤ |y - x| * (|Real.log x| + |Real.log y| + 1) := by
  rcases le_total x y with h | h
  · obtain ⟨h1, h2⟩ := stirlingLead_sub_bounds hx h
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_le]
    have := abs_nonneg (Real.log x)
    have := le_abs_self (Real.log y)
    have := neg_abs_le (Real.log y)
    constructor <;> nlinarith [sub_nonneg.2 h]
  · obtain ⟨h1, h2⟩ := stirlingLead_sub_bounds hy h
    rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.2 h), abs_le]
    have := abs_nonneg (Real.log y)
    have := le_abs_self (Real.log x)
    have := neg_abs_le (Real.log x)
    constructor <;> nlinarith [sub_nonneg.2 h]

/-- Stirling's formula at the natural numbers: `S(n) ≤ ln n! ≤ S(n) + (1/2) ln n + 1`. -/
private theorem log_factorial_bounds (n : ℕ) :
    stirlingLead n ≤ Real.log (n ! : ℝ) ∧
      Real.log (n ! : ℝ) ≤ stirlingLead n + Real.log n / 2 + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [stirlingLead]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn'
  constructor
  · have := Stirling.le_log_factorial_stirling hn.ne'
    have h2 : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold stirlingLead
    linarith
  · -- `stirlingSeq n ≤ stirlingSeq 1 = e/√2`
    have hseq : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    have hpos : 0 < Stirling.stirlingSeq n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact Stirling.stirlingSeq'_pos m
    have hlog := Real.log_le_log hpos hseq
    rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
      Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hlog
    rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at hlog
    unfold stirlingLead
    nlinarith

/-- `ln Γ(y)` between consecutive factorials: for `n ≥ 1` and `y ∈ [n, n + 1)`,
`ln n! - ln y ≤ ln Γ(y) ≤ ln n!`, by the log-convexity of `Γ` (Bohr-Mollerup) at `n, y, n + 1`
and at `y, n + 1, y + 1`, and `Γ(y + 1) = y Γ(y)`. -/
private theorem log_Gamma_bounds {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hny : (n : ℝ) ≤ y)
    (hyn : y < n + 1) :
    Real.log (n ! : ℝ) - Real.log y ≤ Real.log (Real.Gamma y) ∧
      Real.log (Real.Gamma y) ≤ Real.log (n ! : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < y := by linarith
  set t := y - n with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t < 1 := by linarith
  have hconv := Real.convexOn_log_Gamma.2
  -- `Γ(n) = (n - 1)!` and `Γ(n + 1) = n!`
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hG1 : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m ! : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hG2 : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) = ((m + 1)! : ℝ) :=
    Real.Gamma_nat_eq_factorial _
  have hfac : Real.log ((m + 1)! : ℝ) = Real.log (m ! : ℝ) + Real.log ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_comm]
  constructor
  · -- `n + 1 = t y + (1 - t)(y + 1)`
    have h := hconv (x := y) hy0 (y := y + 1) (by simp only [Set.mem_Ioi]; linarith)
      (a := t) (b := 1 - t) ht0 (by linarith) (by ring)
    have e1 : t • y + (1 - t) • (y + 1) = ((m + 1 : ℕ) : ℝ) + 1 := by
      simp only [smul_eq_mul, ht]
      ring
    rw [e1] at h
    simp only [Function.comp, smul_eq_mul, hG2] at h
    rw [Real.Gamma_add_one hy0.ne', Real.log_mul hy0.ne' (Real.Gamma_pos_of_pos hy0).ne'] at h
    have hly : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    nlinarith
  · -- `y = (1 - t) n + t (n + 1)`
    have h := hconv (x := ((m + 1 : ℕ) : ℝ)) (by simp only [Set.mem_Ioi]; linarith)
      (y := ((m + 1 : ℕ) : ℝ) + 1) (by simp only [Set.mem_Ioi]; linarith)
      (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
    have e1 : (1 - t) • ((m + 1 : ℕ) : ℝ) + t • (((m + 1 : ℕ) : ℝ) + 1) = y := by
      simp only [smul_eq_mul, ht]
      ring
    rw [e1] at h
    simp only [Function.comp, smul_eq_mul, hG1, hG2] at h
    rw [hfac] at h
    have hl : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1))
    rw [hfac]
    nlinarith

/-- **Stirling's formula at real arguments**: `|ln Γ(x + 1) - (x ln x - x)| ≤ 2 ln(x + 1) + 1` for
`x ≥ 0`. With `n = ⌊x⌋ + 1`, `ln Γ(x + 1)` lies in `[ln n! - ln(x + 1), ln n!]`
(`log_Gamma_bounds`), `ln n!` in `[S(n), S(n) + (1/2) ln n + 1]` (Stirling's formula at `n`), and
`S(n) - S(x)` in `[-1, ln(x + 1)]` (`stirlingLead_sub_bounds`). -/
private theorem abs_realLogFactorial_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |realLogFactorial x - stirlingLead x| ≤ 2 * Real.log (x + 1) + 1 := by
  set n := ⌊x⌋₊ + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have hnx : (n : ℝ) ≤ x + 1 := by
    rw [hn, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hx]
  have hxn : x < n := by
    rw [hn, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one x
  obtain ⟨hG1, hG2⟩ := log_Gamma_bounds hn1 hnx (by linarith)
  obtain ⟨hF1, hF2⟩ := log_factorial_bounds n
  obtain ⟨hS1, hS2⟩ := stirlingLead_sub_bounds hx hxn.le
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1'
  have hlogn' : Real.log n ≤ Real.log (x + 1) := Real.log_le_log (by linarith) hnx
  have hlogx : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  rw [realLogFactorial, abs_le]
  constructor <;> nlinarith

/-- The bound of `abs_realLogFactorial_sub_le` at any `X ≥ x`. -/
private theorem abs_realLogFactorial_sub_le' {x X : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) :
    |realLogFactorial x - stirlingLead x| ≤ 2 * Real.log (X + 1) + 1 :=
  (abs_realLogFactorial_sub_le hx).trans (by
    have := Real.log_le_log (by linarith) (by linarith : x + 1 ≤ X + 1)
    linarith)

/-- `ln 0! = 0`. -/
private theorem realLogFactorial_zero : realLogFactorial 0 = 0 := by
  simp [realLogFactorial]

/-- `x ↦ ln Γ(x + 1)` is continuous on `(-1, ∞)`, where `Γ(x + 1) > 0`. -/
private theorem continuousOn_realLogFactorial : ContinuousOn realLogFactorial (Set.Ioi (-1)) := by
  intro x hx
  have hx : 0 < x + 1 := by simp only [Set.mem_Ioi] at hx; linarith
  have hG : ContinuousAt Real.Gamma (x + 1) :=
    (Real.differentiableAt_Gamma fun m => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith).continuousAt
  have h : ContinuousAt (fun y : ℝ => Real.Gamma (y + 1)) x :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun y : ℝ => y + 1) hG
      (continuousAt_id.add continuousAt_const)
  exact (h.log (Real.Gamma_pos_of_pos hx).ne').continuousWithinAt

/-- `(E + y) h(E/(E + y)) = S(E + y) - S(E) - S(y)` for `E ≥ 0`, `y > 0`. -/
private theorem mul_binEntropy_eq {E y : ℝ} (hE : 0 ≤ E) (hy : 0 < y) :
    (E + y) * Real.binEntropy (E / (E + y)) =
      stirlingLead (E + y) - stirlingLead E - stirlingLead y := by
  unfold stirlingLead
  rcases hE.eq_or_lt with rfl | hE0
  · simp
  have hEy : 0 < E + y := by linarith
  have h1 : 1 - E / (E + y) = y / (E + y) := by field_simp; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, h1,
    Real.log_div hE0.ne' hEy.ne', Real.log_div hy.ne' hEy.ne']
  field_simp
  ring

/-- The right-hand side of Eq. (68) in the form `(E - N) ln q - (S(E + q²/2) - S(E) - S(q²/2))`. -/
private theorem plantedLogJointApprox_eq_stirlingLead {N E q : ℝ} (hE : 0 ≤ E) (hq : q ≠ 0) :
    plantedLogJointApprox N E q = (E - N) * Real.log q -
      (stirlingLead (E + q ^ 2 / 2) - stirlingLead E - stirlingLead (q ^ 2 / 2)) := by
  rw [plantedLogJointApprox, mul_binEntropy_eq hE (by positivity)]

/-! ## The expansion of Eq. (68), factor by factor -/

/-- The likelihood (63): `q ln((2E/q)!!/(2E/q)!) = -E ln(2E) + E ln q + E` up to
`q (4 ln(2E/q + 1) + 2)`, by Stirling's formula at `E/q` and `2E/q`. -/
private theorem plantedLogLikelihood_approx {E q : ℝ} (hE : 0 ≤ E) (hq : 1 ≤ q) :
    |plantedLogLikelihood E q - (-(E * Real.log (2 * E)) + E * Real.log q + E)| ≤
      q * (4 * Real.log (2 * E / q + 1) + 2) := by
  have hq0 : 0 < q := by linarith
  have hm : 0 ≤ E / q := by positivity
  have hm2 : 0 ≤ 2 * E / q := by positivity
  have h1 := abs_realLogFactorial_sub_le' hm (by
    rw [mul_div_assoc]; linarith : E / q ≤ 2 * E / q)
  have h2 := abs_realLogFactorial_sub_le hm2
  -- the identity of the leading terms
  have hid : q * (E / q * Real.log 2 + stirlingLead (E / q) - stirlingLead (2 * E / q)) =
      -(E * Real.log (2 * E)) + E * Real.log q + E := by
    unfold stirlingLead
    rcases hE.eq_or_lt with rfl | hE0
    · simp
    rw [Real.log_div hE0.ne' hq0.ne', Real.log_div (by positivity) hq0.ne',
      Real.log_mul two_ne_zero hE0.ne']
    field_simp
    ring
  have e : plantedLogLikelihood E q - (-(E * Real.log (2 * E)) + E * Real.log q + E) =
      q * ((realLogFactorial (E / q) - stirlingLead (E / q)) -
        (realLogFactorial (2 * E / q) - stirlingLead (2 * E / q))) := by
    rw [← hid, plantedLogLikelihood]
    ring
  rw [e, abs_mul, abs_of_pos hq0]
  refine mul_le_mul_of_nonneg_left ?_ hq0.le
  calc _ ≤ |realLogFactorial (E / q) - stirlingLead (E / q)| +
        |realLogFactorial (2 * E / q) - stirlingLead (2 * E / q)| := abs_sub _ _
    _ ≤ _ := by linarith

/-- `|S(y) - S(y - 1)| ≤ ln y + 1` for `y ≥ 1`. -/
private theorem abs_stirlingLead_sub_one_le {y : ℝ} (hy : 1 ≤ y) :
    |stirlingLead (y - 1) - stirlingLead y| ≤ Real.log y + 1 := by
  obtain ⟨h1, h2⟩ := stirlingLead_sub_bounds (by linarith : (0 : ℝ) ≤ y - 1) (by linarith : y - 1 ≤ y)
  have := Real.log_nonneg hy
  rw [abs_le]
  constructor <;> nlinarith

/-- The uniform degree prior (66): `-q ln ((N/q  2E/q)) = -(N + 2E) ln(N + 2E) + 2E ln(2E) + N ln N`
up to `q (8 ln(N/q + 2E/q + 1) + 5)`, by Stirling's formula at `N/q + 2E/q - 1`, `2E/q` and
`N/q - 1`: the leading terms do not depend on `q`. -/
private theorem plantedLogDegreePrior_approx {N E q : ℝ} (hE : 0 ≤ E) (hq : 1 ≤ q)
    (hqN : 2 * q ≤ N) :
    |plantedLogDegreePrior N E q -
        (-((N + 2 * E) * Real.log (N + 2 * E)) + 2 * E * Real.log (2 * E) + N * Real.log N)| ≤
      q * (8 * Real.log (N / q + 2 * E / q + 1) + 5) := by
  have hq0 : 0 < q := by linarith
  have hN0 : 0 < N := by linarith
  have hn : 2 ≤ N / q := by rw [le_div_iff₀ hq0]; linarith
  have hm : 0 ≤ 2 * E / q := by positivity
  set n := N / q with hn_def
  set m := 2 * E / q with hm_def
  have ha : 2 ≤ n + m := by linarith
  have hlogs : Real.log (n + m) ≤ Real.log (n + m + 1) := Real.log_le_log (by linarith) (by linarith)
  have hlogn : Real.log n ≤ Real.log (n + m + 1) := Real.log_le_log (by linarith) (by linarith)
  have hl0 : 0 ≤ Real.log (n + m) := Real.log_nonneg (by linarith)
  have r1 := abs_realLogFactorial_sub_le' (by linarith : 0 ≤ n + m - 1) (le_refl (n + m - 1))
  have r2 := abs_realLogFactorial_sub_le' hm (by linarith : m ≤ n + m - 1)
  have r3 := abs_realLogFactorial_sub_le' (by linarith : 0 ≤ n - 1) (by linarith : n - 1 ≤ n + m - 1)
  have d1 := abs_stirlingLead_sub_one_le (by linarith : 1 ≤ n + m)
  have d2 := abs_stirlingLead_sub_one_le (by linarith : 1 ≤ n)
  have e1 : n + m - 1 + 1 = n + m := by ring
  rw [e1] at r1 r2 r3
  -- the identity of the leading terms
  have hid : -(q * (stirlingLead (n + m) - stirlingLead m - stirlingLead n)) =
      -((N + 2 * E) * Real.log (N + 2 * E)) + 2 * E * Real.log (2 * E) + N * Real.log N := by
    unfold stirlingLead
    have hqn : q * n = N := by rw [hn_def]; field_simp
    have hqm : q * m = 2 * E := by rw [hm_def]; field_simp
    have hnm : n + m = (N + 2 * E) / q := by rw [hn_def, hm_def]; ring
    rw [hnm, Real.log_div (by positivity) hq0.ne', hn_def, Real.log_div hN0.ne' hq0.ne']
    rcases hE.eq_or_lt with rfl | hE0
    · simp only [mul_zero, Real.log_zero, add_zero]
      field_simp
      ring
    rw [hm_def, Real.log_div (by positivity) hq0.ne']
    field_simp
    ring
  have e : plantedLogDegreePrior N E q -
      (-((N + 2 * E) * Real.log (N + 2 * E)) + 2 * E * Real.log (2 * E) + N * Real.log N) =
      -(q * ((realLogFactorial (n + m - 1) - stirlingLead (n + m - 1)) +
        (stirlingLead (n + m - 1) - stirlingLead (n + m)) -
        (realLogFactorial m - stirlingLead m) -
        (realLogFactorial (n - 1) - stirlingLead (n - 1)) -
        (stirlingLead (n - 1) - stirlingLead n))) := by
    rw [← hid, plantedLogDegreePrior, realLogMultichoose, realLogChoose,
      show n + m - 1 - m = n - 1 by ring]
    ring
  rw [e, abs_neg, abs_mul, abs_of_pos hq0]
  refine mul_le_mul_of_nonneg_left ?_ hq0.le
  have t := abs_add_three (realLogFactorial (n + m - 1) - stirlingLead (n + m - 1))
    (stirlingLead (n + m - 1) - stirlingLead (n + m)) (-(realLogFactorial m - stirlingLead m))
  have t2 := abs_add_three (realLogFactorial (n + m - 1) - stirlingLead (n + m - 1) +
    (stirlingLead (n + m - 1) - stirlingLead (n + m)) + -(realLogFactorial m - stirlingLead m))
    (-(realLogFactorial (n - 1) - stirlingLead (n - 1))) (-(stirlingLead (n - 1) - stirlingLead n))
  simp only [abs_neg] at t t2
  have : realLogFactorial (n + m - 1) - stirlingLead (n + m - 1) +
      (stirlingLead (n + m - 1) - stirlingLead (n + m)) - (realLogFactorial m - stirlingLead m) -
      (realLogFactorial (n - 1) - stirlingLead (n - 1)) - (stirlingLead (n - 1) - stirlingLead n) =
      realLogFactorial (n + m - 1) - stirlingLead (n + m - 1) +
      (stirlingLead (n + m - 1) - stirlingLead (n + m)) + -(realLogFactorial m - stirlingLead m) +
      -(realLogFactorial (n - 1) - stirlingLead (n - 1)) + -(stirlingLead (n - 1) - stirlingLead n) := by
    ring
  rw [this]
  have hln : Real.log n ≤ Real.log (n + m) := Real.log_le_log (by linarith) (by linarith)
  linarith

/-- The partition prior (64): `q ln(N/q)! - ln N! - ln C(N - 1, q - 1) - ln N = -N ln q` up to
`q (3 ln(N/q + 1) + 2) + 11 ln(N + 1) + 6`, by Stirling's formula; the remainder
`q ln q + (N - q) ln(N - q) - N ln N` is between `-q ln(N/q) - q` and `0`. -/
private theorem plantedLogPartitionPrior_approx {N q : ℝ} (hq : 1 ≤ q) (hqN : 2 * q ≤ N) :
    |plantedLogPartitionPrior N q + N * Real.log q| ≤
      q * (3 * Real.log (N / q + 1) + 2) + 11 * Real.log (N + 1) + 6 := by
  have hq0 : 0 < q := by linarith
  have hN0 : 0 < N := by linarith
  have hn : 2 ≤ N / q := by rw [le_div_iff₀ hq0]; linarith
  set n := N / q with hn_def
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hlogN1 : Real.log N ≤ Real.log (N + 1) := Real.log_le_log hN0 (by linarith)
  have hlogq : Real.log q ≤ Real.log N := Real.log_le_log hq0 (by linarith)
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq
  have r0 := abs_realLogFactorial_sub_le (by linarith : 0 ≤ n)
  have r1 := abs_realLogFactorial_sub_le' (by linarith : 0 ≤ N) (le_refl N)
  have r2 := abs_realLogFactorial_sub_le' (by linarith : 0 ≤ N - 1) (by linarith : N - 1 ≤ N)
  have r3 := abs_realLogFactorial_sub_le' (by linarith : 0 ≤ q - 1) (by linarith : q - 1 ≤ N)
  have r4 := abs_realLogFactorial_sub_le' (by linarith : 0 ≤ N - q) (by linarith : N - q ≤ N)
  have d1 := abs_stirlingLead_sub_one_le (by linarith : 1 ≤ N)
  have d2 := abs_stirlingLead_sub_one_le hq
  -- the remainder `B = q ln q + (N - q) ln(N - q) - N ln N`
  obtain ⟨b1, b2⟩ := stirlingLead_sub_bounds (by linarith : 0 ≤ N - q) (by linarith : N - q ≤ N)
  have hid : q * stirlingLead n - stirlingLead N - stirlingLead N + stirlingLead q +
      stirlingLead (N - q) = -(N * Real.log q) +
        (q * Real.log q + (N - q) * Real.log (N - q) - N * Real.log N) := by
    unfold stirlingLead
    rw [hn_def, Real.log_div hN0.ne' hq0.ne']
    field_simp
    ring
  have hB : |q * Real.log q + (N - q) * Real.log (N - q) - N * Real.log N| ≤
      q * Real.log (n + 1) + q := by
    have hlqn : Real.log N - Real.log q ≤ Real.log (n + 1) := by
      rw [← Real.log_div hN0.ne' hq0.ne']
      exact Real.log_le_log (by positivity) (by rw [← hn_def]; linarith)
    unfold stirlingLead at b1 b2
    rw [abs_le]
    constructor <;> nlinarith
  have e : plantedLogPartitionPrior N q + N * Real.log q =
      q * (realLogFactorial n - stirlingLead n) - (realLogFactorial N - stirlingLead N) -
        (realLogFactorial (N - 1) - stirlingLead (N - 1)) -
        (stirlingLead (N - 1) - stirlingLead N) +
        (realLogFactorial (q - 1) - stirlingLead (q - 1)) +
        (stirlingLead (q - 1) - stirlingLead q) +
        (realLogFactorial (N - q) - stirlingLead (N - q)) +
        (q * Real.log q + (N - q) * Real.log (N - q) - N * Real.log N) - Real.log N := by
    rw [plantedLogPartitionPrior, realLogChoose, show N - 1 - (q - 1) = N - q by ring]
    linear_combination hid
  rw [e]
  have hq1 : |q * (realLogFactorial n - stirlingLead n)| ≤ q * (2 * Real.log (n + 1) + 1) := by
    rw [abs_mul, abs_of_pos hq0]
    exact mul_le_mul_of_nonneg_left r0 hq0.le
  have hlogNq : Real.log (N - q + 1) ≤ Real.log (N + 1) := Real.log_le_log (by linarith) (by linarith)
  have hlogq1 : Real.log (q - 1 + 1) ≤ Real.log (N + 1) := Real.log_le_log (by linarith) (by linarith)
  have hlogN1' : Real.log (N - 1 + 1) ≤ Real.log (N + 1) := Real.log_le_log (by linarith) (by linarith)
  -- the triangle inequality, term by term
  have key : ∀ a b c d f g h i j : ℝ, |a - b - c - d + f + g + h + i - j| ≤
      |a| + |b| + |c| + |d| + |f| + |g| + |h| + |i| + |j| := by
    intro a b c d f g h i j
    have := abs_sub (a - b - c - d + f + g + h + i) j
    have := abs_add_le (a - b - c - d + f + g + h) i
    have := abs_add_le (a - b - c - d + f + g) h
    have := abs_add_le (a - b - c - d + f) g
    have := abs_add_le (a - b - c - d) f
    have := abs_sub (a - b - c) d
    have := abs_sub (a - b) c
    have := abs_sub a b
    linarith
  refine (key _ _ _ _ _ _ _ _ _).trans ?_
  rw [abs_of_nonneg hlogN]
  linarith

/-- The shift of the edge prior: with `δ = q/2 - 1`, `A = E + q²/2` and `a = q²/2`,
`|(S(A + δ) - S(A)) - (S(a + δ) - S(a))| ≤ q (ln(2E/q + 1) + 1) + ln(E + 2) + 2`. For `q ≥ 2`,
both differences are `δ` times a logarithm between `ln(· + δ) - 1` and `ln(· + δ)`, and
`ln((A + δ)/(a + δ)) ≤ ln(1 + 2E/q²)`; for `q < 2`, `|δ| ≤ 1/2` and each difference is bounded. -/
private theorem abs_edgePrior_shift_le {E q : ℝ} (hE : 0 ≤ E) (hq : 1 ≤ q) :
    |(stirlingLead (E + q ^ 2 / 2 + (q / 2 - 1)) - stirlingLead (E + q ^ 2 / 2)) -
        (stirlingLead (q ^ 2 / 2 + (q / 2 - 1)) - stirlingLead (q ^ 2 / 2))| ≤
      q * (Real.log (2 * E / q + 1) + 1) + Real.log (E + 2) + 2 := by
  have hq0 : 0 < q := by linarith
  have hlogE2 : 0 ≤ Real.log (E + 2) := Real.log_nonneg (by linarith)
  have hlog1 : 0 ≤ Real.log (2 * E / q + 1) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 2 * E / q by positivity])
  rcases le_or_gt 2 q with h2 | h2
  · -- `δ ≥ 0`
    set δ := q / 2 - 1 with hδ
    have hδ0 : 0 ≤ δ := by linarith
    have ha : 2 ≤ q ^ 2 / 2 := by nlinarith
    obtain ⟨A1, A2⟩ := stirlingLead_sub_bounds (by positivity : (0 : ℝ) ≤ E + q ^ 2 / 2)
      (by linarith : E + q ^ 2 / 2 ≤ E + q ^ 2 / 2 + δ)
    obtain ⟨a1, a2⟩ := stirlingLead_sub_bounds (by positivity : (0 : ℝ) ≤ q ^ 2 / 2)
      (by linarith : q ^ 2 / 2 ≤ q ^ 2 / 2 + δ)
    simp only [add_sub_cancel_left] at A1 A2 a1 a2
    have hL0 : Real.log (q ^ 2 / 2 + δ) ≤ Real.log (E + q ^ 2 / 2 + δ) :=
      Real.log_le_log (by linarith) (by linarith)
    have hL1 : Real.log (E + q ^ 2 / 2 + δ) - Real.log (q ^ 2 / 2 + δ) ≤
        Real.log (2 * E / q + 1) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ (by linarith)]
      have h3 : 2 * E / q * (q ^ 2 / 2 + δ) ≥ E := by
        rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hq0]
        nlinarith
      nlinarith
    have hδq : δ ≤ q := by linarith
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hδq hlog1]
  · -- `-1/2 ≤ δ < 0`
    have hA : 1 / 2 ≤ E + q ^ 2 / 2 := by nlinarith
    have hA2 : E + q ^ 2 / 2 ≤ E + 2 := by nlinarith
    obtain ⟨A1, A2⟩ := stirlingLead_sub_bounds (by nlinarith : (0 : ℝ) ≤ E + q ^ 2 / 2 + (q / 2 - 1))
      (by linarith : E + q ^ 2 / 2 + (q / 2 - 1) ≤ E + q ^ 2 / 2)
    obtain ⟨a1, a2⟩ := stirlingLead_sub_bounds (by nlinarith : (0 : ℝ) ≤ q ^ 2 / 2 + (q / 2 - 1))
      (by linarith : q ^ 2 / 2 + (q / 2 - 1) ≤ q ^ 2 / 2)
    -- `|ln A| ≤ ln(E + 2) + 1` and `|ln a| ≤ 1`
    have hlA : |Real.log (E + q ^ 2 / 2)| ≤ Real.log (E + 2) + 1 := by
      have u : Real.log (E + q ^ 2 / 2) ≤ Real.log (E + 2) := Real.log_le_log (by linarith) hA2
      have v : -Real.log 2 ≤ Real.log (E + q ^ 2 / 2) := by
        rw [← Real.log_inv]
        exact Real.log_le_log (by norm_num) (by linarith)
      have := Real.log_two_lt_d9
      rw [abs_le]
      constructor <;> linarith
    have hla : |Real.log (q ^ 2 / 2)| ≤ 1 := by
      have u : Real.log (q ^ 2 / 2) ≤ Real.log 2 := Real.log_le_log (by positivity) (by nlinarith)
      have v : -Real.log 2 ≤ Real.log (q ^ 2 / 2) := by
        rw [← Real.log_inv]
        exact Real.log_le_log (by norm_num) (by nlinarith)
      have := Real.log_two_lt_d9
      rw [abs_le]
      constructor <;> linarith
    have k1 := le_abs_self (Real.log (E + q ^ 2 / 2))
    have k2 := neg_abs_le (Real.log (E + q ^ 2 / 2))
    have k3 := le_abs_self (Real.log (q ^ 2 / 2))
    have k4 := neg_abs_le (Real.log (q ^ 2 / 2))
    have hd : 0 ≤ E + q ^ 2 / 2 - (E + q ^ 2 / 2 + (q / 2 - 1)) := by linarith
    have hd' : E + q ^ 2 / 2 - (E + q ^ 2 / 2 + (q / 2 - 1)) ≤ 1 / 2 := by linarith
    have hd2 : q ^ 2 / 2 - (q ^ 2 / 2 + (q / 2 - 1)) = E + q ^ 2 / 2 - (E + q ^ 2 / 2 + (q / 2 - 1)) := by
      ring
    rw [hd2] at a1 a2
    rw [abs_le]
    constructor <;> nlinarith

/-- The uniform edge prior (65): `-ln ((q(q+1)/2  E)) = -(E + q²/2) h(E/(E + q²/2))` up to
`6 ln(q(q+1)/2 + E) + q (ln(2E/q + 1) + 1) + ln(E + 2) + 5`, by Stirling's formula and the
replacement of `q(q+1)/2 - 1` by `q²/2` (`abs_edgePrior_shift_le`). -/
private theorem plantedLogEdgePrior_approx {E q : ℝ} (hE : 0 ≤ E) (hq : 1 ≤ q) :
    |plantedLogEdgePrior E q +
        (stirlingLead (E + q ^ 2 / 2) - stirlingLead E - stirlingLead (q ^ 2 / 2))| ≤
      6 * Real.log (q * (q + 1) / 2 + E) + q * (Real.log (2 * E / q + 1) + 1) +
        Real.log (E + 2) + 5 := by
  have hT : 1 ≤ q * (q + 1) / 2 := by nlinarith
  set T := q * (q + 1) / 2 with hT_def
  have r1 := abs_realLogFactorial_sub_le' (by linarith : 0 ≤ T + E - 1) (le_refl (T + E - 1))
  have r2 := abs_realLogFactorial_sub_le' hE (by linarith : E ≤ T + E - 1)
  have r3 := abs_realLogFactorial_sub_le' (by linarith : 0 ≤ T - 1) (by linarith : T - 1 ≤ T + E - 1)
  rw [show T + E - 1 + 1 = T + E by ring] at r1 r2 r3
  have hsh := abs_edgePrior_shift_le hE hq
  have e1 : E + q ^ 2 / 2 + (q / 2 - 1) = T + E - 1 := by rw [hT_def]; ring
  have e2 : q ^ 2 / 2 + (q / 2 - 1) = T - 1 := by rw [hT_def]; ring
  rw [e1, e2] at hsh
  have e : plantedLogEdgePrior E q +
      (stirlingLead (E + q ^ 2 / 2) - stirlingLead E - stirlingLead (q ^ 2 / 2)) =
      -((realLogFactorial (T + E - 1) - stirlingLead (T + E - 1)) -
        (realLogFactorial E - stirlingLead E) - (realLogFactorial (T - 1) - stirlingLead (T - 1)) +
        ((stirlingLead (T + E - 1) - stirlingLead (E + q ^ 2 / 2)) -
          (stirlingLead (T - 1) - stirlingLead (q ^ 2 / 2)))) := by
    rw [plantedLogEdgePrior, realLogMultichoose, realLogChoose, show T + E - 1 - E = T - 1 by ring]
    ring
  rw [e, abs_neg]
  have t1 := abs_add_le ((realLogFactorial (T + E - 1) - stirlingLead (T + E - 1)) -
        (realLogFactorial E - stirlingLead E) - (realLogFactorial (T - 1) - stirlingLead (T - 1)))
    ((stirlingLead (T + E - 1) - stirlingLead (E + q ^ 2 / 2)) -
          (stirlingLead (T - 1) - stirlingLead (q ^ 2 / 2)))
  have t2 := abs_sub ((realLogFactorial (T + E - 1) - stirlingLead (T + E - 1)) -
        (realLogFactorial E - stirlingLead E)) (realLogFactorial (T - 1) - stirlingLead (T - 1))
  have t3 := abs_sub (realLogFactorial (T + E - 1) - stirlingLead (T + E - 1))
        (realLogFactorial E - stirlingLead E)
  linarith

/-- `ln y ≤ 2 ln x` for `0 < y ≤ x²`. -/
private theorem log_le_two_mul_log {x y : ℝ} (hy : 0 < y) (h : y ≤ x ^ 2) :
    Real.log y ≤ 2 * Real.log x := by
  have : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  rw [← this]
  exact Real.log_le_log hy h

/-- The error of the sharp form of Eq. (68): `q ln((N + E)/q + 2) + ln(N + E)`, which is the
size of the Stirling errors of the `q` groups of `N/q` nodes and `2E/q` half-edges. -/
private noncomputable def sec5Err (N E q : ℝ) : ℝ :=
  q * Real.log ((N + E) / q + 2) + Real.log (N + E)


/-! ## Continuity of the log-joints -/

/-- `x ↦ ln Γ(f(x) + 1)` is continuous where `f` is and `f > -1`. -/
private theorem contOn_lf {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, -1 < f x) : ContinuousOn (fun x => realLogFactorial (f x)) s :=
  continuousOn_realLogFactorial.comp hf h

/-- `realLogChoose (f x) (g x)` is continuous where `f`, `g` are, with `f, g, f - g > -1`. -/
private theorem contOn_lchoose {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (h1 : ∀ x ∈ s, -1 < f x) (h2 : ∀ x ∈ s, -1 < g x)
    (h3 : ∀ x ∈ s, -1 < f x - g x) : ContinuousOn (fun x => realLogChoose (f x) (g x)) s :=
  ((contOn_lf hf h1).sub (contOn_lf hg h2)).sub (contOn_lf (hf.sub hg) h3)

/-- `realLogMultichoose (f x) (g x)` is continuous where `f`, `g` are, with `f ≥ 1`, `g ≥ 0`. -/
private theorem contOn_lmc {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (h1 : ∀ x ∈ s, 1 ≤ f x) (h2 : ∀ x ∈ s, 0 ≤ g x) :
    ContinuousOn (fun x => realLogMultichoose (f x) (g x)) s :=
  contOn_lchoose ((hf.add hg).sub continuousOn_const) hg
    (fun x hx => by linarith [h1 x hx, h2 x hx]) (fun x hx => by linarith [h2 x hx])
    (fun x hx => by linarith [h1 x hx])

/-- The partition prior is continuous in `q` on `[1, N/2]`. -/
private theorem continuousOn_plantedLogPartitionPrior {N b : ℝ} (hb : b ≤ N / 2) :
    ContinuousOn (plantedLogPartitionPrior N) (Set.Icc 1 b) := by
  have hq0 : ∀ q ∈ Set.Icc (1 : ℝ) b, q ≠ 0 := fun q hq => by linarith [hq.1]
  have hNq : ContinuousOn (fun q : ℝ => N / q) (Set.Icc 1 b) :=
    continuousOn_const.div continuousOn_id hq0
  have h1 : ContinuousOn (fun q => realLogFactorial (N / q)) (Set.Icc 1 b) :=
    contOn_lf hNq fun q hq => by
      have : 0 < N / q := div_pos (by linarith [hq.1, hq.2]) (by linarith [hq.1])
      linarith
  have h2 : ContinuousOn (fun q => realLogChoose (N - 1) (q - 1)) (Set.Icc 1 b) :=
    contOn_lchoose (f := fun _ => N - 1) (g := fun q => q - 1) continuousOn_const
      (continuousOn_id.sub continuousOn_const) (fun q hq => by linarith [hq.1, hq.2])
      (fun q hq => by linarith [hq.1]) (fun q hq => by linarith [hq.1, hq.2])
  unfold plantedLogPartitionPrior
  exact (((continuousOn_id.mul h1).sub continuousOn_const).sub h2).sub continuousOn_const

/-- The likelihood (63) is continuous in `q` on `[1, b]`, for `E ≥ 0`. -/
private theorem continuousOn_plantedLogLikelihood {E b : ℝ} (hE : 0 ≤ E) :
    ContinuousOn (plantedLogLikelihood E) (Set.Icc 1 b) := by
  have hq0 : ∀ q ∈ Set.Icc (1 : ℝ) b, q ≠ 0 := fun q hq => by linarith [hq.1]
  have hqpos : ∀ q ∈ Set.Icc (1 : ℝ) b, 0 < q := fun q hq => by linarith [hq.1]
  have hEq : ContinuousOn (fun q : ℝ => E / q) (Set.Icc 1 b) :=
    continuousOn_const.div continuousOn_id hq0
  have h2Eq : ContinuousOn (fun q : ℝ => 2 * E / q) (Set.Icc 1 b) :=
    continuousOn_const.div continuousOn_id hq0
  have a1 := contOn_lf hEq fun q hq => by have := div_nonneg hE (hqpos q hq).le; linarith
  have a2 := contOn_lf h2Eq fun q hq => by
    have := div_nonneg (by linarith : 0 ≤ 2 * E) (hqpos q hq).le; linarith
  unfold plantedLogLikelihood
  exact continuousOn_id.mul (((hEq.mul continuousOn_const).add a1).sub a2)

/-- The uniform degree prior (66) is continuous in `q` on `[1, b]`, `b ≤ N/2`, for `E ≥ 0`. -/
private theorem continuousOn_plantedLogDegreePrior {N E b : ℝ} (hE : 0 ≤ E) (hb : b ≤ N / 2) :
    ContinuousOn (plantedLogDegreePrior N E) (Set.Icc 1 b) := by
  have hq0 : ∀ q ∈ Set.Icc (1 : ℝ) b, q ≠ 0 := fun q hq => by linarith [hq.1]
  have hqpos : ∀ q ∈ Set.Icc (1 : ℝ) b, 0 < q := fun q hq => by linarith [hq.1]
  have h2Eq : ContinuousOn (fun q : ℝ => 2 * E / q) (Set.Icc 1 b) :=
    continuousOn_const.div continuousOn_id hq0
  have hNq : ContinuousOn (fun q : ℝ => N / q) (Set.Icc 1 b) :=
    continuousOn_const.div continuousOn_id hq0
  have a1 := contOn_lmc hNq h2Eq (fun q hq => by
    rw [le_div_iff₀ (hqpos q hq)]; linarith [hq.1, hq.2])
    (fun q hq => div_nonneg (by linarith) (hqpos q hq).le)
  unfold plantedLogDegreePrior
  exact (continuousOn_id.mul a1).neg

/-- The uniform edge prior (65) is continuous in `q` on `[1, b]`, for `E ≥ 0`. -/
private theorem continuousOn_plantedLogEdgePrior {E b : ℝ} (hE : 0 ≤ E) :
    ContinuousOn (plantedLogEdgePrior E) (Set.Icc 1 b) := by
  have a1 := contOn_lmc (f := fun q : ℝ => q * (q + 1) / 2) (g := fun _ => E)
    (s := Set.Icc 1 b) (by fun_prop) continuousOn_const (fun q hq => by have := hq.1; nlinarith)
    (fun q hq => hE)
  unfold plantedLogEdgePrior
  exact a1.neg

/-- The flat log-joint is continuous in `q` on `[1, b]`, `b ≤ N/2`, for `E ≥ 0`. -/
private theorem continuousOn_plantedFlatLogJoint {N E b : ℝ} (hE : 0 ≤ E) (hb : b ≤ N / 2) :
    ContinuousOn (plantedFlatLogJoint N E) (Set.Icc 1 b) :=
  (((continuousOn_plantedLogLikelihood hE).add (continuousOn_plantedLogDegreePrior hE hb)).add
    (continuousOn_plantedLogEdgePrior hE)).add (continuousOn_plantedLogPartitionPrior hb)

/-- `E ln(E/T) - (E + T) ln(E/T + 1) = -(S(E + T) - S(E) - S(T))` for `E ≥ 0`, `T > 0`: the edge
factor `λ̄^E (λ̄ + 1)^{-(E + T)}` of option 2 (Eq. (55)), `λ̄ = E/T`, is `-(E + T) h(E/(E + T))` in
logarithm. -/
private theorem log_edge_option2_eq {E T : ℝ} (hE : 0 ≤ E) (hT : 0 < T) :
    E * Real.log (E / T) - (E + T) * Real.log (E / T + 1) =
      -(stirlingLead (E + T) - stirlingLead E - stirlingLead T) := by
  unfold stirlingLead
  rcases hE.eq_or_lt with rfl | hE0
  · simp
  have h1 : E / T + 1 = (E + T) / T := by field_simp
  rw [h1, Real.log_div hE0.ne' hT.ne', Real.log_div (by positivity) hT.ne']
  ring

/-- The log-joint of option 2 is the likelihood, the uniform degree prior and the partition prior of
the flat model, with the edge factor `-(S(E + T) - S(E) - S(T))`, `T = q(q+1)/2`, in place of the
uniform edge prior (Eq. (56)). -/
private theorem plantedCanonical2LogJoint_eq {N E q : ℝ} (hE : 0 ≤ E) (hq : 0 < q) :
    plantedCanonical2LogJoint N E q = plantedLogLikelihood E q + plantedLogDegreePrior N E q +
      plantedLogPartitionPrior N q - (stirlingLead (E + q * (q + 1) / 2) - stirlingLead E -
        stirlingLead (q * (q + 1) / 2)) := by
  have hT : 0 < q * (q + 1) / 2 := by positivity
  have h := log_edge_option2_eq hE hT
  have e1 : 2 * E / (q * (q + 1)) = E / (q * (q + 1) / 2) := by field_simp
  unfold plantedCanonical2LogJoint plantedLogLikelihood plantedLogDegreePrior realLogMultichoose
    realLogChoose
  rw [e1, show N / q + 2 * E / q - 1 - 2 * E / q = N / q - 1 by ring,
    show 2 * E / q + N / q - 1 = N / q + 2 * E / q - 1 by ring]
  linear_combination h

/-- The factor of a level with `B ≥ 1` groups made of the `B' ≥ B` groups below is continuous in
`(B, B')` along continuous `B`, `B'`. -/
private theorem contOn_logLevelFactor {E : ℝ} (hE : 0 ≤ E) {B B' : ℝ → ℝ} {S : Set ℝ}
    (hB : ContinuousOn B S) (hB' : ContinuousOn B' S) (h1 : ∀ q ∈ S, 1 ≤ B q)
    (h2 : ∀ q ∈ S, B q ≤ B' q) :
    ContinuousOn (fun q => logLevelFactor E (B q) (B' q)) S := by
  have hB0 : ∀ q ∈ S, B q ≠ 0 := fun q hq => by linarith [h1 q hq]
  have hn : ContinuousOn (fun q => B' q / B q) S := hB'.div hB hB0
  have hn1 : ∀ q ∈ S, 1 ≤ B' q / B q := fun q hq => by
    rw [le_div_iff₀ (by linarith [h1 q hq]), one_mul]; exact h2 q hq
  have a1 := contOn_lmc (f := fun q => B' q / B q * (B' q / B q + 1) / 2) (g := fun q => E / B q)
    (s := S) ((hn.mul (hn.add continuousOn_const)).div_const 2)
    (continuousOn_const.div hB hB0) (fun q hq => by have := hn1 q hq; nlinarith)
    (fun q hq => div_nonneg hE (by linarith [h1 q hq]))
  have a2 := contOn_lf hn fun q hq => by linarith [hn1 q hq]
  have a3 := contOn_lf hB' fun q hq => by linarith [h1 q hq, h2 q hq]
  have a4 := contOn_lchoose (f := fun q => B' q - 1) (g := fun q => B q - 1) (s := S)
    (hB'.sub continuousOn_const) (hB.sub continuousOn_const)
    (fun q hq => by linarith [h1 q hq, h2 q hq]) (fun q hq => by linarith [h1 q hq])
    (fun q hq => by linarith [h2 q hq])
  have a5 : ContinuousOn (fun q => Real.log (B' q)) S :=
    hB'.log fun q hq => by linarith [h1 q hq, h2 q hq]
  unfold logLevelFactor
  exact (hB.mul a1).neg.add ((((hB.mul a2).sub a3).sub a4).sub a5)

/-- A level that merges one group into one has the factor `1`: `logLevelFactor E 1 1 = 0`. -/
private theorem logLevelFactor_one_one (E : ℝ) : logLevelFactor E 1 1 = 0 := by
  norm_num [logLevelFactor, realLogMultichoose, realLogChoose, realLogFactorial_zero]

/-- For `q ≥ 1` the prior of the uniform hierarchy is the sum of the factors of the levels
`l = 1, …, D'` for any `D' ≥ ⌈log_σ q⌉`: the levels above the top merge one group into one. -/
private theorem logUniformHierarchyPrior_eq_sum_of_le {σ : ℕ} (hσ : 2 ≤ σ) (E : ℝ) {q : ℝ}
    (hq : 1 ≤ q) {D' : ℕ} (hD : uniformHierarchyDepth σ q ≤ D') :
    logUniformHierarchyPrior σ E q = ∑ l ∈ Icc 1 D',
      logLevelFactor E (uniformLevelSize σ q l) (uniformLevelSize σ q (l - 1)) := by
  have hσ1 : (1 : ℝ) < σ := by exact_mod_cast (by omega : 1 < σ)
  -- `q ≤ σ^D`
  have hqD : q ≤ (σ : ℝ) ^ uniformHierarchyDepth σ q := by
    have h1 : Real.logb σ q ≤ uniformHierarchyDepth σ q := Nat.le_ceil _
    have := (Real.logb_le_iff_le_rpow hσ1 (by linarith)).1 h1
    rwa [Real.rpow_natCast] at this
  unfold logUniformHierarchyPrior
  refine sum_subset (Icc_subset_Icc le_rfl hD) fun l hl hl' => ?_
  have hlD : uniformHierarchyDepth σ q < l := by
    simp only [mem_Icc, not_and, not_le] at hl'
    exact hl' (mem_Icc.1 hl).1
  have hone : ∀ k, uniformHierarchyDepth σ q ≤ k → uniformLevelSize σ q k = 1 := fun k hk => by
    rw [uniformLevelSize, max_eq_right]
    rw [div_le_one (by positivity)]
    exact hqD.trans (pow_le_pow_right₀ hσ1.le hk)
  rw [hone l hlD.le, hone (l - 1) (by omega), logLevelFactor_one_one]

/-! ## Eq. (67): the maximizers exist -/

/-- **Eq. (67)** (`peixoto2017:eq67`). For `E ≥ 0` and `1 ≤ b ≤ N/2`, the log-joint of the flat
model attains its maximum over `q ∈ [1, b]`: it is continuous there, the arguments of `Γ` being at
least `1`. -/
theorem plantedFlatLogJoint_exists_isMaxOn {N E b : ℝ} (hE : 0 ≤ E) (hb : 1 ≤ b)
    (hbN : b ≤ N / 2) :
    ∃ q ∈ Set.Icc 1 b, IsMaxOn (plantedFlatLogJoint N E) (Set.Icc 1 b) q :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hb) (continuousOn_plantedFlatLogJoint hE hbN)

/-- **Eq. (67)** (`peixoto2017:eq67`). For `σ ≥ 2`, `N ≥ 2` and `E ≥ 0`, the log-joint of the
uniform hierarchy attains its maximum over `q ∈ [1, N/2]`: it is continuous there, the factors of
the level that `⌈log_σ q⌉` adds when `q` crosses `σ^L` vanishing at `q = σ^L`. -/
theorem plantedNestedLogJoint_exists_isMaxOn {σ : ℕ} (hσ : 2 ≤ σ) {N E : ℝ} (hN : 2 ≤ N)
    (hE : 0 ≤ E) :
    ∃ q ∈ Set.Icc 1 (N / 2), IsMaxOn (plantedNestedLogJoint σ N E) (Set.Icc 1 (N / 2)) q := by
  have hσ1 : (1 : ℝ) < σ := by exact_mod_cast (by omega : 1 < σ)
  set D' := uniformHierarchyDepth σ (N / 2) with hD'
  have hD : ∀ q ∈ Set.Icc 1 (N / 2), uniformHierarchyDepth σ q ≤ D' := fun q hq =>
    Nat.ceil_mono (Real.logb_le_logb_of_le hσ1 (by linarith [hq.1]) hq.2)
  -- the levels, each continuous
  have hlev : ∀ l, ContinuousOn (fun q => uniformLevelSize σ q l) (Set.Icc 1 (N / 2)) := fun l =>
    ((continuous_id.div_const _).max continuous_const).continuousOn
  have hlev1 : ∀ l, ∀ q ∈ Set.Icc (1 : ℝ) (N / 2), 1 ≤ uniformLevelSize σ q l :=
    fun l q _ => le_max_right _ _
  have hlev2 : ∀ l, 1 ≤ l → ∀ q ∈ Set.Icc (1 : ℝ) (N / 2),
      uniformLevelSize σ q l ≤ uniformLevelSize σ q (l - 1) := fun l hl q hq => by
    refine max_le_max ?_ le_rfl
    exact div_le_div_of_nonneg_left (by linarith [hq.1]) (by positivity)
      (pow_le_pow_right₀ hσ1.le (by omega))
  have hH : ContinuousOn (logUniformHierarchyPrior σ E) (Set.Icc 1 (N / 2)) := by
    have hsum : ContinuousOn (fun q => ∑ l ∈ Icc 1 D',
        logLevelFactor E (uniformLevelSize σ q l) (uniformLevelSize σ q (l - 1)))
        (Set.Icc 1 (N / 2)) :=
      continuousOn_finsetSum _ fun l hl =>
        contOn_logLevelFactor hE (hlev l) (hlev (l - 1)) (hlev1 l)
          (hlev2 l (mem_Icc.1 hl).1)
    exact hsum.congr fun q hq => logUniformHierarchyPrior_eq_sum_of_le hσ E hq.1 (hD q hq)
  have hc : ContinuousOn (plantedNestedLogJoint σ N E) (Set.Icc 1 (N / 2)) :=
    (((continuousOn_plantedLogLikelihood hE).add (continuousOn_plantedLogDegreePrior hE le_rfl)).add
      (continuousOn_plantedLogPartitionPrior le_rfl)).add hH
  exact isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by linarith)) hc

/-- **Eq. (67)** (`peixoto2017:eq67`). For `N ≥ 2` and `E ≥ 0`, the log-joint of option 1
(Eq. (51)) attains its maximum over `q ∈ [1, N/2]`. -/
theorem plantedCanonical1LogJoint_exists_isMaxOn {N E : ℝ} (hN : 2 ≤ N) (hE : 0 ≤ E) :
    ∃ q ∈ Set.Icc 1 (N / 2), IsMaxOn (plantedCanonical1LogJoint N E) (Set.Icc 1 (N / 2)) q := by
  have hq0 : ∀ q ∈ Set.Icc (1 : ℝ) (N / 2), q ≠ 0 := fun q hq => by linarith [hq.1]
  have hqpos : ∀ q ∈ Set.Icc (1 : ℝ) (N / 2), 0 < q := fun q hq => by linarith [hq.1]
  have hEq : ContinuousOn (fun q : ℝ => E / q) (Set.Icc 1 (N / 2)) :=
    continuousOn_const.div continuousOn_id hq0
  have h2Eq : ContinuousOn (fun q : ℝ => 2 * E / q) (Set.Icc 1 (N / 2)) :=
    continuousOn_const.div continuousOn_id hq0
  have hNq : ContinuousOn (fun q : ℝ => N / q) (Set.Icc 1 (N / 2)) :=
    continuousOn_const.div continuousOn_id hq0
  have hNq2 : ∀ q ∈ Set.Icc (1 : ℝ) (N / 2), 2 ≤ N / q := fun q hq => by
    rw [le_div_iff₀ (hqpos q hq)]; linarith [hq.2]
  have hA : ContinuousOn (fun q : ℝ => 2 * E / N ^ 2 * (N / q) ^ 2) (Set.Icc 1 (N / 2)) :=
    continuousOn_const.mul (hNq.pow 2)
  have hA0 : ∀ q ∈ Set.Icc (1 : ℝ) (N / 2), 0 ≤ 2 * E / N ^ 2 * (N / q) ^ 2 := fun q _ => by
    positivity
  have c2 : ContinuousOn (fun q : ℝ => q * (q - 1) / 2 *
      Real.log (2 * E / N ^ 2 * (N / q) ^ 2 + 1)) (Set.Icc 1 (N / 2)) :=
    ((continuousOn_id.mul (continuousOn_id.sub continuousOn_const)).div_const 2).mul
      ((hA.add continuousOn_const).log fun q hq => by
        simp only [Pi.add_apply]; exact ne_of_gt (by linarith [hA0 q hq]))
  have c3 : ContinuousOn (fun q : ℝ => q * (realLogFactorial (E / q) -
      (E / q + 1) * Real.log (2 * E / N ^ 2 * (N / q) ^ 2 / 2 + 1))) (Set.Icc 1 (N / 2)) :=
    continuousOn_id.mul ((contOn_lf hEq fun q hq => by
        linarith [div_nonneg hE (hqpos q hq).le]).sub
      ((hEq.add continuousOn_const).mul (((hA.div_const 2).add continuousOn_const).log
        fun q hq => by
          simp only [Pi.add_apply]; exact ne_of_gt (by linarith [hA0 q hq]))))
  have c4 : ContinuousOn (fun q : ℝ => q * (2 * E / q * Real.log (N / q) +
      realLogFactorial (N / q - 1) - realLogFactorial (2 * E / q + N / q - 1)))
      (Set.Icc 1 (N / 2)) :=
    continuousOn_id.mul (((h2Eq.mul (hNq.log fun q hq => ne_of_gt (by linarith [hNq2 q hq]))).add
      (contOn_lf (hNq.sub continuousOn_const) fun q hq => by
        simp only [Pi.sub_apply]; linarith [hNq2 q hq])).sub
      (contOn_lf ((h2Eq.add hNq).sub continuousOn_const) fun q hq => by
        linarith [hNq2 q hq, div_nonneg (by linarith : (0 : ℝ) ≤ 2 * E) (hqpos q hq).le]))
  have hc : ContinuousOn (plantedCanonical1LogJoint N E) (Set.Icc 1 (N / 2)) := by
    unfold plantedCanonical1LogJoint
    exact (((continuousOn_const.sub c2).add c3).add c4).add
      (continuousOn_plantedLogPartitionPrior le_rfl)
  exact isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by linarith)) hc

/-- **Eq. (67)** (`peixoto2017:eq67`). For `N ≥ 2` and `E ≥ 0`, the log-joint of option 2
(Eq. (55)) attains its maximum over `q ∈ [1, N/2]`. -/
theorem plantedCanonical2LogJoint_exists_isMaxOn {N E : ℝ} (hN : 2 ≤ N) (hE : 0 ≤ E) :
    ∃ q ∈ Set.Icc 1 (N / 2), IsMaxOn (plantedCanonical2LogJoint N E) (Set.Icc 1 (N / 2)) q := by
  have hS : ContinuousOn (fun q : ℝ => stirlingLead (E + q * (q + 1) / 2) - stirlingLead E -
      stirlingLead (q * (q + 1) / 2)) (Set.Icc 1 (N / 2)) := by
    have := continuous_stirlingLead
    exact Continuous.continuousOn (by fun_prop)
  have hc : ContinuousOn (plantedCanonical2LogJoint N E) (Set.Icc 1 (N / 2)) :=
    ((((continuousOn_plantedLogLikelihood hE).add (continuousOn_plantedLogDegreePrior hE le_rfl)).add
      (continuousOn_plantedLogPartitionPrior le_rfl)).sub hS).congr fun q hq =>
        plantedCanonical2LogJoint_eq hE (by linarith [hq.1])
  exact isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by linarith)) hc

/-! ## Eqs. (68)-(70): the flat model -/

/-- The terms of the log-joint of the planted partition that do not depend on `q` (besides
`ln Ξ(A)`): `C(N, E) = E ln(2E) + E + N ln N - (N + 2E) ln(N + 2E)`, the sum of the leading Stirling
terms of Eqs. (63), (64) and (66). -/
noncomputable def plantedLogJointConst (N E : ℝ) : ℝ :=
  E * Real.log (2 * E) + E + N * Real.log N - (N + 2 * E) * Real.log (N + 2 * E)

/-- The likelihood, the degree prior and the partition prior of the flat model at `q` groups are
`C(N, E) + (E - N) ln q` up to `K (q ln((N + E)/q + 2) + ln(N + E))`. -/
private theorem planted_base_approx :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N E q : ℝ, 2 ≤ N → 0 ≤ E → 1 ≤ q → q ≤ N / 2 →
      |plantedLogLikelihood E q + plantedLogDegreePrior N E q + plantedLogPartitionPrior N q -
          plantedLogJointConst N E - (E - N) * Real.log q| ≤ K * sec5Err N E q := by
  refine ⟨60, by norm_num, fun N E q hN hE hq hqN => ?_⟩
  have hq0 : 0 < q := by linarith
  have hqN' : 2 * q ≤ N := by linarith
  have h1 := plantedLogLikelihood_approx hE hq
  have h2 := plantedLogDegreePrior_approx hE hq hqN'
  have h4 := plantedLogPartitionPrior_approx hq hqN'
  -- `Λ = ln((N + E)/q + 2)` and `ℓ = ln(N + E)`
  set Λ := Real.log ((N + E) / q + 2) with hΛ
  set ℓ := Real.log (N + E) with hℓ
  have hNq : 2 ≤ N / q := by rw [le_div_iff₀ hq0]; linarith
  have hEq : 0 ≤ E / q := by positivity
  have hΛ1 : 1 ≤ 2 * Λ := by
    have : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by
      have : 0 ≤ (N + E) / q := by positivity
      linarith)
    have := Real.log_two_gt_d9
    linarith
  have hsq : ∀ y : ℝ, 0 ≤ y → y + 1 ≤ ((N + E) / q + 2) ^ 2 → Real.log (y + 1) ≤ 2 * Λ := by
    intro y hy h
    exact log_le_two_mul_log (by linarith) h
  have hNEq : (N + E) / q = N / q + E / q := by ring
  have hl1 : Real.log (2 * E / q + 1) ≤ 2 * Λ := hsq _ (by positivity) (by
    rw [hNEq, mul_div_assoc]; nlinarith)
  have hl2 : Real.log (N / q + 2 * E / q + 1) ≤ 2 * Λ := by
    have := hsq (N / q + 2 * E / q) (by positivity) (by rw [hNEq, mul_div_assoc]; nlinarith)
    simpa using this
  have hl4 : Real.log (N / q + 1) ≤ 2 * Λ := hsq _ (by positivity) (by rw [hNEq]; nlinarith)
  have hℓ1 : 1 ≤ 2 * ℓ := by
    have : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
    have := Real.log_two_gt_d9
    linarith
  have hℓN : Real.log (N + 1) ≤ 2 * ℓ := by
    exact log_le_two_mul_log (by linarith) (by nlinarith)
  -- the three expansions, added
  have hid : plantedLogLikelihood E q + plantedLogDegreePrior N E q +
      plantedLogPartitionPrior N q - plantedLogJointConst N E - (E - N) * Real.log q =
      (plantedLogLikelihood E q - (-(E * Real.log (2 * E)) + E * Real.log q + E)) +
      (plantedLogDegreePrior N E q -
        (-((N + 2 * E) * Real.log (N + 2 * E)) + 2 * E * Real.log (2 * E) + N * Real.log N)) +
      (plantedLogPartitionPrior N q + N * Real.log q) := by
    rw [plantedLogJointConst]
    ring
  rw [hid]
  have t1 := abs_add_le (plantedLogLikelihood E q - (-(E * Real.log (2 * E)) + E * Real.log q + E) +
      (plantedLogDegreePrior N E q -
        (-((N + 2 * E) * Real.log (N + 2 * E)) + 2 * E * Real.log (2 * E) + N * Real.log N)))
      (plantedLogPartitionPrior N q + N * Real.log q)
  have t2 := abs_add_le (plantedLogLikelihood E q - (-(E * Real.log (2 * E)) + E * Real.log q + E))
      (plantedLogDegreePrior N E q -
        (-((N + 2 * E) * Real.log (N + 2 * E)) + 2 * E * Real.log (2 * E) + N * Real.log N))
  have m1 : q * (4 * Real.log (2 * E / q + 1) + 2) ≤ q * (12 * Λ) :=
    mul_le_mul_of_nonneg_left (by linarith) hq0.le
  have m2 : q * (8 * Real.log (N / q + 2 * E / q + 1) + 5) ≤ q * (26 * Λ) :=
    mul_le_mul_of_nonneg_left (by linarith) hq0.le
  have m4 : q * (3 * Real.log (N / q + 1) + 2) ≤ q * (10 * Λ) :=
    mul_le_mul_of_nonneg_left (by linarith) hq0.le
  rw [sec5Err]
  nlinarith

/-- The edge prior at `q` groups is `-(E + q²/2) h(E/(E + q²/2))` up to
`K (q ln((N + E)/q + 2) + ln(N + E))`. -/
private theorem planted_edge_approx :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N E q : ℝ, 2 ≤ N → 0 ≤ E → 1 ≤ q → q ≤ N / 2 →
      |plantedLogEdgePrior E q + (E + q ^ 2 / 2) * Real.binEntropy (E / (E + q ^ 2 / 2))| ≤
        K * sec5Err N E q := by
  refine ⟨30, by norm_num, fun N E q hN hE hq hqN => ?_⟩
  have hq0 : 0 < q := by linarith
  rw [mul_binEntropy_eq hE (by positivity)]
  have h := plantedLogEdgePrior_approx hE hq
  set Λ := Real.log ((N + E) / q + 2) with hΛ
  set ℓ := Real.log (N + E) with hℓ
  have hEq : 0 ≤ E / q := by positivity
  have hNq : 2 ≤ N / q := by rw [le_div_iff₀ hq0]; linarith
  have hNEq : (N + E) / q = N / q + E / q := by ring
  have hΛ1 : 1 ≤ 2 * Λ := by
    have : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by
      have : 0 ≤ (N + E) / q := by positivity
      linarith)
    have := Real.log_two_gt_d9
    linarith
  have hl1 : Real.log (2 * E / q + 1) ≤ 2 * Λ :=
    log_le_two_mul_log (by positivity) (by rw [hNEq, mul_div_assoc]; nlinarith)
  have hℓ1 : 1 ≤ 2 * ℓ := by
    have : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
    have := Real.log_two_gt_d9
    linarith
  have hℓT : Real.log (q * (q + 1) / 2 + E) ≤ 2 * ℓ :=
    log_le_two_mul_log (by nlinarith) (by nlinarith)
  have hℓE : Real.log (E + 2) ≤ 2 * ℓ :=
    log_le_two_mul_log (by linarith) (by nlinarith)
  have m1 : q * (Real.log (2 * E / q + 1) + 1) ≤ q * (4 * Λ) :=
    mul_le_mul_of_nonneg_left (by linarith) hq0.le
  rw [sec5Err]
  nlinarith

/-- **Eq. (68)** (`peixoto2017:eq:asymp_l`), the sharp form. The log-joint of the flat model at `q`
groups is `C(N, E) + (E - N) ln q - (E + q²/2) h(E/(E + q²/2))` up to an error at most
`K (q ln((N + E)/q + 2) + ln(N + E))`, uniformly for `N ≥ 2`, `E ≥ 0` and `1 ≤ q ≤ N/2`, with
`C(N, E)` (`plantedLogJointConst`) independent of `q`. The error is `O(N)` at `q` of order `N`, and
`O(q ln ln N + ln N)` at `q ~ N/ln N` with `E ∝ N`; `equation68` is this bound with the coarser
error `O(q ln(N + E) + ln(N + E))`.

Proof: Stirling's formula at each factorial of Eqs. (63)-(66). Each of the `q` groups has `N/q`
nodes and `2E/q` half-edges, so that the Stirling errors of its factorials are
`O(ln((N + 2E)/q + 1))`. The likelihood, the degree prior and the partition prior give
`C(N, E) + (E - N) ln q` (`planted_base_approx`), and the edge prior, with `q(q+1)/2 - 1` replaced
by `q²/2`, gives `-(E + q²/2) h(E/(E + q²/2))` (`planted_edge_approx`). -/
theorem equation68_sharp :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N E q : ℝ, 2 ≤ N → 0 ≤ E → 1 ≤ q → q ≤ N / 2 →
      |plantedFlatLogJoint N E q - plantedLogJointConst N E - plantedLogJointApprox N E q| ≤
        K * (q * Real.log ((N + E) / q + 2) + Real.log (N + E)) := by
  obtain ⟨K1, hK1, h1⟩ := planted_base_approx
  obtain ⟨K2, hK2, h2⟩ := planted_edge_approx
  refine ⟨K1 + K2, by linarith, fun N E q hN hE hq hqN => ?_⟩
  have a := h1 N E q hN hE hq hqN
  have b := h2 N E q hN hE hq hqN
  have e : plantedFlatLogJoint N E q - plantedLogJointConst N E - plantedLogJointApprox N E q =
      (plantedLogLikelihood E q + plantedLogDegreePrior N E q + plantedLogPartitionPrior N q -
          plantedLogJointConst N E - (E - N) * Real.log q) +
      (plantedLogEdgePrior E q + (E + q ^ 2 / 2) * Real.binEntropy (E / (E + q ^ 2 / 2))) := by
    rw [plantedFlatLogJoint, plantedLogJointApprox]
    ring
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add a b).trans_eq (add_mul K1 K2 _).symm)

/-- `q ln((N + E)/q + 2) + ln(N + E) ≤ 2 (q ln(N + E) + ln(N + E))` for `N + E ≥ 2`, `q ≥ 1`. -/
private theorem sec5Err_le {N E q : ℝ} (hN : 2 ≤ N) (hE : 0 ≤ E) (hq : 1 ≤ q) :
    sec5Err N E q ≤ 2 * (q * Real.log (N + E) + Real.log (N + E)) := by
  have hq0 : 0 < q := by linarith
  have hℓ : Real.log 2 ≤ Real.log (N + E) := Real.log_le_log (by norm_num) (by linarith)
  have h : Real.log ((N + E) / q + 2) ≤ 2 * Real.log (N + E) := by
    refine log_le_two_mul_log (by positivity) ?_
    have : (N + E) / q ≤ N + E := div_le_self (by linarith) hq
    nlinarith
  have := Real.log_two_gt_d9
  rw [sec5Err]
  nlinarith [mul_le_mul_of_nonneg_left h hq0.le]

/-- **Eq. (68)** (`peixoto2017:eq:asymp_l`). The log-joint of the flat model at `q` groups is
`C(N, E) + (E - N) ln q - (E + q²/2) h(E/(E + q²/2))` up to an error at most
`K (q ln(N + E) + ln(N + E))`, uniformly for `N ≥ 2`, `E ≥ 0` and `1 ≤ q ≤ N/2`, with `C(N, E)`
(`plantedLogJointConst`) independent of `q`.

This is the precise reading of the paper's "≈" after discarding the terms that do not depend on
`q`: Stirling's formula, `ln x! = x ln x - x + O(ln(x + 2))`, at each of the `O(q)` factorials of
Eqs. (63)-(66), and the replacement of `q(q+1)/2 - 1` by `q²/2` in the edge prior, which moves the
log-joint by `O(q ln(N + E))`. The leading terms are `E ln q` from the likelihood, `-N ln q` from
the partition prior, and the edge prior; the degree prior contributes no `ln q` term. The error is
`O(√N ln N)` at `q ~ √N`, small against the variation of the right-hand side, of order `N` there,
which is what the analysis of the maximizer needs. The paper's assumptions (`N ≫ 1`, `E ∝ N`,
`B ≫ 1`, `N ≫ B`) are not needed for the bound. Numerically, the ratio of the left-hand side to
`q ln(N + E) + ln(N + E)` stays in `[-0.51, 0.94]` (largest at `N = 2`, `q = 1`, `E ≈ 6`) over
random samples with `N ≤ 2 ⋅ 10⁹`, `0 ≤ E ≤ 10³ N` and `q` across `[1, N/2]`, and over a grid with
`N ≤ 10⁶` and `E ≤ 10¹²`.

Proof: the sharper bound `equation68_sharp`, with the error `K (q ln((N + E)/q + 2) + ln(N + E))`,
at most twice the one stated: each of the `q` groups has `N/q` nodes and `2E/q` half-edges, so that
the Stirling errors of the factorials of a group are `O(ln((N + 2E)/q + 1))`. -/
theorem equation68 :
    ∃ K : ℝ, ∀ N E q : ℝ, 2 ≤ N → 0 ≤ E → 1 ≤ q → q ≤ N / 2 →
      |plantedFlatLogJoint N E q - plantedLogJointConst N E - plantedLogJointApprox N E q| ≤
        K * (q * Real.log (N + E) + Real.log (N + E)) := by
  obtain ⟨K, hK0, hK⟩ := equation68_sharp
  refine ⟨2 * K, fun N E q hN hE hq hqN => ?_⟩
  calc _ ≤ K * sec5Err N E q := hK N E q hN hE hq hqN
    _ ≤ K * (2 * (q * Real.log (N + E) + Real.log (N + E))) :=
        mul_le_mul_of_nonneg_left (sec5Err_le hN hE hq) hK0
    _ = _ := by ring

/-! ## Maximizers of functions that converge on compacts -/

/-- `S(N x) = N S(x) + N x ln N` for `N > 0`, `x ≥ 0`. -/
private theorem stirlingLead_mul {N x : ℝ} (hN : 0 < N) (hx : 0 ≤ x) :
    stirlingLead (N * x) = N * stirlingLead x + N * x * Real.log N := by
  unfold stirlingLead
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  rw [Real.log_mul hN.ne' hx0.ne']
  ring

/-- The profile `Φ_e(s) = (e - 1) ln s - (S(e + s²/2) - S(e) - S(s²/2))` of the right-hand side
of Eq. (68) at `q = s √N`, `E = e N` (`plantedLogJointApprox_scale`); `Φ_e` is
`plantedLogJointApprox 1 e` on `(0, ∞)`. -/
private noncomputable def flatProfile (e s : ℝ) : ℝ :=
  (e - 1) * Real.log s -
    (stirlingLead (e + s ^ 2 / 2) - stirlingLead e - stirlingLead (s ^ 2 / 2))

/-- The scaling of the right-hand side of Eq. (68): at `q = s √N`,
`F(q) = (E - N) ln √N + N Φ_{E/N}(s)`. -/
private theorem plantedLogJointApprox_scale {N E t : ℝ} (hN : 0 < N) (hE : 0 ≤ E) (ht : 0 < t) :
    plantedLogJointApprox N E t =
      (E - N) * Real.log √N + N * flatProfile (E / N) (t / √N) := by
  have hs : 0 < √N := Real.sqrt_pos.2 hN
  have hss : √N ^ 2 = N := Real.sq_sqrt hN.le
  rw [plantedLogJointApprox_eq_stirlingLead hE ht.ne', flatProfile]
  have h1 : E + t ^ 2 / 2 = N * (E / N + (t / √N) ^ 2 / 2) := by
    rw [div_pow, hss]; field_simp
  have h2 : E = N * (E / N) := by field_simp
  have h3 : t ^ 2 / 2 = N * ((t / √N) ^ 2 / 2) := by
    rw [div_pow, hss]; field_simp
  have hlt : Real.log t = Real.log (t / √N) + Real.log √N := by
    rw [Real.log_div ht.ne' hs.ne']; ring
  have hA : stirlingLead (E + t ^ 2 / 2) = N * stirlingLead (E / N + (t / √N) ^ 2 / 2) +
      N * (E / N + (t / √N) ^ 2 / 2) * Real.log N := by
    rw [h1]; exact stirlingLead_mul hN (by positivity)
  have hB : stirlingLead E = N * stirlingLead (E / N) + N * (E / N) * Real.log N := by
    conv_lhs => rw [h2]
    exact stirlingLead_mul hN (by positivity)
  have hC : stirlingLead (t ^ 2 / 2) = N * stirlingLead ((t / √N) ^ 2 / 2) +
      N * ((t / √N) ^ 2 / 2) * Real.log N := by
    rw [h3]; exact stirlingLead_mul hN (by positivity)
  rw [hA, hB, hC, hlt]
  field_simp
  ring

/-- `Φ_e = plantedLogJointApprox 1 e` on `(0, ∞)`. -/
private theorem flatProfile_eq {e s : ℝ} (he : 0 ≤ e) (hs : 0 < s) :
    flatProfile e s = plantedLogJointApprox 1 e s := by
  rw [plantedLogJointApprox_eq_stirlingLead he hs.ne', flatProfile]

/-- The properties of a profile `Φ_e(s)` that the argument for the maximizers at the scale `√N`
uses: joint continuity, `Φ_e(s) ≤ (e - 1) ln s` for `s ≤ 1`, and `Φ_e(s) ≤ c - ln s` for `s ≥ 1`,
for `e` near the limit. -/
private structure SqrtNProfile (Φ : ℝ → ℝ → ℝ) (e : ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry Φ) (Set.Ioi 0 ×ˢ Set.Ioi 0)
  left : ∀ᶠ e' in 𝓝 e, ∀ s, 0 < s → s ≤ 1 → Φ e' s ≤ (e' - 1) * Real.log s
  right : ∃ c, ∀ᶠ e' in 𝓝 e, ∀ s, 1 ≤ s → Φ e' s ≤ c - Real.log s

/-- The properties of an error `ε_i(q)` that the argument at the scale `√N` uses: `o(N)` uniformly
for `q ≤ b √N`, and `O(N)` for `q ≤ N/2`. -/
private structure SqrtNError {ι : Type*} (l : Filter ι) (N : ι → ℝ) (ε : ι → ℝ → ℝ) : Prop where
  small : ∀ b > 0, ∀ η > 0, ∀ᶠ i in l, ∀ t, 1 ≤ t → t ≤ b * √(N i) → ε i t ≤ η * N i
  bdd : ∃ c, ∀ᶠ i in l, ∀ t, 1 ≤ t → t ≤ N i / 2 → ε i t ≤ c * N i

/-- A jointly continuous profile converges uniformly on compacts of `(0, ∞)` as `e' → e`. -/
private theorem SqrtNProfile.unif {Φ : ℝ → ℝ → ℝ} {e : ℝ} (h : SqrtNProfile Φ e) (he : 0 < e)
    {a b : ℝ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ e' in 𝓝 e, ∀ s ∈ Set.Icc a b, |Φ e' s - Φ e s| ≤ η := by
  obtain ⟨v, hv, hv'⟩ := (isCompact_Icc (a := a) (b := b)).mem_uniformity_of_prod
    (f := Φ) (s := Set.Ioi 0)
    (h.cont.mono (Set.prod_mono subset_rfl fun s hs => lt_of_lt_of_le ha hs.1)) he
    (Metric.dist_mem_uniformity hη)
  rw [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds he)] at hv
  filter_upwards [hv] with e' he' s hs
  have := hv' e' he' s hs
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at this
  exact this.le

/-- The scaled log-joint `(J(t) - C - (E - N) ln √N)/N`. -/
private noncomputable def sqrtNScaled (J : ℝ → ℝ) (C N E t : ℝ) : ℝ :=
  (J t - C - (E - N) * Real.log √N) / N

/-- The bound of the log-joint by the profile, in the scaled form. -/
private theorem abs_sqrtNScaled_sub_le {J : ℝ → ℝ} {C N E t ε : ℝ} {Φ : ℝ → ℝ → ℝ} (hN : 0 < N)
    (h : |J t - C - ((E - N) * Real.log √N + N * Φ (E / N) (t / √N))| ≤ ε) :
    |sqrtNScaled J C N E t - Φ (E / N) (t / √N)| ≤ ε / N := by
  have e : sqrtNScaled J C N E t - Φ (E / N) (t / √N) =
      (J t - C - ((E - N) * Real.log √N + N * Φ (E / N) (t / √N))) / N := by
    rw [sqrtNScaled]; field_simp; ring
  rw [e, abs_div, abs_of_pos hN]
  exact div_le_div_of_nonneg_right h hN.le

/-- The hypotheses common to the arguments at the scale `√N`: the log-joint `J_i` is
`C_i + (E - N) ln √N + N Φ_{E/N}(q/√N)` up to `ε_i(q)`. -/
private def SqrtNSetup {ι : Type*} (l : Filter ι) (N E C : ι → ℝ) (J ε : ι → ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ᶠ i in l, ∀ t, 1 ≤ t → t ≤ N i / 2 →
    |J i t - C i - ((E i - N i) * Real.log √(N i) + N i * Φ (E i / N i) (t / √(N i)))| ≤ ε i t

/-- Small `q/√N`: the scaled log-joint is below any `c` for `q ≤ a √N`, `a` small. -/
private theorem sqrtN_left {ι : Type*} {l : Filter ι} {N E C : ι → ℝ} {J ε : ι → ℝ → ℝ}
    {Φ : ℝ → ℝ → ℝ} {e : ℝ} (he : 1 < e) (hΦ : SqrtNProfile Φ e) (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 e)) (hJ : SqrtNSetup l N E C J ε Φ)
    (hε : SqrtNError l N ε) (c : ℝ) :
    ∃ a, 0 < a ∧ a ≤ 1 ∧ ∀ᶠ i in l, ∀ t, 1 ≤ t → t ≤ N i / 2 → t ≤ a * √(N i) →
      sqrtNScaled (J i) (C i) (N i) (E i) t ≤ c := by
  set e₀ := (1 + e) / 2 with he₀
  have he₀1 : 1 < e₀ := by linarith
  set a := min 1 (Real.exp ((c - 1) / (e₀ - 1))) with ha
  have ha0 : 0 < a := lt_min one_pos (Real.exp_pos _)
  refine ⟨a, ha0, min_le_left _ _, ?_⟩
  filter_upwards [hE.eventually (Ioi_mem_nhds (show e₀ < e by linarith)), hE.eventually hΦ.left,
    hN.eventually_gt_atTop 0, hJ, hε.small 1 one_pos 1 one_pos] with i hei hleft hNi hJi hεi
  intro t ht1 ht2 hta
  have hs : 0 < √(N i) := Real.sqrt_pos.2 hNi
  have hs0 : 0 < t / √(N i) := div_pos (by linarith) hs
  have hsa : t / √(N i) ≤ a := by rwa [div_le_iff₀ hs]
  have hs1 : t / √(N i) ≤ 1 := hsa.trans (min_le_left _ _)
  have hb := abs_sqrtNScaled_sub_le hNi (hJi t ht1 ht2)
  have hεt := hεi t ht1 (hta.trans (by nlinarith [min_le_left 1 (Real.exp ((c - 1) / (e₀ - 1)))]))
  have hεN : ε i t / N i ≤ 1 := by rw [div_le_iff₀ hNi]; linarith
  have hlog : Real.log (t / √(N i)) ≤ (c - 1) / (e₀ - 1) := by
    calc Real.log (t / √(N i)) ≤ Real.log a := Real.log_le_log hs0 hsa
      _ ≤ Real.log (Real.exp ((c - 1) / (e₀ - 1))) := Real.log_le_log ha0 (min_le_right _ _)
      _ = _ := Real.log_exp _
  have hlog0 : Real.log (t / √(N i)) ≤ 0 := Real.log_nonpos hs0.le hs1
  have hΦ1 := hleft _ hs0 hs1
  have hei' : e₀ < E i / N i := hei
  have h3 : (E i / N i - 1) * Real.log (t / √(N i)) ≤ (e₀ - 1) * Real.log (t / √(N i)) := by
    nlinarith
  have h4 : (e₀ - 1) * Real.log (t / √(N i)) ≤ c - 1 := by
    rw [le_div_iff₀ (by linarith)] at hlog
    linarith
  have := (abs_le.1 hb).2
  linarith

/-- Large `q/√N`: the scaled log-joint is below any `c` for `b √N ≤ q ≤ N/2`, `b` large. -/
private theorem sqrtN_right {ι : Type*} {l : Filter ι} {N E C : ι → ℝ} {J ε : ι → ℝ → ℝ}
    {Φ : ℝ → ℝ → ℝ} {e : ℝ} (hΦ : SqrtNProfile Φ e) (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 e)) (hJ : SqrtNSetup l N E C J ε Φ)
    (hε : SqrtNError l N ε) (c : ℝ) :
    ∃ b, 1 ≤ b ∧ ∀ᶠ i in l, ∀ t, 1 ≤ t → t ≤ N i / 2 → b * √(N i) ≤ t →
      sqrtNScaled (J i) (C i) (N i) (E i) t ≤ c := by
  obtain ⟨c₀, hc₀⟩ := hΦ.right
  obtain ⟨c₁, hc₁⟩ := hε.bdd
  set b := max 1 (Real.exp (c₀ + c₁ - c)) with hb
  refine ⟨b, le_max_left _ _, ?_⟩
  filter_upwards [hE.eventually hc₀, hN.eventually_gt_atTop 0, hJ, hc₁] with i hright hNi hJi hc₁i
  intro t ht1 ht2 htb
  have hs : 0 < √(N i) := Real.sqrt_pos.2 hNi
  have hsb : b ≤ t / √(N i) := by rwa [le_div_iff₀ hs]
  have hs1 : 1 ≤ t / √(N i) := (le_max_left _ _).trans hsb
  have hb := abs_sqrtNScaled_sub_le hNi (hJi t ht1 ht2)
  have hεN : ε i t / N i ≤ c₁ := by rw [div_le_iff₀ hNi]; exact hc₁i t ht1 ht2
  have hlog : c₀ + c₁ - c ≤ Real.log (t / √(N i)) := by
    calc c₀ + c₁ - c = Real.log (Real.exp (c₀ + c₁ - c)) := (Real.log_exp _).symm
      _ ≤ Real.log b := Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
      _ ≤ _ := Real.log_le_log (by positivity) hsb
  have hΦ1 := hright _ hs1
  have := (abs_le.1 hb).2
  linarith

/-- On `a √N ≤ q ≤ b √N` the scaled log-joint converges uniformly to the profile at the limit. -/
private theorem sqrtN_mid {ι : Type*} {l : Filter ι} {N E C : ι → ℝ} {J ε : ι → ℝ → ℝ}
    {Φ : ℝ → ℝ → ℝ} {e : ℝ} (he : 0 < e) (hΦ : SqrtNProfile Φ e) (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 e)) (hJ : SqrtNSetup l N E C J ε Φ)
    (hε : SqrtNError l N ε) {a b : ℝ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ t, 1 ≤ t → t ≤ N i / 2 → a * √(N i) ≤ t → t ≤ b * √(N i) →
      |sqrtNScaled (J i) (C i) (N i) (E i) t - Φ e (t / √(N i))| ≤ η := by
  have hb0 : 0 < max b 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [hE.eventually (hΦ.unif he ha (half_pos hη)), hN.eventually_gt_atTop 0, hJ,
    hε.small (max b 1) hb0 (η / 2) (half_pos hη)] with i hunif hNi hJi hεi
  intro t ht1 ht2 hat htb
  have hs : 0 < √(N i) := Real.sqrt_pos.2 hNi
  have hb := abs_sqrtNScaled_sub_le hNi (hJi t ht1 ht2)
  have hεt := hεi t ht1 (htb.trans (by nlinarith [le_max_left b 1]))
  have hεN : ε i t / N i ≤ η / 2 := by rw [div_le_iff₀ hNi]; linarith
  have hsI : t / √(N i) ∈ Set.Icc a b :=
    ⟨by rwa [le_div_iff₀ hs], by rwa [div_le_iff₀ hs]⟩
  have hu := hunif _ hsI
  calc _ ≤ |sqrtNScaled (J i) (C i) (N i) (E i) t - Φ (E i / N i) (t / √(N i))| +
        |Φ (E i / N i) (t / √(N i)) - Φ e (t / √(N i))| := abs_sub_le _ _ _
    _ ≤ η := by linarith

/-- A maximizer of `J` is a maximizer of the scaled log-joint. -/
private theorem sqrtNScaled_le_of_le {J : ℝ → ℝ} {C N E t t' : ℝ} (hN : 0 < N)
    (h : J t ≤ J t') : sqrtNScaled J C N E t ≤ sqrtNScaled J C N E t' := by
  unfold sqrtNScaled
  exact div_le_div_of_nonneg_right (by linarith) hN.le

/-- A function continuous on a compact set and below `c` there is below `c - δ` there, for some
`δ ∈ (0, 1]`. -/
private theorem exists_le_sub_of_lt {β : Type*} [TopologicalSpace β] {f : β → ℝ} {K : Set β}
    (hK : IsCompact K) (hf : ContinuousOn f K) {c : ℝ} (h : ∀ s ∈ K, f s < c) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ K, f s ≤ c - δ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, le_rfl, fun s hs => hs.elim⟩
  obtain ⟨s₀, hs₀, hmax⟩ := hK.exists_isMaxOn hne hf
  refine ⟨min 1 (c - f s₀), lt_min one_pos (sub_pos.2 (h s₀ hs₀)), min_le_left _ _,
    fun s hs => ?_⟩
  have := hmax hs
  have := min_le_right 1 (c - f s₀)
  simp only [Set.mem_ofPred_eq] at *
  linarith

/-- **Maximizers of functions that converge on a compact set.** Let `K` be a compact subset of a
metric space, `Φ` continuous on `K` with a strict maximum over `K` at `x ∈ K`, and, along a filter,
functions `f_i` on sets `s_i` with maps `g_i` into the metric space such that `f_i` is uniformly
within any `η > 0` of `Φ ∘ g_i` where `g_i ∈ K`, `f_i ≤ Φ(x) - δ₀` where `g_i ∉ K`, and `f_i` takes
a value at least `Φ(x) - η` on `s_i`. Then `g_i(z_i) → x` for every maximizer `z_i` of `f_i` over
`s_i`: at distance `≥ r` from `x`, `Φ ≤ Φ(x) - δ` on `K` (compactness), so that
`f_i(z_i) ≤ Φ(x) - (3/4) min(δ, δ₀)`, against `f_i(z_i) ≥ Φ(x) - (1/4) min(δ, δ₀)`. -/
private theorem tendsto_of_isMaxOn_of_uniform_on_compact {ι α β : Type*} [MetricSpace β]
    {l : Filter ι} {f : ι → α → ℝ} {g : ι → α → β} {s : ι → Set α} {z : ι → α} {Φ : β → ℝ}
    {K : Set β} {x : β} (hK : IsCompact K) (hΦ : ContinuousOn Φ K)
    (hmaxΦ : ∀ t ∈ K, t ≠ x → Φ t < Φ x)
    (hz : ∀ᶠ i in l, z i ∈ s i ∧ IsMaxOn (f i) (s i) (z i)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hout : ∀ᶠ i in l, ∀ a ∈ s i, g i a ∉ K → f i a ≤ Φ x - δ₀)
    (hunif : ∀ η > 0, ∀ᶠ i in l, ∀ a ∈ s i, g i a ∈ K → |f i a - Φ (g i a)| ≤ η)
    (hcmp : ∀ η > 0, ∀ᶠ i in l, ∃ a ∈ s i, Φ x - η ≤ f i a) :
    Tendsto (fun i => g i (z i)) l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  have hK' : IsCompact (K ∩ {t | r ≤ dist t x}) :=
    hK.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  obtain ⟨δ, hδ, -, hδK⟩ := exists_le_sub_of_lt hK' (hΦ.mono Set.inter_subset_left)
    fun t ht => hmaxΦ t ht.1 fun h => by
      have := ht.2
      simp only [Set.mem_ofPred_eq, h, dist_self] at this
      linarith
  set δ' := min δ δ₀ with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ hδ₀
  filter_upwards [hz, hout, hunif (δ' / 4) (by positivity), hcmp (δ' / 4) (by positivity)]
    with i ⟨hzs, hzmax⟩ hout hunif ⟨a, has, ha⟩
  have hfz : f i a ≤ f i (z i) := isMaxOn_iff.1 hzmax a has
  by_contra hfar
  have hfar : r ≤ dist (g i (z i)) x := not_lt.1 hfar
  by_cases hzK : g i (z i) ∈ K
  · have h1 := hδK _ ⟨hzK, hfar⟩
    have h2 := (abs_le.1 (hunif _ hzs hzK)).2
    have h3 : δ' ≤ δ := min_le_left _ _
    linarith
  · have h1 := hout _ hzs hzK
    have h3 : δ' ≤ δ₀ := min_le_right _ _
    linarith

/-- **Maximizers at the scale `√N`.** Let the log-joint `J_i` be
`C_i + (E - N) ln √N + N Φ_{E/N}(q/√N)` up to an error `ε_i(q)` that is `o(N)` for `q = O(√N)`
and `O(N)` for `q ≤ N/2`, with `N → ∞`, `E/N → e > 1`, a profile `Φ` as in `SqrtNProfile` whose
limit `Φ_e` has a unique maximizer `x` on `(0, ∞)`. Then every maximizer `q*` of `J_i` over
`[1, U_i]`, with `x √N ≤ U_i ≤ N/2`, satisfies `q*/√N → x`: outside `[a √N, b √N]` the scaled
log-joint is below `Φ_e(x) - 1` (`sqrtN_left`, `sqrtN_right`), inside it converges uniformly to
`Φ_e` (`sqrtN_mid`), and `tendsto_of_isMaxOn_of_uniform_on_compact` applies with `K = [a, b]`,
the comparison point being `x √N`. -/
private theorem sqrtN_tendsto {ι : Type*} {l : Filter ι} {N E C U q : ι → ℝ}
    {J ε : ι → ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {e x : ℝ} (he : 1 < e) (hx : 0 < x)
    (hΦ : SqrtNProfile Φ e) (hmax : ∀ s, 0 < s → s ≠ x → Φ e s < Φ e x)
    (hN : Tendsto N l atTop) (hE : Tendsto (fun i => E i / N i) l (𝓝 e))
    (hJ : SqrtNSetup l N E C J ε Φ) (hε : SqrtNError l N ε)
    (hU : ∀ᶠ i in l, U i ≤ N i / 2) (hxU : ∀ᶠ i in l, x * √(N i) ≤ U i)
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (U i) ∧ IsMaxOn (J i) (Set.Icc 1 (U i)) (q i)) :
    Tendsto (fun i => q i / √(N i)) l (𝓝 x) := by
  set m := Φ e x with hm
  obtain ⟨a₀, ha₀, -, hleft⟩ := sqrtN_left he hΦ hN hE hJ hε (m - 1)
  obtain ⟨b₀, hb₀, hright⟩ := sqrtN_right hΦ hN hE hJ hε (m - 1)
  set a := min a₀ x with ha
  set b := max b₀ x with hb
  have ha0 : 0 < a := lt_min ha₀ hx
  have hcont : ContinuousOn (Φ e) (Set.Icc a b) := by
    have h1 : ContinuousOn (fun s => Function.uncurry Φ (e, s)) (Set.Ioi 0) :=
      hΦ.cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
        ⟨Set.mem_Ioi.2 (by linarith), hs⟩
    exact h1.mono fun s hs => lt_of_lt_of_le ha0 hs.1
  refine tendsto_of_isMaxOn_of_uniform_on_compact (f := fun i => sqrtNScaled (J i) (C i) (N i) (E i))
    (g := fun i t => t / √(N i)) (s := fun i => Set.Icc 1 (U i)) isCompact_Icc hcont
    (fun t ht htx => hmax t (lt_of_lt_of_le ha0 ht.1) htx) ?_ one_pos ?_ ?_ ?_
  · filter_upwards [hq, hN.eventually_gt_atTop 0] with i ⟨hqs, hqmax⟩ hNi
    exact ⟨hqs, isMaxOn_iff.2 fun t ht =>
      sqrtNScaled_le_of_le hNi (isMaxOn_iff.1 hqmax t ht)⟩
  · filter_upwards [hleft, hright, hU, hN.eventually_gt_atTop 0] with i hli hri hUi hNi t ht htK
    have hs : 0 < √(N i) := Real.sqrt_pos.2 hNi
    simp only [Set.mem_Icc, not_and_or, not_le] at htK
    rcases htK with h | h
    · rw [div_lt_iff₀ hs] at h
      exact hli t ht.1 (ht.2.trans hUi)
        (h.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le))
    · rw [lt_div_iff₀ hs] at h
      exact hri t ht.1 (ht.2.trans hUi)
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le).trans h.le)
  · intro η hη
    filter_upwards [sqrtN_mid (by linarith) hΦ hN hE hJ hε ha0 hη (b := b), hU,
      hN.eventually_gt_atTop 0] with i hmi hUi hNi t ht htK
    have hs : 0 < √(N i) := Real.sqrt_pos.2 hNi
    exact hmi t ht.1 (ht.2.trans hUi) (by rw [← le_div_iff₀ hs]; exact htK.1)
      (by rw [← div_le_iff₀ hs]; exact htK.2)
  · intro η hη
    filter_upwards [sqrtN_mid (by linarith) hΦ hN hE hJ hε ha0 hη (b := b),
      hN.eventually_ge_atTop (1 / x ^ 2), hN.eventually_gt_atTop 0, hU, hxU] with i hmi hNx hNi hUi hxUi
    have hs : 0 < √(N i) := Real.sqrt_pos.2 hNi
    have hy1 : 1 ≤ x * √(N i) := by
      have h1 : 1 / x ≤ √(N i) := (Real.le_sqrt (by positivity) (by linarith)).2 (by
        rw [div_pow, one_pow]; exact hNx)
      calc (1 : ℝ) = x * (1 / x) := by field_simp
        _ ≤ x * √(N i) := mul_le_mul_of_nonneg_left h1 hx.le
    refine ⟨x * √(N i), ⟨hy1, hxUi⟩, ?_⟩
    have := hmi (x * √(N i)) hy1 (hxUi.trans hUi)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)
    rw [mul_div_assoc, div_self hs.ne', mul_one] at this
    linarith [(abs_le.1 this).1]

/-- `S(a) + S(b) ≤ S(a + b)` for `a, b ≥ 0`. -/
private theorem stirlingLead_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    stirlingLead a + stirlingLead b ≤ stirlingLead (a + b) := by
  obtain ⟨h1, -⟩ := stirlingLead_sub_bounds hb (by linarith : b ≤ a + b)
  rw [show a + b - b = a by ring] at h1
  rcases ha.eq_or_lt with rfl | ha0
  · simp [stirlingLead]
  have : Real.log a ≤ Real.log (a + b) := Real.log_le_log ha0 (by linarith)
  unfold stirlingLead at *
  nlinarith

/-- A lower bound for `S(e + y) - S(e) - S(y)`: at least `e (ln y - ln e)`, for `e, y > 0`. -/
private theorem stirlingLead_add_sub_ge {e y : ℝ} (he : 0 < e) (hy0 : 0 < y) :
    e * (Real.log y - Real.log e) ≤ stirlingLead (e + y) - stirlingLead e - stirlingLead y := by
  obtain ⟨h1, -⟩ := stirlingLead_sub_bounds hy0.le (by linarith : y ≤ e + y)
  rw [show e + y - y = e by ring] at h1
  have : Real.log y ≤ Real.log (e + y) := Real.log_le_log hy0 (by linarith)
  unfold stirlingLead at *
  nlinarith

/-- `log x / √x → 0` as `x → ∞`. -/
private theorem tendsto_log_div_sqrt : Tendsto (fun x : ℝ => Real.log x / √x) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun x : ℝ => 2 * (Real.log √x ^ 1 / (1 * √x + 0))) atTop (𝓝 (2 * 0)) :=
    h.const_mul 2
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.log_sqrt hx.le]
  simp only [pow_one, one_mul, add_zero]
  ring

/-- The flat profile has the properties of `SqrtNProfile` at every `e > 0`. -/
private theorem flatProfile_sqrtNProfile {e : ℝ} (he : 0 < e) : SqrtNProfile flatProfile e where
  cont := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.1 - 1) * Real.log p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
      (continuous_fst.sub continuous_const).continuousOn.mul
        (continuous_snd.continuousOn.log fun p hp => (ne_of_gt (Set.mem_Ioi.1 hp.2)))
    have h2 : Continuous (fun p : ℝ × ℝ => stirlingLead (p.1 + p.2 ^ 2 / 2) - stirlingLead p.1 -
        stirlingLead (p.2 ^ 2 / 2)) := by
      have := continuous_stirlingLead
      fun_prop
    exact h1.sub h2.continuousOn
  left := by
    filter_upwards [Ioi_mem_nhds he] with e' he' s hs hs1
    have := stirlingLead_add_le (le_of_lt he') (by positivity : (0 : ℝ) ≤ s ^ 2 / 2)
    unfold flatProfile
    linarith
  right := by
    refine ⟨8 * e ^ 2, ?_⟩
    filter_upwards [Ioo_mem_nhds (by linarith : e / 2 < e) (by linarith : e < 2 * e)]
      with e' he' s hs
    obtain ⟨he1, he2⟩ := he'
    have he0 : 0 < e' := by linarith
    have hs0 : 0 < s := by linarith
    have h := stirlingLead_add_sub_ge he0 (by positivity : (0 : ℝ) < s ^ 2 / 2)
    have hlog : Real.log (s ^ 2 / 2) = 2 * Real.log s - Real.log 2 := by
      rw [Real.log_div (by positivity) two_ne_zero, Real.log_pow]; norm_num
    have hl0 : 0 ≤ Real.log s := Real.log_nonneg hs
    have hl2 : Real.log 2 + Real.log e' ≤ 2 * e' := by
      rw [← Real.log_mul two_ne_zero he0.ne']
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * e')
      linarith
    unfold flatProfile
    rw [hlog] at h
    nlinarith

/-- An error `ε_i(q)` bounded by `K (q ln(N + E + 2) + ln(N + E + 2))` and, for `q ≤ N/2`, by
`K (2(N + E) + q)` is `o(N)` for `q = O(√N)` and `O(N)` for `q ≤ N/2`, when `N → ∞` and
`E/N → e > 0`. -/
private theorem sqrtNError_of_le {ι : Type*} {l : Filter ι} {N E : ι → ℝ} {ε : ι → ℝ → ℝ}
    {e K : ℝ} (he : 0 < e) (hK : 0 ≤ K) (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 e))
    (hsmall : ∀ᶠ i in l, ∀ t, 1 ≤ t →
      ε i t ≤ K * (t * Real.log (N i + E i + 2) + Real.log (N i + E i + 2)))
    (hbdd : ∀ᶠ i in l, ∀ t, 1 ≤ t → t ≤ N i / 2 → ε i t ≤ K * (2 * (N i + E i) + t)) :
    SqrtNError l N ε where
  small := by
    intro b hb η hη
    -- `(c + ln N)/√N → 0`
    set c := Real.log (e + 4) with hc
    have hlim : Tendsto (fun i => K * (b + 1) * ((c + Real.log (N i)) / √(N i))) l (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (c + Real.log x) / √x) atTop (𝓝 0) := by
        have h2 : Tendsto (fun x : ℝ => c / √x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
        have := h2.add tendsto_log_div_sqrt
        rw [add_zero] at this
        exact this.congr fun x => by ring
      have := (h1.comp hN).const_mul (K * (b + 1))
      rwa [mul_zero] at this
    filter_upwards [hlim.eventually (gt_mem_nhds hη), hN.eventually_ge_atTop 1,
      hE.eventually (Iio_mem_nhds (show e < e + 1 by linarith)),
      hE.eventually (Ioi_mem_nhds (show 0 < e from he)), hsmall]
      with i hlim' hN1 hEi hEi' hsm
    intro t ht1 htb
    have hN0 : 0 < N i := by linarith
    have hs1 : 1 ≤ √(N i) := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hN1
    have hEi : E i < (e + 1) * N i := by rwa [div_lt_iff₀ hN0] at hEi
    have hEi' : 0 < E i := by
      have := hEi'; rw [lt_div_iff₀ hN0] at this; linarith
    have hlog : Real.log (N i + E i + 2) ≤ c + Real.log (N i) := by
      rw [hc, ← Real.log_mul (by positivity) hN0.ne']
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hc0 : 0 ≤ Real.log (N i + E i + 2) := Real.log_nonneg (by linarith)
    have h1 : t * Real.log (N i + E i + 2) + Real.log (N i + E i + 2) ≤
        (b + 1) * √(N i) * (c + Real.log (N i)) := by
      have := mul_le_mul htb hlog hc0 (by positivity)
      nlinarith
    have h2 : K * (b + 1) * ((c + Real.log (N i)) / √(N i)) * N i =
        K * ((b + 1) * √(N i) * (c + Real.log (N i))) := by
      rw [show K * (b + 1) * ((c + Real.log (N i)) / √(N i)) * N i =
        K * (b + 1) * (c + Real.log (N i)) * (N i / √(N i)) by ring, Real.div_sqrt]
      ring
    calc ε i t ≤ K * (t * Real.log (N i + E i + 2) + Real.log (N i + E i + 2)) := hsm t ht1
      _ ≤ K * ((b + 1) * √(N i) * (c + Real.log (N i))) := mul_le_mul_of_nonneg_left h1 hK
      _ = K * (b + 1) * ((c + Real.log (N i)) / √(N i)) * N i := h2.symm
      _ ≤ η * N i := mul_le_mul_of_nonneg_right hlim'.le hN0.le
  bdd := by
    refine ⟨K * (2 * e + 5), ?_⟩
    filter_upwards [hN.eventually_ge_atTop 1,
      hE.eventually (Iio_mem_nhds (show e < e + 1 by linarith)), hbdd] with i hN1 hEi hbd
    intro t ht1 htN
    have hN0 : 0 < N i := by linarith
    have hEi : E i < (e + 1) * N i := by rwa [div_lt_iff₀ hN0] at hEi
    calc ε i t ≤ K * (2 * (N i + E i) + t) := hbd t ht1 htN
      _ ≤ K * ((2 * e + 5) * N i) := mul_le_mul_of_nonneg_left (by nlinarith) hK
      _ = _ := by ring

/-- `q ln((N + E)/q + 2) + ln(N + E) ≤ q ln(N + E + 2) + ln(N + E + 2)` for `q ≥ 1`. -/
private theorem sec5Err_le_log {N E q : ℝ} (hNE : 0 < N + E) (hq : 1 ≤ q) :
    sec5Err N E q ≤ q * Real.log (N + E + 2) + Real.log (N + E + 2) := by
  have hq0 : 0 < q := by linarith
  have h1 : Real.log ((N + E) / q + 2) ≤ Real.log (N + E + 2) :=
    Real.log_le_log (by positivity) (by have := div_le_self hNE.le hq; linarith)
  have h2 : Real.log (N + E) ≤ Real.log (N + E + 2) := Real.log_le_log hNE (by linarith)
  rw [sec5Err]
  nlinarith

/-- `q ln((N + E)/q + 2) + ln(N + E) ≤ 2(N + E) + q`, by `ln y ≤ y - 1`. -/
private theorem sec5Err_le_linear {N E q : ℝ} (hNE : 0 < N + E) (hq : 0 < q) :
    sec5Err N E q ≤ 2 * (N + E) + q := by
  have h1 : q * Real.log ((N + E) / q + 2) ≤ N + E + q := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < (N + E) / q + 2)
    have h3 : q * ((N + E) / q + 2 - 1) = N + E + q := by field_simp; ring
    nlinarith
  have h2 : Real.log (N + E) ≤ N + E := by
    have := Real.log_le_sub_one_of_pos hNE; linarith
  rw [sec5Err]
  linarith

/-- The setup of `sqrtN_tendsto` for a log-joint with the sharp expansion of Eq. (68): `C + F(q)`
up to `K (q ln((N + E)/q + 2) + ln(N + E))`. -/
private theorem sqrtNSetup_of_sharp {ι : Type*} {l : Filter ι} {N E C : ι → ℝ} {J : ι → ℝ → ℝ}
    {K : ℝ} (hN : Tendsto N l atTop) (hE0 : ∀ᶠ i in l, 0 ≤ E i)
    (hJ : ∀ᶠ i in l, ∀ t, 1 ≤ t → t ≤ N i / 2 →
      |J i t - C i - plantedLogJointApprox (N i) (E i) t| ≤ K * sec5Err (N i) (E i) t) :
    SqrtNSetup l N E C J (fun i t => K * sec5Err (N i) (E i) t) flatProfile := by
  filter_upwards [hN.eventually_gt_atTop 0, hE0, hJ] with i hN0 hE0 hJi
  intro t ht1 htN
  rw [← plantedLogJointApprox_scale hN0 hE0 (by linarith)]
  exact hJi t ht1 htN

/-- The limit profile of Eq. (68) has a unique maximizer on `(0, ∞)`, the solution `x(⟨k⟩)` of
Eq. (70) (`equation70` at `N = 1`, `E = ⟨k⟩/2`). -/
private theorem flatProfile_lt_of_ne {kbar x : ℝ} (hk : 2 < kbar) (hx : 0 < x)
    (hx70 : kbar - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / kbar)) {s : ℝ}
    (hs : 0 < s) (hsx : s ≠ x) : flatProfile (kbar / 2) s < flatProfile (kbar / 2) x := by
  obtain ⟨q, hq, hmax, huniq, x', hx', hqx, -, huniq70⟩ :=
    equation70 (N := 1) (E := kbar / 2) one_pos (by linarith)
  have hk' : 2 * (kbar / 2) / 1 = kbar := by ring
  rw [hk'] at huniq70
  have hxx : x = x' := huniq70 x hx hx70
  rw [Real.sqrt_one, mul_one] at hqx
  subst hqx
  rw [← hxx] at hmax huniq
  have he : (0 : ℝ) ≤ kbar / 2 := by linarith
  rw [flatProfile_eq he hs, flatProfile_eq he hx]
  have hle : plantedLogJointApprox 1 (kbar / 2) s ≤ plantedLogJointApprox 1 (kbar / 2) x :=
    hmax (Set.mem_Ioi.2 hs)
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    refine hsx (huniq s hs fun y hy => ?_)
    rw [h]
    exact hmax hy

/-- `x √N ≤ N/2` eventually. -/
private theorem eventually_mul_sqrt_le {ι : Type*} {l : Filter ι} {N : ι → ℝ}
    (hN : Tendsto N l atTop) (x : ℝ) : ∀ᶠ i in l, x * √(N i) ≤ N i / 2 := by
  filter_upwards [hN.eventually_ge_atTop (4 * x ^ 2), hN.eventually_gt_atTop 0] with i hi hi0
  have hs : 2 * |x| ≤ √(N i) := (Real.le_sqrt (by positivity) hi0.le).2 (by
    rw [mul_pow, sq_abs]; linarith)
  have hss : √(N i) * √(N i) = N i := Real.mul_self_sqrt hi0.le
  nlinarith [le_abs_self x, Real.sqrt_nonneg (N i)]
/-- The setup at the scale `√N` for a log-joint `J(N, E, q)` with a leading form `F` that scales
with a profile `Φ`, from two bounds of `|J - C(N, E) - F|`: `K (q ln(N + E) + ln(N + E))`, which is
`o(N)` for `q = O(√N)`, and the sharp `K (q ln((N + E)/q + 2) + ln(N + E))`, which is `O(N)` up to
`q = N/2`. -/
private theorem sqrtN_setup_of_bounds {ι : Type*} {l : Filter ι} {N E : ι → ℝ} {e : ℝ}
    (he : 0 < e) (hN : Tendsto N l atTop) (hE : Tendsto (fun i => E i / N i) l (𝓝 e))
    {J F : ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hscale : ∀ N E t : ℝ, 0 < N → 0 ≤ E → 0 < t →
      F N E t = (E - N) * Real.log √N + N * Φ (E / N) (t / √N))
    (hcoarse : ∃ K : ℝ, ∀ N E q : ℝ, 2 ≤ N → 0 ≤ E → 1 ≤ q → q ≤ N / 2 →
      |J N E q - plantedLogJointConst N E - F N E q| ≤
        K * (q * Real.log (N + E) + Real.log (N + E)))
    (hsharp : ∃ K : ℝ, 0 ≤ K ∧ ∀ N E q : ℝ, 2 ≤ N → 0 ≤ E → 1 ≤ q → q ≤ N / 2 →
      |J N E q - plantedLogJointConst N E - F N E q| ≤ K * sec5Err N E q) :
    ∃ ε : ι → ℝ → ℝ, SqrtNSetup l N E (fun i => plantedLogJointConst (N i) (E i))
      (fun i => J (N i) (E i)) ε Φ ∧ SqrtNError l N ε := by
  obtain ⟨K₀, hK₀⟩ := hcoarse
  obtain ⟨K, hK0, hK⟩ := hsharp
  have hE0 : ∀ᶠ i in l, 0 ≤ E i := by
    filter_upwards [hE.eventually (Ioi_mem_nhds he), hN.eventually_gt_atTop 0] with i hi hNi
    exact (div_pos_iff_of_pos_right hNi).1 hi |>.le
  refine ⟨fun i t => min (|K₀| * (t * Real.log (N i + E i) + Real.log (N i + E i)))
    (K * sec5Err (N i) (E i) t), ?_, ?_⟩
  · filter_upwards [hN.eventually_ge_atTop 2, hN.eventually_gt_atTop 0, hE0] with i hN2 hN0 hE0
    intro t ht1 htN
    rw [← hscale _ _ _ hN0 hE0 (by linarith)]
    have h1 := hK₀ (N i) (E i) t hN2 hE0 ht1 htN
    have hX : 0 ≤ t * Real.log (N i + E i) + Real.log (N i + E i) := by
      have : 0 ≤ Real.log (N i + E i) := Real.log_nonneg (by linarith)
      positivity
    refine le_min (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self K₀) hX))
      (hK (N i) (E i) t hN2 hE0 ht1 htN)
  · refine sqrtNError_of_le he (by positivity : 0 ≤ |K₀| + K) hN hE ?_ ?_
    · filter_upwards [hN.eventually_ge_atTop 2, hE0] with i hN2 hE0
      intro t ht1
      have hl1 : Real.log (N i + E i) ≤ Real.log (N i + E i + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hl0 : 0 ≤ Real.log (N i + E i) := Real.log_nonneg (by linarith)
      refine (min_le_left _ _).trans ?_
      have h1 : t * Real.log (N i + E i) + Real.log (N i + E i) ≤
          t * Real.log (N i + E i + 2) + Real.log (N i + E i + 2) := by nlinarith
      have hY : 0 ≤ t * Real.log (N i + E i + 2) + Real.log (N i + E i + 2) := by
        have : 0 ≤ Real.log (N i + E i + 2) := Real.log_nonneg (by linarith)
        positivity
      calc _ ≤ |K₀| * (t * Real.log (N i + E i + 2) + Real.log (N i + E i + 2)) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg K₀)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hY
    · filter_upwards [hN.eventually_ge_atTop 2, hE0] with i hN2 hE0
      intro t ht1 htN
      refine (min_le_right _ _).trans ?_
      have h1 := sec5Err_le_linear (by linarith : 0 < N i + E i) (by linarith : 0 < t)
      calc _ ≤ K * (2 * (N i + E i) + t) := mul_le_mul_of_nonneg_left h1 hK0
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg K₀]) (by linarith)

/-- The setup at the scale `√N` for the flat model: by Eq. (68) (`equation68`) for `q = O(√N)`,
where its error `O(q ln N)` is `o(N)`, and by its sharp form (`equation68_sharp`) up to `N/2`. -/
private theorem flat_sqrtN_setup {ι : Type*} {l : Filter ι} {N E : ι → ℝ} {e : ℝ} (he : 0 < e)
    (hN : Tendsto N l atTop) (hE : Tendsto (fun i => E i / N i) l (𝓝 e)) :
    ∃ ε : ι → ℝ → ℝ, SqrtNSetup l N E (fun i => plantedLogJointConst (N i) (E i))
      (fun i => plantedFlatLogJoint (N i) (E i)) ε flatProfile ∧ SqrtNError l N ε :=
  sqrtN_setup_of_bounds he hN hE (fun _ _ _ hN hE ht => plantedLogJointApprox_scale hN hE ht)
    equation68 equation68_sharp

/-- **Eq. (69)** (`peixoto2017:eq69`). `B_max = x(⟨k⟩) √N`: along any filter on which `N → ∞` and
`E/N → ⟨k⟩/2` with `⟨k⟩ > 2`, every maximizer `q*` of the log-joint of the flat model over
`q ∈ [1, N/2]` satisfies `q*/√N → x(⟨k⟩)`, the solution of Eq. (70).

Proof: at `q = s √N`, the log-joint less `C(N, E) + (E - N) ln √N`, divided by `N`, is the
right-hand side of Eq. (68) at `N = 1`, `E/N` in place of `E`, evaluated at `s`, up to the error of
Eq. (68) divided by `N`. It converges uniformly on the compact sets of `s > 0` to the right-hand
side at `N = 1`, `E = ⟨k⟩/2`, whose unique maximizer is `x(⟨k⟩)` (`equation70`). The error of
Eq. (68) (`equation68`) is `o(N)` for `q = O(√N)`; for `q ≫ √N` its sharp form, `O(N)`, stays below
the drop `(E + N) ln(q/(x √N))` of the right-hand side. -/
theorem equation69 {ι : Type*} {l : Filter ι} {kbar x : ℝ} (hk : 2 < kbar) (hx : 0 < x)
    (hx70 : kbar - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / kbar))
    {N E q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedFlatLogJoint (N i) (E i)) (Set.Icc 1 (N i / 2)) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 x) := by
  obtain ⟨ε, hJ, hε⟩ := flat_sqrtN_setup (by linarith : 0 < kbar / 2) hN hE
  exact sqrtN_tendsto (U := fun i => N i / 2) (by linarith) hx
    (flatProfile_sqrtNProfile (by linarith))
    (fun s hs hsx => flatProfile_lt_of_ne hk hx hx70 hs hsx)
    hN hE hJ hε (Eventually.of_forall fun i => le_rfl) (eventually_mul_sqrt_le hN x) hq

/-- `S'(y) = ln y` for `y > 0`. -/
private theorem hasDerivAt_stirlingLead {y : ℝ} (hy : 0 < y) :
    HasDerivAt stirlingLead (Real.log y) y := by
  have h : HasDerivAt (fun x => x * Real.log x - x) (Real.log y + 1 - 1) y :=
    (Real.hasDerivAt_mul_log hy.ne').sub (hasDerivAt_id' y)
  rw [add_sub_cancel_right] at h
  exact h

/-- `φ(u) = u ln(1 + c/u)` is strictly increasing on `(0, ∞)` for `c > 0`: its derivative
`ln(1 + c/u) - c/(u + c)` is positive, by `ln x < x - 1` at `x = u/(u + c)`. -/
private theorem strictMonoOn_mul_log_one_add_div' {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun u : ℝ => u * Real.log (1 + c / u)) (Set.Ioi 0) := by
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt (fun u : ℝ => u * Real.log (1 + c / u))
      (Real.log (1 + c / u) - c / (u + c)) u := by
    intro u hu
    have h1 : 0 < 1 + c / u := by positivity
    have h := (hasDerivAt_id u).mul
      (((hasDerivAt_inv hu.ne').const_mul c).const_add 1 |>.log h1.ne')
    convert h using 1
    · funext v
      simp [div_eq_mul_inv]
    · simp only [id, one_mul]
      field_simp
      ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Ioi] at hu
  have hu : (0 : ℝ) < u := hu
  rw [(hd u hu).deriv]
  have hx0 : 0 < u / (u + c) := by positivity
  have hx1 : u / (u + c) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq (by positivity)]
    linarith
  have hlog := Real.log_lt_sub_one_of_pos hx0 hx1
  have e : 1 + c / u = (u / (u + c))⁻¹ := by
    field_simp
  rw [e, Real.log_inv]
  have : 1 - u / (u + c) = c / (u + c) := by
    field_simp
    ring
  linarith

/-- The derivative of the flat profile: `Φ_e'(s) = ((e - 1) - s² ln(1 + 2e/s²))/s`. -/
private theorem flatProfile_hasDerivAt {e s : ℝ} (he : 0 < e) (hs : 0 < s) :
    HasDerivAt (flatProfile e) (((e - 1) - s ^ 2 * Real.log (1 + 2 * e / s ^ 2)) / s) s := by
  have hin1 : HasDerivAt (fun s : ℝ => e + s ^ 2 / 2) s s := by
    have := ((hasDerivAt_pow 2 s).div_const 2).const_add e
    convert this using 1; ring
  have hin2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
    have := (hasDerivAt_pow 2 s).div_const 2
    convert this using 1; ring
  have h := ((Real.hasDerivAt_log hs.ne').const_mul (e - 1)).sub
    ((((hasDerivAt_stirlingLead (by positivity : 0 < e + s ^ 2 / 2)).comp s hin1).sub_const
      (stirlingLead e)).sub ((hasDerivAt_stirlingLead (by positivity : 0 < s ^ 2 / 2)).comp s hin2))
  convert h using 1
  · funext t
    simp only [flatProfile, Pi.sub_apply, Function.comp]
  have e1 : Real.log (e + s ^ 2 / 2) - Real.log (s ^ 2 / 2) = Real.log (1 + 2 * e / s ^ 2) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [show (e - 1) * s⁻¹ - (Real.log (e + s ^ 2 / 2) * s - Real.log (s ^ 2 / 2) * s) =
    (e - 1) / s - s * (Real.log (e + s ^ 2 / 2) - Real.log (s ^ 2 / 2)) by ring, e1]
  field_simp

/-- The flat profile at `e = ⟨k⟩/2` increases strictly on `(0, x]`, `x` the solution of Eq. (70):
the numerator `(e - 1) - s² ln(1 + 2e/s²)` of its derivative decreases strictly and vanishes at
`x`. -/
private theorem flatProfile_strictMonoOn {kbar x : ℝ} (hk : 2 < kbar) (hx : 0 < x)
    (hx70 : kbar - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / kbar)) :
    StrictMonoOn (flatProfile (kbar / 2)) (Set.Ioc 0 x) := by
  have he : 0 < kbar / 2 := by linarith
  set G : ℝ → ℝ := fun s => (kbar / 2 - 1) - s ^ 2 * Real.log (1 + 2 * (kbar / 2) / s ^ 2)
    with hG
  have hanti : StrictAntiOn G (Set.Ioi 0) := by
    intro a ha b hb hab
    have ha : (0 : ℝ) < a := ha
    have hb : (0 : ℝ) < b := hb
    have := strictMonoOn_mul_log_one_add_div' (by positivity : 0 < 2 * (kbar / 2))
      (show 0 < a ^ 2 by positivity) (show 0 < b ^ 2 by positivity)
      (pow_lt_pow_left₀ hab ha.le two_ne_zero)
    simp only [hG]
    linarith
  -- `G(x) = 0` by Eq. (70)
  have hGx : G x = 0 := by
    have hy : 1 < 1 + x ^ 2 / kbar := by
      have : 0 < x ^ 2 / kbar := by positivity
      linarith
    rw [(scaledBinEntropy_hasDerivAt hy).deriv] at hx70
    have e1 : (1 + x ^ 2 / kbar) / (1 + x ^ 2 / kbar - 1) = 1 + 2 * (kbar / 2) / x ^ 2 := by
      field_simp
      ring
    rw [e1] at hx70
    simp only [hG]
    linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 x)
    (fun s hs => (flatProfile_hasDerivAt he hs.1).continuousAt.continuousWithinAt)
    fun s hs => ?_
  rw [interior_Ioc] at hs
  rw [(flatProfile_hasDerivAt he hs.1).deriv]
  have : 0 < G s := hGx ▸ hanti hs.1 hx hs.2
  exact div_pos this hs.1

/-- The maximizers over `[1, U]`, `U ≥ x' √N` with `x' > x(⟨k⟩)`, are maximizers over `[1, N/2]`
for `N` large: by Eq. (69), a maximizer over `[1, N/2]` lies in `[1, U]` eventually. Hence they
satisfy `q*/√N → x(⟨k⟩)` (`equation69`). -/
private theorem flat_tendsto_of_lt {ι : Type*} {l : Filter ι} {kbar x x' : ℝ} (hk : 2 < kbar)
    (hx : 0 < x) (hx70 : kbar - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / kbar))
    (hxx' : x < x') {N E U q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2))) (hU : ∀ᶠ i in l, U i ≤ N i / 2)
    (hxU : ∀ᶠ i in l, x' * √(N i) ≤ U i)
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (U i) ∧
      IsMaxOn (plantedFlatLogJoint (N i) (E i)) (Set.Icc 1 (U i)) (q i)) :
    Tendsto (fun i => q i / √(N i)) l (𝓝 x) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hE0 : ∀ᶠ i in l, 0 ≤ E i := by
    filter_upwards [hE.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < kbar / 2)),
      hN.eventually_gt_atTop 0] with i hi hNi
    exact ((div_pos_iff_of_pos_right hNi).1 hi).le
  have hex : ∀ᶠ i in l, ∃ t, t ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedFlatLogJoint (N i) (E i)) (Set.Icc 1 (N i / 2)) t := by
    filter_upwards [hN.eventually_ge_atTop 2, hE0] with i hN2 hE0
    obtain ⟨t, ht, hmax⟩ := plantedFlatLogJoint_exists_isMaxOn (N := N i) hE0 (by linarith) le_rfl
    exact ⟨t, ht, hmax⟩
  obtain ⟨qh, hqh⟩ := hex.choice
  have h69 := equation69 hk hx hx70 hN hE hqh
  have hqhU : ∀ᶠ i in l, qh i ≤ U i := by
    filter_upwards [h69.eventually (Iio_mem_nhds hxx'), hxU, hN.eventually_gt_atTop 0]
      with i h1 h2 h3
    have hs := Real.sqrt_pos.2 h3
    rw [div_lt_iff₀ hs] at h1
    linarith
  refine equation69 hk hx hx70 hN hE ?_
  filter_upwards [hq, hqh, hqhU, hU] with i hqi hqhi hqhU hU
  obtain ⟨hqi, hqmax⟩ := hqi
  obtain ⟨hqhi, hqhmax⟩ := hqhi
  refine ⟨⟨hqi.1, hqi.2.trans hU⟩, isMaxOn_iff.2 fun t ht => ?_⟩
  exact (isMaxOn_iff.1 hqhmax t ht).trans (isMaxOn_iff.1 hqmax _ ⟨hqhi.1, hqhU⟩)

/-- The maximizers over `[1, U]` with `U/√N → β ≤ x(⟨k⟩)` satisfy `q*/√N → β`: the limit profile
increases on `(0, x]` (`flatProfile_strictMonoOn`), so that the right end `U` of the range is
better than every `q` with `q/√N ≤ β - r`. -/
private theorem flat_tendsto_of_ge {ι : Type*} {l : Filter ι} {kbar β x : ℝ} (hk : 2 < kbar)
    (hx : 0 < x) (hx70 : kbar - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / kbar))
    (hβ : 0 < β) (hβx : β ≤ x) {N E U q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2))) (hU : ∀ᶠ i in l, U i ≤ N i / 2)
    (hUβ : Tendsto (fun i => U i / √(N i)) l (𝓝 β))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (U i) ∧
      IsMaxOn (plantedFlatLogJoint (N i) (E i)) (Set.Icc 1 (U i)) (q i)) :
    Tendsto (fun i => q i / √(N i)) l (𝓝 β) := by
  have he : 0 < kbar / 2 := by linarith
  obtain ⟨ε, hJ, hε⟩ := flat_sqrtN_setup he hN hE
  have hΦ := flatProfile_sqrtNProfile he
  have hmono := flatProfile_strictMonoOn hk hx hx70
  set Φ := flatProfile (kbar / 2) with hΦdef
  set m := Φ β with hm
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨a₀, ha₀, -, hleft⟩ := sqrtN_left (by linarith) hΦ hN hE hJ hε (m - 1)
  set a := min a₀ (β / 2) with ha
  have ha0 : 0 < a := lt_min ha₀ (by linarith)
  have haβ : a < β := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hcont : ContinuousOn Φ (Set.Ioi 0) :=
    (hΦ.cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
      ⟨Set.mem_Ioi.2 he, hs⟩ : ContinuousOn (fun s => Function.uncurry flatProfile
        (kbar / 2, s)) (Set.Ioi 0))
  -- the compact set `[a, β - r]`, where `Φ < m`
  obtain ⟨δ, hδ, hδ1, hδK⟩ := exists_le_sub_of_lt (isCompact_Icc (a := a) (b := β - r))
    (hcont.mono fun s hs => lt_of_lt_of_le ha0 hs.1) fun s hs =>
      hmono ⟨lt_of_lt_of_le ha0 hs.1, by linarith [hs.2]⟩ ⟨hβ, hβx⟩ (by linarith [hs.2])
  -- `Φ(U/√N) → m`
  have hΦU : Tendsto (fun i => Φ (U i / √(N i))) l (𝓝 m) :=
    ((hcont.continuousAt (Ioi_mem_nhds hβ)).tendsto).comp hUβ
  filter_upwards [hleft, sqrtN_mid he hΦ hN hE hJ hε ha0 (by positivity : 0 < δ / 4)
      (b := β + 1), hΦU.eventually (Metric.ball_mem_nhds m (by positivity : 0 < δ / 4)),
      hUβ.eventually (Metric.ball_mem_nhds β (lt_min hr one_pos)),
      hUβ.eventually (Ioi_mem_nhds haβ), hN.eventually_gt_atTop 0, hU, hq]
    with i hli hmi hΦi hUi hUa hNi hUN hqi
  obtain ⟨⟨hq1, hqU⟩, hqmax⟩ := hqi
  have hs : 0 < √(N i) := Real.sqrt_pos.2 hNi
  rw [Real.dist_eq] at hΦi hUi
  have hUi' := abs_lt.1 hUi
  have hUa' : a < U i / √(N i) := hUa
  -- the comparison point `U`
  have hU1 : 1 ≤ U i := hq1.trans hqU
  have hyV : m - δ / 2 ≤ sqrtNScaled (fun t => plantedFlatLogJoint (N i) (E i) t)
      (plantedLogJointConst (N i) (E i)) (N i) (E i) (U i) := by
    have := hmi (U i) hU1 hUN (by rw [← le_div_iff₀ hs]; exact hUa'.le)
      (by rw [← div_le_iff₀ hs]; linarith [min_le_right r 1])
    linarith [(abs_le.1 this).1, (abs_lt.1 hΦi).1]
  have hqV := sqrtNScaled_le_of_le (C := plantedLogJointConst (N i) (E i)) (E := E i) hNi
    (hqmax ⟨hU1, le_rfl⟩)
  rw [Real.dist_eq]
  by_contra hfar
  have hfar : r ≤ |q i / √(N i) - β| := not_lt.1 hfar
  have hqs : q i / √(N i) ≤ U i / √(N i) := div_le_div_of_nonneg_right hqU hs.le
  have hqβ : q i / √(N i) ≤ β - r := by
    rcases le_abs'.1 hfar with h | h
    · linarith
    · linarith [min_le_left r 1]
  have hqN : q i ≤ N i / 2 := hqU.trans hUN
  rcases le_or_gt (q i) (a * √(N i)) with h1 | h1
  · have := hli (q i) hq1 hqN (h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le))
    linarith
  have hsK : q i / √(N i) ∈ Set.Icc a (β - r) := ⟨by rw [le_div_iff₀ hs]; exact h1.le, hqβ⟩
  have h3 := hδK _ hsK
  have h4 := hmi (q i) hq1 hqN h1.le (by
    rw [← div_le_iff₀ hs]; linarith [min_le_left r 1])
  linarith [(abs_le.1 h4).2]

/-- **Eqs. (69)-(70)** (`peixoto2017:sec5:sqrtN`). Along any filter on which `N → ∞`,
`E/N → ⟨k⟩/2` with `⟨k⟩ > 2`, and the planted number of groups satisfies `B/√N → β ∈ (0, ∞)`,
every maximizer `q*` of the log-joint of the flat model over `q ∈ [1, min(B, N/2)]` satisfies
`q*/√N → min(β, x(⟨k⟩))`, where `x(⟨k⟩)` is the solution of Eq. (70) (unique, `equation70` at
`N = 1`, `E = ⟨k⟩/2`): the precise reading of `B* = min(B, B_max)` with `B_max = x(⟨k⟩) √N`.

The paper maximizes the right-hand side of Eq. (68); the statement is about the maximizers of the
exact log-joint, whose difference from it is `O(q ln N)` (`equation68`). The bound `q ≤ N/2`
keeps two nodes per group. Numbers (`B = ∞`): at `⟨k⟩ = 10`, `q*/√N = 1.5897, 1.5737, 1.5721,
1.5720, 1.5719` at `N = 10⁴, 10⁶, 10⁸, 10¹⁰, 10¹²`, against `x(10) = 1.57194`; at `⟨k⟩ = 20`,
`2.5364, 2.5118, 2.5094, 2.5092` against `x(20) = 2.50914`; at `⟨k⟩ = 3`, `0.4170, 0.4142,
0.4140, 0.4139` against `x(3) = 0.41392`. The derivative of the log-joint in `q` changes sign once
on `[1, N/2]` at these values, so that the maximizer over `[1, B]` is `min(B, q*)`.

Proof: for `β > x(⟨k⟩)` the maximizers over `[1, N/2]` lie near `x(⟨k⟩) √N < B` (`equation69`),
so that the maximizers over `[1, min(B, N/2)]` are maximizers over `[1, N/2]` for `N` large; for
`β ≤ x(⟨k⟩)` the limit profile of `equation69` increases on `(0, x(⟨k⟩)]`, and the maximizers are
near the right end `B` of the range. -/
theorem sec5_sqrtN {ι : Type*} {l : Filter ι} {kbar β x : ℝ} (hk : 2 < kbar) (hβ : 0 < β)
    (hx : 0 < x) (hx70 : kbar - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / kbar))
    {N E B q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hB : Tendsto (fun i => B i / Real.sqrt (N i)) l (𝓝 β))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (min (B i) (N i / 2)) ∧
      IsMaxOn (plantedFlatLogJoint (N i) (E i)) (Set.Icc 1 (min (B i) (N i / 2))) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 (min β x)) := by
  rcases lt_or_ge x β with hxβ | hβx
  · -- `x < β`: the maximizers are those over `[1, N/2]` (`equation69`)
    rw [min_eq_right hxβ.le]
    refine flat_tendsto_of_lt hk hx hx70 (x' := (x + β) / 2) (by linarith) hN hE
      (U := fun i => min (B i) (N i / 2)) (Eventually.of_forall fun i => min_le_right _ _) ?_ hq
    filter_upwards [hB.eventually (Ioi_mem_nhds (by linarith : (x + β) / 2 < β)),
      eventually_mul_sqrt_le hN ((x + β) / 2), hN.eventually_gt_atTop 0] with i h1 h2 h3
    refine le_min ?_ h2
    have hs := Real.sqrt_pos.2 h3
    have : (x + β) / 2 < B i / √(N i) := h1
    rw [lt_div_iff₀ hs] at this
    exact this.le
  · -- `β ≤ x`: the right end `B` of the range
    rw [min_eq_left hβx]
    refine flat_tendsto_of_ge hk hx hx70 hβ hβx hN hE (U := fun i => min (B i) (N i / 2))
      (Eventually.of_forall fun i => min_le_right _ _) ?_ hq
    have h2 : Tendsto (fun i => N i / 2 / √(N i)) l atTop := by
      refine ((Real.tendsto_sqrt_atTop.comp hN).atTop_div_const two_pos).congr' ?_
      filter_upwards [hN.eventually_gt_atTop 0] with i hi
      simp only [Function.comp]
      rw [div_right_comm, Real.div_sqrt]
    refine hB.congr' ?_
    filter_upwards [h2.eventually_gt_atTop (β + 1),
      hB.eventually (Iio_mem_nhds (by linarith : β < β + 1)), hN.eventually_gt_atTop 0]
      with i h1 h1' h3
    have hs := Real.sqrt_pos.2 h3
    have : B i ≤ N i / 2 := ((div_lt_div_iff_of_pos_right hs).1 (lt_trans h1' h1)).le
    simp only [min_eq_left this]

/-- **Eqs. (69)-(70)** (`peixoto2017:sec5:sqrtN`), many planted groups. As `sec5_sqrtN`, with
`B/√N → ∞`: every maximizer `q*` of the log-joint of the flat model over `q ∈ [1, min(B, N/2)]`
satisfies `q*/√N → x(⟨k⟩)`, the solution of Eq. (70). Proof: as for `β > x(⟨k⟩)` in
`sec5_sqrtN`. -/
theorem sec5_sqrtN_atTop {ι : Type*} {l : Filter ι} {kbar x : ℝ} (hk : 2 < kbar) (hx : 0 < x)
    (hx70 : kbar - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / kbar))
    {N E B q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hB : Tendsto (fun i => B i / Real.sqrt (N i)) l atTop)
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (min (B i) (N i / 2)) ∧
      IsMaxOn (plantedFlatLogJoint (N i) (E i)) (Set.Icc 1 (min (B i) (N i / 2))) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 x) := by
  refine flat_tendsto_of_lt hk hx hx70 (x' := x + 1) (by linarith) hN hE
    (U := fun i => min (B i) (N i / 2)) (Eventually.of_forall fun i => min_le_right _ _) ?_ hq
  filter_upwards [hB.eventually_ge_atTop (x + 1), eventually_mul_sqrt_le hN (x + 1),
    hN.eventually_gt_atTop 0] with i h1 h2 h3
  refine le_min ?_ h2
  have hs := Real.sqrt_pos.2 h3
  rwa [le_div_iff₀ hs] at h1

/-- **Eqs. (69)-(70)** (`peixoto2017:sec5:sqrtN`), few planted groups. As `sec5_sqrtN`, with
`B/√N → 0`: every maximizer `q*` of the log-joint of the flat model over `q ∈ [1, min(B, N/2)]`
satisfies `q*/B → 1`, the case `B* = min(B, B_max) = B` of the paper: the planted number of groups
is resolved.

On `[1, B]` the right-hand side `F` of Eq. (68) increases: `q F'(q) = E - N - q² ln(1 + 2E/q²)`,
and `∫_0^B t ln(1 + 2E/t²) dt ≤ (B²/2)(ln(1 + 2E/B²) + 1) = o(N)` for `B = o(√N)`, so that
`F(B) - F(q) ≥ (E - N) ln(B/q) - o(N)`, of order `N` once `q ≤ (1 - δ)B`, against the error
`O(B ln N) = o(N)` of Eq. (68). The paper's assumption `B ≫ 1` is not needed. Numbers: at
`⟨k⟩ = 3, 10, 20`, `N = 10⁴, 10⁶, …, 10¹²` and `B = 2, 5, N^{0.4}, √N/ln N`, the maximizer is `B`;
at `⟨k⟩ = 3` and `B = √N/(ln N)^{1/4}`, which exceeds `x(3) √N` until `N ≈ 6 ⋅ 10¹⁴`,
`q*/B = 0.73, 0.80, 0.86, 0.91, 0.95` at `N = 10⁴, 10⁶, …, 10¹²`. -/
theorem sec5_sqrtN_small {ι : Type*} {l : Filter ι} {kbar : ℝ} (hk : 2 < kbar)
    {N E B q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hB : Tendsto (fun i => B i / Real.sqrt (N i)) l (𝓝 0))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (min (B i) (N i / 2)) ∧
      IsMaxOn (plantedFlatLogJoint (N i) (E i)) (Set.Icc 1 (min (B i) (N i / 2))) (q i)) :
    Tendsto (fun i => q i / B i) l (𝓝 1) := by
  set e := kbar / 2 with he_def
  have he1 : 1 < e := by linarith
  obtain ⟨K₀, hK₀⟩ := equation68
  set c := (e - 1) / 2 with hc
  have hc0 : 0 < c := by linarith
  set c' := Real.log (e + 4) with hc'
  -- `v = B²/N → 0` and the bound `R → 0`
  set v : ι → ℝ := fun i => (B i / √(N i)) ^ 2 with hv
  have hv0 : Tendsto v l (𝓝 0) := by simpa using hB.pow 2
  set R : ι → ℝ := fun i => v i / 2 * (Real.log (v i + 2 * (E i / N i)) + 1) -
    v i * Real.log (v i) / 2 + 2 * |K₀| * ((c' + Real.log (N i)) / √(N i)) with hR
  have hR0 : Tendsto R l (𝓝 0) := by
    have t1 : Tendsto (fun i => v i / 2 * (Real.log (v i + 2 * (E i / N i)) + 1)) l (𝓝 0) := by
      have h := ((hv0.add (hE.const_mul 2)).log (by rw [zero_add]; positivity)).add_const 1
      simpa using (hv0.div_const 2).mul h
    have t2 : Tendsto (fun i => v i * Real.log (v i) / 2) l (𝓝 0) := by
      have := ((Real.continuous_mul_log.tendsto 0).comp hv0).div_const 2
      simpa using this
    have t3 : Tendsto (fun i => 2 * |K₀| * ((c' + Real.log (N i)) / √(N i))) l (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (c' + Real.log x) / √x) atTop (𝓝 0) := by
        have h2 : Tendsto (fun x : ℝ => c' / √x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
        have := h2.add tendsto_log_div_sqrt
        rw [add_zero] at this
        exact this.congr fun x => by ring
      simpa using (h1.comp hN).const_mul (2 * |K₀|)
    simpa using (t1.sub t2).add t3
  -- `c ln(B/q) ≤ R`
  have key : ∀ᶠ i in l, 0 ≤ Real.log (B i / q i) ∧ c * Real.log (B i / q i) ≤ R i := by
    filter_upwards [hq, hN.eventually_ge_atTop 4,
      hE.eventually (Ioo_mem_nhds (by linarith : (1 + e) / 2 < e) (by linarith : e < e + 1)),
      hB.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hqi hN4 hEN hBN
    have hN0 : 0 < N i := by linarith
    have hs : 0 < √(N i) := Real.sqrt_pos.2 hN0
    have hs2 : 2 ≤ √(N i) := (Real.le_sqrt (by norm_num) hN0.le).2 (by linarith)
    have hss : √(N i) ^ 2 = N i := Real.sq_sqrt hN0.le
    obtain ⟨hEN1, hEN2⟩ := hEN
    rw [lt_div_iff₀ hN0] at hEN1
    rw [div_lt_iff₀ hN0] at hEN2
    have hE0 : 0 < E i := by nlinarith
    have hBN' : B i < √(N i) / 2 := by
      have : B i / √(N i) < 1 / 2 := hBN
      rw [div_lt_iff₀ hs] at this; linarith
    have hBN2 : B i ≤ N i / 2 := by nlinarith
    obtain ⟨⟨hq1, hqU⟩, hqmax⟩ := hqi
    rw [min_eq_left hBN2] at hqU hqmax
    have hB1 : 1 ≤ B i := hq1.trans hqU
    have hq0 : 0 < q i := by linarith
    have hB0 : 0 < B i := by linarith
    have hmax : plantedFlatLogJoint (N i) (E i) (B i) ≤ plantedFlatLogJoint (N i) (E i) (q i) :=
      hqmax ⟨hB1, le_rfl⟩
    have hGB := hK₀ (N i) (E i) (B i) (by linarith) hE0.le hB1 hBN2
    have hGq := hK₀ (N i) (E i) (q i) (by linarith) hE0.le hq1 (hqU.trans hBN2)
    rw [plantedLogJointApprox_eq_stirlingLead hE0.le hB0.ne'] at hGB
    rw [plantedLogJointApprox_eq_stirlingLead hE0.le hq0.ne'] at hGq
    -- `W(q) ≥ 0` and `W(B) ≤ (B²/2)(ln(E + B²/2) - ln(B²/2) + 1)`
    have hWq := stirlingLead_add_le hE0.le (by positivity : (0 : ℝ) ≤ q i ^ 2 / 2)
    obtain ⟨-, hWB⟩ := stirlingLead_sub_bounds hE0.le
      (le_add_of_nonneg_right (by positivity) : E i ≤ E i + B i ^ 2 / 2)
    rw [show E i + B i ^ 2 / 2 - E i = B i ^ 2 / 2 by ring] at hWB
    have hSB : stirlingLead (B i ^ 2 / 2) =
        B i ^ 2 / 2 * Real.log (B i ^ 2 / 2) - B i ^ 2 / 2 := rfl
    -- the logarithms
    have hL0 : 0 ≤ Real.log (B i / q i) :=
      Real.log_nonneg (by rw [le_div_iff₀ hq0]; linarith)
    have hLq : Real.log (B i / q i) = Real.log (B i) - Real.log (q i) :=
      Real.log_div hB0.ne' hq0.ne'
    have hvB : v i = B i ^ 2 / N i := by
      simp only [hv]; rw [div_pow, hss]
    have hv0' : 0 < v i := by rw [hvB]; positivity
    have hlogv : Real.log (E i + B i ^ 2 / 2) - Real.log (B i ^ 2 / 2) =
        Real.log (v i + 2 * (E i / N i)) - Real.log (v i) := by
      rw [← Real.log_div (by positivity) (by positivity),
        ← Real.log_div (by positivity) hv0'.ne', hvB]
      congr 1
      field_simp
      ring
    have hlogNE : Real.log (N i + E i) ≤ c' + Real.log (N i) := by
      rw [hc', ← Real.log_mul (by positivity) hN0.ne']
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hlogNE0 : 0 ≤ Real.log (N i + E i) := Real.log_nonneg (by linarith)
    -- the main inequality, times `N`
    have hmain : (E i - N i) * Real.log (B i / q i) ≤
        B i ^ 2 / 2 * (Real.log (E i + B i ^ 2 / 2) - Real.log (B i ^ 2 / 2) + 1) +
          2 * |K₀| * ((B i + 1) * Real.log (N i + E i)) := by
      have a1 := (abs_le.1 hGB).1
      have a2 := (abs_le.1 hGq).2
      have hK1 : K₀ * (B i * Real.log (N i + E i) + Real.log (N i + E i)) ≤
          |K₀| * ((B i + 1) * Real.log (N i + E i)) := by
        rw [show B i * Real.log (N i + E i) + Real.log (N i + E i) =
          (B i + 1) * Real.log (N i + E i) by ring]
        exact mul_le_mul_of_nonneg_right (le_abs_self K₀) (by positivity)
      have hK2 : K₀ * (q i * Real.log (N i + E i) + Real.log (N i + E i)) ≤
          |K₀| * ((B i + 1) * Real.log (N i + E i)) := by
        calc _ ≤ |K₀| * (q i * Real.log (N i + E i) + Real.log (N i + E i)) :=
              mul_le_mul_of_nonneg_right (le_abs_self K₀) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg K₀)
      rw [hLq]
      linarith
    -- divide by `N`
    have hW : B i ^ 2 / 2 * (Real.log (E i + B i ^ 2 / 2) - Real.log (B i ^ 2 / 2) + 1) / N i =
        v i / 2 * (Real.log (v i + 2 * (E i / N i)) + 1) - v i * Real.log (v i) / 2 := by
      rw [hlogv, hvB]; field_simp; ring
    have hG : 2 * |K₀| * ((B i + 1) * Real.log (N i + E i)) / N i ≤
        2 * |K₀| * ((c' + Real.log (N i)) / √(N i)) := by
      have h1 : (B i + 1) * Real.log (N i + E i) ≤ √(N i) * (c' + Real.log (N i)) :=
        mul_le_mul (by linarith) hlogNE hlogNE0 hs.le
      have h2 : √(N i) * (c' + Real.log (N i)) / N i = (c' + Real.log (N i)) / √(N i) := by
        rw [div_eq_div_iff hN0.ne' hs.ne']
        linear_combination (c' + Real.log (N i)) * Real.mul_self_sqrt hN0.le
      rw [mul_div_assoc, ← h2]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hN0.le) (by positivity)
    refine ⟨hL0, ?_⟩
    have h3 : c * Real.log (B i / q i) * N i ≤ (E i - N i) * Real.log (B i / q i) := by
      have hcN : c * N i ≤ E i - N i := by simp only [hc]; linarith
      calc c * Real.log (B i / q i) * N i = (c * N i) * Real.log (B i / q i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcN hL0
    have h4 : c * Real.log (B i / q i) ≤
        (B i ^ 2 / 2 * (Real.log (E i + B i ^ 2 / 2) - Real.log (B i ^ 2 / 2) + 1) +
          2 * |K₀| * ((B i + 1) * Real.log (N i + E i))) / N i := by
      rw [le_div_iff₀ hN0]; linarith
    have hRi : R i = v i / 2 * (Real.log (v i + 2 * (E i / N i)) + 1) -
        v i * Real.log (v i) / 2 + 2 * |K₀| * ((c' + Real.log (N i)) / √(N i)) := rfl
    rw [hRi]
    rw [add_div, hW] at h4
    linarith
  have hL : Tendsto (fun i => Real.log (B i / q i)) l (𝓝 0) := by
    have hRc : Tendsto (fun i => R i / c) l (𝓝 0) := by
      have := hR0.div_const c
      rwa [zero_div] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRc
      (key.mono fun i hi => hi.1) (key.mono fun i hi => ?_)
    rw [le_div_iff₀ hc0, mul_comm]
    exact hi.2
  have hexp : Tendsto (fun i => Real.exp (-Real.log (B i / q i))) l (𝓝 1) := by
    have h1 : Tendsto (fun i => -Real.log (B i / q i)) l (𝓝 0) := by simpa using hL.neg
    have := (Real.continuous_exp.tendsto 0).comp h1
    rwa [Real.exp_zero] at this
  refine hexp.congr' ?_
  filter_upwards [hq] with i hqi
  have hq0 : 0 < q i := by linarith [hqi.1.1]
  have hB0 : 0 < B i := by linarith [hqi.1.1, hqi.1.2.trans (min_le_left _ _)]
  rw [Real.exp_neg, Real.exp_log (div_pos hB0 hq0), inv_div]

/-! ## Sec. V, the canonical variants: `B_max ∝ √N` -/

/-- The leading form of the log-joint of option 1 (Eq. (51)) at the planted partition merged into
`q` groups, up to the terms that do not depend on `q`:
`F₁(q) = (E - N) ln q - E ln(1 + q²/E) - (q²/2) ln(1 + 2E/q²)`. It differs from the right-hand side
of Eq. (68), `(E - N) ln q - E ln(1 + q²/(2E)) - (q²/2) ln(1 + 2E/q²)`, in the term of the
diagonal edge counts: the prior of option 1 gives each `e_rr/2 = E/q` a geometric law of mean
`p n²/2 = E/q²`. -/
noncomputable def canonical1LogJointApprox (N E q : ℝ) : ℝ :=
  (E - N) * Real.log q - E * Real.log (1 + q ^ 2 / E) - q ^ 2 / 2 * Real.log (1 + 2 * E / q ^ 2)

/-- The log-joint of option 1, factor by factor: with `m = E/q`, `n = N/q`, the remainder
`J₁ - C(N, E) - F₁(q)` is the partition prior's `L₄ + N ln q`, the Stirling errors of `q ln m!`,
`q ln(n - 1)!` and `q ln(2m + n - 1)!` with the shifts `S(n - 1) - S(n)`, `S(2m + n - 1) - S(2m + n)`,
and `(q/2) ln(1 + 2E/q²) - q ln(1 + E/q²)`, from the pairs of distinct groups and the diagonal. -/
private theorem plantedCanonical1LogJoint_sub_eq {N E q : ℝ} (hN : 0 < N) (hE : 0 ≤ E)
    (hq : 0 < q) :
    plantedCanonical1LogJoint N E q - plantedLogJointConst N E - canonical1LogJointApprox N E q =
      (plantedLogPartitionPrior N q + N * Real.log q) +
      q * (realLogFactorial (E / q) - stirlingLead (E / q)) +
      q * ((realLogFactorial (N / q - 1) - stirlingLead (N / q - 1)) +
        (stirlingLead (N / q - 1) - stirlingLead (N / q))) -
      q * ((realLogFactorial (2 * E / q + N / q - 1) - stirlingLead (2 * E / q + N / q - 1)) +
        (stirlingLead (2 * E / q + N / q - 1) - stirlingLead (2 * E / q + N / q))) +
      (q / 2 * Real.log (1 + 2 * E / q ^ 2) - q * Real.log (1 + E / q ^ 2)) := by
  have ha1 : 2 * E / N ^ 2 * (N / q) ^ 2 = 2 * E / q ^ 2 := by field_simp
  have ha2 : 2 * E / q ^ 2 / 2 = E / q ^ 2 := by ring
  unfold plantedCanonical1LogJoint plantedLogJointConst canonical1LogJointApprox stirlingLead
  rw [ha1, ha2]
  rcases hE.eq_or_lt with rfl | hE0
  · simp only [mul_zero, zero_div, zero_mul, add_zero, Real.log_zero, zero_add, Real.log_one,
      sub_zero, div_zero, zero_sub]
    ring
  have hl1 : Real.log (2 * E / N ^ 2) = Real.log 2 + Real.log E - 2 * Real.log N := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul two_ne_zero hE0.ne',
      Real.log_pow]; push_cast; ring
  have hl2 : Real.log (2 * E / q ^ 2 + 1) = Real.log (q ^ 2 + 2 * E) - 2 * Real.log q := by
    rw [show 2 * E / q ^ 2 + 1 = (q ^ 2 + 2 * E) / q ^ 2 by field_simp; ring,
      Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hl3 : Real.log (E / q ^ 2 + 1) = Real.log (q ^ 2 + E) - 2 * Real.log q := by
    rw [show E / q ^ 2 + 1 = (q ^ 2 + E) / q ^ 2 by field_simp; ring,
      Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hl4 : Real.log (N / q) = Real.log N - Real.log q := Real.log_div hN.ne' hq.ne'
  have hl5 : Real.log (E / q) = Real.log E - Real.log q := Real.log_div hE0.ne' hq.ne'
  have hl6 : Real.log (2 * E / q + N / q) = Real.log (N + 2 * E) - Real.log q := by
    rw [show 2 * E / q + N / q = (N + 2 * E) / q by ring, Real.log_div (by positivity) hq.ne']
  have hl7 : Real.log (2 * E) = Real.log 2 + Real.log E := Real.log_mul two_ne_zero hE0.ne'
  have hl8 : Real.log (1 + q ^ 2 / E) = Real.log (q ^ 2 + E) - Real.log E := by
    rw [show 1 + q ^ 2 / E = (q ^ 2 + E) / E by field_simp; ring,
      Real.log_div (by positivity) hE0.ne']
  have hl9 : Real.log (1 + 2 * E / q ^ 2) = Real.log (q ^ 2 + 2 * E) - 2 * Real.log q := by
    rw [add_comm]; exact hl2
  have hl10 : Real.log (1 + E / q ^ 2) = Real.log (q ^ 2 + E) - 2 * Real.log q := by
    rw [add_comm]; exact hl3
  rw [hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10]
  field_simp
  ring

/-- The sharp form of the expansion of the log-joint of option 1: `C(N, E) + F₁(q)` up to
`K (q ln((N + E)/q + 2) + ln(N + E))`, from `plantedCanonical1LogJoint_sub_eq` and Stirling's
formula. -/
private theorem canonical1_sharp :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N E q : ℝ, 2 ≤ N → 0 ≤ E → 1 ≤ q → q ≤ N / 2 →
      |plantedCanonical1LogJoint N E q - plantedLogJointConst N E -
          canonical1LogJointApprox N E q| ≤ K * sec5Err N E q := by
  refine ⟨40, by norm_num, fun N E q hN hE hq hqN => ?_⟩
  have hq0 : 0 < q := by linarith
  have hN0 : 0 < N := by linarith
  rw [plantedCanonical1LogJoint_sub_eq hN0 hE hq0]
  have hn : 2 ≤ N / q := by rw [le_div_iff₀ hq0]; linarith
  have hm : 0 ≤ E / q := by positivity
  have hm2 : 0 ≤ 2 * E / q := by positivity
  set n := N / q with hn_def
  set m2 := 2 * E / q with hm2_def
  have hmm : E / q ≤ m2 := by rw [hm2_def, mul_div_assoc]; linarith
  set X := Real.log (m2 + n + 1) with hX
  have hX0 : 0 ≤ X := Real.log_nonneg (by linarith)
  have hlogX : ∀ y, 0 < y → y ≤ m2 + n + 1 → Real.log y ≤ X := fun y hy h => Real.log_le_log hy h
  have h4 := plantedLogPartitionPrior_approx hq (by linarith : 2 * q ≤ N)
  have r1 := abs_realLogFactorial_sub_le hm
  have r2 := abs_realLogFactorial_sub_le (by linarith : 0 ≤ n - 1)
  have r3 := abs_realLogFactorial_sub_le (by linarith : 0 ≤ m2 + n - 1)
  have d2 := abs_stirlingLead_sub_one_le (by linarith : 1 ≤ n)
  have d3 := abs_stirlingLead_sub_one_le (by linarith : 1 ≤ m2 + n)
  rw [show n - 1 + 1 = n by ring] at r2
  rw [show m2 + n - 1 + 1 = m2 + n by ring] at r3
  have x1 : Real.log (E / q + 1) ≤ X := hlogX _ (by linarith) (by linarith)
  have x2 : Real.log n ≤ X := hlogX _ (by linarith) (by linarith)
  have x3 : Real.log (m2 + n) ≤ X := hlogX _ (by linarith) (by linarith)
  have x4 : Real.log (n + 1) ≤ X := hlogX _ (by linarith) (by linarith)
  have x5 : Real.log (1 + 2 * E / q ^ 2) ≤ X := hlogX _ (by positivity) (by
    have : 2 * E / q ^ 2 ≤ m2 := by
      rw [hm2_def, div_le_div_iff₀ (by positivity) hq0]
      nlinarith [mul_nonneg (mul_nonneg hE hq0.le) (sub_nonneg.2 hq)]
    linarith)
  have x6 : Real.log (1 + E / q ^ 2) ≤ X := hlogX _ (by positivity) (by
    have : E / q ^ 2 ≤ m2 := by
      rw [hm2_def, div_le_div_iff₀ (by positivity) hq0]
      nlinarith [mul_nonneg (mul_nonneg hE hq0.le) (sub_nonneg.2 hq), mul_nonneg hE (sq_nonneg q)]
    linarith)
  have x50 : 0 ≤ Real.log (1 + 2 * E / q ^ 2) := Real.log_nonneg (by
    have : 0 ≤ 2 * E / q ^ 2 := by positivity
    linarith)
  have x60 : 0 ≤ Real.log (1 + E / q ^ 2) := Real.log_nonneg (by
    have : 0 ≤ E / q ^ 2 := by positivity
    linarith)
  -- the terms
  have t1 : |q * (realLogFactorial (E / q) - stirlingLead (E / q))| ≤ q * (2 * X + 1) := by
    rw [abs_mul, abs_of_pos hq0]
    exact mul_le_mul_of_nonneg_left (r1.trans (by linarith)) hq0.le
  have t2 : |q * ((realLogFactorial (n - 1) - stirlingLead (n - 1)) +
      (stirlingLead (n - 1) - stirlingLead n))| ≤ q * (3 * X + 2) := by
    rw [abs_mul, abs_of_pos hq0]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hq0.le
    linarith
  have t3 : |q * ((realLogFactorial (m2 + n - 1) - stirlingLead (m2 + n - 1)) +
      (stirlingLead (m2 + n - 1) - stirlingLead (m2 + n)))| ≤ q * (3 * X + 2) := by
    rw [abs_mul, abs_of_pos hq0]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hq0.le
    linarith
  have t4 : |q / 2 * Real.log (1 + 2 * E / q ^ 2) - q * Real.log (1 + E / q ^ 2)| ≤
      q * (2 * X) := by
    have a1 : q / 2 * Real.log (1 + 2 * E / q ^ 2) ≤ q * X := by
      have := mul_le_mul_of_nonneg_left x5 hq0.le
      nlinarith
    have a2 : q * Real.log (1 + E / q ^ 2) ≤ q * X := mul_le_mul_of_nonneg_left x6 hq0.le
    have a3 : 0 ≤ q / 2 * Real.log (1 + 2 * E / q ^ 2) := by positivity
    have a4 : 0 ≤ q * Real.log (1 + E / q ^ 2) := by positivity
    rw [abs_le]; constructor <;> linarith
  have t5 : |plantedLogPartitionPrior N q + N * Real.log q| ≤
      q * (3 * X + 2) + 11 * Real.log (N + 1) + 6 :=
    h4.trans (by
      have := mul_le_mul_of_nonneg_left (show 3 * Real.log (N / q + 1) + 2 ≤ 3 * X + 2 by
        linarith) hq0.le
      linarith)
  -- `X ≤ 2Λ`, `1 ≤ 2Λ`, `ln(N + 1) ≤ 2ℓ`, `1 ≤ 2ℓ`
  set Λ := Real.log ((N + E) / q + 2) with hΛ
  set ℓ := Real.log (N + E) with hℓ
  have hEq : 0 ≤ E / q := hm
  have hNEq : (N + E) / q = n + E / q := by rw [hn_def]; ring
  have hΛ1 : 1 ≤ 2 * Λ := by
    have : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by
      have : 0 ≤ (N + E) / q := by positivity
      linarith)
    have := Real.log_two_gt_d9
    linarith
  have hXΛ : X ≤ 2 * Λ := by
    refine log_le_two_mul_log (by linarith) ?_
    rw [hNEq, hm2_def, mul_div_assoc]
    nlinarith
  have hℓ1 : 1 ≤ 2 * ℓ := by
    have : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
    have := Real.log_two_gt_d9
    linarith
  have hℓN : Real.log (N + 1) ≤ 2 * ℓ := log_le_two_mul_log (by linarith) (by nlinarith)
  have m1 : q * (2 * X + 1) + q * (3 * X + 2) + q * (3 * X + 2) + q * (2 * X) + q * (3 * X + 2) ≤
      q * (40 * Λ) := by
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hq0.le
  have hsec : 40 * sec5Err N E q = 40 * (q * Λ) + 40 * ℓ := by rw [sec5Err]; ring
  have hqΛ : 0 ≤ q * Λ := mul_nonneg hq0.le (by linarith)
  rw [hsec]
  calc _ ≤ |plantedLogPartitionPrior N q + N * Real.log q| +
        |q * (realLogFactorial (E / q) - stirlingLead (E / q))| +
        |q * ((realLogFactorial (n - 1) - stirlingLead (n - 1)) +
          (stirlingLead (n - 1) - stirlingLead n))| +
        |q * ((realLogFactorial (m2 + n - 1) - stirlingLead (m2 + n - 1)) +
          (stirlingLead (m2 + n - 1) - stirlingLead (m2 + n)))| +
        |q / 2 * Real.log (1 + 2 * E / q ^ 2) - q * Real.log (1 + E / q ^ 2)| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- **Sec. V** (`peixoto2017:sec5:variants`), the analogue of Eq. (68) for Eq. (51). The log-joint
of option 1 at `q` groups is `C(N, E) + F₁(q)` (`canonical1LogJointApprox`) up to an error at most
`K (q ln(N + E) + ln(N + E))`, uniformly for `N ≥ 2`, `E ≥ 0` and `1 ≤ q ≤ N/2`, with the same
`C(N, E)` as Eq. (68). By Stirling's formula, the factorials `(E/q)!` give `-E ln q`, the degree
factors `n^{2E/q} (n - 1)!/(2E/q + n - 1)!` give `-2E ln q + 2E ln q`, and the partition prior
gives `-N ln q`, up to terms that do not depend on `q`; the pairs of distinct groups give
`-(q(q - 1)/2) ln(1 + 2E/q²)` and the diagonal `-(E + q) ln(1 + E/q²)`, where
`-E ln(1 + E/q²) = 2E ln q - E ln E - E ln(1 + q²/E)`. The replacements of `q(q - 1)/2` by `q²/2`
and of `E + q` by `E` move the log-joint by `O(q ln(N + E))`. Numerically the ratio of the
left-hand side to `q ln(N + E) + ln(N + E)` stays in `[-0.51, 0.60]` on the samples of
`equation68`. -/
theorem sec5_variants_expansion51 :
    ∃ K : ℝ, ∀ N E q : ℝ, 2 ≤ N → 0 ≤ E → 1 ≤ q → q ≤ N / 2 →
      |plantedCanonical1LogJoint N E q - plantedLogJointConst N E -
          canonical1LogJointApprox N E q| ≤
        K * (q * Real.log (N + E) + Real.log (N + E)) := by
  obtain ⟨K, hK0, hK⟩ := canonical1_sharp
  refine ⟨2 * K, fun N E q hN hE hq hqN => ?_⟩
  calc _ ≤ K * sec5Err N E q := hK N E q hN hE hq hqN
    _ ≤ K * (2 * (q * Real.log (N + E) + Real.log (N + E))) :=
        mul_le_mul_of_nonneg_left (sec5Err_le hN hE hq) hK0
    _ = _ := by ring

/-- For `a > 0`, `δ ≥ 0`, `E ≥ 0`:
`|(S(E + a + δ) - S(E + a)) - (S(a + δ) - S(a))| ≤ δ (ln(1 + E/a) + 1)`: each difference is `δ`
times a logarithm between `ln(· + δ) - 1` and `ln(· + δ)`, and `ln((E + a + δ)/(a + δ)) ≤ ln(1 + E/a)`. -/
private theorem abs_stirlingLead_shift_le {E a δ : ℝ} (hE : 0 ≤ E) (ha : 0 < a) (hδ : 0 ≤ δ) :
    |(stirlingLead (E + a + δ) - stirlingLead (E + a)) -
        (stirlingLead (a + δ) - stirlingLead a)| ≤ δ * (Real.log (1 + E / a) + 1) := by
  obtain ⟨A1, A2⟩ := stirlingLead_sub_bounds (by positivity : 0 ≤ E + a)
    (by linarith : E + a ≤ E + a + δ)
  obtain ⟨a1, a2⟩ := stirlingLead_sub_bounds ha.le (by linarith : a ≤ a + δ)
  simp only [add_sub_cancel_left] at A1 A2 a1 a2
  have hL0 : Real.log (a + δ) ≤ Real.log (E + a + δ) := Real.log_le_log (by linarith) (by linarith)
  have hL1 : Real.log (E + a + δ) - Real.log (a + δ) ≤ Real.log (1 + E / a) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by linarith)]
    have : E ≤ E / a * (a + δ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]; nlinarith
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- The sharp form of the expansion of the log-joint of option 2: `C(N, E) + F(q)` up to
`K (q ln((N + E)/q + 2) + ln(N + E))`. With `T = q(q+1)/2`, the edge factor of option 2 is
`-(S(E + T) - S(E) - S(T))` (`plantedCanonical2LogJoint_eq`), which differs from the term
`-(S(E + q²/2) - S(E) - S(q²/2))` of `F` by at most `(q/2)(ln(1 + 2E/q²) + 1)`
(`abs_stirlingLead_shift_le`); the other factors are those of the flat model. -/
private theorem canonical2_sharp :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N E q : ℝ, 2 ≤ N → 0 ≤ E → 1 ≤ q → q ≤ N / 2 →
      |plantedCanonical2LogJoint N E q - plantedLogJointConst N E -
          plantedLogJointApprox N E q| ≤ K * sec5Err N E q := by
  obtain ⟨K1, hK1, h1⟩ := planted_base_approx
  refine ⟨K1 + 2, by linarith, fun N E q hN hE hq hqN => ?_⟩
  have hq0 : 0 < q := by linarith
  have a := h1 N E q hN hE hq hqN
  have hsh := abs_stirlingLead_shift_le hE (by positivity : 0 < q ^ 2 / 2)
    (by linarith : 0 ≤ q / 2)
  have e1 : E + q ^ 2 / 2 + q / 2 = E + q * (q + 1) / 2 := by ring
  have e2 : q ^ 2 / 2 + q / 2 = q * (q + 1) / 2 := by ring
  rw [e1, e2] at hsh
  -- `(q/2)(ln(1 + 2E/q²) + 1) ≤ 2 (q ln((N + E)/q + 2) + ln(N + E))`
  have hb : q / 2 * (Real.log (1 + E / (q ^ 2 / 2)) + 1) ≤ 2 * sec5Err N E q := by
    set Λ := Real.log ((N + E) / q + 2) with hΛ
    have hNq : 2 ≤ N / q := by rw [le_div_iff₀ hq0]; linarith
    have hEq : 0 ≤ E / q := by positivity
    have hΛ1 : 1 ≤ 2 * Λ := by
      have : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by
        have : 0 ≤ (N + E) / q := by positivity
        linarith)
      have := Real.log_two_gt_d9
      linarith
    have hl : Real.log (1 + E / (q ^ 2 / 2)) ≤ 2 * Λ := by
      refine log_le_two_mul_log (by positivity) ?_
      have h3 : E / (q ^ 2 / 2) ≤ 2 * (E / q) := by
        rw [div_le_iff₀ (by positivity)]
        have : E / q * q = E := by field_simp
        nlinarith
      have h4 : (N + E) / q = N / q + E / q := by ring
      rw [h4]
      nlinarith
    have hℓ : 0 ≤ Real.log (N + E) := Real.log_nonneg (by linarith)
    rw [sec5Err]
    nlinarith
  have e : plantedCanonical2LogJoint N E q - plantedLogJointConst N E -
      plantedLogJointApprox N E q =
      (plantedLogLikelihood E q + plantedLogDegreePrior N E q + plantedLogPartitionPrior N q -
          plantedLogJointConst N E - (E - N) * Real.log q) -
        ((stirlingLead (E + q * (q + 1) / 2) - stirlingLead (E + q ^ 2 / 2)) -
          (stirlingLead (q * (q + 1) / 2) - stirlingLead (q ^ 2 / 2))) := by
    rw [plantedCanonical2LogJoint_eq hE hq0, plantedLogJointApprox_eq_stirlingLead hE hq0.ne']
    ring
  rw [e]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ K1 * sec5Err N E q + 2 * sec5Err N E q := add_le_add a (hsh.trans hb)
    _ = _ := by ring

/-- **Sec. V** (`peixoto2017:sec5:variants`), the analogue of Eq. (68) for Eq. (55). The log-joint
of option 2 at `q` groups is `C(N, E) + F(q)` up to an error at most `K (q ln(N + E) + ln(N + E))`,
uniformly for `N ≥ 2`, `E ≥ 0` and `1 ≤ q ≤ N/2`, with the same `C(N, E)` and the same right-hand
side `F` (`plantedLogJointApprox`) as Eq. (68). By Eq. (56), option 2 is the flat model with the
uniform degree prior and the edge prior `λ̄^E (λ̄ + 1)^{-(E + m)}`, `m = q(q+1)/2`, `λ̄ = E/m`,
whose logarithm `-(E + m) h(E/(E + m))` is the Stirling form of `-ln ((m E))`: the factor that
lets the total number of edges fluctuate, `P(E | q) = ((m E)) λ̄^E (λ̄ + 1)^{-(E + m)}`, has
`ln P(E | q) = O(ln(E + m))`. Numerically the ratio stays in `[-0.51, 0.54]` on the samples of
`equation68`. -/
theorem sec5_variants_expansion55 :
    ∃ K : ℝ, ∀ N E q : ℝ, 2 ≤ N → 0 ≤ E → 1 ≤ q → q ≤ N / 2 →
      |plantedCanonical2LogJoint N E q - plantedLogJointConst N E - plantedLogJointApprox N E q| ≤
        K * (q * Real.log (N + E) + Real.log (N + E)) := by
  obtain ⟨K, hK0, hK⟩ := canonical2_sharp
  refine ⟨2 * K, fun N E q hN hE hq hqN => ?_⟩
  calc _ ≤ K * sec5Err N E q := hK N E q hN hE hq hqN
    _ ≤ K * (2 * (q * Real.log (N + E) + Real.log (N + E))) :=
        mul_le_mul_of_nonneg_left (sec5Err_le hN hE hq) hK0
    _ = _ := by ring

/-- The Padé lower bound `ln(1 + y) ≥ 2y/(2 + y)` for `y ≥ 0`: the difference vanishes at `0` and
has the derivative `y²/((1 + y)(2 + y)²) ≥ 0`. -/
private theorem two_mul_div_two_add_le_log_one_add {y : ℝ} (hy : 0 ≤ y) :
    2 * y / (2 + y) ≤ Real.log (1 + y) := by
  have hd : ∀ z : ℝ, 0 ≤ z → HasDerivAt (fun z => Real.log (1 + z) - 2 * z / (2 + z))
      (z ^ 2 / ((1 + z) * (2 + z) ^ 2)) z := by
    intro z hz
    have h1 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + z)) z := by
      have := ((hasDerivAt_id' z).const_add 1).log (by positivity : (1 : ℝ) + z ≠ 0)
      simpa using this
    have h2 : HasDerivAt (fun z : ℝ => 2 * z / (2 + z)) ((2 * (2 + z) - 2 * z * 1) / (2 + z) ^ 2) z :=
      ((hasDerivAt_id z).const_mul 2 |>.congr_deriv (by simp)).div
        ((hasDerivAt_id z).const_add 2 |>.congr_deriv (by simp)) (by positivity)
    convert h1.sub h2 using 1
    have : (1 : ℝ) + z ≠ 0 := by positivity
    have : (2 : ℝ) + z ≠ 0 := by positivity
    field_simp
    ring
  have hmono : MonotoneOn (fun z => Real.log (1 + z) - 2 * z / (2 + z)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      fun z hz => ?_
    rw [interior_Ici] at hz
    rw [(hd z (le_of_lt hz)).deriv]
    have : (0 : ℝ) < z := hz
    positivity
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  simp only [add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at h
  linarith

/-- `K(u) = u ln(1 + 2E/u) + 2E² u/((E + u)(u + 2E))`: with `u = q²`, `q F₁'(q) = (E - N) - K(q²)`. -/
private noncomputable def eq51Rhs (E u : ℝ) : ℝ :=
  u * Real.log (1 + 2 * E / u) + 2 * E ^ 2 * u / ((E + u) * (u + 2 * E))

/-- `K` is strictly increasing on `(0, ∞)`: its derivative is at least
`2E²(3Eu + 4E²)/((E + u)(u + 2E))² > 0`, by the Padé bound `ln(1 + y) ≥ 2y/(2 + y)`. -/
private theorem eq51Rhs_strictMonoOn {E : ℝ} (hE : 0 < E) : StrictMonoOn (eq51Rhs E) (Set.Ioi 0) := by
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt (eq51Rhs E) (Real.log (1 + 2 * E / u) -
      2 * E / (u + 2 * E) + (2 * E ^ 2 * ((E + u) * (u + 2 * E)) - 2 * E ^ 2 * u *
        ((u + 2 * E) + (E + u))) / ((E + u) * (u + 2 * E)) ^ 2) u := by
    intro u hu
    have h1 : 0 < 1 + 2 * E / u := by positivity
    have hA : HasDerivAt (fun u : ℝ => u * Real.log (1 + 2 * E / u))
        (Real.log (1 + 2 * E / u) - 2 * E / (u + 2 * E)) u := by
      have h := (hasDerivAt_id u).mul
        (((hasDerivAt_inv hu.ne').const_mul (2 * E)).const_add 1 |>.log h1.ne')
      convert h using 1
      · funext v
        simp [div_eq_mul_inv]
      · simp only [id, one_mul]
        field_simp
        ring
    have hB : HasDerivAt (fun u : ℝ => 2 * E ^ 2 * u / ((E + u) * (u + 2 * E)))
        ((2 * E ^ 2 * ((E + u) * (u + 2 * E)) - 2 * E ^ 2 * u * ((u + 2 * E) + (E + u))) /
          ((E + u) * (u + 2 * E)) ^ 2) u := by
      have hn : HasDerivAt (fun u : ℝ => 2 * E ^ 2 * u) (2 * E ^ 2) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * E ^ 2)
      have hD : HasDerivAt (fun u : ℝ => (E + u) * (u + 2 * E)) ((u + 2 * E) + (E + u)) u := by
        have h1 : HasDerivAt (fun u : ℝ => E + u) 1 u := (hasDerivAt_id' u).const_add E
        have h2 : HasDerivAt (fun u : ℝ => u + 2 * E) 1 u := (hasDerivAt_id' u).add_const (2 * E)
        convert h1.mul h2 using 1
        ring
      exact hn.div hD (by positivity)
    exact hA.add hB
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Ioi] at hu
  have hu : (0 : ℝ) < u := hu
  rw [(hd u hu).deriv]
  have hp := two_mul_div_two_add_le_log_one_add (by positivity : (0 : ℝ) ≤ 2 * E / u)
  have e1 : 2 * (2 * E / u) / (2 + 2 * E / u) = 2 * E / (u + E) := by field_simp
  rw [e1] at hp
  have key : 2 * E / (u + E) - 2 * E / (u + 2 * E) + (2 * E ^ 2 * ((E + u) * (u + 2 * E)) -
      2 * E ^ 2 * u * ((u + 2 * E) + (E + u))) / ((E + u) * (u + 2 * E)) ^ 2 =
      2 * E ^ 2 * (3 * E * u + 4 * E ^ 2) / ((E + u) * (u + 2 * E)) ^ 2 := by
    field_simp
    ring
  have : 0 < 2 * E ^ 2 * (3 * E * u + 4 * E ^ 2) / ((E + u) * (u + 2 * E)) ^ 2 := by positivity
  linarith

/-- The derivative of the leading form of option 1: `F₁'(q) = ((E - N) - K(q²))/q`. -/
private theorem canonical1LogJointApprox_hasDerivAt {N E q : ℝ} (hE : 0 < E) (hq : 0 < q) :
    HasDerivAt (canonical1LogJointApprox N E) (((E - N) - eq51Rhs E (q ^ 2)) / q) q := by
  have hq2 : 0 < q ^ 2 := by positivity
  have hA : HasDerivAt (fun q : ℝ => (E - N) * Real.log q) ((E - N) * q⁻¹) q :=
    (Real.hasDerivAt_log hq.ne').const_mul (E - N)
  have hB : HasDerivAt (fun q : ℝ => E * Real.log (1 + q ^ 2 / E))
      (E * ((2 * q / E) / (1 + q ^ 2 / E))) q := by
    have hin : HasDerivAt (fun q : ℝ => 1 + q ^ 2 / E) (2 * q / E) q := by
      have := ((hasDerivAt_pow 2 q).div_const E).const_add 1
      convert this using 1
      push_cast; ring
    exact (hin.log (by positivity)).const_mul E
  have hC : HasDerivAt (fun q : ℝ => q ^ 2 / 2 * Real.log (1 + 2 * E / q ^ 2))
      (q * Real.log (1 + 2 * E / q ^ 2) + q ^ 2 / 2 *
        ((2 * E * (-(2 * q) / (q ^ 2) ^ 2)) / (1 + 2 * E / q ^ 2))) q := by
    have hsq : HasDerivAt (fun q : ℝ => q ^ 2 / 2) q q := by
      have := (hasDerivAt_pow 2 q).div_const 2
      convert this using 1
      push_cast; ring
    have hin : HasDerivAt (fun q : ℝ => 1 + 2 * E / q ^ 2) (2 * E * (-(2 * q) / (q ^ 2) ^ 2)) q := by
      have h := (((hasDerivAt_pow 2 q).inv hq2.ne').const_mul (2 * E)).const_add 1
      convert h using 1
      · funext v; simp [div_eq_mul_inv]
      · push_cast; ring
    exact hsq.mul (hin.log (by positivity))
  have h := (hA.sub hB).sub hC
  convert h using 1
  · funext v
    simp only [canonical1LogJointApprox, Pi.sub_apply]
  · simp only [eq51Rhs]
    rw [show 2 * E / q ^ 2 = 2 * E / q ^ 2 from rfl]
    field_simp
    ring

/-- **Sec. V** (`peixoto2017:sec5:variants`), the analogue of Eqs. (69)-(70) for Eq. (51). For
`E > N > 0` (`⟨k⟩ = 2E/N > 2`), the leading form `F₁` of the log-joint of option 1 has a unique
maximizer `q*` on `(0, ∞)`, and `q* = x₁ √N` where `x₁` is the unique positive solution of
`⟨k⟩ - 2 = 2x² ln(1 + ⟨k⟩/x²) + 2⟨k⟩² x²/((⟨k⟩ + x²)(⟨k⟩ + 2x²))`. Indeed
`q F₁'(q) = N(⟨k⟩/2 - 1) - q² ln(1 + 2E/q²) - 2E q²/(E + q²) + 2E q²/(q² + 2E)`, which at
`q = x √N` is `N/2` times the difference of the two sides. The first term of the right-hand side is
that of Eq. (70) (`2x² f'(1 + x²/⟨k⟩) = 2x² ln(1 + ⟨k⟩/x²)`); the second, positive, comes from the
diagonal term of `F₁`, so that `x₁(⟨k⟩) < x(⟨k⟩)`: `x₁(10) = 1.20976` against `x(10) = 1.57194`,
`x₁(20) = 1.89503`, `x₁(3) = 0.34743`. With `t = x²/⟨k⟩` the right-hand side is
`2⟨k⟩ (t ln(1 + 1/t) + t/((1 + t)(1 + 2t)))`, increasing in `t` from `0` to `2⟨k⟩`.

Proof: as for `equation70`; the monotonicity of the right-hand side follows from the Padé bound
`ln(1 + y) ≥ 2y/(2 + y)`, which makes its derivative at least a positive rational function. -/
theorem sec5_variants_equation51 {N E : ℝ} (hN : 0 < N) (hNE : N < E) :
    ∃ q, 0 < q ∧ IsMaxOn (canonical1LogJointApprox N E) (Set.Ioi 0) q ∧
      (∀ q', 0 < q' → IsMaxOn (canonical1LogJointApprox N E) (Set.Ioi 0) q' → q' = q) ∧
      ∃ x, 0 < x ∧ q = x * Real.sqrt N ∧
        2 * E / N - 2 = 2 * x ^ 2 * Real.log (1 + 2 * E / N / x ^ 2) +
          2 * (2 * E / N) ^ 2 * x ^ 2 / ((2 * E / N + x ^ 2) * (2 * E / N + 2 * x ^ 2)) ∧
        ∀ y, 0 < y → 2 * E / N - 2 = 2 * y ^ 2 * Real.log (1 + 2 * E / N / y ^ 2) +
          2 * (2 * E / N) ^ 2 * y ^ 2 / ((2 * E / N + y ^ 2) * (2 * E / N + 2 * y ^ 2)) →
          y = x := by
  have hE : 0 < E := hN.trans hNE
  set F := canonical1LogJointApprox N E with hF
  set G : ℝ → ℝ := fun q => (E - N) - eq51Rhs E (q ^ 2) with hG
  have hanti : StrictAntiOn G (Set.Ioi 0) := by
    intro a ha b hb hab
    have ha : (0 : ℝ) < a := ha
    have hb : (0 : ℝ) < b := hb
    have := eq51Rhs_strictMonoOn hE (show 0 < a ^ 2 by positivity) (show 0 < b ^ 2 by positivity)
      (pow_lt_pow_left₀ hab ha.le two_ne_zero)
    simp only [hG]
    linarith
  -- a zero of `G`, by the intermediate value theorem for the continuous extension of `G` to `0`
  obtain ⟨q, hq, hGq⟩ : ∃ q, 0 < q ∧ G q = 0 := by
    set G' : ℝ → ℝ := fun q => (E - N) - ((q ^ 2 * Real.log (q ^ 2 + 2 * E) -
      q ^ 2 * Real.log (q ^ 2)) + 2 * E ^ 2 * q ^ 2 / ((E + q ^ 2) * (q ^ 2 + 2 * E))) with hG'
    have hGG : ∀ q, q ≠ 0 → G q = G' q := by
      intro q hq
      have hq2 : 0 < q ^ 2 := by positivity
      simp only [hG, hG', eq51Rhs]
      rw [show 1 + 2 * E / q ^ 2 = (q ^ 2 + 2 * E) / q ^ 2 by field_simp,
        Real.log_div (by positivity) hq2.ne']
      ring
    have hcont : Continuous G' := by
      refine continuous_const.sub (Continuous.add ?_ ?_)
      · exact ((continuous_pow 2).mul ((continuous_pow 2).add continuous_const |>.log fun q =>
          (by positivity : (0 : ℝ) < q ^ 2 + 2 * E).ne')).sub
            (Real.continuous_mul_log.comp (continuous_pow 2))
      · exact (continuous_const.mul (continuous_pow 2)).div
          ((continuous_const.add (continuous_pow 2)).mul ((continuous_pow 2).add continuous_const))
          fun q => by positivity
    set b := Real.sqrt (2 * E) with hb
    have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
    have hb2 : b ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
    have hG0 : G' 0 = E - N := by simp [hG']
    have hGb : G' b < 0 := by
      simp only [hG', hb2]
      rw [show 2 * E + 2 * E = 2 * (2 * E) by ring, Real.log_mul two_ne_zero (by positivity)]
      have h1 : 2 * E ^ 2 * (2 * E) / ((E + 2 * E) * (2 * (2 * E))) = E / 3 := by
        field_simp; ring
      rw [h1]
      have := Real.log_two_gt_d9
      nlinarith
    obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc' hb0.le hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (G' b) (G' 0) by rw [hG0]; exact ⟨hGb.le, by linarith⟩)
    have hqpos : 0 < q := by
      rcases hq.1.eq_or_lt with h | h
      · rw [← h, hG0] at hq0
        linarith
      · exact h
    exact ⟨q, hqpos, (hGG q hqpos.ne').trans hq0⟩
  have hderiv : ∀ x, 0 < x → HasDerivAt F (G x / x) x :=
    fun x hx => canonical1LogJointApprox_hasDerivAt hE hx
  have hmono : StrictMonoOn F (Set.Ioc 0 q) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 q)
      (fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [(hderiv x hx.1).deriv]
    exact div_pos (hGq ▸ hanti hx.1 hq hx.2) hx.1
  have hanti' : StrictAntiOn F (Set.Ici q) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici q)
      (fun x hx => (hderiv x (hq.trans_le hx)).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hq.trans hx
    rw [(hderiv x hx0).deriv]
    exact div_neg_of_neg_of_pos (hGq ▸ hanti hq hx0 hx) hx0
  have hmax : IsMaxOn F (Set.Ioi 0) q := by
    intro x hx
    have hx : (0 : ℝ) < x := hx
    rcases le_or_gt x q with h | h
    · exact hmono.monotoneOn ⟨hx, h⟩ ⟨hq, le_rfl⟩ h
    · exact hanti'.antitoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h.le
  refine ⟨q, hq, hmax, fun q' hq' hmax' => ?_, ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (hmax' (Set.mem_Ioi.2 hq)) (not_le.2 (hmono ⟨hq', h.le⟩ ⟨hq, le_rfl⟩ h))
    · exact absurd (hmax' (Set.mem_Ioi.2 hq)) (not_le.2 (hanti' (Set.mem_Ici.2 le_rfl)
        (Set.mem_Ici.2 h.le) h))
  -- `x = q/√N`: the equation at `y` says `G(y √N) = 0`
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hrhs : ∀ y, 0 < y → 2 * y ^ 2 * Real.log (1 + 2 * E / N / y ^ 2) +
      2 * (2 * E / N) ^ 2 * y ^ 2 / ((2 * E / N + y ^ 2) * (2 * E / N + 2 * y ^ 2)) =
      2 / N * eq51Rhs E ((y * Real.sqrt N) ^ 2) := by
    intro y hy
    have hsq : (y * Real.sqrt N) ^ 2 = y ^ 2 * N := by rw [mul_pow, Real.sq_sqrt hN.le]
    rw [hsq, eq51Rhs, show 2 * E / N / y ^ 2 = 2 * E / (y ^ 2 * N) by field_simp]
    field_simp
    ring
  have hzero : ∀ y, 0 < y → (2 * E / N - 2 = 2 * y ^ 2 * Real.log (1 + 2 * E / N / y ^ 2) +
      2 * (2 * E / N) ^ 2 * y ^ 2 / ((2 * E / N + y ^ 2) * (2 * E / N + 2 * y ^ 2)) ↔
      G (y * Real.sqrt N) = 0) := by
    intro y hy
    rw [hrhs y hy]
    simp only [hG]
    generalize eq51Rhs E ((y * Real.sqrt N) ^ 2) = L
    constructor
    · intro h
      field_simp at h
      linarith
    · intro h
      field_simp
      linarith
  refine ⟨q / Real.sqrt N, div_pos hq hsN, by field_simp, ?_, fun y hy hy' => ?_⟩
  · refine (hzero _ (div_pos hq hsN)).2 ?_
    rwa [div_mul_cancel₀ _ hsN.ne']
  · have h1 := (hzero y hy).1 hy'
    have h2 : y * Real.sqrt N = q := hanti.injOn (mul_pos hy hsN) hq (h1.trans hGq.symm)
    rw [← h2, mul_div_cancel_right₀ _ hsN.ne']

/-- The scaling of the leading form of option 1: at `q = s √N`,
`F₁(q) = (E - N) ln √N + N F₁^{(1)}_{E/N}(s)`, where `F₁^{(1)}_e = canonical1LogJointApprox 1 e`. -/
private theorem canonical1LogJointApprox_scale {N E t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    canonical1LogJointApprox N E t =
      (E - N) * Real.log √N + N * canonical1LogJointApprox 1 (E / N) (t / √N) := by
  have hs : 0 < √N := Real.sqrt_pos.2 hN
  have hss : √N ^ 2 = N := Real.sq_sqrt hN.le
  set s := t / √N with hs_def
  have hts : t = s * √N := by rw [hs_def]; field_simp
  have hs0 : 0 < s := div_pos ht hs
  obtain ⟨e, rfl⟩ : ∃ e, E = N * e := ⟨E / N, by field_simp⟩
  have he : N * e / N = e := by field_simp
  rw [he, hts]
  unfold canonical1LogJointApprox
  have h1 : (s * √N) ^ 2 = s ^ 2 * N := by rw [mul_pow, hss]
  rw [h1, Real.log_mul hs0.ne' hs.ne']
  have h2 : N * e * Real.log (1 + s ^ 2 * N / (N * e)) = N * (e * Real.log (1 + s ^ 2 / e)) := by
    rcases eq_or_ne e 0 with rfl | he0
    · simp
    rw [show s ^ 2 * N / (N * e) = s ^ 2 / e by field_simp]
    ring
  have h3 : 2 * (N * e) / (s ^ 2 * N) = 2 * e / s ^ 2 := by field_simp
  rw [h2, h3]
  ring

/-- The leading form of option 1 at `N = 1` has the properties of `SqrtNProfile` at every
`e > 0`. -/
private theorem canonical1_sqrtNProfile {e : ℝ} (he : 0 < e) :
    SqrtNProfile (fun e s => canonical1LogJointApprox 1 e s) e where
  cont := by
    unfold canonical1LogJointApprox
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.1 - 1) * Real.log p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
      (continuous_fst.sub continuous_const).continuousOn.mul
        (continuous_snd.continuousOn.log fun p hp => (ne_of_gt (Set.mem_Ioi.1 hp.2)))
    have h2 : ContinuousOn (fun p : ℝ × ℝ => p.1 * Real.log (1 + p.2 ^ 2 / p.1))
        (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
      refine continuous_fst.continuousOn.mul (ContinuousOn.log ?_ fun p hp => ?_)
      · exact continuousOn_const.add ((continuous_snd.pow 2).continuousOn.div
          continuous_fst.continuousOn fun p hp => (ne_of_gt (Set.mem_Ioi.1 hp.1)))
      · have := hp.1; have := hp.2; simp only [Set.mem_Ioi] at *; positivity
    have h3 : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ 2 / 2 * Real.log (1 + 2 * p.1 / p.2 ^ 2))
        (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
      refine ((continuous_snd.pow 2).div_const 2).continuousOn.mul (ContinuousOn.log ?_ fun p hp => ?_)
      · exact continuousOn_const.add ((continuous_const.mul continuous_fst).continuousOn.div
          (continuous_snd.pow 2).continuousOn fun p hp => by
            have := Set.mem_Ioi.1 hp.2; positivity)
      · have := hp.1; have := hp.2; simp only [Set.mem_Ioi] at *; positivity
    exact (h1.sub h2).sub h3
  left := by
    filter_upwards [Ioi_mem_nhds he] with e' he' s hs hs1
    have he' : 0 < e' := he'
    have h1 : 0 ≤ e' * Real.log (1 + s ^ 2 / e') :=
      mul_nonneg he'.le (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ s ^ 2 / e' by positivity]))
    have h2 : 0 ≤ s ^ 2 / 2 * Real.log (1 + 2 * e' / s ^ 2) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by
        have : 0 ≤ 2 * e' / s ^ 2 := by positivity
        linarith))
    unfold canonical1LogJointApprox
    linarith
  right := by
    refine ⟨4 * e ^ 2, ?_⟩
    filter_upwards [Ioo_mem_nhds (by linarith : e / 2 < e) (by linarith : e < 2 * e)]
      with e' he' s hs
    obtain ⟨he1, he2⟩ := he'
    have he0 : 0 < e' := by linarith
    have hs0 : 0 < s := by linarith
    have hl0 : 0 ≤ Real.log s := Real.log_nonneg hs
    have h1 : 2 * Real.log s - Real.log e' ≤ Real.log (1 + s ^ 2 / e') := by
      have e1 : Real.log (s ^ 2 / e') = 2 * Real.log s - Real.log e' := by
        rw [Real.log_div (by positivity) he0.ne', Real.log_pow]; push_cast; ring
      rw [← e1]
      exact Real.log_le_log (by positivity) (by linarith)
    have h2 : 0 ≤ s ^ 2 / 2 * Real.log (1 + 2 * e' / s ^ 2) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by
        have : 0 ≤ 2 * e' / s ^ 2 := by positivity
        linarith))
    have h3 : Real.log e' ≤ e' := (Real.log_le_sub_one_of_pos he0).trans (by linarith)
    unfold canonical1LogJointApprox
    have := mul_le_mul_of_nonneg_left h1 he0.le
    nlinarith

/-- The limit profile of option 1 has a unique maximizer on `(0, ∞)`, the solution `x₁(⟨k⟩)` of
its leading-order equation (`sec5_variants_equation51` at `N = 1`, `E = ⟨k⟩/2`). -/
private theorem canonical1Profile_lt_of_ne {kbar x : ℝ} (hk : 2 < kbar) (hx : 0 < x)
    (hx51 : kbar - 2 = 2 * x ^ 2 * Real.log (1 + kbar / x ^ 2) +
      2 * kbar ^ 2 * x ^ 2 / ((kbar + x ^ 2) * (kbar + 2 * x ^ 2))) {s : ℝ}
    (hs : 0 < s) (hsx : s ≠ x) :
    canonical1LogJointApprox 1 (kbar / 2) s < canonical1LogJointApprox 1 (kbar / 2) x := by
  obtain ⟨q, hq, hmax, huniq, x', hx', hqx, -, huniq51⟩ :=
    sec5_variants_equation51 (N := 1) (E := kbar / 2) one_pos (by linarith)
  have hk' : 2 * (kbar / 2) / 1 = kbar := by ring
  rw [hk'] at huniq51
  have hxx : x = x' := huniq51 x hx hx51
  rw [Real.sqrt_one, mul_one] at hqx
  subst hqx
  rw [← hxx] at hmax huniq
  have hle : canonical1LogJointApprox 1 (kbar / 2) s ≤ canonical1LogJointApprox 1 (kbar / 2) x :=
    hmax (Set.mem_Ioi.2 hs)
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    refine hsx (huniq s hs fun y hy => ?_)
    rw [h]
    exact hmax hy

/-- **Sec. V** (`peixoto2017:sec5:variants`), Eq. (51). Along any filter on which `N → ∞` and
`E/N → ⟨k⟩/2` with `⟨k⟩ > 2`, every maximizer `q*` of the log-joint of option 1 over
`q ∈ [1, N/2]` satisfies `q*/√N → x₁(⟨k⟩)`, the positive solution of
`⟨k⟩ - 2 = 2x² ln(1 + ⟨k⟩/x²) + 2⟨k⟩² x²/((⟨k⟩ + x²)(⟨k⟩ + 2x²))`
(`sec5_variants_equation51`): `B_max = x₁(⟨k⟩) √N`.

The paper states (Sec. V, after Eq. (70)), without derivation, that Eqs. (51) and (55) give
`B_max ∝ √(N/ln N)`, which is false: both give `B_max ∝ √N` (`sec5_variants_printed51`). At
`q ~ √N` the cost of each pair of groups is `ln(1 + 2E/q²) = O(1)`, not `O(ln N)`. Numbers: at
`⟨k⟩ = 10`, `q*/√N = 1.2193, 1.2107, 1.2099, 1.2098, 1.2098` at `N = 10⁴, 10⁶, 10⁸, 10¹⁰, 10¹²`,
against `x₁(10) = 1.20976`; at `⟨k⟩ = 20`, `1.9086, 1.8964, 1.8952, 1.8950` against
`x₁(20) = 1.89503`; at `⟨k⟩ = 3`, `0.3501, 0.3477, 0.3475, 0.3474` against `x₁(3) = 0.34743`.

Proof: as for `equation69`, with `F₁` (`sec5_variants_expansion51`, and its sharp form up to
`q = N/2`) and the unique maximizer `x₁(⟨k⟩)` of its limit profile (`sec5_variants_equation51`). -/
theorem sec5_variants_canonical51 {ι : Type*} {l : Filter ι} {kbar x : ℝ} (hk : 2 < kbar)
    (hx : 0 < x)
    (hx51 : kbar - 2 = 2 * x ^ 2 * Real.log (1 + kbar / x ^ 2) +
      2 * kbar ^ 2 * x ^ 2 / ((kbar + x ^ 2) * (kbar + 2 * x ^ 2)))
    {N E q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedCanonical1LogJoint (N i) (E i)) (Set.Icc 1 (N i / 2)) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 x) := by
  obtain ⟨ε, hJ, hε⟩ := sqrtN_setup_of_bounds (J := plantedCanonical1LogJoint)
    (F := canonical1LogJointApprox) (Φ := fun e s => canonical1LogJointApprox 1 e s)
    (by linarith : 0 < kbar / 2) hN hE
    (fun _ _ _ hN _ ht => canonical1LogJointApprox_scale hN ht) sec5_variants_expansion51
    canonical1_sharp
  exact sqrtN_tendsto (U := fun i => N i / 2) (by linarith) hx
    (canonical1_sqrtNProfile (by linarith))
    (fun s hs hsx => canonical1Profile_lt_of_ne hk hx hx51 hs hsx)
    hN hE hJ hε (Eventually.of_forall fun i => le_rfl) (eventually_mul_sqrt_le hN x) hq

/-- **Sec. V** (`peixoto2017:sec5:variants`), Eq. (55). Along any filter on which `N → ∞` and
`E/N → ⟨k⟩/2` with `⟨k⟩ > 2`, every maximizer `q*` of the log-joint of option 2 over
`q ∈ [1, N/2]` satisfies `q*/√N → x(⟨k⟩)`, the solution of Eq. (70): the leading form of option 2
is the right-hand side of Eq. (68) (`sec5_variants_expansion55`), and `B_max = x(⟨k⟩) √N` is that
of the microcanonical model.

The paper states `B_max ∝ √(N/ln N)` for Eq. (55) (Sec. V, after Eq. (70)), attributing the
`√(ln N)` to the fluctuating number of edges; the factor `P(E | q)` that makes it fluctuate is
`O(ln(E + q²))` in logarithm and nearly independent of `q`. Numbers: at `⟨k⟩ = 10`,
`q*/√N = 1.5897, 1.5721, 1.5719, 1.5719` at `N = 10⁴, 10⁸, 10¹², 10¹⁶`, against
`x(10) = 1.57194`; at `⟨k⟩ = 3`, `0.4170, 0.4140, 0.4139, 0.4139` against `x(3) = 0.41392`.

Proof: as for `equation69`, with `sec5_variants_expansion55` and its sharp form up to `q = N/2`. -/
theorem sec5_variants_canonical55 {ι : Type*} {l : Filter ι} {kbar x : ℝ} (hk : 2 < kbar)
    (hx : 0 < x) (hx70 : kbar - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / kbar))
    {N E q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedCanonical2LogJoint (N i) (E i)) (Set.Icc 1 (N i / 2)) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 x) := by
  obtain ⟨ε, hJ, hε⟩ := sqrtN_setup_of_bounds (J := plantedCanonical2LogJoint)
    (by linarith : 0 < kbar / 2) hN hE
    (fun _ _ _ hN hE ht => plantedLogJointApprox_scale hN hE ht) sec5_variants_expansion55
    canonical2_sharp
  exact sqrtN_tendsto (U := fun i => N i / 2) (by linarith) hx
    (flatProfile_sqrtNProfile (by linarith))
    (fun s hs hsx => flatProfile_lt_of_ne hk hx hx70 hs hsx)
    hN hE hJ hε (Eventually.of_forall fun i => le_rfl) (eventually_mul_sqrt_le hN x) hq

/-- If `q/√N → x > 0` and `N → ∞`, then `q/√(N/ln N) → ∞`. -/
private theorem tendsto_div_sqrt_div_log {ι : Type*} {l : Filter ι} {N q : ι → ℝ} {x : ℝ}
    (hN : Tendsto N l atTop) (hx : 0 < x)
    (hq : Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 x)) :
    Tendsto (fun i => q i / Real.sqrt (N i / Real.log (N i))) l atTop := by
  have hlog : Tendsto (fun i => Real.sqrt (Real.log (N i))) l atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hN)
  refine (hq.pos_mul_atTop hx hlog).congr' ?_
  filter_upwards [hN.eventually_gt_atTop 1] with i hi
  have h1 : 0 < Real.log (N i) := Real.log_pos hi
  have h2 : 0 < Real.sqrt (N i) := Real.sqrt_pos.2 (by linarith)
  have h3 : 0 < Real.sqrt (Real.log (N i)) := Real.sqrt_pos.2 h1
  rw [Real.sqrt_div' _ h1.le]
  field_simp

/-- **Sec. V** (`peixoto2017:sec5:variants`). The paper's `B_max ∝ √(N/ln N)` for Eq. (51) is
false: along any filter on which `N → ∞` and `E/N → ⟨k⟩/2` with `⟨k⟩ > 2`, every maximizer `q*`
of the log-joint of option 1 over `q ∈ [1, N/2]` satisfies `q*/√(N/ln N) → ∞`. Numbers: at
`⟨k⟩ = 10`, `q*/√(N/ln N) = 3.70, 4.50, 5.19, 5.81, 6.36, 7.34` at
`N = 10⁴, 10⁶, 10⁸, 10¹⁰, 10¹², 10¹⁶`. -/
theorem sec5_variants_printed51 {ι : Type*} {l : Filter ι} {kbar : ℝ} (hk : 2 < kbar)
    {N E q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedCanonical1LogJoint (N i) (E i)) (Set.Icc 1 (N i / 2)) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i / Real.log (N i))) l atTop := by
  obtain ⟨-, -, -, -, x, hx, -, hx51, -⟩ :=
    sec5_variants_equation51 (N := 1) (E := kbar / 2) one_pos (by linarith)
  rw [show 2 * (kbar / 2) / 1 = kbar by ring] at hx51
  exact tendsto_div_sqrt_div_log hN hx (sec5_variants_canonical51 hk hx hx51 hN hE hq)

/-- **Sec. V** (`peixoto2017:sec5:variants`). The paper's `B_max ∝ √(N/ln N)` for Eq. (55) is
false: along any filter on which `N → ∞` and `E/N → ⟨k⟩/2` with `⟨k⟩ > 2`, every maximizer `q*`
of the log-joint of option 2 over `q ∈ [1, N/2]` satisfies `q*/√(N/ln N) → ∞`. Numbers: at
`⟨k⟩ = 10`, `q*/√(N/ln N) = 4.82, 6.75, 8.26, 9.54` at `N = 10⁴, 10⁸, 10¹², 10¹⁶`. -/
theorem sec5_variants_printed55 {ι : Type*} {l : Filter ι} {kbar : ℝ} (hk : 2 < kbar)
    {N E q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedCanonical2LogJoint (N i) (E i)) (Set.Icc 1 (N i / 2)) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i / Real.log (N i))) l atTop := by
  obtain ⟨-, -, -, -, x, hx, -, hx70, -⟩ :=
    equation70 (N := 1) (E := kbar / 2) one_pos (by linarith)
  rw [show 2 * (kbar / 2) / 1 = kbar by ring] at hx70
  exact tendsto_div_sqrt_div_log hN hx (sec5_variants_canonical55 hk hx hx70 hN hE hq)

/-! ## Sec. V, the uniform hyperprior of the degrees: `B_max = x(⟨k⟩) √N` -/

/-- The logarithm of the prior conditioned on the degree counts (Eqs. (27)-(29)) of a planted
network whose `N` nodes all have the degree `k̄`, at `q` groups: `-q ln q(k̄ n, n)`, with
`n = ⌊N/q⌋`. In a group of `n` nodes of degree `k̄`, `e_r = k̄ n` and the only nonzero degree count
is `η_k̄ = n`, so that the factor `∏_d η_d!/n!` of Eq. (28) is `1` and the factor of Eq. (29) is
`q(k̄ n, n)⁻¹`. The floor extends the prior to a real number of groups; at `q` dividing `N` it is
the prior of the network (`log_flatJoint_regular_planted`). -/
noncomputable def plantedLogRegularDegreePrior (k : ℕ) (N q : ℝ) : ℝ :=
  -(q * Real.log (restrictedPartitionCount (k * ⌊N / q⌋₊) ⌊N / q⌋₊))

/-- The log-joint `ln P(A, k, e, b(q)) - ln Ξ(A)` of a planted network whose `N` nodes all have the
degree `k̄` (`E = k̄N/2`), merged into `q` equal groups, for the microcanonical model with the prior
conditioned on the degree counts (Eqs. (27)-(29), with the uniform hyperprior of the degree counts)
in place of the uniform prior of the degrees: `plantedFlatLogJoint` with
`plantedLogRegularDegreePrior` in place of `plantedLogDegreePrior`, as a function of real `N` and
`q`. -/
noncomputable def plantedRegularLogJoint (k : ℕ) (N q : ℝ) : ℝ :=
  plantedLogLikelihood (k * N / 2) q + plantedLogRegularDegreePrior k N q +
    plantedLogEdgePrior (k * N / 2) q + plantedLogPartitionPrior N q

/-- `plantedRegularLogJoint` at integer `q`: for a multigraph `A` whose nodes all have the degree
`k̄`, with `E = k̄N/2` edges, and a partition `b` into `q` groups of `N/q` nodes with the planted
edge counts `e_rs = 2E δ_rs/q`, it is `ln P(A, k, e, b) - ln Ξ(A)` for the prior conditioned on the
degree counts (Eqs. (27)-(29)). The factors are those of `log_flatJoint_planted` but the degree
prior, which is `q(k̄ N/q, N/q)^{-q}` (`plantedLogRegularDegreePrior`). -/
theorem log_flatJoint_regular_planted {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N) (k E : ℕ)
    (hkE : k * N = 2 * E) (hE : q ∣ E) (A : Fin N → Fin N → ℕ) (hA : IsAdj A)
    (hk : ∀ i, degree A i = k) (b : Fin N → Fin q) (hb : ∀ r, blockSize b r = N / q)
    (he : blockEdges A b = plantedEdges q E) :
    Real.log (flatJoint .distributed E A b) = plantedRegularLogJoint k N q + Real.log (xi A) := by
  obtain ⟨hqn, hn⟩ := planted_sizes hq hqN b hb
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hu := log_flatJoint_planted hq hqN E hE A hA b hb he
  have hfit : DegreesFit (degree A) b (plantedEdges q E) := he ▸ degreesFit_blockEdges A b
  have hDu := equation66 b (degree A) E hb hfit
  -- `2E/q = k (N/q)`
  have h2E : 2 * E / q = k * (N / q) := by
    rw [← hkE]
    conv_lhs => rw [← hqn]
    rw [mul_left_comm, Nat.mul_div_cancel_left _ hq]
  -- the prior conditioned on the degree counts is `q(k n, n)^{-q}`, `n = N/q`: each group has
  -- its `n` nodes at the degree `k`
  have hcount : ∀ r d, degreeCount (degree A) b r d = if d = k then N / q else 0 := by
    intro r d
    unfold degreeCount
    split_ifs with h
    · subst h
      simp only [hk, and_true]
      exact hb r
    · simp only [hk]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _ hi
      exact h hi.2.symm
  have hDd : degreePrior .distributed (plantedEdges q E) b (degree A) =
      ((restrictedPartitionCount (k * (N / q)) (N / q) : ℕ) : ℝ)⁻¹ ^ q := by
    unfold degreePrior
    rw [ite_eq_left hfit]
    simp only [edgeTotal_plantedEdges_eq, hb, h2E, hcount]
    have hprod : ∏ d ∈ range (k * (N / q) + 1),
        (((if d = k then N / q else 0)! : ℕ) : ℝ) = ((N / q)! : ℝ) := by
      rw [prod_eq_single k (fun d _ hd => by simp [hd]) (fun hk' => by
        exfalso; exact hk' (mem_range.2 (by nlinarith)))]
      simp
    simp only [hprod]
    rw [prod_const, card_univ, Fintype.card_fin]
    have : ((N / q)! : ℝ) ≠ 0 := by positivity
    congr 1
    field_simp
  have hqpos : 1 ≤ restrictedPartitionCount (k * (N / q)) (N / q) := by
    rw [show restrictedPartitionCount (k * (N / q)) (N / q) =
      Nat.partitionNumberAtMost (k * (N / q)) (N / q) from rfl,
      ← Nat.partitionNumberAtMost_one_right (k * (N / q))]
    exact Nat.partitionNumberAtMost_mono_right _ hn
  have hqposR : (0 : ℝ) < ((restrictedPartitionCount (k * (N / q)) (N / q) : ℕ) : ℝ) := by
    exact_mod_cast hqpos
  have hDdpos : (0 : ℝ) < ((restrictedPartitionCount (k * (N / q)) (N / q) : ℕ) : ℝ)⁻¹ ^ q := by
    positivity
  have hmc : (0 : ℝ) < Nat.multichoose (N / q) (2 * E / q) := by
    exact_mod_cast multichoose_pos hn
  have hDupos : (0 : ℝ) < ((Nat.multichoose (N / q) (2 * E / q) : ℕ) : ℝ)⁻¹ ^ q := by positivity
  -- the joint of the uniform prior is positive
  have hpos : 0 < flatJoint .uniform E A b := by
    obtain ⟨m, rfl⟩ := hE
    have hxi : (∏ i, ((degree A i)! : ℝ)) /
        ((∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ)) = xi A := rfl
    have h2m : 2 * (q * m) / q = 2 * m := by
      rw [mul_left_comm, Nat.mul_div_cancel_left _ hq]
    unfold flatJoint
    rw [he, equation63 A hA b (q * m) he, hDu, equation65 q (q * m) (dvd_mul_right q m),
      equation64 b hb, hxi, h2m, Nat.doubleFactorial_two_mul]
    have h5 := xi_pos A
    have h1 : (0 : ℝ) < Nat.multichoose (N / q) (2 * m) := by exact_mod_cast multichoose_pos hn
    have hM1 : 1 ≤ q * (q + 1) / 2 := by
      have : 2 ≤ q * (q + 1) := by nlinarith
      omega
    have h2 : (0 : ℝ) < Nat.multichoose (q * (q + 1) / 2) (q * m) := by
      exact_mod_cast multichoose_pos hM1
    have h3 : (0 : ℝ) < (N - 1).choose (q - 1) := by exact_mod_cast Nat.choose_pos (by omega)
    have h4 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  -- the two joints differ by the degree priors
  have hrel : flatJoint .distributed E A b *
      degreePrior .uniform (plantedEdges q E) b (degree A) =
      flatJoint .uniform E A b * degreePrior .distributed (plantedEdges q E) b (degree A) := by
    unfold flatJoint
    rw [he]
    ring
  rw [hDu, hDd] at hrel
  have hd : flatJoint .distributed E A b = flatJoint .uniform E A b *
      ((restrictedPartitionCount (k * (N / q)) (N / q) : ℕ) : ℝ)⁻¹ ^ q /
      ((Nat.multichoose (N / q) (2 * E / q) : ℕ) : ℝ)⁻¹ ^ q :=
    (eq_div_iff hDupos.ne').2 hrel
  rw [hd, Real.log_div (by positivity) hDupos.ne', Real.log_mul hpos.ne' hDdpos.ne', hu]
  have hlogDd : Real.log (((restrictedPartitionCount (k * (N / q)) (N / q) : ℕ) : ℝ)⁻¹ ^ q) =
      plantedLogRegularDegreePrior k N q := by
    rw [Real.log_pow, Real.log_inv, plantedLogRegularDegreePrior, Nat.floor_div_eq_div]
    ring
  have hlogDu : Real.log (((Nat.multichoose (N / q) (2 * E / q) : ℕ) : ℝ)⁻¹ ^ q) =
      plantedLogDegreePrior N E q := by
    have hNq : (N : ℝ) / q = ((N / q : ℕ) : ℝ) := (Nat.cast_div ⟨_, hqn.symm⟩ hqR).symm
    have h2Eq : 2 * (E : ℝ) / q = ((2 * E / q : ℕ) : ℝ) := by
      rw [Nat.cast_div (hE.trans (dvd_mul_left E 2)) hqR]
      push_cast
      ring
    rw [Real.log_pow, Real.log_inv, plantedLogDegreePrior, hNq, h2Eq,
      realLogMultichoose_natCast hn]
    ring
  rw [hlogDd, hlogDu]
  have hEk : (E : ℝ) = (k : ℝ) * N / 2 := by
    have := congrArg (Nat.cast (R := ℝ)) hkE
    push_cast at this
    linarith
  simp only [plantedRegularLogJoint, plantedFlatLogJoint]
  rw [← hEk]
  ring

/-- The sum of two errors with the properties of `SqrtNError` has them. -/
private theorem SqrtNError.add {ι : Type*} {l : Filter ι} {N : ι → ℝ} {ε₁ ε₂ : ι → ℝ → ℝ}
    (h₁ : SqrtNError l N ε₁) (h₂ : SqrtNError l N ε₂) :
    SqrtNError l N fun i t => ε₁ i t + ε₂ i t where
  small b hb η hη := by
    filter_upwards [h₁.small b hb (η / 2) (by positivity), h₂.small b hb (η / 2) (by positivity)]
      with i h1 h2 t ht1 htb
    linarith [h1 t ht1 htb, h2 t ht1 htb]
  bdd := by
    obtain ⟨c₁, h1⟩ := h₁.bdd
    obtain ⟨c₂, h2⟩ := h₂.bdd
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h1, h2] with i h1 h2 t ht1 htN
    linarith [h1 t ht1 htN, h2 t ht1 htN]

/-- The error `c √(q N)` is `o(N)` for `q = O(√N)` (it is `O(N^{3/4})`) and `O(N)` for `q ≤ N`. -/
private theorem sqrtNError_sqrt {ι : Type*} {l : Filter ι} {N : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hN : Tendsto N l atTop) : SqrtNError l N fun i t => c * √(t * N i) where
  small b hb η hη := by
    have hlim : Tendsto (fun i => √(N i)) l atTop := Real.tendsto_sqrt_atTop.comp hN
    filter_upwards [hlim.eventually_ge_atTop (c ^ 2 * b / η ^ 2), hN.eventually_gt_atTop 0]
      with i hi hN0 t ht1 htb
    have hs : 0 < √(N i) := Real.sqrt_pos.2 hN0
    have hss : √(N i) * √(N i) = N i := Real.mul_self_sqrt hN0.le
    have h1 : c ^ 2 * b ≤ η ^ 2 * √(N i) := by
      rw [div_le_iff₀ (by positivity)] at hi; linarith
    have h2 : c ^ 2 * (t * N i) ≤ (η * N i) ^ 2 := by
      have : c ^ 2 * (t * N i) ≤ c ^ 2 * (b * √(N i) * N i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htb hN0.le) (by positivity)
      have h3 : c ^ 2 * (b * √(N i) * N i) ≤ η ^ 2 * √(N i) * √(N i) * N i := by
        have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ √(N i) * N i)
        nlinarith
      rw [mul_assoc (η ^ 2), hss] at h3
      nlinarith
    calc c * √(t * N i) = √(c ^ 2 * (t * N i)) := by
          rw [Real.sqrt_mul (sq_nonneg c) (t * N i), Real.sqrt_sq hc]
      _ ≤ √((η * N i) ^ 2) := Real.sqrt_le_sqrt h2
      _ = η * N i := Real.sqrt_sq (by positivity)
  bdd := by
    refine ⟨c, ?_⟩
    filter_upwards [hN.eventually_gt_atTop 0] with i hN0 t ht1 htN
    calc c * √(t * N i) ≤ c * √(N i * N i) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) hc
      _ = c * N i := by rw [Real.sqrt_mul_self hN0.le]

/-- The uniform degree prior in the sharp form: `|ln P(k | e, b) - c₂(N, E)| ≤ 26 (q ln((N + E)/q + 2)
+ ln(N + E))`, `c₂ = -(N + 2E) ln(N + 2E) + 2E ln(2E) + N ln N`. -/
private theorem planted_degree_sharp {N E q : ℝ} (hN : 2 ≤ N) (hE : 0 ≤ E) (hq : 1 ≤ q)
    (hqN : q ≤ N / 2) :
    |plantedLogDegreePrior N E q -
        (-((N + 2 * E) * Real.log (N + 2 * E)) + 2 * E * Real.log (2 * E) + N * Real.log N)| ≤
      26 * sec5Err N E q := by
  have hq0 : 0 < q := by linarith
  have h2 := plantedLogDegreePrior_approx (N := N) hE hq (by linarith)
  set Λ := Real.log ((N + E) / q + 2) with hΛ
  have hNq : 2 ≤ N / q := by rw [le_div_iff₀ hq0]; linarith
  have hEq : 0 ≤ E / q := by positivity
  have hΛ1 : 1 ≤ 2 * Λ := by
    have : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by
      have : 0 ≤ (N + E) / q := by positivity
      linarith)
    have := Real.log_two_gt_d9
    linarith
  have hl2 : Real.log (N / q + 2 * E / q + 1) ≤ 2 * Λ := by
    refine log_le_two_mul_log (by positivity) ?_
    have h4 : (N + E) / q = N / q + E / q := by ring
    rw [h4, mul_div_assoc]
    nlinarith
  have hℓ : 0 ≤ Real.log (N + E) := Real.log_nonneg (by linarith)
  have m2 : q * (8 * Real.log (N / q + 2 * E / q + 1) + 5) ≤ q * (26 * Λ) :=
    mul_le_mul_of_nonneg_left (by linarith) hq0.le
  rw [sec5Err]
  nlinarith

/-- The prior conditioned on the degree counts of a regular network is between `-c √(q N)` and `0`,
`c = π √(2k̄/3)`: `1 ≤ q(m, n) ≤ p(m) ≤ e^{π √(2m/3)}` with `m = k̄ ⌊N/q⌋ ≤ k̄ N/q`. -/
private theorem abs_plantedLogRegularDegreePrior_le {k : ℕ} {N q : ℝ} (hN : 0 ≤ N) (hq : 0 < q) :
    |plantedLogRegularDegreePrior k N q| ≤ Real.pi * √(2 * k / 3) * √(q * N) := by
  set n := ⌊N / q⌋₊ with hn
  set c := restrictedPartitionCount (k * n) n with hc
  have hlog0 : 0 ≤ Real.log (c : ℝ) := Real.log_natCast_nonneg c
  have hlog1 : Real.log (c : ℝ) ≤ Real.pi * √(2 * ((k * n : ℕ) : ℝ) / 3) := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; positivity
    have hle : (c : ℝ) ≤ Real.exp (Real.pi * √(2 * ((k * n : ℕ) : ℝ) / 3)) :=
      Nat.partitionNumberAtMost_le_exp (k * n) n
    calc Real.log (c : ℝ) ≤ Real.log (Real.exp (Real.pi * √(2 * ((k * n : ℕ) : ℝ) / 3))) :=
          Real.log_le_log (by exact_mod_cast h) hle
      _ = _ := Real.log_exp _
  have hnN : (n : ℝ) ≤ N / q := Nat.floor_le (by positivity)
  have h2 : √(2 * ((k * n : ℕ) : ℝ) / 3) ≤ √(2 * k * N / (3 * q)) := by
    refine Real.sqrt_le_sqrt ?_
    push_cast
    have : (k : ℝ) * n ≤ k * (N / q) := mul_le_mul_of_nonneg_left hnN (Nat.cast_nonneg k)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have e : (k : ℝ) * (N / q) * q = k * N := by field_simp
    nlinarith
  have h3 : q * √(2 * k * N / (3 * q)) = √(2 * k / 3) * √(q * N) := by
    rw [← Real.sqrt_mul (by positivity), show q = √(q ^ 2) from (Real.sqrt_sq hq.le).symm,
      ← Real.sqrt_mul (by positivity), Real.sqrt_sq hq.le]
    congr 1
    field_simp
  rw [plantedLogRegularDegreePrior, abs_neg, abs_mul, abs_of_pos hq, abs_of_nonneg hlog0]
  calc q * Real.log (c : ℝ) ≤ q * (Real.pi * √(2 * k * N / (3 * q))) :=
        mul_le_mul_of_nonneg_left (hlog1.trans (mul_le_mul_of_nonneg_left h2 Real.pi_pos.le))
          hq.le
    _ = Real.pi * (q * √(2 * k * N / (3 * q))) := by ring
    _ = _ := by rw [h3]; ring

/-- **Sec. V** (`peixoto2017:sec5:variants`), the uniform hyperprior of the degrees. "Using the
uniform hyperpriors for the degree sequences also has no effect on this limitation": for a planted
network whose nodes all have the degree `k̄ > 2` (`E = k̄N/2`), with the prior conditioned on the
degree counts (Eqs. (27)-(29)) in place of the uniform prior of the degrees, along any filter on
which `N → ∞`, every maximizer `q*` of the log-joint over `q ∈ [1, N/2]` satisfies
`q*/√N → x(k̄)`, the solution of Eq. (70): `B_max = x(k̄) √N`, as with the uniform prior
(`equation69`).

The reading is for regular degree sequences. The prior of Eqs. (27)-(29) depends on the degree
counts of each group, which the planted model of Sec. V leaves free, so that the log-joint at `q`
merged groups is a function of `N`, `E` and `q` only once the counts of every merged group are
fixed; with all degrees equal to `k̄`, the factor `∏_d η_d!/n_r!` is `1` at every `q` and the
prior is `q(k̄ N/q, N/q)^{-q}`. Its logarithm lies between `-π √(2k̄/3) √(qN)` and `0`
(`q(m, n) ≤ p(m) ≤ e^{π √(2m/3)}`): it varies with `q` by `O(√(qN))`, `O(N^{3/4})` at `q ~ √N`,
below the terms of order `N` that fix `x(k̄)`; the uniform prior that it replaces depends on `q`
only through terms of order `q ln N`. The maximizer approaches `x(k̄) √N` slowly, with a relative
error of order `N^{-1/4}`. Numbers, with the exact `q(m, n)`: at `k̄ = 10`,
`q*/√N = 1.429, 1.478, 1.515` at `N = 10⁴, 10⁵, 10⁶`, and with `ln q(k̄ n, n)` replaced by the
Hardy-Ramanujan value of `ln p(k̄ n)` at `n = N/q` (which gives `1.515` at `N = 10⁶`),
`1.5528, 1.5657, 1.5700, 1.5717` at `N = 10⁸, 10¹⁰, 10¹², 10¹⁶`, against `x(10) = 1.57194`; at
`k̄ = 3`, `0.343, 0.371, 0.388` (exact), then `0.4054, 0.4112, 0.4131, 0.4138`, against
`x(3) = 0.41392`.

Proof: as for `equation69`, the log-joint being that of the uniform prior with the degree prior
replaced: the uniform degree prior is a constant up to `O(q ln((N + E)/q + 2))`, and the prior
conditioned on the degree counts is between `-π √(2k̄/3) √(qN)` and `0` (`q(m, n) ≤ p(m)` and the
elementary bound `p(m) ≤ e^{π √(2m/3)}`), an error `o(N)` for `q = O(√N)` and `O(N)` up to
`q = N/2`. -/
theorem sec5_variants_regular {ι : Type*} {l : Filter ι} {k : ℕ} (hk : 2 < k) {x : ℝ}
    (hx : 0 < x) (hx70 : (k : ℝ) - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / k))
    {N q : ι → ℝ} (hN : Tendsto N l atTop)
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedRegularLogJoint k (N i)) (Set.Icc 1 (N i / 2)) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 x) := by
  set E : ι → ℝ := fun i => (k : ℝ) * N i / 2 with hEdef
  have hkR : (2 : ℝ) < k := by exact_mod_cast hk
  have hE : Tendsto (fun i => E i / N i) l (𝓝 ((k : ℝ) / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with i hi
    simp only [hEdef]
    field_simp
  obtain ⟨K, hK0, hK⟩ := equation68_sharp
  set cP := Real.pi * √(2 * k / 3) with hcP
  have hcP0 : 0 ≤ cP := by positivity
  have hsetup : SqrtNSetup l N E (fun i => plantedLogJointConst (N i) (E i) -
      (-((N i + 2 * E i) * Real.log (N i + 2 * E i)) + 2 * E i * Real.log (2 * E i) +
        N i * Real.log (N i))) (fun i => plantedRegularLogJoint k (N i))
      (fun i t => (K + 26) * sec5Err (N i) (E i) t + cP * √(t * N i)) flatProfile := by
    filter_upwards [hN.eventually_ge_atTop 2] with i hN2
    intro t ht1 htN
    have hN0 : 0 < N i := by linarith
    have hE0 : 0 ≤ E i := by simp only [hEdef]; positivity
    rw [← plantedLogJointApprox_scale hN0 hE0 (by linarith)]
    have a : |plantedFlatLogJoint (N i) (E i) t - plantedLogJointConst (N i) (E i) -
        plantedLogJointApprox (N i) (E i) t| ≤ K * sec5Err (N i) (E i) t :=
      hK (N i) (E i) t hN2 hE0 ht1 htN
    have b := planted_degree_sharp hN2 hE0 ht1 htN
    have c := abs_plantedLogRegularDegreePrior_le (k := k) hN0.le (by linarith : (0 : ℝ) < t)
    have e : plantedRegularLogJoint k (N i) t - (plantedLogJointConst (N i) (E i) -
        (-((N i + 2 * E i) * Real.log (N i + 2 * E i)) + 2 * E i * Real.log (2 * E i) +
          N i * Real.log (N i))) - plantedLogJointApprox (N i) (E i) t =
        (plantedFlatLogJoint (N i) (E i) t - plantedLogJointConst (N i) (E i) -
          plantedLogJointApprox (N i) (E i) t) -
        (plantedLogDegreePrior (N i) (E i) t -
          (-((N i + 2 * E i) * Real.log (N i + 2 * E i)) + 2 * E i * Real.log (2 * E i) +
            N i * Real.log (N i))) + plantedLogRegularDegreePrior k (N i) t := by
      simp only [plantedRegularLogJoint, plantedFlatLogJoint, hEdef]
      ring
    rw [e]
    have hcPt : |plantedLogRegularDegreePrior k (N i) t| ≤ cP * √(t * N i) := c
    calc _ ≤ |plantedFlatLogJoint (N i) (E i) t - plantedLogJointConst (N i) (E i) -
            plantedLogJointApprox (N i) (E i) t - (plantedLogDegreePrior (N i) (E i) t -
              (-((N i + 2 * E i) * Real.log (N i + 2 * E i)) + 2 * E i * Real.log (2 * E i) +
                N i * Real.log (N i)))| + |plantedLogRegularDegreePrior k (N i) t| :=
          abs_add_le _ _
      _ ≤ _ := by
        have := abs_sub (plantedFlatLogJoint (N i) (E i) t - plantedLogJointConst (N i) (E i) -
            plantedLogJointApprox (N i) (E i) t) (plantedLogDegreePrior (N i) (E i) t -
              (-((N i + 2 * E i) * Real.log (N i + 2 * E i)) + 2 * E i * Real.log (2 * E i) +
                N i * Real.log (N i)))
        nlinarith
  have hε : SqrtNError l N fun i t => (K + 26) * sec5Err (N i) (E i) t + cP * √(t * N i) := by
    refine SqrtNError.add (ε₁ := fun i t => (K + 26) * sec5Err (N i) (E i) t)
      (ε₂ := fun i t => cP * √(t * N i)) ?_ (sqrtNError_sqrt hcP0 hN)
    refine sqrtNError_of_le (K := K + 26) (by linarith : (0 : ℝ) < k / 2) (by linarith) hN hE
      ?_ ?_
    · filter_upwards [hN.eventually_ge_atTop 2] with i hN2 t ht1
      have hE0 : 0 ≤ E i := by simp only [hEdef]; positivity
      exact mul_le_mul_of_nonneg_left (sec5Err_le_log (by linarith) ht1) (by linarith)
    · filter_upwards [hN.eventually_ge_atTop 2] with i hN2 t ht1 htN
      have hE0 : 0 ≤ E i := by simp only [hEdef]; positivity
      exact mul_le_mul_of_nonneg_left (sec5Err_le_linear (by linarith) (by linarith))
        (by linarith)
  exact sqrtN_tendsto (U := fun i => N i / 2) (by linarith) hx
    (flatProfile_sqrtNProfile (by linarith))
    (fun s hs hsx => flatProfile_lt_of_ne hkR hx hx70 hs hsx)
    hN hE hsetup hε (Eventually.of_forall fun i => le_rfl) (eventually_mul_sqrt_le hN x) hq

/-! ## Eqs. (72)-(73): the uniform hierarchy -/

/-! ### The levels of the uniform hierarchy at a real number of groups -/

/-- `m' = σ(σ+1)/2` as a real number is the natural number `σ(σ+1)/2`. -/
private theorem cast_mul_succ_div_two (σ : ℕ) :
    (((σ * (σ + 1) / 2 : ℕ)) : ℝ) = (σ : ℝ) * (σ + 1) / 2 := by
  rw [Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_succ_self σ)) two_ne_zero]
  push_cast
  ring

/-- `ln Γ(y + n) = ln Γ(y) + ∑_{j < n} ln(y + j)` for `y > 0`. -/
private theorem log_Gamma_add_nat {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Real.log (Real.Gamma (y + n)) = Real.log (Real.Gamma y) + ∑ j ∈ range n, Real.log (y + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity),
      Real.log_mul (by positivity) (Real.Gamma_pos_of_pos (by positivity)).ne', ih, sum_range_succ]
    ring

/-- `ln n! = ∑_{j < n} ln(1 + j)`. -/
private theorem log_factorial_eq_sum (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ j ∈ range n, Real.log (1 + j) := by
  rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
    Real.log_prod (fun j _ => by positivity)]
  push_cast
  exact sum_congr rfl fun j _ => by ring_nf

/-- The multiset coefficient `((m  x))` at a natural `m ≥ 1` and a real `x ≥ 0`:
`ln ((m  x)) = ∑_{j < m - 1} ln(x + 1 + j) - ln (m - 1)!`, by `Γ(y + 1) = y Γ(y)`. -/
private theorem realLogMultichoose_natCast_left {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    realLogMultichoose m x =
      ∑ j ∈ range (m - 1), Real.log (x + 1 + j) - Real.log ((m - 1)! : ℝ) := by
  have hm1 : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm]; simp
  rw [realLogMultichoose, realLogChoose,
    show (m : ℝ) + x - 1 - x = ((m - 1 : ℕ) : ℝ) by rw [← hm1]; ring,
    realLogFactorial_natCast, realLogFactorial, realLogFactorial,
    show (m : ℝ) + x - 1 + 1 = (x + 1) + ((m - 1 : ℕ) : ℝ) by rw [← hm1]; ring,
    log_Gamma_add_nat (by linarith)]
  ring

/-- `0 ≤ ln ((m  x)) ≤ (m - 1) ln(x + m)` for a natural `m ≥ 1` and `x ≥ 0`. -/
private theorem realLogMultichoose_natCast_left_bounds {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : 0 ≤ x) :
    0 ≤ realLogMultichoose m x ∧ realLogMultichoose m x ≤ ((m : ℝ) - 1) * Real.log (x + m) := by
  rw [realLogMultichoose_natCast_left hm hx]
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
  constructor
  · rw [log_factorial_eq_sum, sub_nonneg]
    exact sum_le_sum fun j _ => Real.log_le_log (by positivity) (by linarith)
  · have h0 : 0 ≤ Real.log ((m - 1)! : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
    have h1 : ∑ j ∈ range (m - 1), Real.log (x + 1 + j) ≤
        ∑ j ∈ range (m - 1), Real.log (x + m) := sum_le_sum fun j hj => by
      have hj := mem_range.1 hj
      have : (j : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : j + 1 ≤ m)
      exact Real.log_le_log (by positivity) (by linarith)
    rw [sum_const, card_range, nsmul_eq_mul, hm1] at h1
    linarith

/-- `|ln ((m  x)) - (m - 1) ln x| ≤ (m - 1) ln m` for a natural `m ≥ 1` and `x ≥ 1`: the multiset
coefficient is a polynomial of degree `m - 1` in `x`. -/
private theorem abs_realLogMultichoose_natCast_left_sub_le {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : 1 ≤ x) :
    |realLogMultichoose m x - ((m : ℝ) - 1) * Real.log x| ≤ ((m : ℝ) - 1) * Real.log m := by
  rw [realLogMultichoose_natCast_left hm (by linarith), log_factorial_eq_sum]
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
  have hx0 : 0 < x := by linarith
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- each `ln(x + 1 + j) - ln x` and each `ln(1 + j)` is in `[0, ln m]`
  have h1 : ∀ j ∈ range (m - 1), 0 ≤ Real.log (x + 1 + j) - Real.log x ∧
      Real.log (x + 1 + j) - Real.log x ≤ Real.log m := by
    intro j hj
    have hj := mem_range.1 hj
    have hjm : (j : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : j + 2 ≤ m)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    constructor
    · rw [sub_nonneg]; exact Real.log_le_log hx0 (by linarith)
    · rw [← Real.log_div (by positivity) hx0.ne']
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hx0]
      nlinarith
  have h2 : ∀ j ∈ range (m - 1), 0 ≤ Real.log (1 + j) ∧ Real.log (1 + j) ≤ Real.log m := by
    intro j hj
    have hj := mem_range.1 hj
    have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : j + 1 ≤ m)
    exact ⟨Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) j; linarith),
      Real.log_le_log (by positivity) (by linarith)⟩
  have s1 := sum_le_sum fun j hj => (h1 j hj).2
  have s1' := sum_nonneg fun j hj => (h1 j hj).1
  have s2 := sum_le_sum fun j hj => (h2 j hj).2
  have s2' := sum_nonneg fun j hj => (h2 j hj).1
  rw [sum_const, card_range, nsmul_eq_mul, hm1] at s1 s2
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hm1] at s1 s1'
  rw [abs_le]
  constructor <;> linarith

/-- `|ln C(sB - 1, B - 1)| ≤ (s - 1) B (ln 2 + 1) + 6 ln(sB) + 3` for `s ≥ 2`, `B ≥ 1`: by
Stirling's formula, the leading terms `S(sB - 1) - S(B - 1) - S((s - 1)B)` are between `0` and
`(s - 1) B (ln(s/(s - 1)) + 1) ≤ (s - 1) B (ln 2 + 1)`. -/
private theorem abs_realLogChoose_mul_sub_one_le {s B : ℝ} (hs : 2 ≤ s) (hB : 1 ≤ B) :
    |realLogChoose (s * B - 1) (B - 1)| ≤ (s - 1) * B * (Real.log 2 + 1) + 6 * Real.log (s * B) + 3 := by
  have hsB : 2 ≤ s * B := by nlinarith
  have r1 := abs_realLogFactorial_sub_le' (by linarith : 0 ≤ s * B - 1) (le_refl (s * B - 1))
  have r2 := abs_realLogFactorial_sub_le' (by linarith : 0 ≤ B - 1) (by nlinarith : B - 1 ≤ s * B - 1)
  have r3 := abs_realLogFactorial_sub_le' (by nlinarith : 0 ≤ s * B - B)
    (by nlinarith : s * B - B ≤ s * B - 1)
  rw [show s * B - 1 + 1 = s * B by ring] at r1 r2 r3
  obtain ⟨b1, b2⟩ := stirlingLead_sub_bounds (by linarith : 0 ≤ B - 1) (by nlinarith : B - 1 ≤ s * B - 1)
  rw [show s * B - 1 - (B - 1) = s * B - B by ring] at b1 b2
  have hpos : 0 < s * B - B := by nlinarith
  have hL0 : Real.log (s * B - B) ≤ Real.log (s * B - 1) := Real.log_le_log hpos (by linarith)
  have hL1 : Real.log (s * B - 1) - Real.log (s * B - B) ≤ Real.log 2 := by
    rw [← Real.log_div (by linarith) hpos.ne']
    exact Real.log_le_log (div_pos (by linarith) hpos) (by rw [div_le_iff₀ hpos]; nlinarith)
  have hS : stirlingLead (s * B - B) = (s * B - B) * Real.log (s * B - B) - (s * B - B) := rfl
  have hl : 0 ≤ Real.log (s * B) := Real.log_nonneg (by linarith)
  have e : realLogChoose (s * B - 1) (B - 1) =
      (realLogFactorial (s * B - 1) - stirlingLead (s * B - 1)) -
        (realLogFactorial (B - 1) - stirlingLead (B - 1)) -
        (realLogFactorial (s * B - B) - stirlingLead (s * B - B)) +
        ((stirlingLead (s * B - 1) - stirlingLead (B - 1)) - stirlingLead (s * B - B)) := by
    rw [realLogChoose, show s * B - 1 - (B - 1) = s * B - B by ring]
    ring
  rw [e]
  have h1 := abs_le.1 r1
  have h2 := abs_le.1 r2
  have h3 := abs_le.1 r3
  rw [abs_le]
  have hsB' : (s - 1) * B = s * B - B := by ring
  constructor <;> nlinarith

/-- The factor of a level of the uniform hierarchy with `B ≥ 1` groups of `σ` groups each:
`ln P = -B ln ((m'  E/B)) - σ B ln(σ B) + O(B + ln(σ B + 1))`, `m' = σ(σ+1)/2`, uniformly in
`E ≥ 0`: the partition prior of the level is `σB ln σ! - ln(σB)! - ln C(σB - 1, B - 1) - ln(σB)`,
with Stirling's formula at `σ B`. -/
private theorem abs_logLevelFactor_add_le {σ : ℕ} (hσ : 2 ≤ σ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ E B : ℝ, 0 ≤ E → 1 ≤ B →
      |logLevelFactor E B (σ * B) +
          B * realLogMultichoose ((σ * (σ + 1) / 2 : ℕ) : ℝ) (E / B) +
          σ * B * Real.log (σ * B)| ≤ c * B + 9 * Real.log (σ * B + 1) + 4 := by
  have hσR : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hfac : 0 ≤ Real.log (σ ! : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
  refine ⟨Real.log (σ ! : ℝ) + σ + (σ - 1) * (Real.log 2 + 1), by
    have := Real.log_two_gt_d9; nlinarith, fun E B hE hB => ?_⟩
  have hB0 : 0 < B := by linarith
  have hσB : σ * B / B = σ := by field_simp
  have hsB : 2 ≤ (σ : ℝ) * B := by nlinarith
  have hch := abs_realLogChoose_mul_sub_one_le hσR hB
  have hR := abs_realLogFactorial_sub_le (by linarith : (0 : ℝ) ≤ σ * B)
  have hl : 0 ≤ Real.log ((σ : ℝ) * B) := Real.log_nonneg (by linarith)
  have hl1 : Real.log ((σ : ℝ) * B) ≤ Real.log (σ * B + 1) := Real.log_le_log (by linarith) (by linarith)
  have e : logLevelFactor E B (σ * B) +
      B * realLogMultichoose ((σ * (σ + 1) / 2 : ℕ) : ℝ) (E / B) + σ * B * Real.log (σ * B) =
      B * Real.log (σ ! : ℝ) - (realLogFactorial (σ * B) - stirlingLead (σ * B)) + σ * B -
        realLogChoose (σ * B - 1) (B - 1) - Real.log (σ * B) := by
    rw [logLevelFactor, hσB, cast_mul_succ_div_two, realLogFactorial_natCast, stirlingLead]
    ring
  rw [e]
  have h1 := abs_le.1 hR
  have h2 := abs_le.1 hch
  rw [abs_le]
  constructor <;> nlinarith

/-- The prior of the uniform hierarchy above `σ^L` planted groups, `σ^L` dividing `E`, is in
logarithm the sum over the levels of `logLevelFactor E σ^i σ^{i+1}`, `i = 0, …, L - 1`
(Eq. (71), `equation71`, with the levels numbered from the top). -/
private theorem log_hierarchyPrior_uniform {σ : ℕ} (hσ : 2 ≤ σ) (L E : ℕ) (hE : σ ^ L ∣ E) :
    Real.log (hierarchyPrior E (plantedEdges (σ ^ L) E) (uniformHierarchy σ hσ L)) =
      ∑ i ∈ range L, logLevelFactor E ((σ : ℝ) ^ i) (σ * (σ : ℝ) ^ i) := by
  obtain ⟨c, rfl⟩ := hE
  have h71 := equation71 σ hσ L (σ ^ L * c) (dvd_mul_right _ _)
  dsimp only at h71
  rw [h71, Real.log_prod fun l hl => (eq71_level hσ c (mem_Icc.1 hl).1 (mem_Icc.1 hl).2).1.ne',
    sum_congr rfl fun l hl => (eq71_level hσ c (mem_Icc.1 hl).1 (mem_Icc.1 hl).2).2]
  have hterm : ∀ l ∈ Icc 1 L, logLevelFactor ((σ ^ L * c : ℕ) : ℝ)
      (uniformLevelSize σ ((σ ^ L : ℕ) : ℝ) l) (uniformLevelSize σ ((σ ^ L : ℕ) : ℝ) (l - 1)) =
      (fun i => logLevelFactor ((σ ^ L * c : ℕ) : ℝ) ((σ : ℝ) ^ i) (σ * (σ : ℝ) ^ i)) (L - l) := by
    intro l hl
    obtain ⟨hl1, hlL⟩ := mem_Icc.1 hl
    rw [uniformLevelSize_pow hσ hlL, uniformLevelSize_pow hσ (by omega : l - 1 ≤ L),
      show L - (l - 1) = (L - l) + 1 by omega]
    push_cast
    rw [pow_succ]
    ring_nf
  rw [sum_congr rfl hterm, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_reflect (fun i => logLevelFactor ((σ ^ L * c : ℕ) : ℝ) ((σ : ℝ) ^ i)
      (σ * (σ : ℝ) ^ i)) 1 (m := L + 1) (n := L) le_rfl, Nat.sub_self, Nat.add_sub_cancel,
    Nat.Ico_zero_eq_range]

/-- `(s - 1)² ∑_{i < L} i s^i = (L - 1) s^{L+1} - L s^L + s`. -/
private theorem sq_sub_one_mul_sum_range_mul_pow (s : ℝ) (L : ℕ) :
    (s - 1) ^ 2 * ∑ i ∈ range L, (i : ℝ) * s ^ i = (L - 1) * s ^ (L + 1) - L * s ^ L + s := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `L² ≤ 4 ⋅ 2^L`. -/
private theorem sq_le_four_mul_two_pow (L : ℕ) : (L : ℝ) ^ 2 ≤ 4 * 2 ^ L := by
  have h : L ^ 2 ≤ 4 * 2 ^ L := by
    induction L with
    | zero => norm_num
    | succ L ih =>
      have := Nat.lt_two_pow_self (n := L)
      have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := pow_succ' 2 L
      nlinarith
  exact_mod_cast h

/-- **Eq. (72)** (`peixoto2017:eq72`), the cost of the uniform hierarchy in every regime. For
`σ ≥ 2` there is `K` such that for every `L` and every `E > 0` divisible by `B = σ^L`, the
hierarchical edge prior of Eq. (71) satisfies
`|ln P(e) + (σ/(σ - 1)) B ln B + ((m' - 1)/(σ - 1)) (B - 1) ln(E/B)| ≤ K B`, with
`m' = σ(σ + 1)/2`. The first term is the partition priors of the upper levels,
`∑_l ln B_{l-1}! ≈ ∑_l B_{l-1} ln B_{l-1}`; the second is the multigraph factors,
`B_l ln ((m'  Eσ^l/B)) = (m' - 1) B_l ln(Eσ^l/B) + O(B_l)`, summed with `∑_l B_l = (B - 1)/(σ - 1)`.
Numerically `(ln P(e) + …)/B` stays in `[-0.28, 0.70]` for `σ = 2` and in `[-0.76, 1.05]` for
`σ = 3`, over `B ≤ 10¹⁸` and `E` from `B` to `B^{1001}`. -/
theorem equation72_expansion {σ : ℕ} (hσ : 2 ≤ σ) :
    ∃ K : ℝ, ∀ L E : ℕ, 0 < E → σ ^ L ∣ E →
      |Real.log (hierarchyPrior E (plantedEdges (σ ^ L) E) (uniformHierarchy σ hσ L)) +
          (σ : ℝ) / (σ - 1) * (σ : ℝ) ^ L * Real.log ((σ : ℝ) ^ L) +
          ((σ : ℝ) * (σ + 1) / 2 - 1) / (σ - 1) * ((σ : ℝ) ^ L - 1) *
            Real.log (E / (σ : ℝ) ^ L)| ≤
        K * (σ : ℝ) ^ L := by
  obtain ⟨c, hc0, hc⟩ := abs_logLevelFactor_add_le hσ
  set m : ℕ := σ * (σ + 1) / 2 with hm
  have hm2 : 2 ≤ m := by
    have : 4 ≤ σ * (σ + 1) := by nlinarith
    omega
  have hmR : (m : ℝ) = (σ : ℝ) * (σ + 1) / 2 := cast_mul_succ_div_two σ
  set s : ℝ := (σ : ℝ) with hs_def
  have hs : (2 : ℝ) ≤ s := by rw [hs_def]; exact_mod_cast hσ
  have hls : 0 < Real.log s := Real.log_pos (by linarith)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  have hlm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  refine ⟨c + 13 + 36 * Real.log s + ((m : ℝ) - 1) * Real.log m +
    3 * s * ((m : ℝ) - 1) * Real.log s + s * Real.log s, fun L E hE0 hdvd => ?_⟩
  rw [log_hierarchyPrior_uniform hσ L E hdvd]
  have hsL1 : 1 ≤ s ^ L := one_le_pow₀ (by linarith)
  have hEL : s ^ L ≤ (E : ℝ) := by
    have := Nat.le_of_dvd hE0 hdvd
    rw [hs_def]
    exact_mod_cast this
  have hE0' : (0 : ℝ) < E := by linarith
  -- the error of each level, and of its multiset factor
  set u : ℕ → ℝ := fun i => logLevelFactor E (s ^ i) (s * s ^ i) +
    s ^ i * realLogMultichoose m (E / s ^ i) + s * s ^ i * Real.log (s * s ^ i) with hu_def
  set d : ℕ → ℝ := fun i => realLogMultichoose m (E / s ^ i) -
    ((m : ℝ) - 1) * Real.log (E / s ^ i) with hd_def
  have hlogL : Real.log (s ^ L + 1) ≤ 1 + L * Real.log s := by
    have h1 : Real.log (s ^ L + 1) ≤ Real.log (2 * s ^ L) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow] at h1
    have := Real.log_two_lt_d9
    linarith
  have hu : ∀ i ∈ range L, |u i| ≤ c * s ^ i + 9 * Real.log (s ^ L + 1) + 4 := by
    intro i hi
    have h := hc E (s ^ i) hE0'.le (one_le_pow₀ (by linarith))
    have h1 : s * s ^ i ≤ s ^ L := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by linarith) (mem_range.1 hi)
    have h2 := Real.log_le_log (by positivity) (by linarith : s * s ^ i + 1 ≤ s ^ L + 1)
    exact h.trans (by linarith)
  have hd : ∀ i ∈ range L, |d i| ≤ ((m : ℝ) - 1) * Real.log m := by
    intro i hi
    refine abs_realLogMultichoose_natCast_left_sub_le (by omega) ?_
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_right₀ (by linarith) (mem_range.1 hi).le).trans hEL
  -- each level factor in terms of `u`, `d`
  have hφ : ∀ i ∈ range L, logLevelFactor E (s ^ i) (s * s ^ i) =
      u i - s ^ i * d i - ((m : ℝ) - 1) * Real.log E * s ^ i +
        ((m : ℝ) - 1) * Real.log s * ((i : ℝ) * s ^ i) - s * Real.log s * ((i : ℝ) * s ^ i) -
        s * Real.log s * s ^ i := by
    intro i _
    simp only [hu_def, hd_def]
    rw [Real.log_div hE0'.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    ring
  rw [sum_congr rfl hφ]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  set G := ∑ i ∈ range L, s ^ i with hG_def
  set P := ∑ i ∈ range L, (i : ℝ) * s ^ i with hP_def
  set U := ∑ i ∈ range L, u i with hU_def
  set Dd := ∑ i ∈ range L, s ^ i * d i with hD_def
  have hG : G * (s - 1) = s ^ L - 1 := by
    rw [hG_def, geom_sum_eq (by linarith) L, div_mul_cancel₀ _ (by linarith : s - 1 ≠ 0)]
  have hP := sq_sub_one_mul_sum_range_mul_pow s L
  rw [← hP_def] at hP
  -- the bounds of the sums
  have hUb : |U| ≤ c * G + L * (9 * Real.log (s ^ L + 1) + 4) := by
    calc |U| ≤ ∑ i ∈ range L, |u i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range L, (c * s ^ i + 9 * Real.log (s ^ L + 1) + 4) := sum_le_sum hu
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum]; simp; ring
  have hDb : |Dd| ≤ ((m : ℝ) - 1) * Real.log m * G := by
    calc |Dd| ≤ ∑ i ∈ range L, |s ^ i * d i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range L, s ^ i * (((m : ℝ) - 1) * Real.log m) := sum_le_sum fun i hi => by
          rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left (hd i hi) (by positivity)
      _ = _ := by rw [← sum_mul]; ring
  have hGL : G ≤ s ^ L := by nlinarith
  have hG0 : 0 ≤ G := sum_nonneg fun i _ => by positivity
  have hLs : (L : ℝ) ≤ s ^ L := by
    have h1 : (L : ℝ) < 2 ^ L := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ L ≤ s ^ L := pow_le_pow_left₀ (by norm_num) hs L
    linarith
  have hL2 : (L : ℝ) ^ 2 ≤ 4 * s ^ L := by
    have h2 : (2 : ℝ) ^ L ≤ s ^ L := pow_le_pow_left₀ (by norm_num) hs L
    linarith [sq_le_four_mul_two_pow L]
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  -- `P - L G = (s + L (s - 1) - s^{L+1})/(s - 1)²`
  have hPLG : (s - 1) ^ 2 * (P - L * G) = s + L * (s - 1) - s ^ (L + 1) := by
    linear_combination hP - (L : ℝ) * (s - 1) * hG
  have hs1 : 1 ≤ (s - 1) ^ 2 := by nlinarith
  have hPLGb : |P - L * G| ≤ 3 * s * s ^ L := by
    have h1 : |s + L * (s - 1) - s ^ (L + 1)| ≤ 3 * s * s ^ L := by
      rw [pow_succ, abs_le]
      constructor <;> nlinarith
    calc |P - L * G| ≤ (s - 1) ^ 2 * |P - L * G| := le_mul_of_one_le_left (abs_nonneg _) hs1
      _ = |s + L * (s - 1) - s ^ (L + 1)| := by
          rw [← hPLG, abs_mul, abs_of_nonneg (sq_nonneg (s - 1))]
      _ ≤ _ := h1
  -- `s L s^L/(s - 1) - s (P + G) = s (s^L - 1)/(s - 1)²`
  have hX : (s - 1) ^ 2 * (s * L * s ^ L / (s - 1) - s * (P + G)) = s * (s ^ L - 1) := by
    have h1 : (s - 1) ^ 2 * (s * L * s ^ L / (s - 1)) = s * L * s ^ L * (s - 1) := by
      field_simp
    rw [mul_sub, h1]
    linear_combination (-s) * hP - s * (s - 1) * hG
  have hXb : |s * L * s ^ L / (s - 1) - s * (P + G)| ≤ s * s ^ L := by
    calc _ ≤ (s - 1) ^ 2 * |s * L * s ^ L / (s - 1) - s * (P + G)| :=
          le_mul_of_one_le_left (abs_nonneg _) hs1
      _ = |s * (s ^ L - 1)| := by rw [← hX, abs_mul, abs_of_nonneg (sq_nonneg (s - 1))]
      _ ≤ s * s ^ L := by rw [abs_of_nonneg (by nlinarith)]; nlinarith
  -- the identity of the remainder
  have hlogE : Real.log (E / s ^ L) = Real.log E - L * Real.log s := by
    rw [Real.log_div hE0'.ne' (by positivity), Real.log_pow]
  have hcoef : (s * (s + 1) / 2 - 1) / (s - 1) * (s ^ L - 1) = ((m : ℝ) - 1) * G := by
    have hs1ne : s - 1 ≠ 0 := by linarith
    rw [← hG, hmR]
    field_simp
  have key : U - Dd - ((m : ℝ) - 1) * Real.log E * G + ((m : ℝ) - 1) * Real.log s * P -
        s * Real.log s * P - s * Real.log s * G + s / (s - 1) * s ^ L * Real.log (s ^ L) +
        (s * (s + 1) / 2 - 1) / (s - 1) * (s ^ L - 1) * Real.log (E / s ^ L) =
      U - Dd + ((m : ℝ) - 1) * Real.log s * (P - L * G) +
        Real.log s * (s * L * s ^ L / (s - 1) - s * (P + G)) := by
    rw [hcoef, hlogE, Real.log_pow]
    ring
  rw [key]
  -- the final bound
  have hUb' : |U| ≤ (c + 13 + 36 * Real.log s) * s ^ L := by
    have hA : (L : ℝ) * Real.log (s ^ L + 1) ≤ L + L ^ 2 * Real.log s := by
      have := mul_le_mul_of_nonneg_left hlogL hL0
      have e : (L : ℝ) * (1 + L * Real.log s) = L + L ^ 2 * Real.log s := by ring
      linarith
    have hB : (L : ℝ) ^ 2 * Real.log s ≤ 4 * s ^ L * Real.log s :=
      mul_le_mul_of_nonneg_right hL2 hls.le
    have hcG : c * G ≤ c * s ^ L := mul_le_mul_of_nonneg_left hGL hc0
    have e : (L : ℝ) * (9 * Real.log (s ^ L + 1) + 4) = 9 * (L * Real.log (s ^ L + 1)) + 4 * L := by
      ring
    have e2 : (c + 13 + 36 * Real.log s) * s ^ L = c * s ^ L + 13 * s ^ L + 9 * (4 * s ^ L * Real.log s) := by
      ring
    rw [e2]
    linarith
  have hDb' : |Dd| ≤ ((m : ℝ) - 1) * Real.log m * s ^ L := by
    refine hDb.trans ?_
    exact mul_le_mul_of_nonneg_left hGL (by positivity)
  have hA0 : 0 ≤ ((m : ℝ) - 1) * Real.log s := by positivity
  calc |U - Dd + ((m : ℝ) - 1) * Real.log s * (P - L * G) +
        Real.log s * (s * L * s ^ L / (s - 1) - s * (P + G))|
      ≤ |U - Dd + ((m : ℝ) - 1) * Real.log s * (P - L * G)| +
        |Real.log s * (s * L * s ^ L / (s - 1) - s * (P + G))| := abs_add_le _ _
    _ ≤ (|U| + |Dd| + ((m : ℝ) - 1) * Real.log s * |P - L * G|) +
        Real.log s * |s * L * s ^ L / (s - 1) - s * (P + G)| := by
        rw [abs_mul (Real.log s), abs_of_pos hls]
        gcongr
        calc _ ≤ |U - Dd| + |((m : ℝ) - 1) * Real.log s * (P - L * G)| := abs_add_le _ _
          _ ≤ _ := by
            rw [abs_mul, abs_of_nonneg hA0]
            gcongr
            exact abs_sub _ _
    _ ≤ ((c + 13 + 36 * Real.log s) * s ^ L + ((m : ℝ) - 1) * Real.log m * s ^ L +
          ((m : ℝ) - 1) * Real.log s * (3 * s * s ^ L)) + Real.log s * (s * s ^ L) := by
        gcongr
    _ = _ := by ring

/-- **Eq. (72)** (`peixoto2017:eq72`), the regime where the paper's leading form holds. Along any
filter on which `B = σ^L → ∞`, `E → ∞` and `ln B/ln E → 0` (`B ≪ E^ε` for every `ε > 0`), with `B`
dividing `E`, the hierarchical edge prior of the uniform hierarchy satisfies
`ln P(e) / (B ln E) → -(m' - 1)/(σ - 1)`, `m' = σ(σ + 1)/2`, that is `-(σ + 2)/2`.

The paper states `ln P(e) ≈ -[B σ(σ + 1) ln E]/[2(σ - 1)]`, with `m'` where `(m' - 1)` belongs:
`ln ((m'  x)) = (m' - 1) ln x + O(1)` as `x → ∞`, the multiset coefficient being a polynomial of
degree `m' - 1` in `x` (`equation72_printed`). Numbers: for `σ = 3`, `B = 3^30`, the ratio is
`-1.99, -2.30, -2.45, -2.49` at `E = B², B⁵, B²⁰, B¹⁰⁰`, against `-2.5` (printed: `-3`); for
`σ = 2`, `B = 2^30`, `-1.985, -1.994, -1.9985, -1.9997`, against `-2` (printed: `-3`). -/
theorem equation72 {σ : ℕ} (hσ : 2 ≤ σ) {ι : Type*} {l : Filter ι} {L E : ι → ℕ}
    (hdvd : ∀ i, σ ^ L i ∣ E i) (hL : Tendsto L l atTop)
    (hE : Tendsto (fun i => (E i : ℝ)) l atTop)
    (hBE : Tendsto (fun i => Real.log ((σ : ℝ) ^ L i) / Real.log (E i)) l (𝓝 0)) :
    Tendsto (fun i => Real.log (hierarchyPrior (E i) (plantedEdges (σ ^ L i) (E i))
        (uniformHierarchy σ hσ (L i))) / ((σ : ℝ) ^ L i * Real.log (E i))) l
      (𝓝 (-(((σ : ℝ) * (σ + 1) / 2 - 1) / (σ - 1)))) := by
  obtain ⟨K, hK⟩ := equation72_expansion hσ
  set a : ℝ := (σ : ℝ) / (σ - 1) with ha
  set b : ℝ := ((σ : ℝ) * (σ + 1) / 2 - 1) / (σ - 1) with hb
  have hσ1 : (1 : ℝ) < σ := by exact_mod_cast (by omega : 1 < σ)
  have hB : Tendsto (fun i => (σ : ℝ) ^ L i) l atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hσ1).comp hL
  have hlnE : Tendsto (fun i => Real.log (E i)) l atTop := Real.tendsto_log_atTop.comp hE
  set P : ι → ℝ := fun i => Real.log (hierarchyPrior (E i) (plantedEdges (σ ^ L i) (E i))
    (uniformHierarchy σ hσ (L i))) with hP
  set x : ι → ℝ := fun i => Real.log ((σ : ℝ) ^ L i) / Real.log (E i) with hx
  set r : ι → ℝ := fun i => P i + a * (σ : ℝ) ^ L i * Real.log ((σ : ℝ) ^ L i) +
    b * ((σ : ℝ) ^ L i - 1) * Real.log (E i / (σ : ℝ) ^ L i) with hr
  -- the remainder over `B ln E` tends to `0`: it is at most `K/ln E`
  have hr0 : Tendsto (fun i => r i / ((σ : ℝ) ^ L i * Real.log (E i))) l (𝓝 0) := by
    have h1 : Tendsto (fun i => |K| / Real.log (E i)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlnE
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hE.eventually_gt_atTop 1] with i hi
    have hE0 : 0 < E i := by exact_mod_cast (show (0 : ℝ) < E i by linarith)
    have hl : 0 < Real.log (E i) := Real.log_pos hi
    have hBpos : 0 < (σ : ℝ) ^ L i := by positivity
    have hKi := hK (L i) (E i) hE0 (hdvd i)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hBpos hl), div_le_div_iff₀
      (mul_pos hBpos hl) hl]
    calc |r i| * Real.log (E i) ≤ K * (σ : ℝ) ^ L i * Real.log (E i) :=
          mul_le_mul_of_nonneg_right hKi hl.le
      _ ≤ |K| * ((σ : ℝ) ^ L i * Real.log (E i)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K)
            hBpos.le) (by positivity)
  have hinv : Tendsto (fun i => 1 / (σ : ℝ) ^ L i) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hB
  have hlim : Tendsto (fun i => -a * x i - b * (1 - 1 / (σ : ℝ) ^ L i) * (1 - x i) +
      r i / ((σ : ℝ) ^ L i * Real.log (E i))) l (𝓝 (-a * 0 - b * (1 - 0) * (1 - 0) + 0)) :=
    (((hBE.const_mul (-a)).sub ((((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul b).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hBE))).add hr0)
  rw [show -a * 0 - b * (1 - 0) * (1 - 0) + 0 = -b by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hE.eventually_gt_atTop 1] with i hi
  have hE0 : (0 : ℝ) < E i := by linarith
  have hl : 0 < Real.log (E i) := Real.log_pos hi
  have hBpos : 0 < (σ : ℝ) ^ L i := by positivity
  have hP' : P i = r i - a * (σ : ℝ) ^ L i * Real.log ((σ : ℝ) ^ L i) -
      b * ((σ : ℝ) ^ L i - 1) * (Real.log (E i) - Real.log ((σ : ℝ) ^ L i)) := by
    simp only [hr]
    rw [Real.log_div hE0.ne' hBpos.ne']
    ring
  change -a * x i - b * (1 - 1 / (σ : ℝ) ^ L i) * (1 - x i) +
      r i / ((σ : ℝ) ^ L i * Real.log (E i)) = P i / ((σ : ℝ) ^ L i * Real.log (E i))
  rw [hP', hx]
  field_simp
  ring

/-- **Eq. (72)** (`peixoto2017:eq72`), counterexample to the printed leading form. With
`B = σ^L` and `E = σ^{L²}` (so that `ln B/ln E = 1/L → 0`, the regime where the paper's leading
form holds), `ln P(e) / (B ln E)` does not tend to the paper's `-σ(σ + 1)/(2(σ - 1))`; it tends to
`-(σ + 2)/2` (`equation72`). -/
theorem equation72_printed {σ : ℕ} (hσ : 2 ≤ σ) :
    ¬ Tendsto (fun L : ℕ => Real.log (hierarchyPrior (σ ^ (L ^ 2))
        (plantedEdges (σ ^ L) (σ ^ (L ^ 2))) (uniformHierarchy σ hσ L)) /
        ((σ : ℝ) ^ L * Real.log ((σ : ℝ) ^ (L ^ 2)))) atTop
      (𝓝 (-((σ : ℝ) * (σ + 1) / (2 * (σ - 1))))) := by
  intro h
  have hσ1 : (1 : ℝ) < σ := by exact_mod_cast (by omega : 1 < σ)
  have hE : Tendsto (fun L : ℕ => ((σ ^ (L ^ 2) : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_pow]
    exact (tendsto_pow_atTop_atTop_of_one_lt hσ1).comp (tendsto_pow_atTop two_ne_zero)
  have hBE : Tendsto (fun L : ℕ => Real.log ((σ : ℝ) ^ L) / Real.log ((σ ^ (L ^ 2) : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have hlogσ : 0 < Real.log σ := Real.log_pos hσ1
    have hev : ∀ᶠ L : ℕ in atTop,
        (L : ℝ)⁻¹ = Real.log ((σ : ℝ) ^ L) / Real.log ((σ ^ (L ^ 2) : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hL' : (0 : ℝ) < L := by exact_mod_cast hL
      rw [Nat.cast_pow, Real.log_pow, Real.log_pow]
      push_cast
      field_simp
    exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr' hev
  have h72 := equation72 hσ (L := fun L : ℕ => L) (E := fun L : ℕ => σ ^ (L ^ 2))
    (fun L => pow_dvd_pow σ (Nat.le_self_pow two_ne_zero L)) tendsto_id hE hBE
  simp only [Nat.cast_pow] at h72
  have heq := tendsto_nhds_unique h72 h
  have hσ' : (0 : ℝ) < σ - 1 := by linarith
  field_simp at heq
  linarith

/-- The depth `D = ⌈log_σ q⌉` of the uniform hierarchy above `q > 1` groups: `D ≥ 1` and
`σ^{D-1} < q ≤ σ^D`. -/
private theorem uniformHierarchyDepth_spec {σ : ℕ} (hσ : 2 ≤ σ) {q : ℝ} (hq : 1 < q) :
    1 ≤ uniformHierarchyDepth σ q ∧ (σ : ℝ) ^ (uniformHierarchyDepth σ q - 1) < q ∧
      q ≤ (σ : ℝ) ^ uniformHierarchyDepth σ q := by
  have hσ1 : (1 : ℝ) < σ := by exact_mod_cast (by omega : 1 < σ)
  have hlog : 0 < Real.logb σ q := Real.logb_pos hσ1 hq
  have hD1 : 1 ≤ uniformHierarchyDepth σ q := Nat.one_le_ceil_iff.2 hlog
  refine ⟨hD1, ?_, ?_⟩
  · have h1 : (uniformHierarchyDepth σ q : ℝ) < Real.logb σ q + 1 :=
      Nat.ceil_lt_add_one hlog.le
    have h2 : (((uniformHierarchyDepth σ q - 1 : ℕ) : ℝ)) < Real.logb σ q := by
      rw [Nat.cast_sub hD1]; push_cast; linarith
    have := (Real.lt_logb_iff_rpow_lt hσ1 (by linarith)).1 h2
    rwa [Real.rpow_natCast] at this
  · have h1 : Real.logb σ q ≤ uniformHierarchyDepth σ q := Nat.le_ceil _
    have := (Real.logb_le_iff_le_rpow hσ1 (by linarith)).1 h1
    rwa [Real.rpow_natCast] at this

/-- The prior of the uniform hierarchy above `q > 1` groups, level by level: the `D - 1` levels of
`B_l = q/σ^l` groups made of `σ` groups each, `l = 1, …, D - 1`, and the top level, which merges the
`q/σ^{D-1} ∈ (1, σ]` groups left into one. -/
private theorem logUniformHierarchyPrior_eq_levels {σ : ℕ} (hσ : 2 ≤ σ) {E q : ℝ} (hq : 1 < q) :
    logUniformHierarchyPrior σ E q =
      ∑ j ∈ range (uniformHierarchyDepth σ q - 1),
          logLevelFactor E (q / (σ : ℝ) ^ (j + 1)) (σ * (q / (σ : ℝ) ^ (j + 1))) +
        logLevelFactor E 1 (q / (σ : ℝ) ^ (uniformHierarchyDepth σ q - 1)) := by
  obtain ⟨hD1, hlow, hupp⟩ := uniformHierarchyDepth_spec hσ hq
  have hσ1 : (1 : ℝ) < σ := by exact_mod_cast (by omega : 1 < σ)
  have hσ0 : (0 : ℝ) < σ := by linarith
  unfold logUniformHierarchyPrior
  obtain ⟨n, hn⟩ : ∃ n, uniformHierarchyDepth σ q = n + 1 := ⟨_, (Nat.sub_add_cancel hD1).symm⟩
  rw [hn] at hlow hupp ⊢
  rw [Nat.add_sub_cancel] at hlow ⊢
  rw [Finset.sum_Icc_succ_top (by omega)]
  have hge : ∀ j, j ≤ n → 1 ≤ q / (σ : ℝ) ^ j := fun j hj => by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_right₀ hσ1.le hj).trans hlow.le
  congr 1
  · rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    have h1 : uniformLevelSize σ q (1 + j) = q / (σ : ℝ) ^ (j + 1) := by
      rw [uniformLevelSize, add_comm, max_eq_left (hge (j + 1) (by omega))]
    have h2 : uniformLevelSize σ q (1 + j - 1) = σ * (q / (σ : ℝ) ^ (j + 1)) := by
      rw [show 1 + j - 1 = j by omega, uniformLevelSize, max_eq_left (hge j (by omega)), pow_succ]
      field_simp
    rw [h1, h2]
  · have h1 : uniformLevelSize σ q (n + 1) = 1 := by
      rw [uniformLevelSize, max_eq_right]
      rw [div_le_one (by positivity)]
      exact hupp
    have h2 : uniformLevelSize σ q (n + 1 - 1) = q / (σ : ℝ) ^ n := by
      rw [Nat.add_sub_cancel, uniformLevelSize, max_eq_left (hge n le_rfl)]
    rw [h1, h2]

/-- `|S(y)| ≤ y² + y + 1` for `y ≥ 0`. -/
private theorem abs_stirlingLead_le {y : ℝ} (hy : 0 ≤ y) : |stirlingLead y| ≤ y ^ 2 + y + 1 := by
  unfold stirlingLead
  rcases hy.eq_or_lt with rfl | hy0
  · simp
  have h1 := Real.log_le_sub_one_of_pos hy0
  have h2 : 1 - 1 / y ≤ Real.log y := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hy0)
    rw [Real.log_inv] at this
    rw [one_div]
    linarith
  have h3 : y - 1 ≤ y * Real.log y := by
    have := mul_le_mul_of_nonneg_left h2 hy0.le
    rwa [mul_sub, mul_one, mul_one_div_cancel hy0.ne'] at this
  have h4 : y * Real.log y ≤ y * (y - 1) := mul_le_mul_of_nonneg_left h1 hy0.le
  rw [abs_le]
  constructor <;> nlinarith

/-- The top level of the uniform hierarchy, which merges `ρ ∈ (1, σ]` groups into one:
`|ln P| ≤ C (ln(E + σ²) + 1)` for `E ≥ 1`. -/
private theorem abs_logLevelFactor_top_le {σ : ℕ} (hσ : 2 ≤ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E ρ : ℝ, 1 ≤ E → 1 < ρ → ρ ≤ σ →
      |logLevelFactor E 1 ρ| ≤ C * (Real.log (E + (σ : ℝ) ^ 2) + 1) := by
  have hσR : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
  set s : ℝ := (σ : ℝ) with hs
  refine ⟨6 + s ^ 2 + (s ^ 4 + s ^ 2 + 1) + s, by positivity, fun E ρ hE hρ1 hρσ => ?_⟩
  set A := ρ * (ρ + 1) / 2 with hA
  have hA1 : 1 < A := by nlinarith
  have hAs : A ≤ s ^ 2 := by nlinarith
  have hlog0 : 0 ≤ Real.log (E + s ^ 2) := Real.log_nonneg (by nlinarith)
  -- the factor is `-ln ((A  E)) - ln ρ`
  have e : logLevelFactor E 1 ρ = -(realLogFactorial (A + E - 1) - realLogFactorial E -
      realLogFactorial (A - 1)) - Real.log ρ := by
    rw [logLevelFactor, realLogMultichoose, realLogChoose, realLogChoose, div_one, div_one,
      show ρ * (ρ + 1) / 2 + E - 1 - E = A - 1 by rw [hA]; ring, sub_self, sub_zero,
      realLogFactorial_zero]
    ring
  rw [e]
  have r1 := abs_realLogFactorial_sub_le' (by linarith : 0 ≤ A + E - 1) (le_refl (A + E - 1))
  have r2 := abs_realLogFactorial_sub_le' (by linarith : 0 ≤ E) (by linarith : E ≤ A + E - 1)
  have r3 := abs_realLogFactorial_sub_le' (by linarith : 0 ≤ A - 1) (by linarith : A - 1 ≤ A + E - 1)
  rw [show A + E - 1 + 1 = A + E by ring] at r1 r2 r3
  have hlAE : Real.log (A + E) ≤ Real.log (E + s ^ 2) := Real.log_le_log (by linarith) (by linarith)
  obtain ⟨b1, b2⟩ := stirlingLead_sub_bounds (by linarith : 0 ≤ E) (by linarith : E ≤ E + (A - 1))
  rw [show E + (A - 1) - E = A - 1 by ring] at b1 b2
  have hl1 : 0 ≤ Real.log (E + (A - 1)) := Real.log_nonneg (by linarith)
  have hl2 : Real.log (E + (A - 1)) ≤ Real.log (E + s ^ 2) := Real.log_le_log (by linarith) (by linarith)
  have hSA := abs_stirlingLead_le (by linarith : 0 ≤ A - 1)
  have hlρ : 0 ≤ Real.log ρ := Real.log_nonneg hρ1.le
  have hlρ' : Real.log ρ ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hS1 : |stirlingLead (A + E - 1) - stirlingLead E| ≤ s ^ 2 * (Real.log (E + s ^ 2) + 1) := by
    rw [show A + E - 1 = E + (A - 1) by ring, abs_le]
    constructor <;> nlinarith
  have hA2 : (A - 1) ^ 2 + (A - 1) + 1 ≤ s ^ 4 + s ^ 2 + 1 := by nlinarith
  have e2 : -(realLogFactorial (A + E - 1) - realLogFactorial E - realLogFactorial (A - 1)) -
      Real.log ρ = -((realLogFactorial (A + E - 1) - stirlingLead (A + E - 1)) -
        (realLogFactorial E - stirlingLead E) - (realLogFactorial (A - 1) - stirlingLead (A - 1))) -
      (stirlingLead (A + E - 1) - stirlingLead E) + stirlingLead (A - 1) - Real.log ρ := by ring
  rw [e2]
  have k1 := abs_le.1 r1
  have k2 := abs_le.1 r2
  have k3 := abs_le.1 r3
  have k4 := abs_le.1 hS1
  have k5 := abs_le.1 hSA
  rw [abs_le]
  constructor <;> nlinarith

/-- `(ln y)² ≤ 4 y` for `y ≥ 1`. -/
private theorem log_sq_le_four_mul {y : ℝ} (hy : 1 ≤ y) : Real.log y ^ 2 ≤ 4 * y := by
  have hs : 0 < √y := Real.sqrt_pos.2 (by linarith)
  have h1 : Real.log y = 2 * Real.log √y := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h2 := Real.log_le_sub_one_of_pos hs
  have h3 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h4 : √y ^ 2 = y := Real.sq_sqrt (by linarith)
  nlinarith

/-- `n ≤ 2 ln q` when `2 ≤ s` and `s^n < q`. -/
private theorem natCast_le_two_mul_log {s q : ℝ} {n : ℕ} (hs : 2 ≤ s) (hlow : s ^ n < q) :
    (n : ℝ) ≤ 2 * Real.log q := by
  have h1 : (2 : ℝ) ^ n ≤ s ^ n := pow_le_pow_left₀ (by norm_num) hs n
  have h2 : (n : ℝ) * Real.log 2 < Real.log q := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) (by linarith)
  have h3 := Real.log_two_gt_d9
  have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- `(∑_{j < n} x^j)(1 - x) = 1 - x^n` for `x < 1`. -/
private theorem geom_sum_mul_one_sub {x : ℝ} (hx1 : x < 1) (n : ℕ) :
    (∑ j ∈ range n, x ^ j) * (1 - x) = 1 - x ^ n := by
  rw [geom_sum_eq (by linarith) n, div_mul_eq_mul_div, div_eq_iff (by linarith : x - 1 ≠ 0)]
  ring

/-- `∑_{j < n} j x^j ≤ 2` for `0 < x ≤ 1/2`. -/
private theorem sum_range_mul_pow_le_two {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ range n, (j : ℝ) * x ^ j ≤ 2 := by
  have h := sq_sub_one_mul_sum_range_mul_pow x n
  set P := ∑ j ∈ range n, (j : ℝ) * x ^ j
  have hxn : 0 ≤ x ^ n := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ((n : ℝ) - 1) * x ^ (n + 1) - n * x ^ n ≤ 0 := by
    rw [pow_succ]
    have : ((n : ℝ) - 1) * x ≤ n := by nlinarith
    nlinarith
  have h2 : (x - 1) ^ 2 * P ≤ x := by linarith
  have h3 : 1 / 4 ≤ (x - 1) ^ 2 := by nlinarith
  have hP0 : 0 ≤ P := sum_nonneg fun j _ => by positivity
  nlinarith

/-- The Stirling errors of the levels, summed: `∑_j |u_j| ≤ (c + 160) q` when
`|u_j| ≤ c B_j + 9 ln(q + 1) + 4`, `∑_j B_j ≤ q` and `n ≤ 2 ln q`. -/
private theorem abs_sum_level_errors_le {n : ℕ} {u B : ℕ → ℝ} {c q : ℝ} (hc : 0 ≤ c)
    (hq : 1 ≤ q) (hu : ∀ j ∈ range n, |u j| ≤ c * B j + 9 * Real.log (q + 1) + 4)
    (hB : ∑ j ∈ range n, B j ≤ q) (hn : (n : ℝ) ≤ 2 * Real.log q) :
    |∑ j ∈ range n, u j| ≤ (c + 160) * q := by
  have hlq : Real.log q ≤ Real.log (q + 1) := Real.log_le_log (by linarith) (by linarith)
  have hsq := log_sq_le_four_mul (by linarith : 1 ≤ q + 1)
  have hl1 : Real.log (q + 1) ≤ q + 1 :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hl0 : 0 ≤ Real.log (q + 1) := Real.log_nonneg (by linarith)
  have h2 : (n : ℝ) * (9 * Real.log (q + 1) + 4) ≤
      2 * Real.log (q + 1) * (9 * Real.log (q + 1) + 4) :=
    mul_le_mul_of_nonneg_right (hn.trans (by linarith)) (by positivity)
  have h3 : 2 * Real.log (q + 1) * (9 * Real.log (q + 1) + 4) ≤ 160 * q := by nlinarith
  calc |∑ j ∈ range n, u j| ≤ ∑ j ∈ range n, |u j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range n, (c * B j + 9 * Real.log (q + 1) + 4) := sum_le_sum hu
    _ = c * ∑ j ∈ range n, B j + n * (9 * Real.log (q + 1) + 4) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum]; simp; ring
    _ ≤ (c + 160) * q := by
        have := mul_le_mul_of_nonneg_left hB hc
        linarith

/-- The geometric sums of the levels: with `x = 1/s ≤ 1/2`, `G = ∑_{j<n} x^j` and
`P = ∑_{j<n} j x^j` satisfy `x G ≤ 1`, `P ≤ 2` and `G (1 - x) = 1 - x^n`. -/
private theorem hier_geom_facts {s : ℝ} (hs : 2 ≤ s) (n : ℕ) :
    0 ≤ ∑ j ∈ range n, s⁻¹ ^ j ∧ s⁻¹ * ∑ j ∈ range n, s⁻¹ ^ j ≤ 1 ∧
      0 ≤ ∑ j ∈ range n, (j : ℝ) * s⁻¹ ^ j ∧ ∑ j ∈ range n, (j : ℝ) * s⁻¹ ^ j ≤ 2 ∧
      (∑ j ∈ range n, s⁻¹ ^ j) * (1 - s⁻¹) = 1 - s⁻¹ ^ n := by
  have hx0 : 0 < s⁻¹ := by positivity
  have hx1 : s⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hG := geom_sum_mul_one_sub (by linarith : s⁻¹ < 1) n
  have hG0 : 0 ≤ ∑ j ∈ range n, s⁻¹ ^ j := sum_nonneg fun j _ => by positivity
  refine ⟨hG0, ?_, sum_nonneg fun j _ => by positivity, sum_range_mul_pow_le_two hx0 hx1 n, hG⟩
  have h1 : s⁻¹ * ∑ j ∈ range n, s⁻¹ ^ j ≤ 1 / 2 * ∑ j ∈ range n, s⁻¹ ^ j :=
    mul_le_mul_of_nonneg_right hx1 hG0
  have h2 : 0 ≤ s⁻¹ ^ n := pow_nonneg hx0.le n
  have h3 : (∑ j ∈ range n, s⁻¹ ^ j) * (1 - s⁻¹) =
      ∑ j ∈ range n, s⁻¹ ^ j - s⁻¹ * ∑ j ∈ range n, s⁻¹ ^ j := by ring
  linarith

/-- The multigraph factors of the levels of the uniform hierarchy above `q` groups, `B_j = q/s^{j+1}`:
`0 ≤ ∑_j B_j ln ((m'  E/B_j)) ≤ (s² + 2 s² ln s) (q ln(E/q + s²) + q + ln(E + s²))`, by
`ln ((m'  y)) ≤ (m' - 1) ln(y + m')` and `E/B_j + m' ≤ s^{j+1} (E/q + s²)`. -/
private theorem hier_multigraph_le {s q E : ℝ} {m : ℕ} (hs : 2 ≤ s) (hm1 : 1 ≤ m)
    (hms : (m : ℝ) ≤ s ^ 2) (hq : 1 ≤ q) (hE : 1 ≤ E) (n : ℕ) :
    0 ≤ ∑ j ∈ range n, q * s⁻¹ ^ (j + 1) * realLogMultichoose m (E / (q * s⁻¹ ^ (j + 1))) ∧
      ∑ j ∈ range n, q * s⁻¹ ^ (j + 1) * realLogMultichoose m (E / (q * s⁻¹ ^ (j + 1))) ≤
        (s ^ 2 + 2 * s ^ 2 * Real.log s) *
          (q * Real.log (E / q + s ^ 2) + q + Real.log (E + s ^ 2)) := by
  obtain ⟨hG0, hxG, hP0, hP2, -⟩ := hier_geom_facts hs n
  set x := s⁻¹ with hx_def
  set G := ∑ j ∈ range n, x ^ j with hG_def
  set P := ∑ j ∈ range n, (j : ℝ) * x ^ j with hP_def
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx_def, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hls : 0 < Real.log s := Real.log_pos (by linarith)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  have hEq : 0 ≤ E / q := by positivity
  have hT0 : 0 ≤ Real.log (E / q + s ^ 2) := Real.log_nonneg (by nlinarith)
  have hT1 : 0 ≤ Real.log (E + s ^ 2) := Real.log_nonneg (by nlinarith)
  have hterm : ∀ j ∈ range n, 0 ≤ q * x ^ (j + 1) * realLogMultichoose m (E / (q * x ^ (j + 1))) ∧
      q * x ^ (j + 1) * realLogMultichoose m (E / (q * x ^ (j + 1))) ≤
        ((m : ℝ) - 1) * (Real.log s * (q * x * (((j : ℝ) * x ^ j) + x ^ j)) +
          Real.log (E / q + s ^ 2) * (q * x * x ^ j)) := by
    intro j _
    obtain ⟨l0, l1⟩ := realLogMultichoose_natCast_left_bounds hm1
      (by positivity : 0 ≤ E / (q * x ^ (j + 1)))
    have e1 : E / (q * x ^ (j + 1)) = s ^ (j + 1) * (E / q) := by
      rw [hx_def, inv_pow]; field_simp
    have hsj : 1 ≤ s ^ (j + 1) := one_le_pow₀ (by linarith)
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hlog : Real.log (E / (q * x ^ (j + 1)) + m) ≤
        ((j : ℝ) + 1) * Real.log s + Real.log (E / q + s ^ 2) := by
      have h1 : E / (q * x ^ (j + 1)) + m ≤ s ^ (j + 1) * (E / q + s ^ 2) := by
        rw [e1]; nlinarith
      calc _ ≤ Real.log (s ^ (j + 1) * (E / q + s ^ 2)) :=
            Real.log_le_log (by rw [e1]; positivity) h1
        _ = _ := by
            rw [Real.log_mul (by positivity) (by nlinarith), Real.log_pow]
            push_cast; ring
    constructor
    · exact mul_nonneg (by positivity) l0
    · have hBpos : 0 ≤ q * x ^ (j + 1) := by positivity
      calc _ ≤ q * x ^ (j + 1) * (((m : ℝ) - 1) * Real.log (E / (q * x ^ (j + 1)) + m)) :=
            mul_le_mul_of_nonneg_left l1 hBpos
        _ ≤ q * x ^ (j + 1) * (((m : ℝ) - 1) * (((j : ℝ) + 1) * Real.log s +
            Real.log (E / q + s ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hm0) hBpos
        _ = _ := by ring
  refine ⟨sum_nonneg fun j hj => (hterm j hj).1, ?_⟩
  have hM1 : ∑ j ∈ range n, q * x ^ (j + 1) * realLogMultichoose m (E / (q * x ^ (j + 1))) ≤
      ((m : ℝ) - 1) * (Real.log s * (q * x * (P + G)) +
        Real.log (E / q + s ^ 2) * (q * x * G)) := by
    calc _ ≤ _ := sum_le_sum fun j hj => (hterm j hj).2
      _ = _ := by simp only [hP_def, hG_def, mul_sum, ← sum_add_distrib]
  have hxP : x * P ≤ 1 := by
    have := mul_le_mul hx1 hP2 hP0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have h1 : Real.log s * (q * x * (P + G)) ≤ 2 * Real.log s * q := by
    have hxPG : x * (P + G) ≤ 2 := by rw [mul_add]; linarith
    have := mul_le_mul_of_nonneg_left hxPG (by positivity : 0 ≤ Real.log s * q)
    have e : Real.log s * (q * x * (P + G)) = Real.log s * q * (x * (P + G)) := by ring
    linarith
  have h2 : Real.log (E / q + s ^ 2) * (q * x * G) ≤ q * Real.log (E / q + s ^ 2) := by
    have := mul_le_mul_of_nonneg_left hxG (by positivity : 0 ≤ q * Real.log (E / q + s ^ 2))
    have e : Real.log (E / q + s ^ 2) * (q * x * G) = q * Real.log (E / q + s ^ 2) * (x * G) := by
      ring
    linarith
  have h3 : ((m : ℝ) - 1) * (Real.log s * (q * x * (P + G)) +
      Real.log (E / q + s ^ 2) * (q * x * G)) ≤
      s ^ 2 * (2 * Real.log s * q + q * Real.log (E / q + s ^ 2)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hTq : q ≤ q * Real.log (E / q + s ^ 2) + q + Real.log (E + s ^ 2) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ q) hT0; linarith
  have h4 : s ^ 2 * (2 * Real.log s * q) ≤
      2 * s ^ 2 * Real.log s * (q * Real.log (E / q + s ^ 2) + q + Real.log (E + s ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hTq (by positivity : 0 ≤ 2 * s ^ 2 * Real.log s)
    linarith
  have h5 : s ^ 2 * (q * Real.log (E / q + s ^ 2)) ≤
      s ^ 2 * (q * Real.log (E / q + s ^ 2) + q + Real.log (E + s ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e : s ^ 2 * (2 * Real.log s * q + q * Real.log (E / q + s ^ 2)) =
      s ^ 2 * (2 * Real.log s * q) + s ^ 2 * (q * Real.log (E / q + s ^ 2)) := by ring
  have e2 : (s ^ 2 + 2 * s ^ 2 * Real.log s) *
      (q * Real.log (E / q + s ^ 2) + q + Real.log (E + s ^ 2)) =
      s ^ 2 * (q * Real.log (E / q + s ^ 2) + q + Real.log (E + s ^ 2)) +
        2 * s ^ 2 * Real.log s * (q * Real.log (E / q + s ^ 2) + q + Real.log (E + s ^ 2)) := by
    ring
  linarith

/-- The partition priors of the levels of the uniform hierarchy above `q` groups, `s^n < q ≤ s^{n+1}`:
`∑_{j<n} (q/s^j) ln(q/s^j) = q ln q G - q ln s P` is `(s/(s - 1)) q ln q` up to `(2s + 2 ln s) q`,
since `s/(s - 1) - G = (s/(s - 1)) s^{-n}` and `q s^{-n} ≤ s`. -/
private theorem hier_partition_le {s q : ℝ} {n : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q)
    (hupp : q ≤ s ^ (n + 1)) :
    |q * Real.log q * ∑ j ∈ range n, s⁻¹ ^ j - q * Real.log s * ∑ j ∈ range n, (j : ℝ) * s⁻¹ ^ j -
        s / (s - 1) * q * Real.log q| ≤ (2 * s + 2 * Real.log s) * q := by
  obtain ⟨hG0, hxG, hP0, hP2, hG⟩ := hier_geom_facts hs n
  set x := s⁻¹ with hx_def
  set G := ∑ j ∈ range n, x ^ j with hG_def
  set P := ∑ j ∈ range n, (j : ℝ) * x ^ j with hP_def
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx_def, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hls : 0 < Real.log s := Real.log_pos (by linarith)
  have ha : s / (s - 1) = 1 / (1 - x) := by rw [hx_def]; field_simp
  have ha2 : s / (s - 1) ≤ 2 := by rw [ha, div_le_iff₀ (by linarith)]; linarith
  have haG : s / (s - 1) - G = s / (s - 1) * x ^ n := by
    have hx1' : 1 - x ≠ 0 := by linarith
    rw [ha]
    field_simp
    linarith
  have hρ : q * x ^ n = q / s ^ n := by rw [hx_def, inv_pow, div_eq_mul_inv]
  have hρs : q / s ^ n ≤ s := by rw [div_le_iff₀ (by positivity), ← pow_succ']; exact hupp
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq
  have hlqq : Real.log q ≤ q := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have e : q * Real.log q * G - q * Real.log s * P - s / (s - 1) * q * Real.log q =
      -(s / (s - 1) * (q / s ^ n) * Real.log q) - q * Real.log s * P := by
    rw [← hρ]
    have : q * Real.log q * G - s / (s - 1) * q * Real.log q =
        -(q * Real.log q * (s / (s - 1) - G)) := by ring
    rw [show q * Real.log q * G - q * Real.log s * P - s / (s - 1) * q * Real.log q =
      (q * Real.log q * G - s / (s - 1) * q * Real.log q) - q * Real.log s * P by ring, this, haG]
    ring
  rw [e]
  have h1 : s / (s - 1) * (q / s ^ n) * Real.log q ≤ 2 * s * q := by
    have h0 : s / (s - 1) * (q / s ^ n) ≤ 2 * s :=
      mul_le_mul ha2 hρs (by positivity) (by norm_num)
    have := mul_le_mul h0 hlqq hlq0 (by positivity)
    linarith
  have h2 : q * Real.log s * P ≤ 2 * Real.log s * q := by
    have := mul_le_mul_of_nonneg_left hP2 (by positivity : 0 ≤ q * Real.log s)
    linarith
  have h3 : 0 ≤ s / (s - 1) * (q / s ^ n) * Real.log q := by
    have : 0 < s / (s - 1) := div_pos (by linarith) (by linarith)
    positivity
  have h4 : 0 ≤ q * Real.log s * P := by
    have : 0 ≤ q := by linarith
    positivity
  have e2 : (2 * s + 2 * Real.log s) * q = 2 * s * q + 2 * Real.log s * q := by ring
  rw [abs_le, e2]
  constructor <;> linarith

/-- **Eq. (72)** (`peixoto2017:eq72`), the uniform hierarchy at a real number of groups. For
`σ ≥ 2` there is `K` such that for `E ≥ 1` and `q ≥ 1` the prior `ln P(e)` of the uniform
hierarchy above `q` groups (`logUniformHierarchyPrior`) satisfies
`|ln P(e) + (σ/(σ - 1)) q ln q| ≤ K (q ln(E/q + σ²) + q + ln(E + σ²))`.

This is the expansion of the paper's `ln P(e)` where Eq. (73) needs it, at `q ~ N/ln N` with
`E ∝ N`, so that `E/q = O(ln q)`: there the partition priors of the upper levels lead, and the
multigraph factors, `O(q ln ln N)`, are of lower order. The leading form that the paper keeps,
`-c q ln E`, holds instead when `ln q/ln E → 0` (`equation72`, with the corrected coefficient
`c = (m' - 1)/(σ - 1)`). This bound and `equation72_expansion`, the expansion at `q = σ^L` with the
multigraph factors kept, both sum the expansion of one level (`abs_logLevelFactor_add_le`).

Proof: the partition priors of the levels cost `∑_l σ B_l ln(σ B_l) = (σ/(σ - 1)) q ln q + O(q)`
(`hier_partition_le`), the multigraph factors `∑_l B_l ln ((m'  E/B_l)) = O(q ln(E/q + σ²) + q)`
(`hier_multigraph_le`), the Stirling errors `O(q + ln² q)` (`abs_sum_level_errors_le`), and the top
level, which merges `q/σ^{D-1} ∈ (1, σ]` groups into one, `O(ln(E + σ²))`
(`abs_logLevelFactor_top_le`). -/
theorem equation72_real {σ : ℕ} (hσ : 2 ≤ σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ E q : ℝ, 1 ≤ E → 1 ≤ q →
      |logUniformHierarchyPrior σ E q + (σ : ℝ) / (σ - 1) * q * Real.log q| ≤
        K * (q * Real.log (E / q + (σ : ℝ) ^ 2) + q + Real.log (E + (σ : ℝ) ^ 2)) := by
  obtain ⟨c, hc0, hc⟩ := abs_logLevelFactor_add_le hσ
  obtain ⟨Ct, hCt0, hCt⟩ := abs_logLevelFactor_top_le hσ
  set s : ℝ := (σ : ℝ) with hs_def
  have hs : (2 : ℝ) ≤ s := by rw [hs_def]; exact_mod_cast hσ
  have hls : 0 < Real.log s := Real.log_pos (by linarith)
  set m : ℕ := σ * (σ + 1) / 2 with hm
  have hm1 : 1 ≤ m := by
    have : 2 ≤ σ * (σ + 1) := by nlinarith
    omega
  have hmR : (m : ℝ) = s * (s + 1) / 2 := cast_mul_succ_div_two σ
  have hms : (m : ℝ) ≤ s ^ 2 := by rw [hmR]; nlinarith
  refine ⟨c + 160 + s ^ 2 + 2 * s ^ 2 * Real.log s + 2 * s + 2 * Real.log s + 2 * Ct,
    by positivity, fun E q hE hq => ?_⟩
  set T := q * Real.log (E / q + s ^ 2) + q + Real.log (E + s ^ 2) with hT
  have hT0 : 0 ≤ Real.log (E / q + s ^ 2) := Real.log_nonneg (by
    have : 0 ≤ E / q := by positivity
    nlinarith)
  have hT1 : 0 ≤ Real.log (E + s ^ 2) := Real.log_nonneg (by nlinarith)
  have hTq : q ≤ T := by have := mul_nonneg (by linarith : (0 : ℝ) ≤ q) hT0; linarith
  have hTb : Real.log (E + s ^ 2) ≤ T := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ q) hT0; linarith
  rcases hq.eq_or_lt with rfl | hq1
  · have hD : uniformHierarchyDepth σ 1 = 0 := by simp [uniformHierarchyDepth]
    simp only [logUniformHierarchyPrior, hD, Real.log_one, mul_zero, add_zero]
    simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, sum_empty, abs_zero]
    positivity
  rw [logUniformHierarchyPrior_eq_levels hσ hq1]
  obtain ⟨hD1, hlow, hupp⟩ := uniformHierarchyDepth_spec hσ hq1
  rw [← hs_def] at hlow hupp ⊢
  set n := uniformHierarchyDepth σ q - 1 with hn
  have hupp' : q ≤ s ^ (n + 1) := by rw [hn, Nat.sub_add_cancel hD1]; exact hupp
  have hx0 : 0 < s⁻¹ := by positivity
  have hB : ∀ j, q / s ^ (j + 1) = q * s⁻¹ ^ (j + 1) := fun j => by
    rw [inv_pow, div_eq_mul_inv]
  have hsB : ∀ j, s * (q * s⁻¹ ^ (j + 1)) = q * s⁻¹ ^ j := fun j => by
    rw [pow_succ]; field_simp
  have hB1 : ∀ j ∈ range n, 1 ≤ q * s⁻¹ ^ (j + 1) := fun j hj => by
    rw [← hB, le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_right₀ (by linarith) (mem_range.1 hj)).trans hlow.le
  have hsBq : ∀ j, q * s⁻¹ ^ j ≤ q := fun j =>
    mul_le_of_le_one_right (by linarith) (pow_le_one₀ hx0.le (by
      rw [inv_le_one₀ (by linarith)]; linarith))
  simp only [hB]
  obtain ⟨hG0, hxG, -, -, -⟩ := hier_geom_facts hs n
  have hSB : ∑ j ∈ range n, q * s⁻¹ ^ (j + 1) ≤ q := by
    have : ∑ j ∈ range n, q * s⁻¹ ^ (j + 1) = q * (s⁻¹ * ∑ j ∈ range n, s⁻¹ ^ j) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this]
    exact mul_le_of_le_one_right (by linarith) hxG
  -- the Stirling errors of the levels
  have hU := abs_sum_level_errors_le (n := n) (B := fun j => q * s⁻¹ ^ (j + 1))
    (u := fun j => logLevelFactor E (q * s⁻¹ ^ (j + 1)) (s * (q * s⁻¹ ^ (j + 1))) +
      q * s⁻¹ ^ (j + 1) * realLogMultichoose m (E / (q * s⁻¹ ^ (j + 1))) +
      s * (q * s⁻¹ ^ (j + 1)) * Real.log (s * (q * s⁻¹ ^ (j + 1)))) hc0 hq
    (fun j hj => by
      have h := hc E (q * s⁻¹ ^ (j + 1)) (by linarith) (hB1 j hj)
      have h2 : Real.log (s * (q * s⁻¹ ^ (j + 1)) + 1) ≤ Real.log (q + 1) := by
        rw [hsB]
        exact Real.log_le_log (by positivity) (by linarith [hsBq j])
      exact h.trans (by linarith)) hSB (natCast_le_two_mul_log hs hlow)
  obtain ⟨hM0, hM⟩ := hier_multigraph_le hs hm1 hms hq hE n
  have hL := hier_partition_le (n := n) hs hq hupp'
  -- each level factor
  have hφ : ∀ j ∈ range n, logLevelFactor E (q * s⁻¹ ^ (j + 1)) (s * (q * s⁻¹ ^ (j + 1))) =
      (logLevelFactor E (q * s⁻¹ ^ (j + 1)) (s * (q * s⁻¹ ^ (j + 1))) +
        q * s⁻¹ ^ (j + 1) * realLogMultichoose m (E / (q * s⁻¹ ^ (j + 1))) +
        s * (q * s⁻¹ ^ (j + 1)) * Real.log (s * (q * s⁻¹ ^ (j + 1)))) -
      q * s⁻¹ ^ (j + 1) * realLogMultichoose m (E / (q * s⁻¹ ^ (j + 1))) -
        (q * Real.log q * s⁻¹ ^ j - q * Real.log s * ((j : ℝ) * s⁻¹ ^ j)) := by
    intro j _
    have hl : Real.log (s * (q * s⁻¹ ^ (j + 1))) = Real.log q - j * Real.log s := by
      rw [hsB, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv]
      ring
    rw [hl, hsB]
    ring
  rw [sum_congr rfl hφ, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  set U := ∑ j ∈ range n, (logLevelFactor E (q * s⁻¹ ^ (j + 1)) (s * (q * s⁻¹ ^ (j + 1))) +
    q * s⁻¹ ^ (j + 1) * realLogMultichoose m (E / (q * s⁻¹ ^ (j + 1))) +
    s * (q * s⁻¹ ^ (j + 1)) * Real.log (s * (q * s⁻¹ ^ (j + 1)))) with hU_def
  set M := ∑ j ∈ range n, q * s⁻¹ ^ (j + 1) * realLogMultichoose m (E / (q * s⁻¹ ^ (j + 1)))
    with hM_def
  set L := q * Real.log q * ∑ j ∈ range n, s⁻¹ ^ j -
    q * Real.log s * ∑ j ∈ range n, (j : ℝ) * s⁻¹ ^ j with hL_def
  -- the top level, `ρ = q/s^n ∈ (1, s]`
  have hρ1 : 1 < q / s ^ n := by rw [lt_div_iff₀ (by positivity), one_mul]; exact hlow
  have hρs : q / s ^ n ≤ s := by rw [div_le_iff₀ (by positivity), ← pow_succ']; exact hupp'
  have htop := hCt E (q / s ^ n) hE hρ1 hρs
  have htop' : |logLevelFactor E 1 (q / s ^ n)| ≤ 2 * Ct * T := by
    have := mul_le_mul_of_nonneg_left (show Real.log (E + s ^ 2) + 1 ≤ 2 * T by linarith) hCt0
    linarith
  have hU' : |U| ≤ (c + 160) * T := hU.trans (mul_le_mul_of_nonneg_left hTq (by positivity))
  have hL' : |L - s / (s - 1) * q * Real.log q| ≤ (2 * s + 2 * Real.log s) * T :=
    hL.trans (mul_le_mul_of_nonneg_left hTq (by positivity))
  have e : U - M - L + logLevelFactor E 1 (q / s ^ n) + s / (s - 1) * q * Real.log q =
      U - M - (L - s / (s - 1) * q * Real.log q) + logLevelFactor E 1 (q / s ^ n) := by ring
  rw [e]
  have k1 := abs_le.1 hU'
  have k2 := abs_le.1 hL'
  have k3 := abs_le.1 htop'
  have hK : (c + 160 + s ^ 2 + 2 * s ^ 2 * Real.log s + 2 * s + 2 * Real.log s + 2 * Ct) * T =
      (c + 160) * T + (s ^ 2 + 2 * s ^ 2 * Real.log s) * T + (2 * s + 2 * Real.log s) * T +
        2 * Ct * T := by ring
  rw [hK, abs_le]
  constructor <;> linarith

/-! ### Maximizers at the scale `N/ln N` -/

/-- The error of the expansion of the hierarchical log-joint:
`q ln((N + E)/q + c₀) + q + ln(N + E + c₀)`. -/
private noncomputable def nlogErr (c₀ N E q : ℝ) : ℝ :=
  q * Real.log ((N + E) / q + c₀) + q + Real.log (N + E + c₀)

/-- The scaled log-joint at the scale `λ = N/ln N`: `(J(q) - C - (E - N) ln λ)/N`. -/
private noncomputable def nlogScaled (J : ℝ → ℝ) (C N E q : ℝ) : ℝ :=
  (J q - C - (E - N) * Real.log (N / Real.log N)) / N

/-- With `t = q ln N/N`: the scaled log-joint is `(E/N - 1) ln t - a t ln q/ln N` plus the error
`(J - C - ((E - N) ln q - a q ln q))/N`. -/
private theorem nlogScaled_eq {J : ℝ → ℝ} {C N E q a : ℝ} (hN : 1 < N) (hq : 0 < q) :
    nlogScaled J C N E q = (E / N - 1) * Real.log (q * Real.log N / N) -
      a * (q * Real.log N / N) * (Real.log q / Real.log N) +
      (J q - C - ((E - N) * Real.log q - a * q * Real.log q)) / N := by
  have hN0 : 0 < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos hN
  unfold nlogScaled
  rw [Real.log_div (by positivity) hN0.ne', Real.log_mul hq.ne' hl.ne',
    Real.log_div hN0.ne' hl.ne']
  field_simp
  ring

/-- `ln(A ln x + c)/ln x → 0` as `x → ∞`, for `A ≥ 0`, `c ≥ 1`. -/
private theorem tendsto_log_mul_log_add_div_log {A c : ℝ} (hA : 0 ≤ A) (hc : 1 ≤ c) :
    Tendsto (fun x : ℝ => Real.log (A * Real.log x + c) / Real.log x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => (Real.log (A + c + 1) + Real.log y) / y) atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => Real.log (A + c + 1) / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa [add_div] using h2.add h3
  have h4 : Tendsto (fun y : ℝ => Real.log (A * y + c) / y) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 1] with y hy
      exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with y hy
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      rw [← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by nlinarith) (by nlinarith)
  exact h4.comp Real.tendsto_log_atTop

/-- `(c + ln x)/x → 0` as `x → ∞`. -/
private theorem tendsto_const_add_log_div {c : ℝ} :
    Tendsto (fun x : ℝ => (c + Real.log x) / x) atTop (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ => c / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa [add_div] using h2.add h3

/-- The error for `q ≤ t N/ln N`: at most `4 t N + c₁ + ln N`, when `ln N ≥ max(1, c₁)` and
`ln(N + E + c₀) ≤ c₁ + ln N`. -/
private theorem nlogErr_le_of_le {c₀ c₁ N E q t : ℝ} (hc₀ : 0 ≤ c₀) (hN : 1 < N) (hE : 0 ≤ E)
    (hq : 1 ≤ q) (ht : 0 ≤ t) (hqt : q ≤ t * (N / Real.log N)) (hl1 : 1 ≤ Real.log N)
    (hc₁ : 0 ≤ c₁) (hc₁N : c₁ ≤ Real.log N)
    (hlog : Real.log (N + E + c₀) ≤ c₁ + Real.log N) :
    nlogErr c₀ N E q ≤ 4 * t * N + (c₁ + Real.log N) := by
  have hN0 : 0 < N := by linarith
  have hlN : 0 < Real.log N := by linarith
  have h1 : Real.log ((N + E) / q + c₀) ≤ Real.log (N + E + c₀) :=
    Real.log_le_log (by positivity)
      (by have := div_le_self (by linarith : 0 ≤ N + E) hq; linarith)
  have h2 : q * (c₁ + Real.log N) ≤ t * N * (c₁ / Real.log N + 1) := by
    calc q * (c₁ + Real.log N) ≤ t * (N / Real.log N) * (c₁ + Real.log N) :=
          mul_le_mul_of_nonneg_right hqt (by positivity)
      _ = _ := by field_simp
  have h3 : c₁ / Real.log N ≤ 1 := by rw [div_le_one hlN]; exact hc₁N
  have h4 : t * N * (c₁ / Real.log N + 1) ≤ 2 * t * N := by
    have := mul_le_mul_of_nonneg_left (by linarith : c₁ / Real.log N + 1 ≤ 2)
      (by positivity : 0 ≤ t * N)
    linarith
  have h5 : q ≤ q * (c₁ + Real.log N) := le_mul_of_one_le_right (by linarith) (by linarith)
  have h6 : q * Real.log ((N + E) / q + c₀) ≤ q * (c₁ + Real.log N) :=
    mul_le_mul_of_nonneg_left (h1.trans hlog) (by linarith)
  unfold nlogErr
  linarith

/-- The error for `q ≥ t N/ln N`: at most `q (ln(((e + 2)/t) ln N + c₀) + 1) + c₁ + ln N`, when
`E ≤ (e + 1) N` and `ln(N + E + c₀) ≤ c₁ + ln N`. -/
private theorem nlogErr_le_of_ge {c₀ c₁ N E q t e : ℝ} (hc₀ : 0 ≤ c₀) (hN : 1 < N) (hE : 0 ≤ E)
    (hEN : E ≤ (e + 1) * N) (hq : 1 ≤ q) (ht : 0 < t) (hqt : t * (N / Real.log N) ≤ q)
    (hlog : Real.log (N + E + c₀) ≤ c₁ + Real.log N) :
    nlogErr c₀ N E q ≤
      q * (Real.log ((e + 2) / t * Real.log N + c₀) + 1) + (c₁ + Real.log N) := by
  have hN0 : 0 < N := by linarith
  have hlN : 0 < Real.log N := Real.log_pos hN
  have hq0 : 0 < q := by linarith
  have h1 : (N + E) / q ≤ (e + 2) / t * Real.log N := by
    rw [div_le_iff₀ hq0]
    have h2 : (e + 2) / t * Real.log N * (t * (N / Real.log N)) = (e + 2) * N := by
      field_simp
    have h3 : (e + 2) / t * Real.log N * (t * (N / Real.log N)) ≤
        (e + 2) / t * Real.log N * q :=
      mul_le_mul_of_nonneg_left hqt (by
        have : 0 ≤ e + 2 := by nlinarith
        positivity)
    nlinarith
  have h4 : Real.log ((N + E) / q + c₀) ≤ Real.log ((e + 2) / t * Real.log N + c₀) :=
    Real.log_le_log (by positivity) (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h4 hq0.le
  unfold nlogErr
  nlinarith

/-- The hypotheses common to the arguments at the scale `N/ln N`: the log-joint `J_i` is
`C_i + (E - N) ln q - a q ln q` up to `K (q ln((N + E)/q + c₀) + q + ln(N + E + c₀))`. -/
private def NLogSetup {ι : Type*} (l : Filter ι) (N E C : ι → ℝ) (J : ι → ℝ → ℝ)
    (a c₀ K : ℝ) : Prop :=
  ∀ᶠ i in l, ∀ q, 1 ≤ q → q ≤ N i / 2 →
    |J i q - C i - ((E i - N i) * Real.log q - a * q * Real.log q)| ≤
      K * nlogErr c₀ (N i) (E i) q

/-- Eventually: `N > 1`, `ln N ≥ 1`, `0 ≤ E ≤ (e + 1) N`, and
`ln(N + E + c₀) ≤ c₁ + ln N` with `c₁ = ln(e + 2 + c₀) ≤ ln N`. -/
private theorem nlog_eventually {ι : Type*} {l : Filter ι} {N E : ι → ℝ} {e c₀ : ℝ} (he : 0 < e)
    (hc₀ : 0 ≤ c₀) (hN : Tendsto N l atTop) (hE : Tendsto (fun i => E i / N i) l (𝓝 e)) :
    ∀ᶠ i in l, 1 < N i ∧ 1 ≤ Real.log (N i) ∧ 0 ≤ E i ∧ E i ≤ (e + 1) * N i ∧
      Real.log (e + 2 + c₀) ≤ Real.log (N i) ∧
      Real.log (N i + E i + c₀) ≤ Real.log (e + 2 + c₀) + Real.log (N i) := by
  have hlog := Real.tendsto_log_atTop.comp hN
  filter_upwards [hN.eventually_gt_atTop 1, hE.eventually (Ioo_mem_nhds (by linarith : 0 < e)
    (by linarith : e < e + 1)), hN.eventually_ge_atTop (c₀ + 1),
    hlog.eventually_ge_atTop (max 1 (Real.log (e + 2 + c₀)))] with i hN1 hEi hNc hl
  obtain ⟨h1, h2⟩ := hEi
  have hN0 : 0 < N i := by linarith
  rw [lt_div_iff₀ hN0, zero_mul] at h1
  rw [div_lt_iff₀ hN0] at h2
  refine ⟨hN1, (le_max_left _ _).trans hl, h1.le, h2.le, (le_max_right _ _).trans hl, ?_⟩
  rw [← Real.log_mul (by positivity) hN0.ne']
  exact Real.log_le_log (by linarith) (by nlinarith)

/-- Small `q ln N/N`: the scaled log-joint is below any `c` for `q ≤ t₀ N/ln N`, `t₀` small. -/
private theorem nlog_left {ι : Type*} {l : Filter ι} {N E C : ι → ℝ} {J : ι → ℝ → ℝ}
    {e a c₀ K : ℝ} (he : 1 < e) (ha : 0 < a) (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K)
    (hN : Tendsto N l atTop) (hE : Tendsto (fun i => E i / N i) l (𝓝 e))
    (hJ : NLogSetup l N E C J a c₀ K) (c : ℝ) :
    ∃ t₀, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ᶠ i in l, ∀ q, 1 ≤ q → q ≤ N i / 2 →
      q ≤ t₀ * (N i / Real.log (N i)) → nlogScaled (J i) (C i) (N i) (E i) q ≤ c := by
  set e₀ := (1 + e) / 2 with he₀
  have he₀1 : 1 < e₀ := by linarith
  set c₁ := Real.log (e + 2 + c₀) with hc₁
  have hc₁0 : 0 ≤ c₁ := Real.log_nonneg (by linarith)
  set t₀ := min 1 (Real.exp ((c - 4 * K - 1) / (e₀ - 1))) with ht₀
  have ht₀0 : 0 < t₀ := lt_min one_pos (Real.exp_pos _)
  refine ⟨t₀, ht₀0, min_le_left _ _, ?_⟩
  have hlim1 : Tendsto (fun i => K * ((c₁ + Real.log (N i)) / N i)) l (𝓝 0) := by
    simpa using (tendsto_const_add_log_div.comp hN).const_mul K
  filter_upwards [nlog_eventually (by linarith) hc₀ hN hE, hJ,
    hE.eventually (Ioi_mem_nhds (show e₀ < e by linarith)),
    hlim1.eventually (gt_mem_nhds one_pos)]
    with i ⟨hN1, hl1, hE0, hEN, hc₁N, hlogNE⟩ hJi hei hl
  intro q hq1 hqN hqt
  have hN0 : 0 < N i := by linarith
  have hlN : 0 < Real.log (N i) := by linarith
  have hq0 : 0 < q := by linarith
  have hei : e₀ < E i / N i := hei
  have ht0 : 0 < q * Real.log (N i) / N i := by positivity
  have htt₀ : q * Real.log (N i) / N i ≤ t₀ := by
    rw [div_le_iff₀ hN0]
    have := mul_le_mul_of_nonneg_right hqt hlN.le
    rwa [show t₀ * (N i / Real.log (N i)) * Real.log (N i) = t₀ * N i by field_simp] at this
  have ht1 : q * Real.log (N i) / N i ≤ 1 := htt₀.trans (min_le_left _ _)
  rw [nlogScaled_eq (a := a) hN1 hq0]
  have hJq := (abs_le.1 (hJi q hq1 hqN)).2
  have hErr := nlogErr_le_of_le hc₀ hN1 hE0 hq1 ht₀0.le hqt hl1 hc₁0 hc₁N hlogNE
  have hErrN : (J i q - C i - ((E i - N i) * Real.log q - a * q * Real.log q)) / N i ≤
      4 * K + 1 := by
    rw [div_le_iff₀ hN0]
    have h1 : K * nlogErr c₀ (N i) (E i) q ≤ K * (4 * t₀ * N i + (c₁ + Real.log (N i))) :=
      mul_le_mul_of_nonneg_left hErr hK
    have h2 : K * (c₁ + Real.log (N i)) ≤ N i := by
      have : K * ((c₁ + Real.log (N i)) / N i) < 1 := hl
      rw [mul_div_assoc', div_lt_one hN0] at this
      linarith
    have h3 : K * (4 * t₀ * N i) ≤ 4 * K * N i := by
      have := mul_le_mul_of_nonneg_left (min_le_left 1 _ : t₀ ≤ 1) (by positivity : 0 ≤ 4 * K * N i)
      nlinarith
    nlinarith
  have hlog : Real.log (q * Real.log (N i) / N i) ≤ (c - 4 * K - 1) / (e₀ - 1) := by
    calc Real.log (q * Real.log (N i) / N i) ≤ Real.log t₀ := Real.log_le_log ht0 htt₀
      _ ≤ Real.log (Real.exp ((c - 4 * K - 1) / (e₀ - 1))) :=
          Real.log_le_log ht₀0 (min_le_right _ _)
      _ = _ := Real.log_exp _
  have hlog0 : Real.log (q * Real.log (N i) / N i) ≤ 0 := Real.log_nonpos ht0.le ht1
  have h3 : (E i / N i - 1) * Real.log (q * Real.log (N i) / N i) ≤
      (e₀ - 1) * Real.log (q * Real.log (N i) / N i) := by nlinarith
  have h4 : (e₀ - 1) * Real.log (q * Real.log (N i) / N i) ≤ c - 4 * K - 1 := by
    rw [le_div_iff₀ (by linarith)] at hlog
    linarith
  have h5 : 0 ≤ a * (q * Real.log (N i) / N i) * (Real.log q / Real.log (N i)) := by
    have : 0 ≤ Real.log q := Real.log_nonneg hq1
    positivity
  linarith

/-- `ln(ln x)/ln x → 0` as `x → ∞`. -/
private theorem tendsto_log_log_div_log :
    Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h.comp Real.tendsto_log_atTop

/-- Large `q ln N/N`: the scaled log-joint is below any `c` for `t₁ N/ln N ≤ q ≤ N/2`, `t₁`
large: there `ln q ≥ (1/2) ln N`, so that the partition priors of the hierarchy cost at least
`(a/2) t` in the scaled form, against `(e - 1) ln t`. -/
private theorem nlog_right {ι : Type*} {l : Filter ι} {N E C : ι → ℝ} {J : ι → ℝ → ℝ}
    {e a c₀ K : ℝ} (he : 1 < e) (ha : 0 < a) (hc₀ : 1 ≤ c₀) (hK : 0 ≤ K)
    (hN : Tendsto N l atTop) (hE : Tendsto (fun i => E i / N i) l (𝓝 e))
    (hJ : NLogSetup l N E C J a c₀ K) (c : ℝ) :
    ∃ t₁, 1 ≤ t₁ ∧ ∀ᶠ i in l, ∀ q, 1 ≤ q → q ≤ N i / 2 →
      t₁ * (N i / Real.log (N i)) ≤ q → nlogScaled (J i) (C i) (N i) (E i) q ≤ c := by
  set M := 8 * e / a with hM
  have hM0 : 0 < M := by positivity
  set t₁ := max 1 (8 * (e * (Real.log M - 1) + 1 - c) / a) with ht₁
  refine ⟨t₁, le_max_left _ _, ?_⟩
  set c₁ := Real.log (e + 2 + c₀) with hc₁
  have hlogN := Real.tendsto_log_atTop.comp hN
  have hδ : Tendsto (fun i => K * ((Real.log ((e + 2) / 1 * Real.log (N i) + c₀) + 1) /
      Real.log (N i))) l (𝓝 0) := by
    have h1 := (tendsto_log_mul_log_add_div_log (A := (e + 2) / 1) (by positivity) hc₀).comp hN
    have h2 : Tendsto (fun i => 1 / Real.log (N i)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogN
    simpa [add_div] using (h1.add h2).const_mul K
  have hlim1 : Tendsto (fun i => K * ((c₁ + Real.log (N i)) / N i)) l (𝓝 0) := by
    simpa using (tendsto_const_add_log_div.comp hN).const_mul K
  have hsq : ∀ᶠ i in l, √(N i) ≤ N i / Real.log (N i) := by
    filter_upwards [(tendsto_log_div_sqrt.comp hN).eventually (gt_mem_nhds one_pos),
      hN.eventually_gt_atTop 1] with i hi hN1
    have hN0 : 0 < N i := by linarith
    have hs : 0 < √(N i) := Real.sqrt_pos.2 hN0
    have hl : 0 < Real.log (N i) := Real.log_pos hN1
    have : Real.log (N i) / √(N i) < 1 := hi
    rw [div_lt_one hs] at this
    rw [le_div_iff₀ hl]
    have hss : √(N i) * √(N i) = N i := Real.mul_self_sqrt hN0.le
    nlinarith
  filter_upwards [nlog_eventually (c₀ := c₀) (by linarith) (by linarith) hN hE, hJ,
    hδ.eventually (gt_mem_nhds (by positivity : 0 < a / 4)),
    hlim1.eventually (gt_mem_nhds one_pos), hsq]
    with i ⟨hN1, hl1, hE0, hEN, hc₁N, hlogNE⟩ hJi hδi hli hsqi
  intro q hq1 hqN hqt
  have hN0 : 0 < N i := by linarith
  have hlN : 0 < Real.log (N i) := by linarith
  have hq0 : 0 < q := by linarith
  set t := q * Real.log (N i) / N i with ht
  have htt₁ : t₁ ≤ t := by
    rw [ht, le_div_iff₀ hN0]
    have := mul_le_mul_of_nonneg_right hqt hlN.le
    rwa [show t₁ * (N i / Real.log (N i)) * Real.log (N i) = t₁ * N i by field_simp] at this
  have ht1 : 1 ≤ t := (le_max_left _ _).trans htt₁
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht1
  rw [nlogScaled_eq (a := a) hN1 hq0]
  -- `ln q ≥ (1/2) ln N`
  have hqlam : N i / Real.log (N i) ≤ q :=
    le_trans (by rw [le_mul_iff_one_le_left (by positivity)]; exact le_max_left _ _) hqt
  have hlq : Real.log (N i) / 2 ≤ Real.log q := by
    have : Real.log (√(N i)) ≤ Real.log q :=
      Real.log_le_log (Real.sqrt_pos.2 hN0) (hsqi.trans hqlam)
    rw [Real.log_sqrt hN0.le] at this
    exact this
  have hlqN : 1 / 2 ≤ Real.log q / Real.log (N i) := by
    rw [le_div_iff₀ hlN]; linarith
  -- the error
  have hJq := (abs_le.1 (hJi q hq1 hqN)).2
  have hErr := nlogErr_le_of_ge (c₁ := c₁) (by linarith) hN1 hE0 hEN hq1 one_pos
    (by rwa [one_mul]) hlogNE
  set L := Real.log ((e + 2) / 1 * Real.log (N i) + c₀) with hL
  have hErrN : (J i q - C i - ((E i - N i) * Real.log q - a * q * Real.log q)) / N i ≤
      a / 4 * t + 1 := by
    rw [div_le_iff₀ hN0]
    have h1 : K * nlogErr c₀ (N i) (E i) q ≤ K * (q * (L + 1) + (c₁ + Real.log (N i))) :=
      mul_le_mul_of_nonneg_left hErr hK
    have h2 : K * (c₁ + Real.log (N i)) ≤ N i := by
      have : K * ((c₁ + Real.log (N i)) / N i) < 1 := hli
      rw [mul_div_assoc', div_lt_one hN0] at this
      linarith
    have h3 : K * (q * (L + 1)) ≤ a / 4 * t * N i := by
      have e1 : K * (q * (L + 1)) = K * ((L + 1) / Real.log (N i)) * (t * N i) := by
        rw [ht]; field_simp
      rw [e1]
      have := mul_le_mul_of_nonneg_right hδi.le (by positivity : 0 ≤ t * N i)
      linarith
    nlinarith
  have hei : E i / N i - 1 ≤ e := by
    have : E i / N i ≤ e + 1 := by rw [div_le_iff₀ hN0]; linarith
    linarith
  have h4 : (E i / N i - 1) * Real.log t ≤ e * Real.log t := mul_le_mul_of_nonneg_right hei hlt
  have h5 : a / 2 * t ≤ a * t * (Real.log q / Real.log (N i)) := by
    have := mul_le_mul_of_nonneg_left hlqN (by positivity : 0 ≤ a * t)
    linarith
  -- `e ln t ≤ a t/8 + e (ln M - 1)`
  have h6 : e * Real.log t ≤ a * t / 8 + e * (Real.log M - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < t) hM0)
    rw [Real.log_div (by linarith) hM0.ne'] at h
    have e1 : e * (t / M) = a * t / 8 := by rw [hM]; field_simp
    have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ e)
    nlinarith
  have h7 : 8 * (e * (Real.log M - 1) + 1 - c) / a ≤ t := (le_max_right _ _).trans htt₁
  rw [div_le_iff₀ ha] at h7
  nlinarith

/-- On `t₀ N/ln N ≤ q ≤ t₁ N/ln N` the scaled log-joint converges uniformly to the profile
`Ψ(t) = (e - 1) ln t - a t` at `t = q ln N/N`. -/
private theorem nlog_mid {ι : Type*} {l : Filter ι} {N E C : ι → ℝ} {J : ι → ℝ → ℝ}
    {e a c₀ K : ℝ} (he : 1 < e) (ha : 0 < a) (hc₀ : 1 ≤ c₀) (hK : 0 ≤ K)
    (hN : Tendsto N l atTop) (hE : Tendsto (fun i => E i / N i) l (𝓝 e))
    (hJ : NLogSetup l N E C J a c₀ K) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ q, 1 ≤ q → q ≤ N i / 2 → t₀ * (N i / Real.log (N i)) ≤ q →
      q ≤ t₁ * (N i / Real.log (N i)) →
      |nlogScaled (J i) (C i) (N i) (E i) q - ((e - 1) * Real.log (q * Real.log (N i) / N i) -
        a * (q * Real.log (N i) / N i))| ≤ η := by
  set Lt := |Real.log t₀| + |Real.log t₁| with hLt
  set c₁ := Real.log (e + 2 + c₀) with hc₁
  have hlogN := Real.tendsto_log_atTop.comp hN
  have hlim1 : Tendsto (fun i => K * ((c₁ + Real.log (N i)) / N i)) l (𝓝 0) := by
    simpa using (tendsto_const_add_log_div.comp hN).const_mul K
  have hlim2 : Tendsto (fun i => K * |t₁| * ((Real.log ((e + 2) / t₀ * Real.log (N i) + c₀) + 1) /
      Real.log (N i))) l (𝓝 0) := by
    have h1 := (tendsto_log_mul_log_add_div_log (A := (e + 2) / t₀)
      (div_nonneg (by linarith) ht₀.le) hc₀).comp hN
    have h2 : Tendsto (fun i => 1 / Real.log (N i)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogN
    simpa [add_div] using (h1.add h2).const_mul (K * |t₁|)
  have hlim3 : Tendsto (fun i => a * |t₁| * ((Lt + Real.log (Real.log (N i))) / Real.log (N i)))
      l (𝓝 0) := by
    have h1 : Tendsto (fun i => Lt / Real.log (N i)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogN
    have h2 := tendsto_log_log_div_log.comp hN
    simpa [add_div] using (h1.add h2).const_mul (a * |t₁|)
  have hlim4 : Tendsto (fun i => |E i / N i - e| * Lt) l (𝓝 0) := by
    have := ((hE.sub_const e).abs).mul_const Lt
    simpa using this
  have hη4 : 0 < η / 4 := by positivity
  filter_upwards [nlog_eventually (c₀ := c₀) (by linarith) (by linarith) hN hE, hJ,
    hlim1.eventually (gt_mem_nhds hη4), hlim2.eventually (gt_mem_nhds hη4),
    hlim3.eventually (gt_mem_nhds hη4), hlim4.eventually (gt_mem_nhds hη4)]
    with i ⟨hN1, hl1, hE0, hEN, hc₁N, hlogNE⟩ hJi h1i h2i h3i h4i
  intro q hq1 hqN hqt₀ hqt₁
  have hN0 : 0 < N i := by linarith
  have hlN : 0 < Real.log (N i) := by linarith
  have hq0 : 0 < q := by linarith
  set t := q * Real.log (N i) / N i with ht
  have ht0 : 0 < t := by positivity
  have htt₀ : t₀ ≤ t := by
    rw [ht, le_div_iff₀ hN0]
    have := mul_le_mul_of_nonneg_right hqt₀ hlN.le
    rwa [show t₀ * (N i / Real.log (N i)) * Real.log (N i) = t₀ * N i by field_simp] at this
  have htt₁ : t ≤ t₁ := by
    rw [ht, div_le_iff₀ hN0]
    have := mul_le_mul_of_nonneg_right hqt₁ hlN.le
    rwa [show t₁ * (N i / Real.log (N i)) * Real.log (N i) = t₁ * N i by field_simp] at this
  have hlogt : |Real.log t| ≤ Lt := by
    have a1 : Real.log t₀ ≤ Real.log t := Real.log_le_log ht₀ htt₀
    have a2 : Real.log t ≤ Real.log t₁ := Real.log_le_log ht0 htt₁
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log t₀), abs_nonneg (Real.log t₁)]
    · linarith [le_abs_self (Real.log t₁), abs_nonneg (Real.log t₀)]
  rw [nlogScaled_eq (a := a) hN1 hq0]
  -- `ln q/ln N - 1 = (ln t - ln ln N)/ln N`
  have hlq : Real.log q = Real.log t + Real.log (N i) - Real.log (Real.log (N i)) := by
    rw [ht, Real.log_div (by positivity) hN0.ne', Real.log_mul hq0.ne' hlN.ne']
    ring
  have hlln : 0 ≤ Real.log (Real.log (N i)) := Real.log_nonneg hl1
  have hq1' : |Real.log q / Real.log (N i) - 1| ≤ (Lt + Real.log (Real.log (N i))) / Real.log (N i) := by
    rw [hlq, show (Real.log t + Real.log (N i) - Real.log (Real.log (N i))) / Real.log (N i) - 1 =
      (Real.log t - Real.log (Real.log (N i))) / Real.log (N i) by field_simp; ring,
      abs_div, abs_of_pos hlN]
    refine div_le_div_of_nonneg_right ?_ hlN.le
    calc |Real.log t - Real.log (Real.log (N i))| ≤ |Real.log t| + |Real.log (Real.log (N i))| :=
          abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg hlln]; linarith
  -- the error
  have hJq := hJi q hq1 hqN
  have hErr := nlogErr_le_of_ge (c₁ := c₁) (by linarith) hN1 hE0 hEN hq1 ht₀ hqt₀ hlogNE
  set L := Real.log ((e + 2) / t₀ * Real.log (N i) + c₀) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by have : 0 ≤ (e + 2) / t₀ * Real.log (N i) := by positivity
                                          linarith)
  have hErrN : |(J i q - C i - ((E i - N i) * Real.log q - a * q * Real.log q)) / N i| ≤
      η / 4 + η / 4 := by
    rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    have h1 : K * nlogErr c₀ (N i) (E i) q ≤ K * (q * (L + 1) + (c₁ + Real.log (N i))) :=
      mul_le_mul_of_nonneg_left hErr hK
    have h2 : K * (c₁ + Real.log (N i)) ≤ η / 4 * N i := by
      have : K * ((c₁ + Real.log (N i)) / N i) < η / 4 := h1i
      rw [mul_div_assoc', div_lt_iff₀ hN0] at this
      linarith
    have h3 : K * (q * (L + 1)) ≤ η / 4 * N i := by
      have e1 : K * (q * (L + 1)) = K * t * ((L + 1) / Real.log (N i)) * N i := by
        rw [ht]; field_simp
      rw [e1]
      have h5 : K * t * ((L + 1) / Real.log (N i)) ≤ K * |t₁| * ((L + 1) / Real.log (N i)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (htt₁.trans (le_abs_self t₁)) hK) (by positivity)
      have := mul_le_mul_of_nonneg_right (h5.trans h2i.le) hN0.le
      linarith
    linarith
  have hA : |(E i / N i - 1) * Real.log t - (e - 1) * Real.log t| ≤ η / 4 := by
    rw [show (E i / N i - 1) * Real.log t - (e - 1) * Real.log t = (E i / N i - e) * Real.log t by
      ring, abs_mul]
    calc |E i / N i - e| * |Real.log t| ≤ |E i / N i - e| * Lt :=
          mul_le_mul_of_nonneg_left hlogt (abs_nonneg _)
      _ ≤ η / 4 := h4i.le
  have hB : |a * t * (Real.log q / Real.log (N i)) - a * t| ≤ η / 4 := by
    rw [show a * t * (Real.log q / Real.log (N i)) - a * t =
      a * t * (Real.log q / Real.log (N i) - 1) by ring, abs_mul, abs_of_pos (by positivity)]
    calc a * t * |Real.log q / Real.log (N i) - 1| ≤
          a * |t₁| * ((Lt + Real.log (Real.log (N i))) / Real.log (N i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (htt₁.trans (le_abs_self t₁)) ha.le) hq1'
            (abs_nonneg _) (by positivity)
      _ ≤ η / 4 := h3i.le
  calc _ = |((E i / N i - 1) * Real.log t - (e - 1) * Real.log t) -
        (a * t * (Real.log q / Real.log (N i)) - a * t) +
        (J i q - C i - ((E i - N i) * Real.log q - a * q * Real.log q)) / N i| := by
        congr 1; ring
    _ ≤ |(E i / N i - 1) * Real.log t - (e - 1) * Real.log t| +
        |a * t * (Real.log q / Real.log (N i)) - a * t| +
        |(J i q - C i - ((E i - N i) * Real.log q - a * q * Real.log q)) / N i| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ η / 4 + η / 4 + (η / 4 + η / 4) := by gcongr
    _ = η := by ring

/-- `N/ln N ≥ √N` for `N` large. -/
private theorem eventually_sqrt_le_div_log {ι : Type*} {l : Filter ι} {N : ι → ℝ}
    (hN : Tendsto N l atTop) : ∀ᶠ i in l, √(N i) ≤ N i / Real.log (N i) := by
  filter_upwards [(tendsto_log_div_sqrt.comp hN).eventually (gt_mem_nhds one_pos),
    hN.eventually_gt_atTop 1] with i hi hN1
  have hN0 : 0 < N i := by linarith
  have hs : 0 < √(N i) := Real.sqrt_pos.2 hN0
  have hl : 0 < Real.log (N i) := Real.log_pos hN1
  have : Real.log (N i) / √(N i) < 1 := hi
  rw [div_lt_one hs] at this
  rw [le_div_iff₀ hl]
  have hss : √(N i) * √(N i) = N i := Real.mul_self_sqrt hN0.le
  nlinarith

/-- **Maximizers at the scale `N/ln N`.** Let the log-joint `J_i` be
`C_i + (E - N) ln q - a q ln q` up to `K (q ln((N + E)/q + c₀) + q + ln(N + E + c₀))`, with
`N → ∞` and `E/N → e > 1`. Then every maximizer `q*` of `J_i` over `[1, N/2]` satisfies
`q* ln N/N → (e - 1)/a`, the maximizer of the limit profile `Ψ(t) = (e - 1) ln t - a t` of the scaled
log-joint at `q = t N/ln N` (`nlog_left`, `nlog_right`, `nlog_mid`, and
`tendsto_of_isMaxOn_of_uniform_on_compact` with `K = [t₀, t₁]`). -/
private theorem nlog_tendsto {ι : Type*} {l : Filter ι} {N E C q : ι → ℝ} {J : ι → ℝ → ℝ}
    {e a c₀ K : ℝ} (he : 1 < e) (ha : 0 < a) (hc₀ : 1 ≤ c₀) (hK : 0 ≤ K)
    (hN : Tendsto N l atTop) (hE : Tendsto (fun i => E i / N i) l (𝓝 e))
    (hJ : NLogSetup l N E C J a c₀ K)
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧ IsMaxOn (J i) (Set.Icc 1 (N i / 2)) (q i)) :
    Tendsto (fun i => q i * Real.log (N i) / N i) l (𝓝 ((e - 1) / a)) := by
  set x := (e - 1) / a with hx_def
  have hx : 0 < x := div_pos (by linarith) ha
  set Ψ : ℝ → ℝ := fun t => (e - 1) * Real.log t - a * t with hΨ
  have hΨcont : ContinuousOn Ψ (Set.Ioi 0) :=
    (continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => (ne_of_gt ht))).sub
      (continuous_const.mul continuous_id).continuousOn
  -- `Ψ(x) - Ψ(t) = (e - 1)(ln(x/t) - 1 + t/x) > 0` for `t ≠ x`
  have hΨmax : ∀ t, 0 < t → t ≠ x → Ψ t < Ψ x := by
    intro t ht htx
    have h1 := Real.log_lt_sub_one_of_pos (div_pos ht hx) (by
      rw [ne_eq, div_eq_one_iff_eq hx.ne']; exact htx)
    rw [Real.log_div ht.ne' hx.ne'] at h1
    have h2 : a * x = e - 1 := by rw [hx_def]; field_simp
    have h3 : (e - 1) * (t / x) = a * t := by rw [← h2]; field_simp
    simp only [hΨ]
    have := mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < e - 1)
    nlinarith
  set m := Ψ x with hm
  obtain ⟨t₀', ht₀', -, hleft⟩ := nlog_left he ha (by linarith) hK hN hE hJ (m - 1)
  obtain ⟨t₁', ht₁', hright⟩ := nlog_right he ha hc₀ hK hN hE hJ (m - 1)
  set t₀ := min t₀' x with ht₀
  set t₁ := max t₁' x with ht₁
  have ht₀0 : 0 < t₀ := lt_min ht₀' hx
  have hlam : ∀ i, 1 < N i → ∀ q t : ℝ, (q * Real.log (N i) / N i ≤ t ↔
      q ≤ t * (N i / Real.log (N i))) ∧ (t ≤ q * Real.log (N i) / N i ↔
      t * (N i / Real.log (N i)) ≤ q) := by
    intro i hN1 q t
    have hN0 : 0 < N i := by linarith
    have hlN : 0 < Real.log (N i) := Real.log_pos hN1
    constructor
    · rw [div_le_iff₀ hN0, ← le_div_iff₀ hlN, mul_div_assoc]
    · rw [le_div_iff₀ hN0, ← div_le_iff₀ hlN, mul_div_assoc]
  refine tendsto_of_isMaxOn_of_uniform_on_compact (f := fun i => nlogScaled (J i) (C i) (N i) (E i))
    (g := fun i q => q * Real.log (N i) / N i) (s := fun i => Set.Icc 1 (N i / 2))
    (K := Set.Icc t₀ t₁) isCompact_Icc (hΨcont.mono fun t ht => lt_of_lt_of_le ht₀0 ht.1)
    (fun t ht htx => hΨmax t (lt_of_lt_of_le ht₀0 ht.1) htx) ?_ one_pos ?_ ?_ ?_
  · filter_upwards [hq, hN.eventually_gt_atTop 0] with i ⟨hqs, hqmax⟩ hNi
    refine ⟨hqs, isMaxOn_iff.2 fun t ht => ?_⟩
    unfold nlogScaled
    exact div_le_div_of_nonneg_right (by linarith [isMaxOn_iff.1 hqmax t ht]) hNi.le
  · filter_upwards [hleft, hright, hN.eventually_gt_atTop 1] with i hli hri hN1 t ht htK
    simp only [Set.mem_Icc, not_and_or, not_le] at htK
    rcases htK with h | h
    · refine hli t ht.1 ht.2 ((hlam i hN1 t t₀').1.1 ?_)
      exact h.le.trans (min_le_left _ _)
    · refine hri t ht.1 ht.2 ((hlam i hN1 t t₁').2.1 ?_)
      exact (le_max_left _ _).trans h.le
  · intro η hη
    filter_upwards [nlog_mid he ha hc₀ hK hN hE hJ ht₀0 (t₁ := t₁) hη,
      hN.eventually_gt_atTop 1] with i hmi hN1 t ht htK
    exact hmi t ht.1 ht.2 ((hlam i hN1 t t₀).2.1 htK.1) ((hlam i hN1 t t₁).1.1 htK.2)
  · intro η hη
    have hlogN := Real.tendsto_log_atTop.comp hN
    filter_upwards [nlog_mid he ha hc₀ hK hN hE hJ ht₀0 (t₁ := t₁) hη,
      hN.eventually_gt_atTop 1, eventually_sqrt_le_div_log hN,
      (Real.tendsto_sqrt_atTop.comp hN).eventually_ge_atTop (1 / x),
      hlogN.eventually_ge_atTop (2 * x)] with i hmi hN1 hsq hsx hlx
    have hN0 : 0 < N i := by linarith
    have hlN : 0 < Real.log (N i) := Real.log_pos hN1
    set lam := N i / Real.log (N i) with hlam_def
    have hlam0 : 0 < lam := by positivity
    have hy1 : 1 ≤ x * lam := by
      have h1 : 1 / x ≤ lam := hsx.trans hsq
      calc (1 : ℝ) = x * (1 / x) := by field_simp
        _ ≤ x * lam := mul_le_mul_of_nonneg_left h1 hx.le
    have hyN : x * lam ≤ N i / 2 := by
      rw [hlam_def, mul_div_assoc', div_le_div_iff₀ hlN (by norm_num)]
      have := mul_le_mul_of_nonneg_right (show 2 * x ≤ Real.log (N i) from hlx) hN0.le
      nlinarith
    have hyt : x * lam * Real.log (N i) / N i = x := by rw [hlam_def]; field_simp
    refine ⟨x * lam, ⟨hy1, hyN⟩, ?_⟩
    have := hmi (x * lam) hy1 hyN (mul_le_mul_of_nonneg_right (min_le_right _ _) hlam0.le)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlam0.le)
    rw [hyt] at this
    linarith [(abs_le.1 this).1]

/-- **Eq. (73)** (`peixoto2017:eq73`). For fixed `σ ≥ 2`, along any filter on which `N → ∞` and
`E/N → ⟨k⟩/2` with `⟨k⟩ > 2`, every maximizer `q*` of the log-joint of the uniform hierarchy over
`q ∈ [1, N/2]` satisfies `q* ln N / N → (σ - 1)(⟨k⟩ - 2)/(2σ)`: `B_max ∝ N/ln N`, with this
constant.

Correction: the paper prints the constant `(σ - 1)(⟨k⟩ - 2)/(σ(σ + 1))`, from Eq. (72), which
fails at `q ~ N/ln N` (`equation73_printed`). There the log-joint is
`C + (E - N) ln q - (σ/(σ - 1)) q ln q - ((m' - 1)/(σ - 1)) q ln(E/q) + O(q + ln N)`: the partition
priors of the upper levels cost `(σ/(σ - 1)) q ln q`, of the same order as the kept terms, while
the multigraph factors cost only `((m' - 1)/(σ - 1)) q ln(E/q) + O(q) = O(q ln ln N)`, since
`E/q ~ ln N`, and not `q ln E` (`equation72_expansion`; numerically, for `⟨k⟩ = 3, 10, 20`,
`N ≤ 10¹²` and `q` across `[1, N/2]`, the remainder stays between `1.5` and `4.8` times
`q + ln N` for `σ = 2, 3, 4`). Setting the derivative to zero gives
`q* = (E - N)/((σ/(σ - 1)) ln N + c_σ ln ln N + O(1))`, `c_σ = (σ - 2)(σ + 1)/(2(σ - 1))`, hence the
limit, approached slowly. Numbers: `σ = 2`, `⟨k⟩ = 10`: `q* ln N/N = 2.053, 2.029, 2.019, 2.014,
2.006, 2.002, 2.001` at `N = 10⁴, 10⁶, 10⁸, 10¹⁰, 10²⁰, 10⁵⁰, 10¹⁰⁰`, against `2` (printed:
`1.333`); `σ = 2`, `⟨k⟩ = 20`: `4.568, 4.494, 4.480, 4.477, 4.482, 4.492, 4.496` against `4.5`
(printed: `3`); `σ = 3`, `⟨k⟩ = 10`: `2.519, 2.536, 2.574, 2.615, 2.635, 2.648, 2.653` at
`N = 10⁶, 10¹⁰, 10²⁰, 10⁵⁰, 10¹⁰⁰, 10²⁰⁰, 10³⁰⁰`, against `2.667` (printed: `1.333`); `σ = 4`,
`⟨k⟩ = 10`: `2.707, 2.745, 2.817, 2.897, 2.937, 2.963, 2.973` against `3` (printed: `1.2`).

Proof: the paper's route, with Eqs. (68) and (72) in the forms that hold at `q ~ N/ln N`. Eq. (68)
in its sharp form (`equation68_sharp`), less the expansion of its edge-prior term, gives the
likelihood, the degree prior and the partition prior as `C + (E - N) ln q` up to
`O(q ln((N + E)/q + 2) + ln(N + E))`; Eq. (72) at a real number of groups (`equation72_real`),
which the maximizer ranges over, gives the prior of the uniform hierarchy as
`-(σ/(σ - 1)) q ln q` up to `O(q ln(E/q + σ²) + q + ln(E + σ²))`. The sharp error of Eq. (68) is
needed: the coarser error `O(q ln N)` of `equation68` is of order `N` at `q ~ N/ln N`, the size of
the terms that fix the maximizer. At `q = t N/ln N` the log-joint less `C + (E - N) ln(N/ln N)`,
divided by `N`, converges uniformly on the compact sets of `t > 0` to
`(⟨k⟩/2 - 1) ln t - (σ/(σ - 1)) t`, whose maximizer is `(σ - 1)(⟨k⟩ - 2)/(2σ)`; it is below that
maximum by a margin for `t` small and, since `ln q ≥ (ln N)/2` there, for `t` large.

Departure from the paper: the paper maximizes the leading form of `ln P(e)` before Eq. (72),
`-c q ln E`, which does not hold at the maximizer, `q ~ N/ln N`, since `ln q/ln E → 1` there: the
partition priors of the upper levels cost `(σ/(σ - 1)) q ln q` and the multigraph factors only
`O(q ln ln N)` (which is why the printed constant fails). The proof uses in its place the expansion
of Eq. (72) at real `q` (`equation72_real`), whose leading term is that of the partition priors. -/
theorem equation73 {σ : ℕ} (hσ : 2 ≤ σ) {ι : Type*} {l : Filter ι} {kbar : ℝ} (hk : 2 < kbar)
    {N E q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedNestedLogJoint σ (N i) (E i)) (Set.Icc 1 (N i / 2)) (q i)) :
    Tendsto (fun i => q i * Real.log (N i) / N i) l
      (𝓝 ((σ - 1) * (kbar - 2) / (2 * σ))) := by
  -- Eq. (68) less its edge-prior term, and Eq. (72) at real `q`
  obtain ⟨K₀, hK₀, h68⟩ := equation68_sharp
  obtain ⟨K₃, hK₃, hedge⟩ := planted_edge_approx
  obtain ⟨K₂, hK₂, hhier⟩ := equation72_real hσ
  have hbase : ∀ N E q : ℝ, 2 ≤ N → 0 ≤ E → 1 ≤ q → q ≤ N / 2 →
      |plantedLogLikelihood E q + plantedLogDegreePrior N E q + plantedLogPartitionPrior N q -
          plantedLogJointConst N E - (E - N) * Real.log q| ≤ (K₀ + K₃) * sec5Err N E q := by
    intro N E q hN hE hq hqN
    have a : |plantedFlatLogJoint N E q - plantedLogJointConst N E - plantedLogJointApprox N E q| ≤
        K₀ * sec5Err N E q := h68 N E q hN hE hq hqN
    have b := hedge N E q hN hE hq hqN
    have e : plantedLogLikelihood E q + plantedLogDegreePrior N E q + plantedLogPartitionPrior N q -
        plantedLogJointConst N E - (E - N) * Real.log q =
        (plantedFlatLogJoint N E q - plantedLogJointConst N E - plantedLogJointApprox N E q) -
          (plantedLogEdgePrior E q + (E + q ^ 2 / 2) * Real.binEntropy (E / (E + q ^ 2 / 2))) := by
      rw [plantedFlatLogJoint, plantedLogJointApprox]
      ring
    rw [e]
    exact (abs_sub _ _).trans ((add_le_add a b).trans_eq (add_mul _ _ _).symm)
  set K₁ := K₀ + K₃ with hK₁def
  have hK₁ : 0 ≤ K₁ := by positivity
  have hσR : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
  have ha : 0 < (σ : ℝ) / (σ - 1) := div_pos (by linarith) (by linarith)
  have he : 1 < kbar / 2 := by linarith
  have hc₀ : (1 : ℝ) ≤ (σ : ℝ) ^ 2 := by nlinarith
  have hE1 : ∀ᶠ i in l, 1 ≤ E i := by
    filter_upwards [hE.eventually (Ioi_mem_nhds he), hN.eventually_ge_atTop 1] with i hi hN1
    have hi : 1 < E i / N i := hi
    rw [lt_div_iff₀ (by linarith), one_mul] at hi
    linarith
  have hJ : NLogSetup l N E (fun i => plantedLogJointConst (N i) (E i))
      (fun i => plantedNestedLogJoint σ (N i) (E i)) ((σ : ℝ) / (σ - 1)) ((σ : ℝ) ^ 2)
      (K₁ + K₂) := by
    filter_upwards [hN.eventually_ge_atTop 2, hE1] with i hN2 hE1 q hq1 hqN
    have h1 := hbase (N i) (E i) q hN2 (by linarith) hq1 hqN
    have h2 := hhier (E i) q hE1 hq1
    have hq0 : 0 < q := by linarith
    have hl1 : Real.log ((N i + E i) / q + 2) ≤ Real.log ((N i + E i) / q + (σ : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hl2 : Real.log (N i + E i) ≤ Real.log (N i + E i + (σ : ℝ) ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    have hl3 : Real.log (E i / q + (σ : ℝ) ^ 2) ≤ Real.log ((N i + E i) / q + (σ : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by
        have : E i / q ≤ (N i + E i) / q := div_le_div_of_nonneg_right (by linarith) hq0.le
        linarith)
    have hl4 : Real.log (E i + (σ : ℝ) ^ 2) ≤ Real.log (N i + E i + (σ : ℝ) ^ 2) :=
      Real.log_le_log (by nlinarith) (by linarith)
    have hl5 : 0 ≤ Real.log ((N i + E i) / q + (σ : ℝ) ^ 2) := Real.log_nonneg (by
      have : 0 ≤ (N i + E i) / q := by positivity
      linarith)
    have hErr1 : sec5Err (N i) (E i) q ≤ nlogErr ((σ : ℝ) ^ 2) (N i) (E i) q := by
      unfold sec5Err nlogErr
      have := mul_le_mul_of_nonneg_left hl1 hq0.le
      linarith
    have hErr2 : q * Real.log (E i / q + (σ : ℝ) ^ 2) + q + Real.log (E i + (σ : ℝ) ^ 2) ≤
        nlogErr ((σ : ℝ) ^ 2) (N i) (E i) q := by
      unfold nlogErr
      have := mul_le_mul_of_nonneg_left hl3 hq0.le
      linarith
    have e : plantedNestedLogJoint σ (N i) (E i) q - plantedLogJointConst (N i) (E i) -
        ((E i - N i) * Real.log q - (σ : ℝ) / (σ - 1) * q * Real.log q) =
        (plantedLogLikelihood (E i) q + plantedLogDegreePrior (N i) (E i) q +
            plantedLogPartitionPrior (N i) q - plantedLogJointConst (N i) (E i) -
            (E i - N i) * Real.log q) +
          (logUniformHierarchyPrior σ (E i) q + (σ : ℝ) / (σ - 1) * q * Real.log q) := by
      unfold plantedNestedLogJoint
      ring
    rw [e]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ K₁ * sec5Err (N i) (E i) q +
          K₂ * (q * Real.log (E i / q + (σ : ℝ) ^ 2) + q + Real.log (E i + (σ : ℝ) ^ 2)) :=
          add_le_add h1 h2
      _ ≤ K₁ * nlogErr ((σ : ℝ) ^ 2) (N i) (E i) q + K₂ * nlogErr ((σ : ℝ) ^ 2) (N i) (E i) q :=
          add_le_add (mul_le_mul_of_nonneg_left hErr1 hK₁) (mul_le_mul_of_nonneg_left hErr2 hK₂)
      _ = _ := by ring
  have h := nlog_tendsto he ha hc₀ (by positivity) hN hE hJ hq
  have hc : (kbar / 2 - 1) / ((σ : ℝ) / (σ - 1)) = (σ - 1) * (kbar - 2) / (2 * σ) := by
    have : (σ : ℝ) - 1 ≠ 0 := by linarith
    have : (σ : ℝ) ≠ 0 := by linarith
    field_simp
  rwa [hc] at h

/-- **Eq. (73)** (`peixoto2017:eq73`), counterexample to the printed constant. For `σ ≥ 2`, along
any nontrivial filter on which `N → ∞` and `E/N → ⟨k⟩/2` with `⟨k⟩ > 2`, the maximizers `q*` of the
log-joint of the uniform hierarchy over `q ∈ [1, N/2]` do not satisfy
`q* ln N / N → (σ - 1)(⟨k⟩ - 2)/(σ(σ + 1))`, the constant of Eq. (73): their limit is
`(σ - 1)(⟨k⟩ - 2)/(2σ)` (`equation73`), and `2σ ≠ σ(σ + 1)`. The maximizers exist
(`plantedNestedLogJoint_exists_isMaxOn`). -/
theorem equation73_printed {σ : ℕ} (hσ : 2 ≤ σ) {ι : Type*} {l : Filter ι} [l.NeBot]
    {kbar : ℝ} (hk : 2 < kbar) {N E q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedNestedLogJoint σ (N i) (E i)) (Set.Icc 1 (N i / 2)) (q i)) :
    ¬ Tendsto (fun i => q i * Real.log (N i) / N i) l
      (𝓝 ((σ - 1) * (kbar - 2) / (σ * (σ + 1)))) := by
  intro h
  have heq := tendsto_nhds_unique (equation73 hσ hk hN hE hq) h
  have hσ' : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
  have ha : 0 < ((σ : ℝ) - 1) * (kbar - 2) := mul_pos (by linarith) (by linarith)
  rw [div_eq_div_iff (by positivity) (by positivity)] at heq
  nlinarith [mul_pos ha (by nlinarith : (0 : ℝ) < σ * (σ - 1))]

end Peixoto2017
