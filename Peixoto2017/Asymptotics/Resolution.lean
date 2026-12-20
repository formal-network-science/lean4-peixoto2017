module

public import Peixoto2017.Resolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Cast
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

The claims: the expansion of Eq. (68) with an explicit error; the law `B* = min(B, x(⟨k⟩) √N)` of
Eqs. (69)-(70) for every maximizer, in each regime of `B/√N`; for the canonical variants, the same
`√N` law with the constant `x₁(⟨k⟩)` of their own leading-order equation for Eq. (51) and
`x(⟨k⟩)` for Eq. (55), where the paper states `√(N/ln N)`; for the prior conditioned on the degree
counts, the law `x(⟨k⟩) √N` of the uniform prior, for regular degree sequences; for the uniform
hierarchy, the `N/ln N` law with the constant
`(σ - 1)(⟨k⟩ - 2)/(2σ)` where Eq. (73) prints `(σ - 1)(⟨k⟩ - 2)/(σ(σ + 1))`, and the leading form
of `ln P(e)` that replaces the one stated before Eq. (72).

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

/-! ## Eq. (67): the maximizers exist -/

/-- **Eq. (67)** (`peixoto2017:eq67`). For `N ≥ 2`, `E ≥ 0` and `1 ≤ b ≤ N/2`, the log-joint of
the flat model attains its maximum over `q ∈ [1, b]`: it is continuous there, the arguments of
`Γ` being at least `1`. -/
theorem plantedFlatLogJoint_exists_isMaxOn {N E b : ℝ} (hN : 2 ≤ N) (hE : 0 ≤ E) (hb : 1 ≤ b)
    (hbN : b ≤ N / 2) :
    ∃ q ∈ Set.Icc 1 b, IsMaxOn (plantedFlatLogJoint N E) (Set.Icc 1 b) q := by
  sorry

/-- **Eq. (67)** (`peixoto2017:eq67`). For `σ ≥ 2`, `N ≥ 2` and `E ≥ 0`, the log-joint of the
uniform hierarchy attains its maximum over `q ∈ [1, N/2]`: it is continuous there, the factors of
the level that `⌈log_σ q⌉` adds when `q` crosses `σ^L` vanishing at `q = σ^L`. -/
theorem plantedNestedLogJoint_exists_isMaxOn {σ : ℕ} (hσ : 2 ≤ σ) {N E : ℝ} (hN : 2 ≤ N)
    (hE : 0 ≤ E) :
    ∃ q ∈ Set.Icc 1 (N / 2), IsMaxOn (plantedNestedLogJoint σ N E) (Set.Icc 1 (N / 2)) q := by
  sorry

/-- **Eq. (67)** (`peixoto2017:eq67`). For `N ≥ 2` and `E ≥ 0`, the log-joint of option 1
(Eq. (51)) attains its maximum over `q ∈ [1, N/2]`. -/
theorem plantedCanonical1LogJoint_exists_isMaxOn {N E : ℝ} (hN : 2 ≤ N) (hE : 0 ≤ E) :
    ∃ q ∈ Set.Icc 1 (N / 2), IsMaxOn (plantedCanonical1LogJoint N E) (Set.Icc 1 (N / 2)) q := by
  sorry

/-- **Eq. (67)** (`peixoto2017:eq67`). For `N ≥ 2` and `E ≥ 0`, the log-joint of option 2
(Eq. (55)) attains its maximum over `q ∈ [1, N/2]`. -/
theorem plantedCanonical2LogJoint_exists_isMaxOn {N E : ℝ} (hN : 2 ≤ N) (hE : 0 ≤ E) :
    ∃ q ∈ Set.Icc 1 (N / 2), IsMaxOn (plantedCanonical2LogJoint N E) (Set.Icc 1 (N / 2)) q := by
  sorry

/-! ## Eqs. (68)-(70): the flat model -/

/-- The terms of the log-joint of the planted partition that do not depend on `q` (besides
`ln Ξ(A)`): `C(N, E) = E ln(2E) + E + N ln N - (N + 2E) ln(N + 2E)`, the sum of the leading Stirling
terms of Eqs. (63), (64) and (66). -/
noncomputable def plantedLogJointConst (N E : ℝ) : ℝ :=
  E * Real.log (2 * E) + E + N * Real.log N - (N + 2 * E) * Real.log (N + 2 * E)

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
`N ≤ 10⁶` and `E ≤ 10¹²`. -/
theorem equation68 :
    ∃ K : ℝ, ∀ N E q : ℝ, 2 ≤ N → 0 ≤ E → 1 ≤ q → q ≤ N / 2 →
      |plantedFlatLogJoint N E q - plantedLogJointConst N E - plantedLogJointApprox N E q| ≤
        K * (q * Real.log (N + E) + Real.log (N + E)) := by
  sorry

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
on `[1, N/2]` at these values, so that the maximizer over `[1, B]` is `min(B, q*)`. -/
theorem sec5_sqrtN {ι : Type*} {l : Filter ι} {kbar β x : ℝ} (hk : 2 < kbar) (hβ : 0 < β)
    (hx : 0 < x) (hx70 : kbar - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / kbar))
    {N E B q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hB : Tendsto (fun i => B i / Real.sqrt (N i)) l (𝓝 β))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (min (B i) (N i / 2)) ∧
      IsMaxOn (plantedFlatLogJoint (N i) (E i)) (Set.Icc 1 (min (B i) (N i / 2))) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 (min β x)) := by
  sorry

/-- **Eqs. (69)-(70)** (`peixoto2017:sec5:sqrtN`), many planted groups. As `sec5_sqrtN`, with
`B/√N → ∞`: every maximizer `q*` of the log-joint of the flat model over `q ∈ [1, min(B, N/2)]`
satisfies `q*/√N → x(⟨k⟩)`, the solution of Eq. (70). -/
theorem sec5_sqrtN_atTop {ι : Type*} {l : Filter ι} {kbar x : ℝ} (hk : 2 < kbar) (hx : 0 < x)
    (hx70 : kbar - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / kbar))
    {N E B q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hB : Tendsto (fun i => B i / Real.sqrt (N i)) l atTop)
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (min (B i) (N i / 2)) ∧
      IsMaxOn (plantedFlatLogJoint (N i) (E i)) (Set.Icc 1 (min (B i) (N i / 2))) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 x) := by
  sorry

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
  sorry

/-- **Eq. (69)** (`peixoto2017:eq69`). `B_max = x(⟨k⟩) √N`: along any filter on which `N → ∞` and
`E/N → ⟨k⟩/2` with `⟨k⟩ > 2`, every maximizer `q*` of the log-joint of the flat model over
`q ∈ [1, N/2]` satisfies `q*/√N → x(⟨k⟩)`, the solution of Eq. (70). -/
theorem equation69 {ι : Type*} {l : Filter ι} {kbar x : ℝ} (hk : 2 < kbar) (hx : 0 < x)
    (hx70 : kbar - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / kbar))
    {N E q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedFlatLogJoint (N i) (E i)) (Set.Icc 1 (N i / 2)) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 x) := by
  sorry

/-! ## Sec. V, the canonical variants: `B_max ∝ √N` -/

/-- The leading form of the log-joint of option 1 (Eq. (51)) at the planted partition merged into
`q` groups, up to the terms that do not depend on `q`:
`F₁(q) = (E - N) ln q - E ln(1 + q²/E) - (q²/2) ln(1 + 2E/q²)`. It differs from the right-hand side
of Eq. (68), `(E - N) ln q - E ln(1 + q²/(2E)) - (q²/2) ln(1 + 2E/q²)`, in the term of the
diagonal edge counts: the prior of option 1 gives each `e_rr/2 = E/q` a geometric law of mean
`p n²/2 = E/q²`. -/
noncomputable def canonical1LogJointApprox (N E q : ℝ) : ℝ :=
  (E - N) * Real.log q - E * Real.log (1 + q ^ 2 / E) - q ^ 2 / 2 * Real.log (1 + 2 * E / q ^ 2)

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
  sorry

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
  sorry

/-- **Sec. V** (`peixoto2017:sec5:variants`), the analogue of Eqs. (69)-(70) for Eq. (51). For
`E > N > 0` (`⟨k⟩ = 2E/N > 2`), the leading form `F₁` of the log-joint of option 1 has a unique
maximizer `q*` on `(0, ∞)`, and `q* = x₁ √N` where `x₁` is the unique positive solution of
`⟨k⟩ - 2 = 2x² ln(1 + ⟨k⟩/x²) + 2⟨k⟩² x²/((⟨k⟩ + x²)(⟨k⟩ + 2x²))`. Indeed
`q F₁'(q) = N(⟨k⟩/2 - 1) - q² ln(1 + 2E/q²) - 2E q²/(E + q²) + 2E q²/(q² + 2E)`, which at
`q = x √N` is `N/2` times the difference of the two sides. The first term of the right-hand side is
that of Eq. (70) (`2x² f'(1 + x²/⟨k⟩) = 2x² ln(1 + ⟨k⟩/x²)`); the second, positive, comes from the
diagonal term of `F₁`, so that `x₁(⟨k⟩) < x(⟨k⟩)`: `x₁(10) = 1.20976` against `x(10) = 1.57194`,
`x₁(20) = 1.89503`, `x₁(3) = 0.34743`. With `t = x²/⟨k⟩` the right-hand side is
`2⟨k⟩ (t ln(1 + 1/t) + t/((1 + t)(1 + 2t)))`, increasing in `t` from `0` to `2⟨k⟩`. -/
theorem sec5_variants_equation51 {N E : ℝ} (hN : 0 < N) (hNE : N < E) :
    ∃ q, 0 < q ∧ IsMaxOn (canonical1LogJointApprox N E) (Set.Ioi 0) q ∧
      (∀ q', 0 < q' → IsMaxOn (canonical1LogJointApprox N E) (Set.Ioi 0) q' → q' = q) ∧
      ∃ x, 0 < x ∧ q = x * Real.sqrt N ∧
        2 * E / N - 2 = 2 * x ^ 2 * Real.log (1 + 2 * E / N / x ^ 2) +
          2 * (2 * E / N) ^ 2 * x ^ 2 / ((2 * E / N + x ^ 2) * (2 * E / N + 2 * x ^ 2)) ∧
        ∀ y, 0 < y → 2 * E / N - 2 = 2 * y ^ 2 * Real.log (1 + 2 * E / N / y ^ 2) +
          2 * (2 * E / N) ^ 2 * y ^ 2 / ((2 * E / N + y ^ 2) * (2 * E / N + 2 * y ^ 2)) →
          y = x := by
  sorry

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
`x₁(20) = 1.89503`; at `⟨k⟩ = 3`, `0.3501, 0.3477, 0.3475, 0.3474` against `x₁(3) = 0.34743`. -/
theorem sec5_variants_canonical51 {ι : Type*} {l : Filter ι} {kbar x : ℝ} (hk : 2 < kbar)
    (hx : 0 < x)
    (hx51 : kbar - 2 = 2 * x ^ 2 * Real.log (1 + kbar / x ^ 2) +
      2 * kbar ^ 2 * x ^ 2 / ((kbar + x ^ 2) * (kbar + 2 * x ^ 2)))
    {N E q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedCanonical1LogJoint (N i) (E i)) (Set.Icc 1 (N i / 2)) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 x) := by
  sorry

/-- **Sec. V** (`peixoto2017:sec5:variants`), Eq. (55). Along any filter on which `N → ∞` and
`E/N → ⟨k⟩/2` with `⟨k⟩ > 2`, every maximizer `q*` of the log-joint of option 2 over
`q ∈ [1, N/2]` satisfies `q*/√N → x(⟨k⟩)`, the solution of Eq. (70): the leading form of option 2
is the right-hand side of Eq. (68) (`sec5_variants_expansion55`), and `B_max = x(⟨k⟩) √N` is that
of the microcanonical model.

The paper states `B_max ∝ √(N/ln N)` for Eq. (55) (Sec. V, after Eq. (70)), attributing the
`√(ln N)` to the fluctuating number of edges; the factor `P(E | q)` that makes it fluctuate is
`O(ln(E + q²))` in logarithm and nearly independent of `q`. Numbers: at `⟨k⟩ = 10`,
`q*/√N = 1.5897, 1.5721, 1.5719, 1.5719` at `N = 10⁴, 10⁸, 10¹², 10¹⁶`, against
`x(10) = 1.57194`; at `⟨k⟩ = 3`, `0.4170, 0.4140, 0.4139, 0.4139` against `x(3) = 0.41392`. -/
theorem sec5_variants_canonical55 {ι : Type*} {l : Filter ι} {kbar x : ℝ} (hk : 2 < kbar)
    (hx : 0 < x) (hx70 : kbar - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / kbar))
    {N E q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedCanonical2LogJoint (N i) (E i)) (Set.Icc 1 (N i / 2)) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 x) := by
  sorry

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
  sorry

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
`x(3) = 0.41392`. -/
theorem sec5_variants_regular {ι : Type*} {l : Filter ι} {k : ℕ} (hk : 2 < k) {x : ℝ}
    (hx : 0 < x) (hx70 : (k : ℝ) - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / k))
    {N q : ι → ℝ} (hN : Tendsto N l atTop)
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedRegularLogJoint k (N i)) (Set.Icc 1 (N i / 2)) (q i)) :
    Tendsto (fun i => q i / Real.sqrt (N i)) l (𝓝 x) := by
  sorry

/-! ## Eqs. (72)-(73): the uniform hierarchy -/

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
  sorry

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
  sorry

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
`⟨k⟩ = 10`: `2.707, 2.745, 2.817, 2.897, 2.937, 2.963, 2.973` against `3` (printed: `1.2`). -/
theorem equation73 {σ : ℕ} (hσ : 2 ≤ σ) {ι : Type*} {l : Filter ι} {kbar : ℝ} (hk : 2 < kbar)
    {N E q : ι → ℝ} (hN : Tendsto N l atTop)
    (hE : Tendsto (fun i => E i / N i) l (𝓝 (kbar / 2)))
    (hq : ∀ᶠ i in l, q i ∈ Set.Icc 1 (N i / 2) ∧
      IsMaxOn (plantedNestedLogJoint σ (N i) (E i)) (Set.Icc 1 (N i / 2)) (q i)) :
    Tendsto (fun i => q i * Real.log (N i) / N i) l
      (𝓝 ((σ - 1) * (kbar - 2) / (2 * σ))) := by
  sorry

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
