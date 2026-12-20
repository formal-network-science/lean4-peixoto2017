module

public import Peixoto2017.Defs
public import Peixoto2017.PartitionPrior
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Cast

/-! # Peixoto 2017, Secs. II and III: the asymptotic claims on the model and its priors

Precise readings of the approximate claims of Secs. II and III on the microcanonical model and on
the priors of the partition and of the degrees.

* The multiple edges of the configuration model (Sec. II): the exact expected numbers of
  self-loops and of pairs of parallel edges, a bound on their sum that depends on the largest
  degree only, hence `O(1/N)` of them per edge when `E ≥ cN`. The probability of some self-loop
  or multiple edge does not decrease with `N` (`3`-regular degrees), and the per-edge bound needs
  bounded degrees (a hub with `h` leaves). With more than one group, the constraints of the groups
  can force parallel edges with probability one.
* The entropy form of the prior of the partition (Eq. (18)): `ln P(b, n | B)` lies between
  `-N H(n) - (B - 1) ln(N + 1)` and `-N H(n)`, and no other prior of the group sizes gains more
  than `(B - 1) ln(N + 1)` over it.
* The degree of a node under the non-degree-corrected prior (binomial, tending to Poisson) and
  under the uniform prior of Eq. (26) (tending to geometric), with the moments of the limit laws.
* The entropy form of the prior conditioned on the degree counts (Eq. (39)) with an explicit
  constant, and the bound on what the knowledge of the true degree counts gains over it. -/

@[expose] public section

namespace Peixoto2017

open Finset Filter Topology
open scoped Nat

variable {N B : ℕ}

/-! ## Multiple edges (Sec. II) -/

/-- The number `∑_i A_ii/2` of self-loops of a multigraph. -/
def selfLoopCount (A : Fin N → Fin N → ℕ) : ℕ :=
  ∑ i, A i i / 2

/-- The number `∑_{i<j} C(A_ij, 2)` of pairs of parallel edges of a multigraph: the pairs of
distinct edges with the same two distinct ends. -/
def parallelPairCount (A : Fin N → Fin N → ℕ) : ℕ :=
  ∑ i, ∑ j ∈ Ioi i, (A i j).choose 2

/-- The configuration model of the degrees `k` (Peixoto 2017, Sec. II): the likelihood of
Eq. (3) with one group, `e_11 = ∑_i k_i`, which is the law of the multigraph of a uniformly random
pairing of all the half-edges. -/
noncomputable def configModel (k : Fin N → ℕ) (A : Fin N → Fin N → ℕ) : ℝ :=
  likelihood k (fun _ _ : Fin 1 => ∑ i, k i) (fun _ => 0) A

/-- **Sec. II** (`peixoto2017:sec2:multiedge`), the self-loops. In the configuration model with
`2E` half-edges, each pair of distinct half-edges is paired with probability `1/(2E - 1)`, so
that the expected number of self-loops is `∑_i C(k_i, 2)/(2E - 1)`. -/
theorem sec2_multiedge_selfLoops (k : Fin N → ℕ) (E : ℕ) (hk : ∑ i, k i = 2 * E) :
    HasSum (fun A : Fin N → Fin N → ℕ => configModel k A * selfLoopCount A)
      (∑ i, ((k i).choose 2 : ℝ) / (2 * E - 1)) := by
  sorry

/-- **Sec. II** (`peixoto2017:sec2:multiedge`), the parallel edges. In the configuration model
with `2E` half-edges, two disjoint pairs of half-edges are both paired with probability
`1/((2E - 1)(2E - 3))`; two half-edges of `i` and two of `j ≠ i` form two edges between `i` and
`j` in two ways, so that the expected number of pairs of parallel edges is
`∑_{i<j} 2 C(k_i, 2) C(k_j, 2)/((2E - 1)(2E - 3))`. (For `E ≤ 1` both sides are zero.) -/
theorem sec2_multiedge_parallelPairs (k : Fin N → ℕ) (E : ℕ) (hk : ∑ i, k i = 2 * E) :
    HasSum (fun A : Fin N → Fin N → ℕ => configModel k A * parallelPairCount A)
      (∑ i, ∑ j ∈ Ioi i,
        2 * ((k i).choose 2 : ℝ) * (k j).choose 2 / ((2 * E - 1) * (2 * E - 3))) := by
  sorry

/-- **Sec. II** (`peixoto2017:sec2:multiedge`). In the configuration model with all degrees at
most `d`, the expected number of self-loops plus the expected number of pairs of parallel edges is
at most `d(d - 1)`, whatever the numbers of nodes and edges.

From the exact expectations (`sec2_multiedge_selfLoops`, `sec2_multiedge_parallelPairs`) and
`∑_i k_i(k_i - 1) ≤ 2E(d - 1)`, the sum is at most
`(d - 1)E/(2E - 1) + (d - 1)²E²/((2E - 1)(2E - 3))` for `E ≥ 2`, at most `(3/5) d(d - 1)` for
`E ≥ 3`, and it tends to `(d² - 1)/4` for `d`-regular degrees as `E → ∞`. For `E ≤ 2` the
multigraph has at most two edges, so that the count is at most `2`, and it is `0` unless some
degree is at least `2`. -/
theorem sec2_multiedge (k : Fin N → ℕ) (E d : ℕ) (hk : ∑ i, k i = 2 * E) (hd : ∀ i, k i ≤ d) :
    ∑' A : Fin N → Fin N → ℕ,
        configModel k A * ((selfLoopCount A + parallelPairCount A : ℕ) : ℝ) ≤
      (d : ℝ) * ((d : ℝ) - 1) := by
  sorry

/-- **Sec. II** (`peixoto2017:sec2:multiedge`). "As is true with the traditional configuration
model, the probability of multiple edges will decrease with `1/N` for sparse networks with
`E ∝ N` edges": in the configuration model with all degrees at most `d` and `E ≥ cN` edges, the
expected number of self-loops and pairs of parallel edges per edge is at most `d(d - 1)/(cN)`.

The claim is read per edge: the expected number of self-loops and pairs of parallel edges divided
by the number of edges. The probability that the multigraph has some self-loop or some multiple
edge does not tend to zero: for `3`-regular degrees it is at least `1/2` for every `N`
(`sec2_multiedge_cubic`) and tends to `1 - e^{-2} ≈ 0.865`.

The paper's condition, sparse networks with `E ∝ N`, is not enough. With `S = ∑_i k_i (k_i - 1)`,
the expected numbers of self-loops and of pairs of parallel edges per edge are of the orders
`S/E²` and `S²/E³`, which are `O(1/N)` for bounded degrees, or more generally when `S = O(E)`. A
hub of degree `h` joined to `h` leaves has `E = N - 1` edges and about `1/4` self-loop per edge in
expectation (`sec2_multiedge_star`). -/
theorem sec2_multiedge_perEdge (k : Fin N → ℕ) (E d : ℕ) (hk : ∑ i, k i = 2 * E)
    (hd : ∀ i, k i ≤ d) {c : ℝ} (hc : 0 < c) (hE : c * N ≤ E) :
    (∑' A : Fin N → Fin N → ℕ,
        configModel k A * ((selfLoopCount A + parallelPairCount A : ℕ) : ℝ)) / E ≤
      (d : ℝ) * ((d : ℝ) - 1) / (c * N) := by
  sorry

/-- **Sec. II** (`peixoto2017:sec2:multiedge`), counterexample to the printed claim "the
probability of multiple edges will decrease with `1/N`". For `3`-regular degrees on `N = 2m`
nodes, `m ≥ 1`, the probability that the multigraph of the configuration model has a self-loop or
a pair of parallel edges is at least `1/2`, for every `N`; it tends to `1 - e^{-2} ≈ 0.865` (the
numbers of self-loops and of double edges tend to independent Poisson laws of means `1` and `1`).
The expected number per edge does tend to zero (`sec2_multiedge_perEdge`).

The bound comes from the self-loops alone: their number `S` satisfies
`1[S ≥ 1] ≥ S - C(S, 2)`, with `E[S] = 3N/(3N - 1)` (`sec2_multiedge_selfLoops`) and, since a node
of degree `3` carries at most one self-loop, `E[C(S, 2)] = 9 C(N, 2)/((3N - 1)(3N - 3)) =
3N/(2(3N - 1))`, so that a self-loop has probability at least `3N/(2(3N - 1)) > 1/2` (equality at
`N = 2`). Numbers: the probability is `1` at `N = 2` and `337/385 ≈ 0.875` at `N = 4` (exact),
and about `0.868, 0.864, 0.866` at `N = 10², 10³, 10⁴` (simulated). -/
theorem sec2_multiedge_cubic (m : ℕ) (hm : 1 ≤ m) :
    1 / 2 ≤ ∑' A : Fin (2 * m) → Fin (2 * m) → ℕ, configModel (fun _ => 3) A *
      (if 0 < selfLoopCount A + parallelPairCount A then 1 else 0) := by
  sorry

/-- **Sec. II** (`peixoto2017:sec2:multiedge`), counterexample to the per-edge reading under the
paper's condition alone, sparse networks with `E ∝ N`. A hub of degree `h` joined to `h` leaves,
on `N = h + 1` nodes, has `E = h = N - 1` edges, and in the configuration model its expected
number of self-loops is `C(h, 2)/(2h - 1) ≥ (h - 1)/4`, so that the expected number per edge
tends to `1/4` and not to zero. The per-edge bound of `sec2_multiedge_perEdge` needs bounded
degrees. -/
theorem sec2_multiedge_star (h : ℕ) :
    let k : Fin (h + 1) → ℕ := fun i => if i = 0 then h else 1
    ∑ i, k i = 2 * h ∧
      HasSum (fun A : Fin (h + 1) → Fin (h + 1) → ℕ => configModel k A * selfLoopCount A)
        ((h.choose 2 : ℝ) / (2 * h - 1)) ∧
      ((h : ℝ) - 1) / 4 ≤ (h.choose 2 : ℝ) / (2 * h - 1) := by
  intro k
  have hk0 : k 0 = h := ite_eq_left rfl
  have hks : ∀ j : Fin h, k j.succ = 1 := fun j => ite_eq_right (Fin.succ_ne_zero j)
  have hsum : ∑ i, k i = 2 * h := by
    rw [Fin.sum_univ_succ, hk0]
    simp only [hks, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    ring
  refine ⟨hsum, ?_, ?_⟩
  · convert sec2_multiedge_selfLoops k h hsum using 1
    rw [Fin.sum_univ_succ, hk0]
    simp [hks]
  · rcases Nat.eq_zero_or_pos h with rfl | hh
    · norm_num
    · have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
      rw [Nat.cast_choose_two, div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith

/-- **Sec. II** (`peixoto2017:sec2:multiedge`), with more than one group. The paper states that
multiple edges become rare in sparse networks for the model of Eq. (3) as for the configuration
model; with more than one group this needs assumptions on the groups. Two groups of one node
each, with `e_12 = E`: the likelihood of Eq. (3) gives probability one to the multigraph with `E`
parallel edges between the two nodes, which has `C(E, 2)` pairs of parallel edges. -/
theorem sec2_multiedge_twoSingletons (E : ℕ) :
    let A : Fin 2 → Fin 2 → ℕ := fun i j => if i = j then 0 else E
    likelihood (fun _ => E) A id A = 1 ∧ numEdges A = E ∧ parallelPairCount A = E.choose 2 := by
  sorry

/-- **Sec. II** (`peixoto2017:sec2:multiedge`), with more than one group, in the sparse regime.
The paper states that the multiple edges of the model of Eq. (3) decrease with `1/N` for sparse
networks with `E ∝ N` edges; with more than one group this is false without assumptions on the
groups, even with bounded degrees. The `N = 2m` nodes in `2m` groups of one node, the groups
`2t` and `2t + 1` joined by `e_rs = 2`: every degree is `2`, `E = N`, and the likelihood gives
probability one to the multigraph with a double edge between the nodes `2t` and `2t + 1`, which
has `N/2` pairs of parallel edges, one half per edge for every `N`. -/
theorem sec2_multiedge_pairedSingletons (m : ℕ) :
    let A : Fin (2 * m) → Fin (2 * m) → ℕ :=
      fun i j => if i ≠ j ∧ (i : ℕ) / 2 = (j : ℕ) / 2 then 2 else 0
    likelihood (fun _ => 2) A id A = 1 ∧ numEdges A = 2 * m ∧ parallelPairCount A = m := by
  sorry

/-! ## The entropy form of the prior of the partition (Eq. (18)) -/

/-- The entropy `H(n) = -∑_r (n_r/N) ln(n_r/N)` of the group sizes of a partition of `N` nodes,
in natural logarithm (Peixoto 2017, after Eq. (18)). -/
noncomputable def groupSizeEntropy (b : Fin N → Fin B) : ℝ :=
  ∑ r, Real.negMulLog ((blockSize b r : ℝ) / N)

/-- **Eq. (18)** (`peixoto2017:eq18`). The prior `P(b, n | B) = P(b | n) P(n | B)` of
Eqs. (16)-(17), at the group sizes `n` of `b`, satisfies
`-N H(n) - (B - 1) ln(N + 1) ≤ ln P(b, n | B) ≤ -N H(n)`.

The paper writes `ln P(b, n | B) ≈ -N H(n) - B ln N`, from Stirling's approximation with `B ≪ N`,
and uses it as `ln P(b, n | B) = -N H(n) + O(B ln N)`; these bounds are that statement with
explicit constants, for every `N` and `B`. They are the bounds of the method of types: the type
class of `n` has the largest probability under `n/N` among the `((B N)) ≤ (N + 1)^{B - 1}` types,
so that `e^{N H(n)}/((B N)) ≤ N!/∏_r n_r! ≤ e^{N H(n)}`. The term `-B ln N` itself is not the
second-order term: for fixed `B` and group sizes proportional to `N`,
`ln P(b, n | B) = -N H(n) - ((B - 1)/2) ln N + O(1)` (Stirling's formula with its `√(2πn)`
factors). -/
theorem equation18 (b : Fin N → Fin B) :
    -(N : ℝ) * groupSizeEntropy b - ((B : ℝ) - 1) * Real.log (N + 1) ≤
        Real.log (partitionPriorGivenB b) ∧
      Real.log (partitionPriorGivenB b) ≤ -(N : ℝ) * groupSizeEntropy b := by
  sorry

/-- **Sec. III B** (`peixoto2017:sec3b:marginal`). Replacing the hyperprior `P(n | B)` of
Eq. (17) by any other prior of the group sizes (a deeper Bayesian hierarchy) gains at most
`(B - 1) ln(N + 1)` in log-probability: if the other prior gives probability `Q ∈ (0, 1]` to the
group sizes `n` of `b`, then `ln(P(b | n) Q) - ln P(b, n | B) ≤ (B - 1) ln(N + 1)`. This is the
paper's "fairly marginal improvement proportional to `ln N`", at most `ln(N + 1)` per group.
(The hypothesis `0 < Q` is needed only because Lean's `log 0` is `0`.) -/
theorem sec3b_marginal (b : Fin N → Fin B) {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q ≤ 1) :
    Real.log (partitionGivenSizes (blockSize b) b * Q) - Real.log (partitionPriorGivenB b) ≤
      ((B : ℝ) - 1) * Real.log (N + 1) := by
  sorry

/-! ## The degree of a node under the non-degree-corrected prior (Sec. III C) -/

/-- The binomial law `Bin(e, 1/n)` at `d`: `C(e, d) (1/n)^d (1 - 1/n)^{e - d}`, the law of the
degree of a node in a group of `n` nodes with `e` half-edges under the non-degree-corrected prior
(Eq. (24)). -/
noncomputable def ndcDegreeLaw (e n d : ℕ) : ℝ :=
  (e.choose d : ℝ) * (1 / (n : ℝ)) ^ d * (1 - 1 / (n : ℝ)) ^ (e - d)

/-- **Sec. III C** (`peixoto2017:sec3c:poisson`), the exact law. Under the non-degree-corrected
prior of Eq. (24), the `e_r` half-edges of group `r` are placed independently and uniformly on its
`n_r` nodes, so that the degree of a node `i` of group `r` has the law `Bin(e_r, 1/n_r)`. Since
the nodes of a group are exchangeable, this is also the expected fraction of the nodes of group `r`
with degree `d`. The hypothesis on the empty groups makes the prior a probability distribution
(`equation24_hasSum`). -/
theorem sec3c_poisson_exact (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (h : ∀ r, blockSize b r = 0 → edgeTotal e r = 0) (i : Fin N) (d : ℕ) :
    HasSum (fun k : Fin N → ℕ => if k i = d then degreePrior .ndc e b k else 0)
      (ndcDegreeLaw (edgeTotal e (b i)) (blockSize b (b i)) d) := by
  sorry

/-- **Sec. III C** (`peixoto2017:sec3c:poisson`), the limit. The degree distribution inside a
group "approaches asymptotically a Poisson": as `n_r → ∞` with `e_r/n_r → c`, the law
`Bin(e_r, 1/n_r)` of the degree of a node (`sec3c_poisson_exact`) tends pointwise to the Poisson
law of mean `c`, `e^{-c} c^d/d!`. -/
theorem sec3c_poisson {c : ℝ} (n e : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (he : Tendsto (fun j => (e j : ℝ) / n j) atTop (𝓝 c)) (d : ℕ) :
    Tendsto (fun j => ndcDegreeLaw (e j) (n j) d) atTop
      (𝓝 (Real.exp (-c) * c ^ d / d !)) := by
  sorry

/-- **Sec. III C** (`peixoto2017:sec3c:poisson`), the moments. The Poisson law of mean `c` has
mean `c` and variance `c`, so that the standard deviation of the degrees inside group `r` is
`σ_k = √⟨k⟩_r` in the limit of `sec3c_poisson`, with `⟨k⟩_r = e_r/n_r → c`. -/
theorem sec3c_poisson_moments {c : ℝ} (hc : 0 ≤ c) :
    HasSum (fun d : ℕ => (d : ℝ) * (Real.exp (-c) * c ^ d / d !)) c ∧
      HasSum (fun d : ℕ => ((d : ℝ) - c) ^ 2 * (Real.exp (-c) * c ^ d / d !)) c := by
  sorry

/-! ## The degree of a node under the uniform prior (Sec. III C, Appendix A) -/

/-- The law `C(e - d + n - 2, n - 2)/C(e + n - 1, n - 1)` of the degree `d ≤ e` of a node in a
group of `n ≥ 2` nodes with `e` half-edges under the uniform prior of Eq. (26): the other `n - 1`
nodes share the remaining `e - d` half-edges in `((n - 1  e - d))` ways among the `((n  e))`
degree sequences. Zero for `d > e`. -/
noncomputable def uniformDegreeLaw (e n d : ℕ) : ℝ :=
  if d ≤ e then ((e - d + n - 2).choose (n - 2) : ℝ) / ((e + n - 1).choose (n - 1) : ℝ) else 0

/-- **Sec. III C** (`peixoto2017:sec3c:geometric`), the exact law. Under the uniform prior of
Eq. (26), the degree of a node `i` of group `r` with `n_r ≥ 2` nodes is `d ≤ e_r` with
probability `C(e_r - d + n_r - 2, n_r - 2)/C(e_r + n_r - 1, n_r - 1)`. Since the nodes of a group
are exchangeable, this is also the expected fraction of the nodes of group `r` with degree `d`.
The hypothesis `n_r ≥ 2` is that of the formula (with `n_r = 1` the node has degree `e_r`); the
hypothesis on the empty groups makes the prior a probability distribution
(`degreePrior_hasSum`). -/
theorem sec3c_geometric_exact (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (h : ∀ r, blockSize b r = 0 → edgeTotal e r = 0) (i : Fin N) (hi : 2 ≤ blockSize b (b i))
    (d : ℕ) :
    HasSum (fun k : Fin N → ℕ => if k i = d then degreePrior .uniform e b k else 0)
      (uniformDegreeLaw (edgeTotal e (b i)) (blockSize b (b i)) d) := by
  sorry

/-- **Sec. III C** (`peixoto2017:sec3c:geometric`) and **Appendix A**
(`peixoto2017:appA:approach`), the limit. Under the uniform prior of Eq. (26), the degree of a
node "approaches" the geometric law `p (1 - p)^d`: as `n → ∞` with `e/n → c`, the exact law of
`sec3c_geometric_exact` tends pointwise to `p (1 - p)^d` with `p = 1/(1 + c)`. This geometric law
is the marginal `(1 - e^{-λ}) e^{-λd}` of the canonical ensemble of Appendix A at
`λ = ln(1 + N/E)` (Eqs. (A3)-(A4)), so the limit is also Appendix A's claim that the canonical
ensemble approaches the microcanonical one in the thermodynamic limit. -/
theorem sec3c_geometric {c : ℝ} (n e : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (he : Tendsto (fun j => (e j : ℝ) / n j) atTop (𝓝 c)) (d : ℕ) :
    Tendsto (fun j => uniformDegreeLaw (e j) (n j) d) atTop
      (𝓝 (1 / (1 + c) * (1 - 1 / (1 + c)) ^ d)) := by
  sorry

/-- **Sec. III C** (`peixoto2017:sec3c:geometric`), the moments. The geometric law `p (1 - p)^d`,
`0 < p ≤ 1`, has mean `⟨k⟩ = (1 - p)/p` and variance `(1 - p)/p²`, so that its standard
deviation is `σ_k = √(1 - p)/p`. -/
theorem sec3c_geometric_moments {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun d : ℕ => (d : ℝ) * (p * (1 - p) ^ d)) ((1 - p) / p) ∧
      HasSum (fun d : ℕ => ((d : ℝ) - (1 - p) / p) ^ 2 * (p * (1 - p) ^ d)) ((1 - p) / p ^ 2) := by
  sorry

/-- **Sec. III C** (`peixoto2017:sec3c:geometric`), `σ_k = O(⟨k⟩)`. At `p = 1/(1 + c)`, the
geometric law has mean `(1 - p)/p = c` and standard deviation `√(1 - p)/p = √(c(1 + c))`, which
lies between `c` and `c + 1/2`, and is at least the Poisson value `√c`. -/
theorem sec3c_geometric_sd {c : ℝ} (hc : 0 ≤ c) :
    let p : ℝ := 1 / (1 + c)
    (1 - p) / p = c ∧ √(1 - p) / p = √(c * (1 + c)) ∧ c ≤ √(1 - p) / p ∧
      √(1 - p) / p ≤ c + 1 / 2 ∧ √c ≤ √(1 - p) / p := by
  sorry

/-! ## The entropy form of the prior conditioned on the degree counts (Eq. (39)) -/

/-- The entropy `H(η_r) = -∑_d (η_d^r/n_r) ln(η_d^r/n_r)` of the degree counts of group `r`, over
the degrees `d ≤ m` (with `m = e_r`, every degree of the group is at most `e_r`), in natural
logarithm (Peixoto 2017, after Eq. (39)). -/
noncomputable def degreeCountEntropy (k : Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) (m : ℕ) :
    ℝ :=
  ∑ d ∈ range (m + 1), Real.negMulLog ((degreeCount k b r d : ℝ) / blockSize b r)

/-- The probability `P(k | η) = ∏_r ∏_d η_d^r!/n_r!` (Peixoto 2017, Eq. (28)) of the degree
sequence `k` given its own degree counts, the degrees of group `r` running over `d ≤ e_r`. -/
noncomputable def degreeGivenCounts (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (k : Fin N → ℕ) : ℝ :=
  ∏ r, (∏ d ∈ range (edgeTotal e r + 1), ((degreeCount k b r d)! : ℝ)) / ((blockSize b r)! : ℝ)

/-- **Eq. (39)** (`peixoto2017:eq:k_dist_asym`), the hyperprior. For "sparse" groups,
`ln q(e_r, n_r) = O(√n_r)`: if `e_r ≤ c n_r`, then
`0 ≤ ln q(e_r, n_r) ≤ π √(2c/3) √n_r`, from `q(m, n) ≤ p(m) ≤ e^{π √(2m/3)}`. -/
theorem equation39_log_q {c : ℝ} {m n : ℕ} (h : (m : ℝ) ≤ c * n) :
    0 ≤ Real.log (restrictedPartitionCount m n) ∧
      Real.log (restrictedPartitionCount m n) ≤ Real.pi * √(2 * c / 3) * √(n : ℝ) := by
  sorry

/-- **Eq. (39)** (`peixoto2017:eq:k_dist_asym`). If every group has `e_r ≤ c n_r`, the prior
conditioned on the degree counts (Eqs. (27)-(29)) satisfies
`|ln P(k | e, b) + ∑_r n_r H(η_r)| ≤ (π √(2c/3) + 1) ∑_r √n_r`.

The paper writes `ln P(k | e, b) ≈ -∑_r n_r H(η_r) + O(√n_r)` for groups with `e_r ∝ n_r` and
`n_r ≫ 1`; this is that statement with an explicit constant, for all group sizes. The factor of
group `r` contributes `(n_r H(η_r) - ln(n_r!/∏_d η_d!)) - ln q(e_r, n_r)` to the left-hand side,
a difference of two nonnegative terms, so that its absolute value is at most the larger of them:
`n_r H(η_r) - ln(n_r!/∏_d η_d!) ≤ 2.03 √e_r + 0.09` by Stirling's bounds, since the `D` distinct
degrees of the group satisfy `D(D - 1)/2 ≤ e_r` and the counts of its nonzero degrees
`d_1 < d_2 < …` satisfy `∑_j ln η_{d_j} ≤ 2 e^{-1/2} √e_r` (from `∑_j j η_{d_j} ≤ e_r` and the
inequality of arithmetic and geometric means); and `ln q(e_r, n_r) ≤ π √(2 e_r/3)`
(`equation39_log_q`). No `ln n_r` term is needed. -/
theorem equation39 {c : ℝ} (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B) (k : Fin N → ℕ)
    (hk : DegreesFit k b e) (hsparse : ∀ r, (edgeTotal e r : ℝ) ≤ c * blockSize b r) :
    |Real.log (degreePrior .distributed e b k) +
        ∑ r, (blockSize b r : ℝ) * degreeCountEntropy k b r (edgeTotal e r)| ≤
      (Real.pi * √(2 * c / 3) + 1) * ∑ r, √(blockSize b r : ℝ) := by
  sorry

/-- **Eq. (39)** (`peixoto2017:eq:k_dist_asym`), the remark after it. "An exact prior knowledge
of the true degree distribution in each group would improve the log-probability only by a factor
`O(√n_r)`": if a prior of the degree counts gives probability `Q ∈ (0, 1]` to the degree counts
of `k` (`Q = 1` for the exact knowledge), the gain `ln(P(k | η) Q) - ln P(k | e, b)` over the
prior of Eqs. (27)-(29) is at most `∑_r ln q(e_r, n_r) ≤ π √(2c/3) ∑_r √n_r` when
`e_r ≤ c n_r`. (The hypothesis `0 < Q` is needed only because Lean's `log 0` is `0`.) -/
theorem equation39_trueCounts {c : ℝ} (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (k : Fin N → ℕ) (hk : DegreesFit k b e)
    (hsparse : ∀ r, (edgeTotal e r : ℝ) ≤ c * blockSize b r) {Q : ℝ} (hQ0 : 0 < Q)
    (hQ1 : Q ≤ 1) :
    Real.log (degreeGivenCounts e b k * Q) - Real.log (degreePrior .distributed e b k) ≤
      Real.pi * √(2 * c / 3) * ∑ r, √(blockSize b r : ℝ) := by
  sorry

end Peixoto2017
