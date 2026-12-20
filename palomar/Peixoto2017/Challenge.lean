module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Peixoto 2017: the statements of record

Tiago P. Peixoto, *Nonparametric Bayesian inference of the microcanonical stochastic block
model*, Phys. Rev. E 95, 012317 (2017), <https://doi.org/10.1103/PhysRevE.95.012317>.

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace
`Peixoto2017Challenge`
(formalize-math-paper, Phase 3). This module imports only Lean and Mathlib: Palomar accepts nothing
else in a Challenge but Tau Ceti and CSLib, which mark the entry as having qualified statement
dependencies.

## Conventions

Nodes are `Fin N`, groups `Fin B` (the paper numbers both from 1). A multigraph is its adjacency
matrix `A : Fin N → Fin N → ℕ` with `IsAdj A`: symmetric, `A i j` edges between `i ≠ j` and `A i i`
twice the number of self-loops at `i`. The degree `k_i = ∑_j A_ij` counts a self-loop twice; a
partition is a map `b : Fin N → Fin B`, `n_r` the size of group `r`,
`e_rs = ∑_{ij} A_ij [b_i = r][b_j = s]` (so `e_rr` is twice the number of edges inside `r`),
`e_r = ∑_s e_rs`, and `E` the number of edges. `((n m)) = C(n + m - 1, m)` is `Nat.multichoose`,
`(2m)!! = 2^m m!` is `Nat.doubleFactorial`. Probabilities are real numbers; division by zero is
zero. A hierarchy of partitions (`Hierarchy n`) partitions the `n` groups of a level into the groups
of the next until one group is left (`B_L = 1`); the bottom partition of the nodes is given
separately.

## The statements

- Eqs. (1)-(3): `Ω(e)` counts the pairings of the half-edges with `e_rs` pairings between groups
  `r` and `s`, `Ξ(A)` the pairings whose multigraph is `A`, and the probability of `A` under a
  uniformly random such pairing is `Ξ(A)/Ω(e)` when `A` satisfies the constraints, zero otherwise;
  it is a probability distribution of the multigraphs.
- Eqs. (7)-(10): summing the joint over `k` and `e` leaves only `k̂(A)` and `ê(A, b)`.
- Eq. (19): the canonical partition prior, integrated over the uniform prior on the simplex,
  equals the microcanonical `P(b | n) P(n | B)`.
- Eq. (23): the partition prior is a probability distribution on the partitions into nonempty
  groups, over all `B`.
- Eqs. (24), (26), (27)-(29): each degree prior is a probability distribution of the degree
  sequences; Eq. (29): `q(m, n)` counts the degree-count vectors of `n` nodes with degree sum `m`.
- Eq. (30): the recurrence of `q(m, n)`, with its boundary values (`q(0, n) = 1`; the paper prints
  `q(m, n) = 0` for `m ≤ 0`, which with the recurrence gives `q(2, 2) = 1`).
- Eq. (37): Euler's recurrence for the partition numbers, over all nonzero integers `k` (the
  paper prints `k > 0`, which gives `p(2) = 1`).
- Eq. (40): the uniform edge prior is a probability distribution.
- Sec. III: the flat model (Eq. (4)) and the hierarchical model (Eq. (44)) are probability
  distributions of the network and the partitions.
- Sec. III D: generating every level with Eq. (3) cancels all levels but the first and last; a
  hierarchy with one level above the groups gives the flat model with the uniform edge prior,
  times the prior `1/B` of the top partition (the paper says `L = 1` recovers the flat model).
- Eqs. (51), (55), (56): the marginal likelihoods of the canonical DC-SBM under the two priors of
  Sec. IV, and the second as the microcanonical model with the uniform degree prior and
  geometric edge counts (the paper's Eq. (51) prints the exponent `e_rs/2 + 1` for `e_rr/2 + 1`).
- Sec. VI: the Metropolis-Hastings step satisfies detailed balance for any proposal; the proposal
  of Eq. (80) is a positive probability distribution and is what steps 1-3 sample.
- Eqs. (84)-(86): the log-evidence is the average log-joint plus the entropy of the posterior.
- Compared theorems: `q(6, 3) = 7`, `p(5) = 7`, and for two nodes with two half-edges each, the
  probability `2/3` of the double edge (two of the three pairings of four half-edges). -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Peixoto2017

open Finset
open scoped Nat

section Multigraph

variable {N B : ℕ}

/-- The adjacency counts of an undirected multigraph with self-loops: symmetric, with even
diagonal (`A i i` is twice the number of self-loops at `i`). -/
def IsAdj (A : Fin N → Fin N → ℕ) : Prop :=
  (∀ i j, A i j = A j i) ∧ ∀ i, Even (A i i)

/-- The degree `k̂_i(A) = ∑_j A_ij` (Peixoto 2017, Eq. (10)). -/
def degree (A : Fin N → Fin N → ℕ) (i : Fin N) : ℕ :=
  ∑ j, A i j

/-- The edge counts between groups, `ê_rs(A, b) = ∑_{ij} A_ij δ_{b_i, r} δ_{b_j, s}`
(Peixoto 2017, Eq. (9)). -/
def blockEdges (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r s : Fin B) : ℕ :=
  ∑ i with b i = r, ∑ j with b j = s, A i j

/-- The number of half-edges in group `r`, `e_r = ∑_s e_rs`. -/
def edgeTotal (e : Fin B → Fin B → ℕ) (r : Fin B) : ℕ :=
  ∑ s, e r s

/-- The size `n_r` of group `r`. -/
def blockSize (b : Fin N → Fin B) (r : Fin B) : ℕ :=
  #{i | b i = r}

/-- The sum of the degrees in group `r`, `∑_{i ∈ r} k_i`. -/
def degreeTotal (k : Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) : ℕ :=
  ∑ i with b i = r, k i

end Multigraph

section Pairing

variable {N B : ℕ}

/-- The half-edges ("stubs") of a degree sequence `k`: node `i` has the `k i` half-edges
`⟨i, 0⟩, …, ⟨i, k i - 1⟩`, which are distinguishable. -/
abbrev Stub (k : Fin N → ℕ) : Type := (i : Fin N) × Fin (k i)

/-- A pairing of half-edges: a permutation that is an involution without fixed points, each
half-edge `s` being paired with `σ s ≠ s`. -/
def IsPairing {S : Type*} (σ : Equiv.Perm S) : Prop :=
  σ * σ = 1 ∧ ∀ s, σ s ≠ s

/-- The multigraph of a pairing: `A_ij` is the number of half-edges of `i` paired with a
half-edge of `j` (so a self-loop, which pairs two half-edges of `i`, adds 2 to `A_ii`). -/
noncomputable def pairingAdj (k : Fin N → ℕ) (σ : Equiv.Perm (Stub k)) (i j : Fin N) : ℕ :=
  open scoped Classical in #{s : Stub k | s.1 = i ∧ (σ s).1 = j}

/-- The number of pairings of the half-edges of `k` with `e_rs` pairings between groups `r` and
`s` (`e_rr` counting the half-edges paired inside `r`, twice the pairs). -/
noncomputable def numPairings (k : Fin N → ℕ) (b : Fin N → Fin B) (e : Fin B → Fin B → ℕ) : ℕ :=
  open scoped Classical in
  #{σ : Equiv.Perm (Stub k) | IsPairing σ ∧ blockEdges (pairingAdj k σ) b = e}

/-- The number of pairings of the half-edges of `k` whose multigraph is `A`. -/
noncomputable def numPairingsOf (k : Fin N → ℕ) (A : Fin N → Fin N → ℕ) : ℕ :=
  open scoped Classical in
  #{σ : Equiv.Perm (Stub k) | IsPairing σ ∧ pairingAdj k σ = A}

/-- `Ω(e) = ∏_r e_r! / (∏_{r<s} e_rs! ∏_r e_rr!!)` (Peixoto 2017, Eq. (1)). -/
noncomputable def omega (e : Fin B → Fin B → ℕ) : ℝ :=
  (∏ r, ((edgeTotal e r)! : ℝ)) /
    ((∏ r, ∏ s ∈ Ioi r, ((e r s)! : ℝ)) * ∏ r, ((e r r)‼ : ℝ))

/-- `Ξ(A) = ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)` (Peixoto 2017, Eq. (2)). -/
noncomputable def xi (A : Fin N → Fin N → ℕ) : ℝ :=
  (∏ i, ((degree A i)! : ℝ)) /
    ((∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ))

/-- The microcanonical DC-SBM likelihood `P(A | k, e, b)` (Peixoto 2017, Sec. II): the
probability that the multigraph of a uniformly random pairing of the half-edges of `k`, among the
pairings with `e_rs` pairings between groups `r` and `s`, is `A`. -/
noncomputable def likelihood (k : Fin N → ℕ) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (A : Fin N → Fin N → ℕ) : ℝ :=
  open scoped Classical in
  (#{σ : Equiv.Perm (Stub k) | IsPairing σ ∧ blockEdges (pairingAdj k σ) b = e ∧
      pairingAdj k σ = A} : ℝ) / numPairings k b e

end Pairing

section Priors

variable {N B : ℕ}

/-- The prior of the node partition (Peixoto 2017, Eq. (23)):
`P(b) = ∏_r n_r! / N! ⋅ C(N - 1, B - 1)⁻¹ ⋅ 1/N` for a partition into `B` nonempty groups, the
product of `P(b | n)` (Eq. (16)), `P(n | B)` (Eq. (22)) and `P(B) = 1/N`. Partitions with an
empty group have probability zero (Eq. (22) excludes them). -/
noncomputable def partitionPrior (b : Fin N → Fin B) : ℝ :=
  open scoped Classical in
  if Function.Surjective b then
    (∏ r, ((blockSize b r)! : ℝ)) / (N ! : ℝ) / ((N - 1).choose (B - 1) : ℝ) / N
  else 0

/-- The degrees `k` match the edge counts `e` on the groups of `b`: `∑_{i ∈ r} k_i = e_r`. -/
def DegreesFit (k : Fin N → ℕ) (b : Fin N → Fin B) (e : Fin B → Fin B → ℕ) : Prop :=
  ∀ r, degreeTotal k b r = edgeTotal e r

/-- The number `η_d^r` of nodes of degree `d` in group `r`. -/
def degreeCount (k : Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) (d : ℕ) : ℕ :=
  #{i | b i = r ∧ k i = d}

/-- `q(m, n)`: the number of partitions of the integer `m` into at most `n` parts
(Peixoto 2017, Eq. (29)). -/
def restrictedPartitionCount (m n : ℕ) : ℕ :=
  #{p : Nat.Partition m | p.parts.card ≤ n}

/-- The three priors for the degrees of the paper: the non-degree-corrected model (Eq. (24)),
the uniform prior (Eq. (26)) and the prior conditioned on the degree distribution
(Eqs. (27)-(29)). -/
inductive DegreePriorKind
  | ndc
  | uniform
  | distributed
  deriving DecidableEq, Fintype

/-- The prior `P(k | e, b)` of the degree sequence, of each kind:
* `ndc`: `∏_r e_r! / (n_r^{e_r} ∏_{i ∈ r} k_i!)` (Eq. (24));
* `uniform`: `∏_r ((n_r e_r))⁻¹` (Eq. (26));
* `distributed`: `∏_r (∏_d η_d^r! / n_r!) q(e_r, n_r)⁻¹` (Eqs. (27)-(29)).
Each is zero unless `∑_{i ∈ r} k_i = e_r` for every group. -/
noncomputable def degreePrior (kind : DegreePriorKind) (e : Fin B → Fin B → ℕ)
    (b : Fin N → Fin B) (k : Fin N → ℕ) : ℝ :=
  open scoped Classical in
  if DegreesFit k b e then
    match kind with
    | .ndc => ∏ r, ((edgeTotal e r)! : ℝ) /
        ((blockSize b r : ℝ) ^ edgeTotal e r * ∏ i with b i = r, ((k i)! : ℝ))
    | .uniform => ∏ r, ((Nat.multichoose (blockSize b r) (edgeTotal e r) : ℕ) : ℝ)⁻¹
    | .distributed => ∏ r,
        (∏ d ∈ range (edgeTotal e r + 1), ((degreeCount k b r d)! : ℝ)) /
          ((blockSize b r)! : ℝ) / (restrictedPartitionCount (edgeTotal e r) (blockSize b r) : ℝ)
  else 0

/-- The uniform prior of the edge counts between groups (Peixoto 2017, Eq. (40)):
`((B(B+1)/2 E))⁻¹` on the symmetric matrices with even diagonal and `∑_{rs} e_rs = 2E`. -/
noncomputable def edgePriorUniform (E : ℕ) (e : Fin B → Fin B → ℕ) : ℝ :=
  open scoped Classical in
  if IsAdj e ∧ ∑ r, ∑ s, e r s = 2 * E then
    ((Nat.multichoose (B * (B + 1) / 2) E : ℕ) : ℝ)⁻¹
  else 0

/-- The uniform non-degree-corrected SBM of multigraphs (Peixoto 2017, Eq. (42)): the
probability of the multigraph `G` on `Fin n` given its edge counts `ê(G, b)` between the groups of
`b : Fin n → Fin m`, `∏_{r<s} ((n_r n_s  ê_rs))⁻¹ ∏_r ((n_r (n_r + 1)/2  ê_rr/2))⁻¹`; zero when
`G` is not a multigraph (not symmetric, or with an odd diagonal entry). -/
noncomputable def multigraphSBM {n m : ℕ} (G : Fin n → Fin n → ℕ) (b : Fin n → Fin m) : ℝ :=
  open scoped Classical in
  if IsAdj G then
    (∏ r, ∏ s ∈ Ioi r,
        ((Nat.multichoose (blockSize b r * blockSize b s) (blockEdges G b r s) : ℕ) : ℝ)⁻¹) *
      ∏ r, ((Nat.multichoose (blockSize b r * (blockSize b r + 1) / 2)
        (blockEdges G b r r / 2) : ℕ) : ℝ)⁻¹
  else 0

/-- The hierarchies of partitions above `n` objects (Peixoto 2017, Sec. III D): `top` when one
group is left (`B_L = 1`), or a partition `b` of the `n ≥ 2` objects into `m` groups followed by a
hierarchy above the `m` groups. The depth `L` is the number of partitions, the bottom one
included. -/
inductive Hierarchy : ℕ → Type
  | top : Hierarchy 1
  | step {n m : ℕ} (hn : 2 ≤ n) (b : Fin n → Fin m) (h : Hierarchy m) : Hierarchy n

/-- The prior of the upper levels of the hierarchy (Peixoto 2017, Eqs. (41)-(43)): for the matrix
`e` of edge counts between the `n` groups of a level and the hierarchy `h` above them, the product
over the upper levels `l` of `P(e_{l-1} | e_l, b_l) P(b_l)`, each `e_l` being the edge counts
between the groups of `b_l` (Eq. (42) and Eq. (23) with `N → B_{l-1}`, `B → B_l`). At the top
(one group), the edge count is `2E`. -/
noncomputable def hierarchyPrior (E : ℕ) : {n : ℕ} → (Fin n → Fin n → ℕ) → Hierarchy n → ℝ
  | _, e, .top => if e 0 0 = 2 * E then 1 else 0
  | _, e, .step _ b h => multigraphSBM e b * partitionPrior b * hierarchyPrior E (blockEdges e b) h

/-- The model that Peixoto 2017 rejects in Sec. III D: every level of the hierarchy generated by
the configuration-model likelihood of Eq. (3) instead of Eq. (42), the level `e_{l-1}` (a
multigraph on the groups of level `l - 1`, its degrees being the `e_r` of that level) having
probability `Ξ(e_{l-1}) / Ω(e_l)` given the edge counts `e_l` between the groups of `b_l`. -/
noncomputable def configChain : {n : ℕ} → (Fin n → Fin n → ℕ) → Hierarchy n → ℝ
  | _, _, .top => 1
  | _, e, .step _ b h => xi e / omega (blockEdges e b) * configChain (blockEdges e b) h

/-- The joint probability `P(A, k, e, b)` of the (non-hierarchical) microcanonical SBM of
Sec. III with the uniform edge prior (Eqs. (4), (23), (40) and the degree prior of the given
kind), at the only `k = k̂(A)` and `e = ê(A, b)` with nonzero probability (Eqs. (7)-(10)), for a
network with `E` edges. -/
noncomputable def flatJoint (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) : ℝ :=
  likelihood (degree A) (blockEdges A b) b A * degreePrior kind (blockEdges A b) b (degree A) *
    edgePriorUniform E (blockEdges A b) * partitionPrior b

/-- The joint probability `P(A, k, {e_l}, {b_l})` of the hierarchical microcanonical SBM
(Peixoto 2017, Eqs. (44)-(45)), at the only `k = k̂(A)` and `e_l` with nonzero probability: the
bottom partition `b` of the nodes into `B` groups and the hierarchy `h` above them, for a network
with `E` edges. -/
noncomputable def nestedJoint (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (h : Hierarchy B) : ℝ :=
  likelihood (degree A) (blockEdges A b) b A * degreePrior kind (blockEdges A b) b (degree A) *
    partitionPrior b * hierarchyPrior E (blockEdges A b) h

end Priors

section Canonical

variable {N B : ℕ}

/-- The canonical (Poisson) DC-SBM of Karrer and Newman, as Peixoto 2017 writes it (Eq. (46),
first line): `∏_{i<j} Poisson(A_ij; θ_i θ_j λ_{b_i b_j}) ∏_i Poisson(A_ii/2; θ_i² λ_{b_i b_i}/2)`. -/
noncomputable def canonicalLikelihood (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (θ : Fin N → ℝ) (lam : Fin B → Fin B → ℝ) : ℝ :=
  (∏ i, ∏ j ∈ Ioi i, (θ i * θ j * lam (b i) (b j)) ^ A i j *
      Real.exp (-(θ i * θ j * lam (b i) (b j))) / ((A i j)! : ℝ)) *
    ∏ i, (θ i ^ 2 * lam (b i) (b i) / 2) ^ (A i i / 2) *
      Real.exp (-(θ i ^ 2 * lam (b i) (b i) / 2)) / ((A i i / 2)! : ℝ)

/-- The nodes that are not the last of their group: the free coordinates of `θ` on the simplex
`{θ ≥ 0, ∑_{i ∈ r} θ_i = c_r}` of each group. -/
def FreeNode (b : Fin N → Fin B) : Type :=
  {i : Fin N // ∃ j, b j = b i ∧ i < j}

noncomputable instance (b : Fin N → Fin B) : Fintype (FreeNode b) :=
  open scoped Classical in Subtype.fintype _

/-- The parameters `θ` on the product of the simplices `{θ ≥ 0, ∑_{i ∈ r} θ_i = c_r}`, from their
free coordinates `x`: the last node of each group gets `c_r` minus the others. -/
noncomputable def thetaOfFree (b : Fin N → Fin B) (c : Fin B → ℝ) (x : FreeNode b → ℝ)
    (i : Fin N) : ℝ :=
  open scoped Classical in
  if h : ∃ j, b j = b i ∧ i < j then x ⟨i, h⟩
  else c (b i) - ∑ j : FreeNode b with b j.1 = b i, x j

/-- The free coordinates of the product of simplices: `x ≥ 0` and `∑_{j ∈ r, free} x_j ≤ c_r`. -/
def freeSimplex (b : Fin N → Fin B) (c : Fin B → ℝ) : Set (FreeNode b → ℝ) :=
  open scoped Classical in
  {x | (∀ j, 0 ≤ x j) ∧ ∀ r, ∑ j : FreeNode b with b j.1 = r, x j ≤ c r}

/-- The pairs of groups `r ≤ s`, which index the parameters `λ_rs = λ_sr`. -/
def GroupPair (B : ℕ) : Type :=
  {p : Fin B × Fin B // p.1 ≤ p.2}

instance : Fintype (GroupPair B) := Subtype.fintype _

/-- The symmetric matrix `λ` from its values on the pairs `r ≤ s`. -/
def lamOfPairs (y : GroupPair B → ℝ) (r s : Fin B) : ℝ :=
  y ⟨(min r s, max r s), min_le_max⟩

/-- The marginal likelihood `P(A | b)` of the canonical DC-SBM with parameters integrated
against their priors (Peixoto 2017, Sec. IV), for a partition into nonempty groups: `θ` has the
density `∏_r (n_r - 1)! / c_r^{n_r - 1}` on the product of the simplices `∑_{i ∈ r} θ_i = c_r`
(uniform on each), and `λ_rs`, `r ≤ s`, are independent with densities `ρ_rs` on `(0, ∞)`. -/
noncomputable def canonicalMarginal (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ)
    (ρ : GroupPair B → ℝ → ℝ) : ℝ :=
  (∏ r, ((blockSize b r - 1)! : ℝ) / c r ^ (blockSize b r - 1)) *
    ∫ x in freeSimplex b c, ∫ y in Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)),
      canonicalLikelihood A b (thetaOfFree b c x) (lamOfPairs y) * ∏ q, ρ q (y q)

/-- The number of edges `E = ∑_{ij} A_ij / 2`. -/
def numEdges (A : Fin N → Fin N → ℕ) : ℕ :=
  (∑ i, ∑ j, A i j) / 2

/-- Option 1 of Sec. IV (Eqs. (48)-(50)): `θ̂_r = n_r` and every `λ_rs` exponential with mean
`p = 2E/N²`. -/
noncomputable def marginalOption1 (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) : ℝ :=
  let p : ℝ := 2 * numEdges A / (N : ℝ) ^ 2
  canonicalMarginal A b (fun r => blockSize b r) (fun _ t => Real.exp (-t / p) / p)

/-- Option 2 of Sec. IV (Eqs. (52)-(54)): `θ̂_r = 1`, `λ_rs` exponential with mean `λ̄` for
`r ≠ s` and `2λ̄` for `r = s`, `λ̄ = 2E/(B(B+1))`. -/
noncomputable def marginalOption2 (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) : ℝ :=
  let lb : ℝ := 2 * numEdges A / ((B : ℝ) * (B + 1))
  canonicalMarginal A b (fun _ => 1)
    (fun q t => if q.1.1 = q.1.2 then Real.exp (-t / (2 * lb)) / (2 * lb)
      else Real.exp (-t / lb) / lb)

/-- The prior of the edge counts that option 2 of Sec. IV implies (Peixoto 2017, Eq. (57)): the
`B(B+1)/2` counts `e_rs`, `r < s`, and `e_rr/2` independent and geometric with mean `λ̄`,
`∏_{r<s} (1 - μ)^{e_rs} μ ∏_r (1 - μ)^{e_rr/2} μ` with `μ = 1/(λ̄ + 1)`. -/
noncomputable def edgePriorGeometric {B : ℕ} (lb : ℝ) (e : Fin B → Fin B → ℕ) : ℝ :=
  let μ : ℝ := 1 / (lb + 1)
  (∏ r, ∏ s ∈ Ioi r, (1 - μ) ^ e r s * μ) * ∏ r, (1 - μ) ^ (e r r / 2) * μ

end Canonical

section Sampling

/-- The Metropolis-Hastings probability of moving from `x` to `y ≠ x` (Peixoto 2017, Eq. (77)):
the proposal `Q x y` times the acceptance `min(1, π(y) Q(y, x) / (π(x) Q(x, y)))`, where `π` is
the target up to normalization (the acceptance needs only `π(y)/π(x) = e^{Δ ln P}`). -/
noncomputable def mhStep {α : Type*} (π : α → ℝ) (Q : α → α → ℝ) (x y : α) : ℝ :=
  Q x y * min 1 (π y * Q y x / (π x * Q x y))

/-- The move proposal of Peixoto 2017, Eq. (80), for a node whose neighbours are in group `t`
with frequency `w t`: the new group `s` among the `B` groups and one new group (`s = B`) is
proposed with probability `∑_t w_t (e_ts + ε) / (e_t + ε (B + 1))`, with `e_ts = 0` for the new
group. -/
noncomputable def smartProposal {B : ℕ} (w : Fin B → ℝ) (e : Fin B → Fin B → ℕ) (ε : ℝ)
    (s : Fin (B + 1)) : ℝ :=
  ∑ t, w t * (((if h : (s : ℕ) < B then e t ⟨s, h⟩ else 0 : ℕ) : ℝ) + ε) /
    ((edgeTotal e t : ℝ) + ε * (B + 1))

/-- The procedure of Peixoto 2017, Sec. VI, steps 1-3, for a neighbour in group `t`: with
probability `ε(B+1)/(e_t + ε(B+1))` a group uniformly among the `B + 1`, otherwise a group `s`
with probability `e_ts/e_t`. -/
noncomputable def proposalStep {B : ℕ} (e : Fin B → Fin B → ℕ) (ε : ℝ) (t : Fin B)
    (s : Fin (B + 1)) : ℝ :=
  ε * (B + 1) / ((edgeTotal e t : ℝ) + ε * (B + 1)) * (1 / (B + 1)) +
    (edgeTotal e t : ℝ) / ((edgeTotal e t : ℝ) + ε * (B + 1)) *
      (((if h : (s : ℕ) < B then e t ⟨s, h⟩ else 0 : ℕ) : ℝ) / edgeTotal e t)

end Sampling

end Peixoto2017

-- END SHARED DEFINITIONS

namespace Peixoto2017Challenge

open Peixoto2017 Finset
open scoped Nat

variable {N B : ℕ}

/-- **Eq. (1)** (`peixoto2017:eq:omega`). `Ω(e)` is the number of pairings of the distinguishable
half-edges with `e_rs` pairings between groups `r` and `s`. -/
theorem equation1 (k : Fin N → ℕ) (b : Fin N → Fin B) (e : Fin B → Fin B → ℕ) (he : IsAdj e)
    (hk : DegreesFit k b e) : (numPairings k b e : ℝ) = omega e := by
  sorry

/-- **Eq. (2)** (`peixoto2017:eq:xi`). `Ξ(A)` is the number of pairings of the half-edges whose
multigraph is `A`. -/
theorem equation2 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) :
    (numPairingsOf (degree A) A : ℝ) = xi A := by
  sorry

open scoped Classical in
/-- **Eq. (3)** (`peixoto2017:eq:model_dc`). The microcanonical likelihood is `Ξ(A)/Ω(e)` when `A`
meets the hard constraints `k̂(A) = k`, `ê(A, b) = e`, and zero otherwise. -/
theorem equation3 (k : Fin N → ℕ) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (A : Fin N → Fin N → ℕ) :
    likelihood k e b A =
      if IsAdj A ∧ degree A = k ∧ blockEdges A b = e then xi A / omega e else 0 := by
  sorry

/-- **Eq. (3)** (`peixoto2017:eq:model_dc`). The microcanonical likelihood is a probability
distribution of the multigraphs. -/
theorem equation3_hasSum (k : Fin N → ℕ) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (he : IsAdj e) (hk : DegreesFit k b e) :
    HasSum (fun A : Fin N → Fin N → ℕ => likelihood k e b A) 1 := by
  sorry

/-- **Eqs. (7)-(10)** (`peixoto2017:eq:joint-marginal`). Whatever the priors, the sum of the joint
`P(A | k, e, b) P(k | e, b) P(e | b) P(b)` over `k` and `e` is its value at `k = k̂(A)` and
`e = ê(A, b)`. -/
theorem equation7 (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (Pk : (Fin B → Fin B → ℕ) → (Fin N → ℕ) → ℝ) (Pe : (Fin B → Fin B → ℕ) → ℝ) (Pb : ℝ) :
    HasSum (fun p : (Fin N → ℕ) × (Fin B → Fin B → ℕ) =>
        likelihood p.1 p.2 b A * Pk p.2 p.1 * Pe p.2 * Pb)
      (likelihood (degree A) (blockEdges A b) b A * Pk (blockEdges A b) (degree A) *
        Pe (blockEdges A b) * Pb) := by
  sorry

/-- **Eq. (19)** (`peixoto2017:eq:canonical_b`). The canonical prior `∏_r p_r^{n_r}` integrated
against the uniform density `(B - 1)!` on the simplex `∑_r p_r = 1` (in the coordinates of all
groups but the last) is `∏_r n_r!/N! ⋅ ((B N))⁻¹`, the product of Eqs. (16) and (17). Here the
number of groups is `B + 1`. -/
theorem equation19 (b : Fin N → Fin (B + 1)) :
    (B ! : ℝ) * ∫ x in {x : Fin B → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1},
        (∏ i, x i ^ blockSize b i.castSucc) * (1 - ∑ i, x i) ^ blockSize b (Fin.last B) =
      (∏ r, ((blockSize b r)! : ℝ)) / (N ! : ℝ) / (Nat.multichoose (B + 1) N : ℝ) := by
  sorry

/-- **Eq. (23)** (`peixoto2017:eq:partition_prior`). The prior of the partitions into nonempty
groups is a probability distribution over all numbers of groups `B ∈ [1, N]`. -/
theorem equation23_sum (hN : 1 ≤ N) :
    ∑ B ∈ Icc 1 N, ∑ b : Fin N → Fin B, partitionPrior b = 1 := by
  sorry

/-- **Eqs. (24), (26), (27)-(29)** (`peixoto2017:eq:k_dist_prior`). Each prior of the degrees is
a probability distribution of the degree sequences, when every empty group has no half-edges. -/
theorem degreePrior_hasSum (kind : DegreePriorKind) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (h : ∀ r, blockSize b r = 0 → edgeTotal e r = 0) :
    HasSum (fun k : Fin N → ℕ => degreePrior kind e b k) 1 := by
  sorry

/-- **Eq. (29)** (`peixoto2017:eq:k_dist_prior`). `q(m, n)` is the number of degree counts
`η_0, …, η_m` of `n` nodes with degree sum `m`: `∑_d η_d = n`, `∑_d d η_d = m`. The paper describes
`q(m, n)` as the number of degree counts with degree sum `m` "that have at most `n` non-zero
counts", which read literally counts too much: for `m = 3`, `n = 1` it admits both `η_3 = 1` and
`η_1 = 3` (all other counts zero), while `q(3, 1) = 1`. The statement takes the degree counts of
`n` nodes, which are the restricted partitions that the paper names. -/
theorem equation29 (m n : ℕ) :
    #{η ∈ Fintype.piFinset (fun _ : Fin (m + 1) => range (n + 1)) |
        ∑ d, η d = n ∧ ∑ d : Fin (m + 1), (d : ℕ) * η d = m} = restrictedPartitionCount m n := by
  sorry

/-- **Eq. (30)** (`peixoto2017:eq:q-exact`). The recurrence `q(m, n) = q(m, n - 1) + q(m - n, n)`
for `1 ≤ n ≤ m`. -/
theorem equation30 (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    restrictedPartitionCount m n =
      restrictedPartitionCount m (n - 1) + restrictedPartitionCount (m - n) n := by
  sorry

/-- **Eq. (30)** (`peixoto2017:eq:q-exact`), the boundary values: `q(0, n) = 1`, `q(m, 1) = 1` and
`q(m, 0) = 0` for `m > 0`, and `q(m, n) = q(m, m)` for `n ≥ m`. Correction of a misprint: the paper
prints `q(m, n) = 0` for `m ≤ 0` or `n ≤ 0`, which is wrong whenever `m = 0`, at `(0, 0)` too:
`q(0, n) = 1` for every `n`, the empty partition having no parts. -/
theorem equation30_boundary :
    (∀ n, restrictedPartitionCount 0 n = 1) ∧
      (∀ m, 1 ≤ m → restrictedPartitionCount m 1 = 1) ∧
      (∀ m, 1 ≤ m → restrictedPartitionCount m 0 = 0) ∧
      ∀ m n, m ≤ n → restrictedPartitionCount m n = restrictedPartitionCount m m := by
  sorry

/-- **Eq. (37)** (`peixoto2017:eq37`). Euler's recurrence `p(m) = ∑_{k ≠ 0} (-1)^{k-1} p(m -
k(3k-1)/2)` for `m ≥ 1`, the sum running over all nonzero integers `k` (the generalized pentagonal
numbers). Correction of a misprint: the paper prints the sum over `k > 0`. -/
theorem equation37 (m : ℕ) (hm : 1 ≤ m) :
    (Fintype.card (Nat.Partition m) : ℤ) =
      ∑ k ∈ (Icc (-(m : ℤ)) m).erase 0,
        if k * (3 * k - 1) / 2 ≤ m then
          (-1) ^ (k - 1).natAbs *
            (Fintype.card (Nat.Partition (m - (k * (3 * k - 1) / 2).toNat)) : ℤ)
        else 0 := by
  sorry

/-- **Eq. (40)** (`peixoto2017:eq:uniform_edge_prior`). The uniform prior of the edge counts is a
probability distribution: `((B(B+1)/2 E))` counts the symmetric matrices with even diagonal and
`∑_{rs} e_rs = 2E`. -/
theorem equation40_hasSum (hB : 1 ≤ B) (E : ℕ) :
    HasSum (fun e : Fin B → Fin B → ℕ => edgePriorUniform E e) 1 := by
  sorry

/-- **Eq. (4)** (`peixoto2017:eq:joint`). The flat model is a probability distribution: summed
over the partitions into any number `B ≤ N` of groups and over the multigraphs, its joint is 1. -/
theorem equation4_hasSum (hN : 1 ≤ N) (kind : DegreePriorKind) (E : ℕ) :
    HasSum (fun x : (B : Fin (N + 1)) × (Fin N → Fin B) × (Fin N → Fin N → ℕ) =>
      flatJoint kind E x.2.2 x.2.1) 1 := by
  sorry

/-- **Eq. (44)** (`peixoto2017:eq:full_joint`). The hierarchical model is a probability
distribution: summed over the bottom partition, the hierarchies above it and the multigraphs, its
joint is 1. -/
theorem equation44_hasSum (hN : 1 ≤ N) (kind : DegreePriorKind) (E : ℕ) :
    HasSum (fun x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B × (Fin N → Fin N → ℕ) =>
      nestedJoint kind E x.2.2.2 x.2.1 x.2.2.1) 1 := by
  sorry

/-- **Sec. III D** (`peixoto2017:sec3d:telescope`). Generating every level with the configuration
likelihood of Eq. (3) gives `Ξ(A)/Ω(e_L)` with `e_L = 2E` at the top: all the levels in between
cancel, and the result does not depend on the partitions. -/
theorem sec3d_telescope (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (h : Hierarchy N) :
    configChain A h * ((2 * numEdges A)! : ℝ) = xi A * ((2 * numEdges A)‼ : ℝ) := by
  sorry

/-- **Sec. III D** (`peixoto2017:sec3d:L1`). A hierarchy with one level above the `B ≥ 2` groups
(all of them in one group) gives the flat model with the uniform edge prior of Eq. (40), times the
prior `1/B` of that top partition. -/
theorem sec3d_oneLevel (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (hB : 2 ≤ B) :
    nestedJoint kind E A b (.step hB (fun _ => 0) .top) = flatJoint kind E A b / B := by
  sorry

/-- **Sec. III D** (`peixoto2017:sec3d:L1`). With one group, the hierarchical and flat models
coincide. -/
theorem sec3d_oneGroup (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin 1) : nestedJoint kind E A b .top = flatJoint kind E A b := by
  sorry

/-- **Eq. (51)** (`peixoto2017:eq:canonical`). The marginal likelihood of option 1 (`θ̂_r = n_r`,
exponential priors of mean `p = 2E/N²`). Correction of a misprint: the paper prints the exponent
`e_rs/2 + 1` in the factor of the diagonal. -/
theorem equation51 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) :
    let p : ℝ := 2 * numEdges A / (N : ℝ) ^ 2
    let e := blockEdges A b
    let n := blockSize b
    marginalOption1 A b =
      p ^ numEdges A *
        (∏ r, ∏ s ∈ Ioi r, ((e r s)! : ℝ) / (p * n r * n s + 1) ^ (e r s + 1)) *
        (∏ r, ((e r r / 2)! : ℝ) / (p * (n r : ℝ) ^ 2 / 2 + 1) ^ (e r r / 2 + 1)) *
        (∏ r, (n r : ℝ) ^ edgeTotal e r * ((n r - 1)! : ℝ) / ((edgeTotal e r + n r - 1)! : ℝ)) *
        xi A := by
  sorry

/-- **Eq. (55)** (`peixoto2017:eq:canonical_alt`). The marginal likelihood of option 2
(`θ̂_r = 1`, exponential priors of mean `λ̄ = 2E/(B(B+1))`, `2λ̄` on the diagonal). -/
theorem equation55 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) :
    let lb : ℝ := 2 * numEdges A / ((B : ℝ) * (B + 1))
    let e := blockEdges A b
    let n := blockSize b
    marginalOption2 A b =
      lb ^ numEdges A / (lb + 1) ^ (numEdges A + B * (B + 1) / 2) *
        ((∏ r, ∏ s ∈ Ioi r, ((e r s)! : ℝ)) * ∏ r, ((e r r)‼ : ℝ)) /
          ((∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ)) *
        (∏ r, ((n r - 1)! : ℝ) / ((edgeTotal e r + n r - 1)! : ℝ)) *
        ∏ i, ((degree A i)! : ℝ) := by
  sorry

/-- **Eq. (56)** (`peixoto2017:eq56`). The marginal likelihood of option 2 is the microcanonical
likelihood (Eq. (3)) times the uniform degree prior (Eq. (26)) times the edge counts as independent
geometric variables of mean `λ̄` (Eq. (57)). -/
theorem equation56 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) :
    marginalOption2 A b =
      likelihood (degree A) (blockEdges A b) b A *
        degreePrior .uniform (blockEdges A b) b (degree A) *
        edgePriorGeometric (2 * numEdges A / ((B : ℝ) * (B + 1))) (blockEdges A b) := by
  sorry

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`). The Metropolis-Hastings step of Eq. (77) satisfies
detailed balance with respect to any positive target, whatever the proposal. -/
theorem sec6_detailedBalance {α : Type*} (π : α → ℝ) (Q : α → α → ℝ) (hπ : ∀ x, 0 < π x)
    (hQ : ∀ x y, 0 ≤ Q x y) (x y : α) :
    π x * mhStep π Q x y = π y * mhStep π Q y x := by
  sorry

/-- **Eq. (80)** (`peixoto2017:eq80`). The proposal is a probability distribution over the `B`
groups and the new one. -/
theorem equation80_sum (w : Fin B → ℝ) (hw : ∑ t, w t = 1) (e : Fin B → Fin B → ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∑ s, smartProposal w e ε s = 1 := by
  sorry

/-- **Eq. (80)** (`peixoto2017:eq80`). Every group, the new one included, is proposed with
positive probability. -/
theorem equation80_pos (w : Fin B → ℝ) (hw0 : ∀ t, 0 ≤ w t) (hw : ∑ t, w t = 1)
    (e : Fin B → Fin B → ℕ) {ε : ℝ} (hε : 0 < ε) (s : Fin (B + 1)) :
    0 < smartProposal w e ε s := by
  sorry

/-- **Sec. VI** (`peixoto2017:sec6:steps`). Steps 1-3 (a neighbour's group `t` with frequency
`w t`, then a uniform group with probability `ε(B+1)/(e_t + ε(B+1))`, else a group `s` with
probability `e_ts/e_t`) sample the proposal of Eq. (80). -/
theorem sec6_steps (w : Fin B → ℝ) (e : Fin B → Fin B → ℕ) {ε : ℝ} (hε : 0 < ε)
    (s : Fin (B + 1)) :
    ∑ t, w t * proposalStep e ε t s = smartProposal w e ε s := by
  sorry

/-- **Eqs. (84)-(86)** (`peixoto2017:eq:free-energy`). With `q = P / ∑ P` the posterior, the
log-evidence `ln ∑ P` is the average log-joint `∑ q ln P` plus the entropy `-∑ q ln q`, exactly.
The joint `P` is nonnegative with a positive sum, the evidence `P(A) > 0` that defines the
posterior; the states of joint zero contribute nothing (`Real.log 0 = 0` and `q = 0` there). This
is the case of a finite set of states; the library also proves the identity for countably many
states, as the sum over hierarchies of the model needs. -/
theorem equation84 {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ i, 0 ≤ P i)
    (hS : 0 < ∑ i, P i) :
    Real.log (∑ i, P i) =
      ∑ i, P i / (∑ j, P j) * Real.log (P i) -
        ∑ i, P i / (∑ j, P j) * Real.log (P i / ∑ j, P j) := by
  sorry

/-- Compared theorem: the partitions of 6 into at most 3 parts are 6, 5+1, 4+2, 3+3, 4+1+1,
3+2+1, 2+2+2. -/
theorem restrictedPartitionCount_six_three : restrictedPartitionCount 6 3 = 7 := by
  sorry

/-- Compared theorem: `p(5) = 7`. -/
theorem card_partition_five : Fintype.card (Nat.Partition 5) = 7 := by
  sorry

/-- Compared theorem: two nodes with two half-edges each, all in one group. Of the three
pairings of the four half-edges, two give the double edge between the nodes and one gives a
self-loop at each node. -/
theorem likelihood_doubleEdge :
    likelihood (N := 2) (B := 1) ![2, 2] ![![4]] (fun _ => 0) ![![0, 2], ![2, 0]] = 2 / 3 := by
  sorry

end Peixoto2017Challenge
