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

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Peixoto2017/Challenge.lean`
(formalize-math-paper, `references/palomar.md`, Section 2).

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection.
`Peixoto2017.Bridges` states where these definitions agree with those of `NetworkScience`:

* `IsAdj`, `degree`, `numEdges`, `blockEdges` and `edgeTotal` with `NetworkScience.Multigraph`,
  its `adj`, `degree`, `numEdges`, `blockEdges`, `blockDegree` and `quotient`, through
  `Multigraph.ofAdj` (on the matrices with `IsAdj`);
* `blockSize` with `NetworkScience.blockSize`;
* `IsPairing`, `pairingAdj`, `numPairings` and `numPairingsOf` with `Equiv.Perm.IsPairing` and
  `Equiv.Perm.classPairCount`;
* the number of multigraphs with given edge counts between groups, the inverse of
  `multigraphSBM` (`equation42_card`), with the number of `NetworkScience.Multigraph`s with these
  block counts, which `NetworkScience.Count` evaluates.

Conventions (Peixoto 2017, Sec. II). Nodes are `Fin N` and groups `Fin B` (the paper numbers both
from 1). A multigraph is given by its adjacency counts `A : Fin N → Fin N → ℕ`, symmetric, where
`A i j` is the number of edges between `i ≠ j` and `A i i` is twice the number of self-loops at
`i`, so that the degree `k_i = ∑_j A_ij` counts a self-loop twice. A partition is a map
`b : Fin N → Fin B`; `e_rs = ∑_{ij} A_ij [b_i = r][b_j = s]`, so that `e_rr` is twice the number of
edges inside group `r`. -/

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
