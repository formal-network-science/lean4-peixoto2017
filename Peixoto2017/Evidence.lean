module

public import Peixoto2017.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Peixoto2017.Comparison

/-! # Peixoto 2017, Sec. VII: the approximation of the evidence

The log-evidence is the average log-joint plus the entropy of the posterior (Eq. (84),
`equation84`). The paper approximates the entropy by assuming a form of the posterior: it factorizes
over the levels (Eq. (90)), over the nodes of each upper level (the "mean field"), and at the first
level takes the Bethe form (Eq. (91)) built from the node and edge marginals of the posterior
(Eqs. (92)-(93)). The log-evidence is then the average log-joint plus the entropies `H_1` of the
first level (Eq. (95)) and `H_l` of the upper levels (Eq. (96)), Eq. (94).

The forms of Eqs. (90)-(91) are modelling assumptions, and the paper writes Eq. (94) with `≈`. What
they carry exactly, and what is stated here:

* a distribution that factorizes over the levels and over the nodes of each upper level has, as
  its entropy, the entropy of its first level plus the sum of the entropies of the nodes' label
  distributions at the upper levels (`equation90`, `equation96`);
* on a network whose graph is a forest, the Bethe form built from consistent node and pair
  marginals is a probability distribution with these marginals (`equation91`), and its entropy is
  `H_1` (`equation95`): the paper's identities, restricted to the networks where they hold, the
  standard identities on trees of Mézard and Montanari (2009), whom the paper cites for the
  approximation;
* off forests the Bethe form, read as printed, need not be a distribution, nor `H_1` the entropy of
  the posterior whose marginals build it: on a triangle, and on the multigraphs with a double edge
  or a self-loop (`equation91_not_forest`);
* Eq. (94) holds with equality when the posterior has the assumed form, with a forest at the first
  level (`equation94`), and in particular for the joint of the hierarchical model on the
  hierarchical partitions of one shape (`equation94_nestedJoint`).

Eq. (94) is stated as an identity under the assumed form; the error of the approximation for a
posterior of another form is not bounded.

## The reading of the Bethe form on multigraphs

The paper's networks are multigraphs, with `A_ij` edges between `i ≠ j` and `A_ii` twice the
number of self-loops at `i`, and `k_i = ∑_j A_ij`. The Bethe form is read as printed: the pair
factor `q_ij` raised to the power `A_ij`, the node factor `q_i` to the power `1 - k_i`, with a
self-loop counted twice in `k_i` and no pair factor of its own. A double edge and a self-loop are
then cycles, and the form is exact only when the network is a simple graph without cycles: its
adjacency matrix is that of a `SimpleGraph` with `IsAcyclic`.

## The levels

The mean-field form presupposes fixed levels and labels: a depth `L + 1`, the first level labelling
the `N` nodes with `Fin (B 0)`, and the upper level `l` (`l < L`, the paper's level `l + 2`)
labelling the `B l` labels of the level below with `Fin (B (l + 1))`, groups being allowed to be
empty (`NestedConfig`), as when the Markov chain of Sec. VI runs at a fixed depth. In `equation94`
the joint `P(A, {b_l})` is any nonnegative function of these hierarchical partitions. For the joint
of the hierarchical model (`shapeJoint`, through `upperHierarchy`, the library's hierarchy of a
configuration), its sum over them is the sum of the joint over the hierarchical partitions of this
shape, at most the evidence `P(A)` (`modelEvidence`, `equation94_nestedJoint`). The paper's
`ln P(A)` sums over all the shapes, on which no product form is defined. -/

@[expose] public section

namespace Peixoto2017

open Finset

variable {N B : ℕ}

/-! ## The marginals and the entropies -/

/-- The node marginals `q_i(r) = ∑_{x : x_i = r} q(x)` of a distribution `q` of the labelings
`x : Fin N → Fin B` of the nodes (Peixoto 2017, Eq. (92), at the first level). -/
noncomputable def nodeMarginal (q : (Fin N → Fin B) → ℝ) (i : Fin N) (r : Fin B) : ℝ :=
  ∑ x with x i = r, q x

/-- The pair marginals `q_ij(r, s) = ∑_{x : x_i = r, x_j = s} q(x)` of a distribution `q` of the
labelings of the nodes (Peixoto 2017, Eq. (93)). -/
noncomputable def pairMarginal (q : (Fin N → Fin B) → ℝ) (i j : Fin N) (r s : Fin B) : ℝ :=
  ∑ x with x i = r ∧ x j = s, q x

/-- The Bethe form on the network `A` built from pair marginals `qp` and node marginals `qn`
(Peixoto 2017, Eq. (91)): `∏_{i<j} qp_ij(x_i, x_j)^{A_ij} ∏_i qn_i(x_i)^{1 - k_i}`, with
`k_i = ∑_j A_ij`. A negative power of zero is zero (`zpow`). -/
noncomputable def betheForm (A : Fin N → Fin N → ℕ) (qp : Fin N → Fin N → Fin B → Fin B → ℝ)
    (qn : Fin N → Fin B → ℝ) (x : Fin N → Fin B) : ℝ :=
  (∏ i, ∏ j ∈ Ioi i, qp i j (x i) (x j) ^ A i j) * ∏ i, qn i (x i) ^ (1 - (degree A i : ℤ))

/-- The entropy of the first level (Peixoto 2017, Eq. (95)):
`H_1 = -∑_{i<j} A_ij ∑_{rs} qp_ij(r, s) ln qp_ij(r, s) - ∑_i (1 - k_i) ∑_r qn_i(r) ln qn_i(r)`. -/
noncomputable def betheEntropy (A : Fin N → Fin N → ℕ) (qp : Fin N → Fin N → Fin B → Fin B → ℝ)
    (qn : Fin N → Fin B → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Ioi i, (A i j : ℝ) * ∑ r, ∑ s, Real.negMulLog (qp i j r s) +
    ∑ i, (1 - (degree A i : ℝ)) * ∑ r, Real.negMulLog (qn i r)

/-- The entropy `H_l = -∑_i ∑_r q_i(r) ln q_i(r)` of a level whose nodes `i` have the label
distributions `q_i` (Peixoto 2017, Eq. (96)). -/
noncomputable def levelEntropy {V X : Type*} [Fintype V] [Fintype X] (q : V → X → ℝ) : ℝ :=
  ∑ i, ∑ r, Real.negMulLog (q i r)

/-! ## The mean field over the levels -/

/-- The hierarchical partitions of one shape: a labeling of the `N` nodes with `Fin (B 0)` (the
paper's `b_1`) and, for each upper level `l < L` (the paper's level `l + 2`), a labeling of the
`B l` labels of the level below with `Fin (B (l + 1))`. Groups may be empty. -/
abbrev NestedConfig (N L : ℕ) (B : ℕ → ℕ) : Type :=
  (Fin N → Fin (B 0)) × ((l : Fin L) → Fin (B l) → Fin (B ((l : ℕ) + 1)))

/-- The distribution `q^1(b_1) = ∑_{b_2, …} q(b_1, b_2, …)` of the first level. -/
noncomputable def firstLevel {L : ℕ} {B : ℕ → ℕ} (q : NestedConfig N L B → ℝ)
    (x : Fin N → Fin (B 0)) : ℝ :=
  ∑ y, q (x, y)

/-- The node marginals `q_i^l(r)` of an upper level (Peixoto 2017, Eq. (92), `l > 1`): the
probability under `q` that the label `i` of the level below has the label `r` at this level. -/
noncomputable def upperMarginal {L : ℕ} {B : ℕ → ℕ} (q : NestedConfig N L B → ℝ) (l : Fin L)
    (i : Fin (B l)) (r : Fin (B ((l : ℕ) + 1))) : ℝ :=
  ∑ z with z.2 l i = r, q z

/-- **Eq. (96)** (`peixoto2017:eq96`). The labels of the nodes of a level, independent with
distributions `q_i` (the mean field of Sec. VII), form the distribution `∏_i q_i(y_i)`, whose
entropy is `H_l = -∑_i ∑_r q_i(r) ln q_i(r)`. -/
theorem equation96 {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] (q : V → X → ℝ)
    (hq : ∀ i r, 0 ≤ q i r) (hq₁ : ∀ i, ∑ r, q i r = 1) :
    ∑ y : V → X, Real.negMulLog (∏ i, q i (y i)) = levelEntropy q := by
  sorry

/-- **Eq. (90)** (`peixoto2017:eq:mf`). A distribution of the hierarchical partitions of one shape
that factorizes over the levels and over the nodes of each upper level,
`q(b_1, b_2, …) = q^1(b_1) ∏_{l>1} ∏_i q_i^l(b_i^l)`, with `q^1` and each `q_i^l` probability
distributions, is a probability distribution; its first level is `q^1`, its node marginals at the
upper levels (Eq. (92)) are the `q_i^l`, and its entropy is the entropy of `q^1` plus the entropies
`H_l` of the upper levels (Eq. (96)). The paper assumes this form of the posterior; what is stated
is the content of the assumption, not that the posterior has the form. -/
theorem equation90 {L : ℕ} {B : ℕ → ℕ} (q₁ : (Fin N → Fin (B 0)) → ℝ) (hq₁ : ∀ x, 0 ≤ q₁ x)
    (hq₁' : ∑ x, q₁ x = 1) (qu : (l : Fin L) → Fin (B l) → Fin (B ((l : ℕ) + 1)) → ℝ)
    (hqu : ∀ l i r, 0 ≤ qu l i r) (hqu' : ∀ l i, ∑ r, qu l i r = 1) :
    let q : NestedConfig N L B → ℝ := fun z => q₁ z.1 * ∏ l, ∏ i, qu l i (z.2 l i)
    (∀ z, 0 ≤ q z) ∧ ∑ z, q z = 1 ∧ firstLevel q = q₁ ∧
      (∀ l i r, upperMarginal q l i r = qu l i r) ∧
      ∑ z, Real.negMulLog (q z) = ∑ x, Real.negMulLog (q₁ x) + ∑ l, levelEntropy (qu l) := by
  sorry

/-! ## The Bethe form at the first level -/

/-- **Eq. (91)** (`peixoto2017:eq91`). On a network whose graph is a forest (the adjacency matrix
of a simple graph with no cycle), the Bethe form built from node distributions `qn_i` and, for each
edge `i < j`, a distribution `qp_ij` of pairs of labels whose marginals are `qn_i` and `qn_j`
(consistent marginals) is a probability distribution of the labelings of the nodes, whose node
marginals (Eq. (92)) are the `qn_i` and whose pair marginals (Eq. (93)) on the edges are the
`qp_ij`. This is the paper's identity, the Bethe form built from the marginals of the first level
being its distribution, at the networks where it holds: the statement is restricted to forests, and
the identity fails, for some posteriors, on a cycle, a double edge and a self-loop
(`equation91_not_forest`). On trees it is the standard identity of Mézard and Montanari (2009),
whom the paper cites for the approximation. -/
theorem equation91 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.IsAcyclic)
    (qn : Fin N → Fin B → ℝ) (hqn : ∀ i r, 0 ≤ qn i r) (hqn₁ : ∀ i, ∑ r, qn i r = 1)
    (qp : Fin N → Fin N → Fin B → Fin B → ℝ)
    (hqp : ∀ i j, i < j → G.Adj i j → ∀ r s, 0 ≤ qp i j r s)
    (hleft : ∀ i j, i < j → G.Adj i j → ∀ r, ∑ s, qp i j r s = qn i r)
    (hright : ∀ i j, i < j → G.Adj i j → ∀ s, ∑ r, qp i j r s = qn j s) :
    (∀ x, 0 ≤ betheForm (G.adjMatrix ℕ) qp qn x) ∧ ∑ x, betheForm (G.adjMatrix ℕ) qp qn x = 1 ∧
      (∀ i r, nodeMarginal (betheForm (G.adjMatrix ℕ) qp qn) i r = qn i r) ∧
      ∀ i j, i < j → G.Adj i j → ∀ r s,
        pairMarginal (betheForm (G.adjMatrix ℕ) qp qn) i j r s = qp i j r s := by
  sorry

/-- **Eq. (95)** (`peixoto2017:eq95`). On a network whose graph is a forest, the entropy of the
Bethe form built from consistent node and pair marginals is `H_1`. This is the paper's identity,
`H_1` being the entropy of the first level, at the networks where it holds: the statement is
restricted to forests, and the identity fails, for some posteriors, on a cycle, a double edge and a
self-loop (`equation91_not_forest`). On trees it is the standard identity of Mézard and Montanari
(2009). -/
theorem equation95 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.IsAcyclic)
    (qn : Fin N → Fin B → ℝ) (hqn : ∀ i r, 0 ≤ qn i r) (hqn₁ : ∀ i, ∑ r, qn i r = 1)
    (qp : Fin N → Fin N → Fin B → Fin B → ℝ)
    (hqp : ∀ i j, i < j → G.Adj i j → ∀ r s, 0 ≤ qp i j r s)
    (hleft : ∀ i j, i < j → G.Adj i j → ∀ r, ∑ s, qp i j r s = qn i r)
    (hright : ∀ i j, i < j → G.Adj i j → ∀ s, ∑ r, qp i j r s = qn j s) :
    ∑ x, Real.negMulLog (betheForm (G.adjMatrix ℕ) qp qn x) =
      betheEntropy (G.adjMatrix ℕ) qp qn := by
  sorry

/-- **Eqs. (91) and (95)** (`peixoto2017:eq91`, `peixoto2017:eq95`), off forests. For the
distribution `q` that gives probability `1/2` to each of the two constant labelings with two
labels, the Bethe form built from the marginals of `q` is not a probability distribution, and `H_1`
(Eq. (95)) is not the entropy `ln 2` of `q`, on three networks: the triangle (a cycle of a simple
graph), two nodes joined by a double edge (`A_01 = 2`), and one node with a self-loop
(`A_00 = 2`). -/
theorem equation91_not_forest :
    let q₃ : (Fin 3 → Fin 2) → ℝ := fun x =>
      if x = (fun _ => 0) ∨ x = (fun _ => 1) then 1 / 2 else 0
    let A₃ : Fin 3 → Fin 3 → ℕ := fun i j => if i = j then 0 else 1
    let q₂ : (Fin 2 → Fin 2) → ℝ := fun x =>
      if x = (fun _ => 0) ∨ x = (fun _ => 1) then 1 / 2 else 0
    let A₂ : Fin 2 → Fin 2 → ℕ := fun i j => if i = j then 0 else 2
    let q₁ : (Fin 1 → Fin 2) → ℝ := fun _ => 1 / 2
    let A₁ : Fin 1 → Fin 1 → ℕ := fun _ _ => 2
    (∑ x, Real.negMulLog (q₃ x) = Real.log 2 ∧
      ∑ x, betheForm A₃ (pairMarginal q₃) (nodeMarginal q₃) x = 2 ∧
      betheEntropy A₃ (pairMarginal q₃) (nodeMarginal q₃) = 0) ∧
    (∑ x, Real.negMulLog (q₂ x) = Real.log 2 ∧
      ∑ x, betheForm A₂ (pairMarginal q₂) (nodeMarginal q₂) x = 2 ∧
      betheEntropy A₂ (pairMarginal q₂) (nodeMarginal q₂) = 0) ∧
    (∑ x, Real.negMulLog (q₁ x) = Real.log 2 ∧
      ∑ x, betheForm A₁ (pairMarginal q₁) (nodeMarginal q₁) x = 4 ∧
      betheEntropy A₁ (pairMarginal q₁) (nodeMarginal q₁) = -Real.log 2) := by
  sorry

/-! ## The approximation of the evidence -/

/-- **Eq. (94)** (`peixoto2017:eq:free-energy-approx`). For a nonnegative joint `P` of the
hierarchical partitions of one shape with a positive sum `Z` (the evidence), whose posterior
`q = P / Z` has the form that Sec. VII assumes, the Bethe form (Eq. (91)) of the node and pair
marginals of its first level (Eqs. (92)-(93)) on a network whose graph is a forest, times the
product of its node marginals at the upper levels (Eq. (90)), the log-evidence is the average
log-joint plus the entropies of the levels (Eqs. (95)-(96)), exactly:
`ln Z = ∑ q ln P + H_1 + ∑_{l>1} H_l`. The paper writes `≈`, the form being an assumption; the
identity is Eq. (84) (`equation84`) with the entropy of the posterior computed from the form. The
evidence `Z` is that of one shape: for the joint of the hierarchical model it is the sum of the
joint over the hierarchical partitions with the numbers of groups `B 0, …, B L`, at most the
evidence `P(A)` (`equation94_nestedJoint`). The paper's `ln P(A)` sums over all the shapes, on which
no product form is defined. The forest `G` is any forest on the nodes; the paper's form is that of
the network, `A = G.adjMatrix ℕ`. -/
theorem equation94 {L : ℕ} {B : ℕ → ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (P : NestedConfig N L B → ℝ) (hP : ∀ z, 0 ≤ P z) (hZ : 0 < ∑ z, P z) :
    let q : NestedConfig N L B → ℝ := fun z => P z / ∑ w, P w
    (∀ z, q z = betheForm (G.adjMatrix ℕ) (pairMarginal (firstLevel q))
        (nodeMarginal (firstLevel q)) z.1 * ∏ l, ∏ i, upperMarginal q l i (z.2 l i)) →
      Real.log (∑ z, P z) = ∑ z, q z * Real.log (P z) +
        betheEntropy (G.adjMatrix ℕ) (pairMarginal (firstLevel q)) (nodeMarginal (firstLevel q)) +
        ∑ l, levelEntropy (upperMarginal q l) := by
  sorry

/-- The hierarchy of the library (`Hierarchy`) made of the upper levels `y` of a configuration,
when it is one: the numbers `B 0, …, B (L - 1)` of labels below the top are at least `2`, and the
top has one label, `B L = 1`. -/
def upperHierarchy : (L : ℕ) → (B : ℕ → ℕ) →
    ((l : Fin L) → Fin (B l) → Fin (B ((l : ℕ) + 1))) → Option (Hierarchy (B 0))
  | 0, B, _ => if h : B 0 = 1 then some (h ▸ Hierarchy.top) else none
  | L + 1, B, y =>
    if h : 2 ≤ B 0 then
      (upperHierarchy L (fun l => B (l + 1)) (fun l => y l.succ)).map
        (Hierarchy.step h (y ⟨0, Nat.succ_pos L⟩))
    else none

/-- The joint `P(A, {b_l})` of the hierarchical model (Eq. (44)) at the hierarchical partition of
one shape `z`: the joint of its bottom partition and the hierarchy of its upper levels, and `0`
when its upper levels are not a hierarchy of the library. It is `0` too unless every level is onto
its labels, the prior of a partition with an empty group being `0`. -/
noncomputable def shapeJoint (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ) {L : ℕ}
    {B : ℕ → ℕ} (z : NestedConfig N L B) : ℝ :=
  match upperHierarchy L B z.2 with
  | some h => nestedJoint kind E A z.1 h
  | none => 0

/-- **Eq. (94)** (`peixoto2017:eq:free-energy-approx`), for the joint of the hierarchical model.
The sum of the joint over the hierarchical partitions with the numbers of groups `B 0, …, B L`
(`shapeJoint`) is at most the evidence `P(A)` (`modelEvidence`, the sum over all the nested
states); when it is positive, and the posterior on these partitions has the form that Sec. VII
assumes, with the Bethe form on a forest `G` at the first level, its logarithm is the average
log-joint plus the entropies `H_1` and `H_l` of the levels (`equation94`). `G` is any forest on the
nodes; the paper's form is that of the network, `G` with `A = G.adjMatrix ℕ`. -/
theorem equation94_nestedJoint (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ) {L : ℕ}
    {B : ℕ → ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.IsAcyclic)
    (hZ : 0 < ∑ z : NestedConfig N L B, shapeJoint kind E A z) :
    let P : NestedConfig N L B → ℝ := shapeJoint kind E A
    let q : NestedConfig N L B → ℝ := fun z => P z / ∑ w, P w
    ∑ z, P z ≤ modelEvidence kind E A ∧
      ((∀ z, q z = betheForm (G.adjMatrix ℕ) (pairMarginal (firstLevel q))
          (nodeMarginal (firstLevel q)) z.1 * ∏ l, ∏ i, upperMarginal q l i (z.2 l i)) →
        Real.log (∑ z, P z) = ∑ z, q z * Real.log (P z) +
          betheEntropy (G.adjMatrix ℕ) (pairMarginal (firstLevel q))
            (nodeMarginal (firstLevel q)) +
          ∑ l, levelEntropy (upperMarginal q l)) := by
  sorry

end Peixoto2017
