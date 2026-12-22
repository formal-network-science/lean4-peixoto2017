module

public import Peixoto2017.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Peixoto2017.Comparison
import Peixoto2017.Hierarchy
import Peixoto2017.Model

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

/-! ### Products of independent labels -/

/-- `-x ln x` at a product is minus the product times the sum of the logarithms of the factors,
also when a factor is zero (both sides are then zero). -/
private theorem negMulLog_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.negMulLog (∏ k ∈ s, f k) = -(∏ k ∈ s, f k) * ∑ k ∈ s, Real.log (f k) := by
  by_cases h : ∏ k ∈ s, f k = 0
  · rw [h, Real.negMulLog_zero, neg_zero, zero_mul]
  · rw [Real.negMulLog, Real.log_prod fun k hk => (Finset.prod_ne_zero_iff.1 h) k hk]

/-- Under a product `∏_i q_i(y_i)` of normalized label distributions, the average of a function
of the label of one node `j` is its average under `q_j`. -/
private theorem sum_prod_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (q : ∀ i, κ i → ℝ) (j : ι) (hq : ∀ i, i ≠ j → ∑ a, q i a = 1)
    (g : κ j → ℝ) :
    ∑ y : (∀ i, κ i), (∏ i, q i (y i)) * g (y j) = ∑ a, q j a * g a := by
  -- the product with the factor of `j` multiplied by `g`
  have h1 : ∀ y : (∀ i, κ i), (∏ i, q i (y i)) * g (y j) =
      ∏ i, Function.update q j (fun a => q j a * g a) i (y i) := by
    intro y
    have h2 : (fun i => Function.update q j (fun a => q j a * g a) i (y i)) =
        Function.update (fun i => q i (y i)) j (q j (y j) * g (y j)) := by
      funext i
      exact Function.apply_update (fun i (φ : κ i → ℝ) => φ (y i)) q j _ i
    rw [h2, Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
      ← Finset.mul_prod_erase Finset.univ (fun i => q i (y i)) (Finset.mem_univ j)]
    ring
  simp_rw [h1]
  rw [← Fintype.prod_sum, Finset.prod_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => ?_]
  · simp only [Function.update_self]
  · simp only [Function.update_of_ne hi]
    exact hq i hi

/-- The entropy of a product of normalized label distributions is the sum of their entropies. -/
private theorem sum_negMulLog_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (q : ∀ i, κ i → ℝ) (hq : ∀ i, ∑ a, q i a = 1) :
    ∑ y : (∀ i, κ i), Real.negMulLog (∏ i, q i (y i)) = ∑ i, ∑ a, Real.negMulLog (q i a) := by
  simp_rw [negMulLog_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := sum_prod_mul_apply q i (fun k _ => hq k) (fun a => Real.log (q i a))
  simp only [neg_mul, Finset.sum_neg_distrib, h, Real.negMulLog]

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
entropy is `H_l = -∑_i ∑_r q_i(r) ln q_i(r)`.

Proof: the paper states it; the standard argument. Where the product is positive, its logarithm is
`∑_i ln q_i(y_i)`, and the average of `ln q_i(y_i)` under the product is its average under `q_i`,
the other factors summing to `1`; the identity needs only that each `q_i` sums to `1`. -/
theorem equation96 {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] (q : V → X → ℝ)
    (hq₁ : ∀ i, ∑ r, q i r = 1) :
    ∑ y : V → X, Real.negMulLog (∏ i, q i (y i)) = levelEntropy q :=
  sum_negMulLog_prod q hq₁

/-- **Eq. (90)** (`peixoto2017:eq:mf`). A distribution of the hierarchical partitions of one shape
that factorizes over the levels and over the nodes of each upper level,
`q(b_1, b_2, …) = q^1(b_1) ∏_{l>1} ∏_i q_i^l(b_i^l)`, with `q^1` and each `q_i^l` probability
distributions, is a probability distribution; its first level is `q^1`, its node marginals at the
upper levels (Eq. (92)) are the `q_i^l`, and its entropy is the entropy of `q^1` plus the entropies
`H_l` of the upper levels (Eq. (96)). The paper assumes this form of the posterior; what is stated
is the content of the assumption, not that the posterior has the form. The paper prints the factor
of the first level as `q_i^1(b_1)`, a misprint for `q^1(b_1)`: the index `i` is bound by nothing,
and the factor is the distribution of the whole first level, which Eq. (91) approximates.

Proof: the paper states it; the standard argument. The upper levels form a product of normalized
factors, which sums to `1` and has the `q_i^l` as marginals; `-x ln x` splits on the product
`q^1(b_1) U(b_2, …)` into the entropies of the two factors, and the entropy of each upper level is
`H_l` by Eq. (96) (`equation96`). -/
theorem equation90 {L : ℕ} {B : ℕ → ℕ} (q₁ : (Fin N → Fin (B 0)) → ℝ) (hq₁ : ∀ x, 0 ≤ q₁ x)
    (hq₁' : ∑ x, q₁ x = 1) (qu : (l : Fin L) → Fin (B l) → Fin (B ((l : ℕ) + 1)) → ℝ)
    (hqu : ∀ l i r, 0 ≤ qu l i r) (hqu' : ∀ l i, ∑ r, qu l i r = 1) :
    let q : NestedConfig N L B → ℝ := fun z => q₁ z.1 * ∏ l, ∏ i, qu l i (z.2 l i)
    (∀ z, 0 ≤ q z) ∧ ∑ z, q z = 1 ∧ firstLevel q = q₁ ∧
      (∀ l i r, upperMarginal q l i r = qu l i r) ∧
      ∑ z, Real.negMulLog (q z) = ∑ x, Real.negMulLog (q₁ x) + ∑ l, levelEntropy (qu l) := by
  intro q
  -- the upper levels: `U y = ∏_l U_l(y_l)`, with `U_l(w) = ∏_i q_i^l(w_i)` normalized
  have hUl : ∀ l : Fin L, ∑ w : Fin (B l) → Fin (B ((l : ℕ) + 1)), ∏ i, qu l i (w i) = 1 :=
    fun l => by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => hqu' l i
  have hU : ∑ y : (l : Fin L) → Fin (B l) → Fin (B ((l : ℕ) + 1)), ∏ l, ∏ i, qu l i (y l i) =
      1 := by
    have h := Fintype.prod_sum fun (l : Fin L) (w : Fin (B l) → Fin (B ((l : ℕ) + 1))) =>
      ∏ i, qu l i (w i)
    rw [← h]
    exact Finset.prod_eq_one fun l _ => hUl l
  have hU0 : ∀ y : (l : Fin L) → Fin (B l) → Fin (B ((l : ℕ) + 1)), 0 ≤ ∏ l, ∏ i, qu l i (y l i) :=
    fun y => Finset.prod_nonneg fun l _ => Finset.prod_nonneg fun i _ => hqu l i _
  refine ⟨fun z => mul_nonneg (hq₁ z.1) (hU0 z.2), ?_, ?_, ?_, ?_⟩
  · -- normalization
    simp only [q, Fintype.sum_prod_type, ← Finset.mul_sum, hU, mul_one, hq₁']
  · -- the first level
    funext x
    simp only [firstLevel, q, ← Finset.mul_sum, hU, mul_one]
  · -- the node marginals of the upper levels (Eq. (92))
    intro l i r
    have h1 := sum_prod_mul_apply (κ := fun l : Fin L => Fin (B l) → Fin (B ((l : ℕ) + 1)))
      (fun l w => ∏ i, qu l i (w i)) l (fun l' _ => hUl l') (fun w => if w i = r then 1 else 0)
    have h2 : ∑ w : Fin (B l) → Fin (B ((l : ℕ) + 1)),
        (∏ i', qu l i' (w i')) * (if w i = r then 1 else 0) = qu l i r := by
      rw [sum_prod_mul_apply (qu l) i (fun i' _ => hqu' l i') (fun a => if a = r then 1 else 0)]
      simp
    rw [h2] at h1
    calc upperMarginal q l i r
        = ∑ x, q₁ x * ∑ y : (l : Fin L) → Fin (B l) → Fin (B ((l : ℕ) + 1)),
            (∏ l, ∏ i, qu l i (y l i)) * (if y l i = r then 1 else 0) := by
          simp only [upperMarginal, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp [q]
      _ = qu l i r := by rw [h1, ← Finset.sum_mul, hq₁', one_mul]
  · -- the entropy (Eq. (96) at each upper level)
    have hUent : ∑ y : (l : Fin L) → Fin (B l) → Fin (B ((l : ℕ) + 1)),
        Real.negMulLog (∏ l, ∏ i, qu l i (y l i)) = ∑ l, levelEntropy (qu l) := by
      have h := sum_negMulLog_prod (κ := fun l : Fin L => Fin (B l) → Fin (B ((l : ℕ) + 1)))
        (fun l w => ∏ i, qu l i (w i)) hUl
      rw [h]
      exact Finset.sum_congr rfl fun l _ => equation96 (qu l) (hqu' l)
    simp only [q, Fintype.sum_prod_type, Real.negMulLog_mul, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hU, hUent, hq₁', one_mul]

/-! ## The Bethe form at the first level -/

/-! ### Marginals -/

/-- A node marginal is the average of an indicator. -/
private theorem nodeMarginal_eq_sum (Q : (Fin N → Fin B) → ℝ) (i : Fin N) (r : Fin B) :
    nodeMarginal Q i r = ∑ x, (if x i = r then 1 else 0) * Q x := by
  simp only [nodeMarginal, Finset.sum_filter, ite_mul, one_mul, zero_mul]

/-- A pair marginal is the average of an indicator. -/
private theorem pairMarginal_eq_sum (Q : (Fin N → Fin B) → ℝ) (i j : Fin N) (r s : Fin B) :
    pairMarginal Q i j r s = ∑ x, (if x i = r ∧ x j = s then 1 else 0) * Q x := by
  simp only [pairMarginal, Finset.sum_filter, ite_mul, one_mul, zero_mul]

private theorem pairMarginal_swap (Q : (Fin N → Fin B) → ℝ) (i j : Fin N) (r s : Fin B) :
    pairMarginal Q j i s r = pairMarginal Q i j r s := by
  simp only [pairMarginal_eq_sum, and_comm]

/-- The pair marginals of `i` and `j`, summed over the label of `j`, are the node marginal of `i`
(the consistency of the marginals of a distribution). -/
private theorem sum_pairMarginal (Q : (Fin N → Fin B) → ℝ) (i j : Fin N) (r : Fin B) :
    ∑ s, pairMarginal Q i j r s = nodeMarginal Q i r := by
  rw [nodeMarginal, ← Finset.sum_fiberwise _ (fun x => x j) Q]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pairMarginal, Finset.filter_filter]

/-- The average of a function of the label of one node is computed from its node marginal. -/
private theorem sum_mul_apply (Q : (Fin N → Fin B) → ℝ) (i : Fin N) (h : Fin B → ℝ) :
    ∑ x, Q x * h (x i) = ∑ r, nodeMarginal Q i r * h r := by
  rw [← Finset.sum_fiberwise Finset.univ (fun x => x i)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [nodeMarginal, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

/-- The average of a function of the labels of two nodes is computed from their pair
marginal. -/
private theorem sum_mul_apply₂ (Q : (Fin N → Fin B) → ℝ) (i j : Fin N) (h : Fin B → Fin B → ℝ) :
    ∑ x, Q x * h (x i) (x j) = ∑ r, ∑ s, pairMarginal Q i j r s * h r s := by
  rw [← Finset.sum_fiberwise Finset.univ (fun x => (x i, x j)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [pairMarginal, Finset.sum_mul]
  refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hx).2
  rw [h1, h2]

/-- Summing over the label of one node: `∑_x ∑_a f(x[v ↦ a]) = B ∑_x f(x)`. -/
private theorem sum_sum_update (v : Fin N) (f : (Fin N → Fin B) → ℝ) :
    ∑ x, ∑ a, f (Function.update x v a) = B * ∑ x, f x := by
  let e : (Fin N → Fin B) × Fin B ≃ (Fin N → Fin B) × Fin B :=
    { toFun := fun p => (Function.update p.1 v p.2, p.1 v)
      invFun := fun p => (Function.update p.1 v p.2, p.1 v)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  calc ∑ x, ∑ a, f (Function.update x v a) = ∑ p : (Fin N → Fin B) × Fin B, f (e p).1 := by
        rw [Fintype.sum_prod_type]
        rfl
    _ = ∑ p : (Fin N → Fin B) × Fin B, f p.1 := e.sum_comp (fun p => f p.1)
    _ = B * ∑ x, f x := by
        rw [Fintype.sum_prod_type]
        simp [Finset.mul_sum]

/-! ### The Bethe form on a forest -/

/-- A forest with an edge has a leaf: a node `v` with exactly one neighbour `u`. The first node of
a longest path. -/
private theorem exists_leaf {V : Type*} [Finite V] {H : SimpleGraph V} (hH : H.IsAcyclic)
    {a b : V} (hab : H.Adj a b) : ∃ v u, H.Adj v u ∧ ∀ w, H.Adj v w → w = u := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨u₀, v₀, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length H
  have hnil : ¬ p.Nil := by
    intro hn
    have h1 := hmax a b (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil) (by simp [hab.ne])
    rw [hn.length_eq_zero] at h1
    simp at h1
  refine ⟨u₀, p.snd, p.adj_snd hnil, fun w hw => ?_⟩
  by_cases hs : w ∈ p.support
  · exact hH.eq_snd_of_adj_start hp hw hs
  · have h1 := hmax w v₀ (SimpleGraph.Walk.cons hw.symm p) (hp.cons hs)
    simp at h1

private theorem degree_adjMatrix (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (i : Fin N) :
    degree (H.adjMatrix ℕ) i = ∑ j, if H.Adj i j then 1 else 0 := by
  simp only [degree, SimpleGraph.adjMatrix_apply]

/-- The product over the pairs `i < j` of a factor that is `1` off the pair `{i₀, j₀}`. -/
private theorem prod_Ioi_ite_sym2 {M : Type*} [CommMonoid M] {i₀ j₀ : Fin N} (h : i₀ < j₀)
    (F : Fin N → Fin N → M) :
    ∏ i, ∏ j ∈ Ioi i, (if s(i, j) = s(i₀, j₀) then F i j else 1) = F i₀ j₀ := by
  have hrow : ∀ i, i ≠ i₀ → ∏ j ∈ Ioi i, (if s(i, j) = s(i₀, j₀) then F i j else 1) = 1 := by
    intro i hi
    refine Finset.prod_eq_one fun j hj => ite_eq_right fun he => ?_
    rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hi h1
    · rw [Finset.mem_Ioi, h1, h2] at hj
      exact lt_asymm h hj
  rw [Finset.prod_eq_single_of_mem i₀ (Finset.mem_univ _) fun i _ hi => hrow i hi,
    Finset.prod_eq_single_of_mem j₀ (Finset.mem_Ioi.2 h) fun j _ hj =>
      ite_eq_right fun he => hj (Sym2.congr_right.1 he), ite_eq_left rfl]

section Bethe

variable (qn : Fin N → Fin B → ℝ) (qp : Fin N → Fin N → Fin B → Fin B → ℝ)

/-- The factor of the edge `{i, j}` in the Bethe form, with the label of `i` first. -/
private noncomputable def bethePair (i j : Fin N) (a b : Fin B) : ℝ :=
  if i < j then qp i j a b else qp j i b a

/-- The hypotheses of `equation91` on the edges of a graph `H`: on each edge `i < j`, a
nonnegative distribution of pairs of labels with marginals `qn_i` and `qn_j`. -/
private def BetheHyp (H : SimpleGraph (Fin N)) : Prop :=
  ∀ i j, i < j → H.Adj i j → (∀ r s, 0 ≤ qp i j r s) ∧ (∀ r, ∑ s, qp i j r s = qn i r) ∧
    ∀ s, ∑ r, qp i j r s = qn j s

private theorem bethePair_swap {i j : Fin N} (h : i ≠ j) (a b : Fin B) :
    bethePair qp j i b a = bethePair qp i j a b := by
  unfold bethePair
  rcases h.lt_or_gt with h | h
  · rw [ite_eq_right (lt_asymm h), ite_eq_left h]
  · rw [ite_eq_left h, ite_eq_right (lt_asymm h)]

private theorem bethePair_spec {H : SimpleGraph (Fin N)} (hH : BetheHyp qn qp H) {i j : Fin N}
    (hij : H.Adj i j) :
    (∀ a b, 0 ≤ bethePair qp i j a b) ∧ (∀ a, ∑ b, bethePair qp i j a b = qn i a) ∧
      ∀ b, ∑ a, bethePair qp i j a b = qn j b := by
  rcases hij.ne.lt_or_gt with h | h
  · obtain ⟨h0, hl, hr⟩ := hH i j h hij
    simp only [bethePair, ite_eq_left h]
    exact ⟨h0, hl, hr⟩
  · obtain ⟨h0, hl, hr⟩ := hH j i h hij.symm
    simp only [bethePair, ite_eq_right (lt_asymm h)]
    exact ⟨fun a b => h0 b a, hr, hl⟩

/-- The Bethe form vanishes at a labeling that has a label of node marginal zero: through the
node factor when the node has no edge, through the factor of an edge otherwise. -/
private theorem betheForm_eq_zero {H : SimpleGraph (Fin N)} [DecidableRel H.Adj]
    (hH : BetheHyp qn qp H) {x : Fin N → Fin B} {i : Fin N} (hi : qn i (x i) = 0) :
    betheForm (H.adjMatrix ℕ) qp qn x = 0 := by
  by_cases hnb : ∃ j, H.Adj i j
  · obtain ⟨j, hij⟩ := hnb
    obtain ⟨h0, hl, -⟩ := bethePair_spec qn qp hH hij
    have hz : bethePair qp i j (x i) (x j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => h0 (x i) b).1 ((hl (x i)).trans hi) (x j)
        (Finset.mem_univ _)
    refine mul_eq_zero_of_left ?_ _
    rcases hij.ne.lt_or_gt with h | h
    · refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_Ioi.2 h) ?_)
      rw [SimpleGraph.adjMatrix_apply, ite_eq_left hij, pow_one]
      simpa [bethePair, h] using hz
    · refine Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero (Finset.mem_Ioi.2 h) ?_)
      rw [SimpleGraph.adjMatrix_apply, ite_eq_left hij.symm, pow_one]
      simpa [bethePair, h, lt_asymm h] using hz
  · simp only [not_exists] at hnb
    have hdeg : degree (H.adjMatrix ℕ) i = 0 := by
      simp [degree_adjMatrix, hnb]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [hdeg, Nat.cast_zero, sub_zero, zpow_one, hi]

/-- **The Bethe form at a leaf.** Let `v` be a leaf of `H` with neighbour `u`, and `H'` the graph
without the edge `{v, u}`. At the labelings that differ only at `v`, the Bethe form of `H` is the
factor `q_vu(b_v, b_u)` times a quantity `C` that does not depend on `b_v`, and the Bethe form of
`H'`, where `v` has no edge, is `q_v(b_v) q_u(b_u) C`. -/
private theorem betheForm_leaf {H H' : SimpleGraph (Fin N)} [DecidableRel H.Adj]
    [DecidableRel H'.Adj] (hH' : BetheHyp qn qp H') {v u : Fin N} (hvu : H.Adj v u)
    (hleaf : ∀ w, H.Adj v w → w = u)
    (hdel : ∀ i j, H'.Adj i j ↔ H.Adj i j ∧ ¬ s(i, j) = s(v, u)) (x : Fin N → Fin B) :
    ∃ C : ℝ, ∀ a, betheForm (H.adjMatrix ℕ) qp qn (Function.update x v a) =
        bethePair qp v u a (x u) * C ∧
      betheForm (H'.adjMatrix ℕ) qp qn (Function.update x v a) = qn v a * qn u (x u) * C := by
  have huv : u ≠ v := hvu.ne.symm
  -- `v` has no edge in `H'`
  have hv' : ∀ w, ¬ H'.Adj v w := fun w h =>
    ((hdel v w).1 h).2 (by rw [hleaf w ((hdel v w).1 h).1])
  -- the degrees
  have hkv : degree (H.adjMatrix ℕ) v = 1 := by
    have : ∀ j, H.Adj v j ↔ j = u := fun j => ⟨hleaf j, fun h => h ▸ hvu⟩
    simp [degree_adjMatrix, this]
  have hkv' : degree (H'.adjMatrix ℕ) v = 0 := by
    simp [degree_adjMatrix, hv']
  have hku : degree (H.adjMatrix ℕ) u = degree (H'.adjMatrix ℕ) u + 1 := by
    rw [degree_adjMatrix, degree_adjMatrix]
    have : ∀ j, (if H.Adj u j then 1 else 0 : ℕ) =
        (if H'.Adj u j then 1 else 0) + if j = v then 1 else 0 := by
      intro j
      by_cases hj : j = v
      · rw [hj]
        have : ¬ H'.Adj u v := fun h => ((hdel u v).1 h).2 Sym2.eq_swap
        simp [hvu.symm, this]
      · have : H'.Adj u j ↔ H.Adj u j := by
          rw [hdel]
          refine and_iff_left fun he => ?_
          rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact huv h1
          · exact hj h2
        simp [this, hj]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hki : ∀ i, i ≠ v → i ≠ u → degree (H'.adjMatrix ℕ) i = degree (H.adjMatrix ℕ) i := by
    intro i hiv hiu
    rw [degree_adjMatrix, degree_adjMatrix]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : H'.Adj i j ↔ H.Adj i j := by
      rw [hdel]
      refine and_iff_left fun he => ?_
      rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hiv h1
      · exact hiu h1
    simp only [this]
  -- the pair factors
  have hPP : ∀ a, (∏ i, ∏ j ∈ Ioi i,
      qp i j (Function.update x v a i) (Function.update x v a j) ^ (H.adjMatrix ℕ) i j) =
      (∏ i, ∏ j ∈ Ioi i, qp i j (x i) (x j) ^ (H'.adjMatrix ℕ) i j) *
        bethePair qp v u a (x u) := by
    intro a
    -- each factor of `H` is that of `H'` times that of the edge `{v, u}`
    have hfac : ∀ i j, qp i j (Function.update x v a i) (Function.update x v a j) ^
        (H.adjMatrix ℕ) i j = qp i j (x i) (x j) ^ (H'.adjMatrix ℕ) i j *
          (if s(i, j) = s(v, u) then
            qp i j (Function.update x v a i) (Function.update x v a j) else 1) := by
      intro i j
      simp only [SimpleGraph.adjMatrix_apply]
      by_cases he : s(i, j) = s(v, u)
      · have hij : H.Adj i j := by
          rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hvu
          · rw [h1, h2]; exact hvu.symm
        have hij' : ¬ H'.Adj i j := fun h => ((hdel i j).1 h).2 he
        simp [hij, hij', he]
      · have hij' : H'.Adj i j ↔ H.Adj i j := (hdel i j).trans (and_iff_left he)
        by_cases hij : H.Adj i j
        · -- neither end is `v`
          have hi : i ≠ v := fun h => he (by rw [h] at hij ⊢; rw [hleaf j hij])
          have hj : j ≠ v := fun h => he (by
            rw [h] at hij ⊢
            rw [hleaf i hij.symm, Sym2.eq_swap])
          simp [hij, hij'.2 hij, he, Function.update_of_ne hi, Function.update_of_ne hj]
        · simp [hij, hij'.not.2 hij, he]
    rw [Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => hfac i j]
    simp only [Finset.prod_mul_distrib]
    congr 1
    rcases hvu.ne.lt_or_gt with h | h
    · rw [prod_Ioi_ite_sym2 h]
      simp [bethePair, h, Function.update_of_ne huv]
    · simp_rw [show s(v, u) = s(u, v) from Sym2.eq_swap]
      rw [prod_Ioi_ite_sym2 h]
      simp [bethePair, lt_asymm h, Function.update_of_ne huv]
  have hPP' : ∀ a, (∏ i, ∏ j ∈ Ioi i,
      qp i j (Function.update x v a i) (Function.update x v a j) ^ (H'.adjMatrix ℕ) i j) =
      ∏ i, ∏ j ∈ Ioi i, qp i j (x i) (x j) ^ (H'.adjMatrix ℕ) i j := by
    intro a
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    by_cases hij : H'.Adj i j
    · have hi : i ≠ v := fun h => hv' j (h ▸ hij)
      have hj : j ≠ v := fun h => hv' i (h ▸ hij.symm)
      rw [Function.update_of_ne hi, Function.update_of_ne hj]
    · simp [SimpleGraph.adjMatrix_apply, hij]
  -- the node factors
  have hNP : ∀ a, ∏ i, qn i (Function.update x v a i) ^ (1 - (degree (H.adjMatrix ℕ) i : ℤ)) =
      ∏ i ∈ Finset.univ.erase v, qn i (x i) ^ (1 - (degree (H.adjMatrix ℕ) i : ℤ)) := by
    intro a
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    simp only [hkv, Nat.cast_one, sub_self, zpow_zero, one_mul]
    exact Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hmem : u ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨huv, Finset.mem_univ u⟩
  have hNP' : qn u (x u) ≠ 0 → ∀ a, ∏ i, qn i (Function.update x v a i) ^
      (1 - (degree (H'.adjMatrix ℕ) i : ℤ)) = qn v a * (qn u (x u) *
        ∏ i ∈ Finset.univ.erase v, qn i (x i) ^ (1 - (degree (H.adjMatrix ℕ) i : ℤ))) := by
    intro hu a
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    simp only [hkv', Nat.cast_zero, sub_zero, zpow_one, Function.update_self]
    congr 1
    rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem,
      Function.update_of_ne huv, ← mul_assoc]
    congr 1
    · rw [← zpow_one_add₀ hu, hku]
      push_cast
      ring_nf
    · refine Finset.prod_congr rfl fun i hi => ?_
      obtain ⟨hiu, hi'⟩ := Finset.mem_erase.1 hi
      have hiv := Finset.ne_of_mem_erase hi'
      rw [Function.update_of_ne hiv, hki i hiv hiu]
  refine ⟨(∏ i, ∏ j ∈ Ioi i, qp i j (x i) (x j) ^ (H'.adjMatrix ℕ) i j) *
    ∏ i ∈ Finset.univ.erase v, qn i (x i) ^ (1 - (degree (H.adjMatrix ℕ) i : ℤ)),
    fun a => ⟨?_, ?_⟩⟩
  · simp only [betheForm]
    rw [hPP a, hNP a]
    ring
  · by_cases hu : qn u (x u) = 0
    · rw [hu, mul_zero, zero_mul]
      exact betheForm_eq_zero qn qp hH' (i := u) (by rw [Function.update_of_ne huv, hu])
    · simp only [betheForm]
      rw [hPP' a, hNP' hu a]
      ring

/-- **The Bethe form on a forest** (the standard identities on trees, Mézard and Montanari 2009,
Ch. 14): built from consistent node and pair marginals, it is a distribution with these node
marginals and these pair marginals on the edges. Proof by induction on the number of edges,
removing an edge at a leaf `v`: summed over the label of `v`, the factor of the edge divided by
the node factor of its neighbour is `1`, by the consistency of the marginals
(`betheForm_leaf`). -/
private theorem bethe_marginals (hqn₁ : ∀ i, ∑ r, qn i r = 1) (n : ℕ) :
    ∀ (H : SimpleGraph (Fin N)) [DecidableRel H.Adj], H.IsAcyclic → BetheHyp qn qp H →
      #{p : Fin N × Fin N | H.Adj p.1 p.2} = n →
      ∑ x, betheForm (H.adjMatrix ℕ) qp qn x = 1 ∧
      (∀ i r, nodeMarginal (betheForm (H.adjMatrix ℕ) qp qn) i r = qn i r) ∧
      ∀ i j, H.Adj i j → ∀ r s,
        pairMarginal (betheForm (H.adjMatrix ℕ) qp qn) i j r s = bethePair qp i j r s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H _ hacyc hH hn
  by_cases hE : ∃ a b, H.Adj a b
  swap
  · -- no edge: the product of the node marginals
    simp only [not_exists] at hE
    have hΦ : ∀ x, betheForm (H.adjMatrix ℕ) qp qn x = ∏ i, qn i (x i) := by
      intro x
      simp [betheForm, degree_adjMatrix, SimpleGraph.adjMatrix_apply, hE]
    refine ⟨?_, fun i r => ?_, fun i j hij => absurd hij (hE i j)⟩
    · simp only [hΦ]
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => hqn₁ i
    · rw [nodeMarginal_eq_sum]
      simp only [hΦ, mul_comm (ite _ _ _)]
      rw [sum_prod_mul_apply qn i (fun k _ => hqn₁ k) (fun a => if a = r then 1 else 0)]
      simp
  -- a leaf `v` with its neighbour `u`, and the forest `H'` without the edge `{v, u}`
  obtain ⟨a, b, hab⟩ := hE
  obtain ⟨v, u, hvu, hleaf⟩ := exists_leaf hacyc hab
  classical
  let H' := H.deleteEdges {s(v, u)}
  have hdel : ∀ i j, H'.Adj i j ↔ H.Adj i j ∧ ¬ s(i, j) = s(v, u) := by
    intro i j
    simp [H']
  have hH' : BetheHyp qn qp H' := fun i j hij h => hH i j hij ((hdel i j).1 h).1
  have hlt : #{p : Fin N × Fin N | H'.Adj p.1 p.2} < n := by
    rw [← hn]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨(v, u), ?_, ?_⟩)
    · intro p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => ((hdel _ _).1 h).1
    · simpa using hvu
    · simp [hdel]
  obtain ⟨hsum', hnode', hpair'⟩ :=
    ih _ hlt H' (hacyc.anti (SimpleGraph.deleteEdges_le _)) hH' rfl
  choose C hC using betheForm_leaf qn qp hH' hvu hleaf hdel
  have h1 : ∀ x a, betheForm (H.adjMatrix ℕ) qp qn (Function.update x v a) =
      bethePair qp v u a (x u) * C x := fun x a => (hC x a).1
  have h2 : ∀ x a, betheForm (H'.adjMatrix ℕ) qp qn (Function.update x v a) =
      qn v a * qn u (x u) * C x := fun x a => (hC x a).2
  have huv : u ≠ v := hvu.ne.symm
  obtain ⟨hp0, hpl, hpr⟩ := bethePair_spec qn qp hH hvu
  have hB : (B : ℝ) ≠ 0 := by
    have h := hqn₁ v
    intro h0
    rw [Nat.cast_eq_zero] at h0
    subst h0
    simp at h
  -- the averages of the functions that do not depend on the label of `v` are those of `H'`
  have htest : ∀ g : (Fin N → Fin B) → ℝ, (∀ x a, g (Function.update x v a) = g x) →
      ∑ y, g y * betheForm (H.adjMatrix ℕ) qp qn y =
        ∑ y, g y * betheForm (H'.adjMatrix ℕ) qp qn y := by
    intro g hg
    refine mul_left_cancel₀ hB ?_
    rw [← sum_sum_update v, ← sum_sum_update v]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hg, h1, h2]
    calc ∑ a, g x * (bethePair qp v u a (x u) * C x)
        = g x * C x * ∑ a, bethePair qp v u a (x u) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = g x * C x * qn u (x u) * ∑ a, qn v a := by rw [hpr, hqn₁ v, mul_one]
      _ = ∑ a, g x * (qn v a * qn u (x u) * C x) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
  have hsum : ∑ x, betheForm (H.adjMatrix ℕ) qp qn x = 1 := by
    have h := htest (fun _ => 1) (fun _ _ => rfl)
    simp only [one_mul] at h
    rw [h, hsum']
  have hnode_ne : ∀ i, i ≠ v → ∀ r,
      nodeMarginal (betheForm (H.adjMatrix ℕ) qp qn) i r = qn i r := by
    intro i hi r
    rw [nodeMarginal_eq_sum, htest _ fun x a => by rw [Function.update_of_ne hi],
      ← nodeMarginal_eq_sum, hnode']
  have hpair_ne : ∀ i j, H.Adj i j → ¬ s(i, j) = s(v, u) → ∀ r s,
      pairMarginal (betheForm (H.adjMatrix ℕ) qp qn) i j r s = bethePair qp i j r s := by
    intro i j hij he r s
    have hi : i ≠ v := fun h => he (by rw [h] at hij ⊢; rw [hleaf j hij])
    have hj : j ≠ v := fun h => he (by
      rw [h] at hij ⊢
      rw [hleaf i hij.symm, Sym2.eq_swap])
    rw [pairMarginal_eq_sum,
      htest _ fun x a => by rw [Function.update_of_ne hi, Function.update_of_ne hj],
      ← pairMarginal_eq_sum, hpair' i j ((hdel i j).2 ⟨hij, he⟩)]
  -- the edge `{v, u}`
  have hpair_vu : ∀ r s,
      pairMarginal (betheForm (H.adjMatrix ℕ) qp qn) v u r s = bethePair qp v u r s := by
    intro r s
    set T := ∑ x, (if x u = s then 1 else 0) * C x with hT
    have hPM : (B : ℝ) * pairMarginal (betheForm (H.adjMatrix ℕ) qp qn) v u r s =
        bethePair qp v u r s * T := by
      rw [pairMarginal_eq_sum, ← sum_sum_update v, hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Function.update_self, Function.update_of_ne huv, h1]
      by_cases hx : x u = s
      · simp [hx]
      · simp [hx]
    have hNM : (B : ℝ) * nodeMarginal (betheForm (H'.adjMatrix ℕ) qp qn) u s = qn u s * T := by
      rw [nodeMarginal_eq_sum, ← sum_sum_update v, hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Function.update_of_ne huv, h2]
      by_cases hx : x u = s
      · simp only [hx, ite_true, one_mul]
        rw [← Finset.sum_mul, ← Finset.sum_mul, hqn₁ v, one_mul]
      · simp [hx]
    rw [hnode' u s] at hNM
    by_cases hq : qn u s = 0
    · have hz : bethePair qp v u r s = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hp0 a s).1 ((hpr s).trans hq) r
          (Finset.mem_univ r)
      rw [hz, zero_mul] at hPM
      rw [hz]
      exact (mul_eq_zero.1 hPM).resolve_left hB
    · have hTB : T = B := by
        rw [mul_comm] at hNM
        exact (mul_left_cancel₀ hq hNM).symm
      rw [hTB] at hPM
      exact mul_left_cancel₀ hB (hPM.trans (mul_comm _ _))
  have hnode_v : ∀ r, nodeMarginal (betheForm (H.adjMatrix ℕ) qp qn) v r = qn v r := by
    intro r
    rw [← sum_pairMarginal _ v u r]
    simp only [hpair_vu]
    exact hpl r
  refine ⟨hsum, fun i r => ?_, fun i j hij r s => ?_⟩
  · by_cases hi : i = v
    · rw [hi]
      exact hnode_v r
    · exact hnode_ne i hi r
  · by_cases he : s(i, j) = s(v, u)
    · rcases Sym2.eq_iff.1 he with ⟨hiv, hju⟩ | ⟨hiu, hjv⟩
      · rw [hiv, hju]
        exact hpair_vu r s
      · rw [hiu, hjv, pairMarginal_swap, hpair_vu]
        exact bethePair_swap qp huv r s
    · exact hpair_ne i j hij he r s

end Bethe


/-- **Eq. (91)** (`peixoto2017:eq91`). On a network whose graph is a forest (the adjacency matrix
of a simple graph with no cycle), the Bethe form built from node distributions `qn_i` and, for each
edge `i < j`, a distribution `qp_ij` of pairs of labels whose marginals are `qn_i` and `qn_j`
(consistent marginals) is a probability distribution of the labelings of the nodes, whose node
marginals (Eq. (92)) are the `qn_i` and whose pair marginals (Eq. (93)) on the edges are the
`qp_ij`. This is the paper's identity, the Bethe form built from the marginals of the first level
being its distribution, at the networks where it holds: the statement is restricted to forests, and
the identity fails, for some posteriors, on a cycle, a double edge and a self-loop
(`equation91_not_forest`). On trees it is the standard identity of Mézard and Montanari (2009),
whom the paper cites for the approximation.

Proof: the paper states it; the standard argument, by induction on the number of edges. A forest
with an edge has a leaf `v` (the first node of a longest path), with one neighbour `u`. At the
labelings that differ only at `v`, the Bethe form is `q_vu(b_v, b_u)` times a factor free of `b_v`,
and the Bethe form of the forest without the edge `{v, u}` is `q_v(b_v) q_u(b_u)` times the same
factor; summed over `b_v`, both give `q_u(b_u)` times it, by the consistency of the marginals. The
two forms then give the same average to every function free of `b_v`: the normalization and the
marginals off `v` pass from the smaller forest to the larger. The pair marginal of `{v, u}` follows
from the node marginal of `u`, and the node marginal of `v` from that pair marginal. A label of node
marginal zero makes the form vanish (through its node factor when the node has no edge, through
the factor of an edge at the node otherwise), which covers the zero marginals. -/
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
  obtain ⟨hsum, hnode, hpair⟩ := bethe_marginals qn qp hqn₁ _ G hG
    (fun i j hij h => ⟨hqp i j hij h, hleft i j hij h, hright i j hij h⟩) rfl
  refine ⟨fun x => ?_, hsum, hnode, fun i j hij h r s => ?_⟩
  · refine mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj => ?_)
      (Finset.prod_nonneg fun i _ => zpow_nonneg (hqn i _) _)
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs with h
    · rw [pow_one]
      exact hqp i j (Finset.mem_Ioi.1 hj) h _ _
    · rw [pow_zero]
      exact zero_le_one
  · rw [hpair i j h r s, bethePair, ite_eq_left hij]

/-- **Eq. (95)** (`peixoto2017:eq95`). On a network whose graph is a forest, the entropy of the
Bethe form built from consistent node and pair marginals is `H_1`. This is the paper's identity,
`H_1` being the entropy of the first level, at the networks where it holds: the statement is
restricted to forests, and the identity fails, for some posteriors, on a cycle, a double edge and a
self-loop (`equation91_not_forest`). On trees it is the standard identity of Mézard and Montanari
(2009).

Proof: the paper states it; the standard argument. Where the Bethe form is positive, its logarithm
is the sum of the terms `A_ij ln q_ij(b_i, b_j)` and `(1 - k_i) ln q_i(b_i)`. The entropy is minus
the average of this sum, and the average of each term is computed from the pair or node marginal
of the form, which are the `q_ij` and the `q_i` (`equation91`). -/
theorem equation95 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.IsAcyclic)
    (qn : Fin N → Fin B → ℝ) (hqn : ∀ i r, 0 ≤ qn i r) (hqn₁ : ∀ i, ∑ r, qn i r = 1)
    (qp : Fin N → Fin N → Fin B → Fin B → ℝ)
    (hqp : ∀ i j, i < j → G.Adj i j → ∀ r s, 0 ≤ qp i j r s)
    (hleft : ∀ i j, i < j → G.Adj i j → ∀ r, ∑ s, qp i j r s = qn i r)
    (hright : ∀ i j, i < j → G.Adj i j → ∀ s, ∑ r, qp i j r s = qn j s) :
    ∑ x, Real.negMulLog (betheForm (G.adjMatrix ℕ) qp qn x) =
      betheEntropy (G.adjMatrix ℕ) qp qn := by
  obtain ⟨-, -, hnode, hpair⟩ := equation91 G hG qn hqn hqn₁ qp hqp hleft hright
  set Φ := betheForm (G.adjMatrix ℕ) qp qn with hΦ
  -- `-Φ ln Φ = -Φ L`, with `L` the sum of the logarithms of the factors of Eq. (91)
  have hlog : ∀ x, Real.negMulLog (Φ x) = -(Φ x) *
      (∑ i, ∑ j ∈ Ioi i, ((G.adjMatrix ℕ) i j : ℝ) * Real.log (qp i j (x i) (x j)) +
        ∑ i, (1 - (degree (G.adjMatrix ℕ) i : ℝ)) * Real.log (qn i (x i))) := by
    intro x
    by_cases h0 : Φ x = 0
    · rw [h0]
      simp
    · rw [Real.negMulLog]
      congr 1
      simp only [hΦ, betheForm] at h0 ⊢
      obtain ⟨hPP, hNP⟩ := mul_ne_zero_iff.1 h0
      rw [Real.log_mul hPP hNP,
        Real.log_prod fun i _ => (Finset.prod_ne_zero_iff.1 hPP) i (Finset.mem_univ _),
        Real.log_prod fun i _ => (Finset.prod_ne_zero_iff.1 hNP) i (Finset.mem_univ _)]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_prod fun j hj =>
          (Finset.prod_ne_zero_iff.1 ((Finset.prod_ne_zero_iff.1 hPP) i (Finset.mem_univ _))) j hj]
        exact Finset.sum_congr rfl fun j _ => Real.log_pow _ _
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_zpow]
        push_cast
        ring
  -- the average of `L` is computed from the node and pair marginals
  have hexp : ∑ x, Φ x *
      (∑ i, ∑ j ∈ Ioi i, ((G.adjMatrix ℕ) i j : ℝ) * Real.log (qp i j (x i) (x j)) +
        ∑ i, (1 - (degree (G.adjMatrix ℕ) i : ℝ)) * Real.log (qn i (x i))) =
      ∑ i, ∑ j ∈ Ioi i, ((G.adjMatrix ℕ) i j : ℝ) * ∑ x, Φ x * Real.log (qp i j (x i) (x j)) +
        ∑ i, (1 - (degree (G.adjMatrix ℕ) i : ℝ)) * ∑ x, Φ x * Real.log (qn i (x i)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  have hpairlog : ∀ i, ∀ j ∈ Ioi i,
      ((G.adjMatrix ℕ) i j : ℝ) * ∑ x, Φ x * Real.log (qp i j (x i) (x j)) =
        -(((G.adjMatrix ℕ) i j : ℝ) * ∑ r, ∑ s, Real.negMulLog (qp i j r s)) := by
    intro i j hj
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs with h
    · rw [sum_mul_apply₂ Φ i j (fun r s => Real.log (qp i j r s))]
      simp only [hpair i j (Finset.mem_Ioi.1 hj) h, Real.negMulLog, Nat.cast_one, one_mul, neg_mul,
        Finset.sum_neg_distrib, neg_neg]
    · simp
  have hnodelog : ∀ i, ∑ x, Φ x * Real.log (qn i (x i)) = -∑ r, Real.negMulLog (qn i r) := by
    intro i
    rw [sum_mul_apply Φ i (fun r => Real.log (qn i r))]
    simp only [hnode, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_congr rfl fun x _ => hlog x]
  simp only [neg_mul, Finset.sum_neg_distrib, hexp]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hpairlog i)]
  simp only [hnodelog, betheEntropy, Finset.sum_neg_distrib, mul_neg, neg_add, neg_neg]

/-! ### The examples off forests -/

/-- The distribution that gives probability `c` to each of the two constant labelings with two
labels splits into its two point masses. -/
private theorem twoConst_split {n : ℕ} (i₀ : Fin n) (c : ℝ) (x : Fin n → Fin 2) :
    (if x = (fun _ => 0) ∨ x = (fun _ => 1) then c else 0) =
      (if x = (fun _ => 0) then c else 0) + if x = (fun _ => 1) then c else 0 := by
  have hne : (fun _ : Fin n => (0 : Fin 2)) ≠ fun _ => 1 := fun h =>
    absurd (congrFun h i₀) (by decide)
  by_cases h0 : x = fun _ => 0
  · have h1 : x ≠ fun _ => 1 := by rw [h0]; exact hne
    rw [ite_eq_left (Or.inl h0), ite_eq_left h0, ite_eq_right h1, add_zero]
  · by_cases h1 : x = fun _ => 1
    · rw [ite_eq_left (Or.inr h1), ite_eq_right h0, ite_eq_left h1, zero_add]
    · rw [ite_eq_right (not_or.2 ⟨h0, h1⟩), ite_eq_right h0, ite_eq_right h1, add_zero]

private theorem negMulLog_half : Real.negMulLog (1 / 2) = Real.log 2 / 2 := by
  rw [Real.negMulLog, one_div, Real.log_inv]
  ring

/-- The entropy of the distribution that gives probability `1/2` to each of the two constant
labelings is `ln 2`. -/
private theorem twoConst_entropy {n : ℕ} (i₀ : Fin n) :
    ∑ x : Fin n → Fin 2,
      Real.negMulLog (if x = (fun _ => 0) ∨ x = (fun _ => 1) then (1 / 2 : ℝ) else 0) =
        Real.log 2 := by
  have h : ∀ x : Fin n → Fin 2,
      Real.negMulLog (if x = (fun _ => 0) ∨ x = (fun _ => 1) then (1 / 2 : ℝ) else 0) =
        if x = (fun _ => 0) ∨ x = (fun _ => 1) then Real.negMulLog (1 / 2) else 0 := fun x => by
    split_ifs <;> simp
  simp only [h]
  simp only [twoConst_split i₀, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, negMulLog_half]
  ring

/-- The node marginals of the distribution of the two constant labelings are `1/2`. -/
private theorem twoConst_nodeMarginal {n : ℕ} (i₀ : Fin n) :
    nodeMarginal (fun x : Fin n → Fin 2 =>
      if x = (fun _ => 0) ∨ x = (fun _ => 1) then (1 / 2 : ℝ) else 0) = fun _ _ => 1 / 2 := by
  funext i r
  rw [nodeMarginal_eq_sum]
  simp only [twoConst_split i₀, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  fin_cases r <;> norm_num

/-- The pair marginals of the distribution of the two constant labelings: the two labels are
equal, each with probability `1/2`. -/
private theorem twoConst_pairMarginal {n : ℕ} (i₀ : Fin n) :
    pairMarginal (fun x : Fin n → Fin 2 =>
      if x = (fun _ => 0) ∨ x = (fun _ => 1) then (1 / 2 : ℝ) else 0) =
        fun _ _ r s => if r = s then 1 / 2 else 0 := by
  funext i j r s
  rw [pairMarginal_eq_sum]
  simp only [twoConst_split i₀, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  fin_cases r <;> fin_cases s <;> norm_num

/-- A sum over the labelings of `n + 1` nodes, by the label of the first node. -/
private theorem sum_pi_fin_succ {α : Type*} [Fintype α] {n : ℕ} (f : (Fin (n + 1) → α) → ℝ) :
    ∑ x, f x = ∑ a, ∑ y : Fin n → α, f (Matrix.vecCons a y) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over the labelings of no node (`Fintype.sum_unique`). -/
private theorem sum_pi_fin_zero {α : Type*} [Fintype α] (f : (Fin 0 → α) → ℝ) :
    ∑ x, f x = f ![] :=
  Fintype.sum_unique f

/-- **Eqs. (91) and (95)** (`peixoto2017:eq91`, `peixoto2017:eq95`), off forests. For the
distribution `q` that gives probability `1/2` to each of the two constant labelings with two
labels, the Bethe form built from the marginals of `q` is not a probability distribution, and `H_1`
(Eq. (95)) is not the entropy `ln 2` of `q`, on three networks: the triangle (a cycle of a simple
graph), two nodes joined by a double edge (`A_01 = 2`), and one node with a self-loop
(`A_00 = 2`).

Proof: computation. The node marginals of `q` are `1/2`, and its pair marginals are `1/2` on the
two pairs of equal labels and `0` on the others. -/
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
  intro q₃ A₃ q₂ A₂ q₁ A₁
  -- every labeling of one node is constant: `q₁` is the distribution of the two constant labelings
  have hq₁ : q₁ = fun x => if x = (fun _ => 0) ∨ x = (fun _ => 1) then (1 / 2 : ℝ) else 0 := by
    funext x
    have hx : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (x 0) with h | h
    · rw [h] at hx
      simp [q₁, hx]
    · rw [h] at hx
      simp [q₁, hx]
  have hn₃ : nodeMarginal q₃ = fun _ _ => 1 / 2 := twoConst_nodeMarginal 0
  have hp₃ : pairMarginal q₃ = fun _ _ r s => if r = s then 1 / 2 else 0 :=
    twoConst_pairMarginal 0
  have hn₂ : nodeMarginal q₂ = fun _ _ => 1 / 2 := twoConst_nodeMarginal 0
  have hp₂ : pairMarginal q₂ = fun _ _ r s => if r = s then 1 / 2 else 0 :=
    twoConst_pairMarginal 0
  have hn₁ : nodeMarginal q₁ = fun _ _ => 1 / 2 := by rw [hq₁]; exact twoConst_nodeMarginal 0
  have hp₁ : pairMarginal q₁ = fun _ _ r s => if r = s then 1 / 2 else 0 := by
    rw [hq₁]; exact twoConst_pairMarginal 0
  refine ⟨⟨twoConst_entropy 0, ?_, ?_⟩, ⟨twoConst_entropy 0, ?_, ?_⟩,
    ⟨by rw [hq₁]; exact twoConst_entropy 0, ?_, ?_⟩⟩
  · rw [hn₃, hp₃]
    simp only [sum_pi_fin_succ, sum_pi_fin_zero, Fin.sum_univ_two, betheForm, A₃, degree,
      ← Finset.filter_lt_eq_Ioi, Finset.prod_filter, Fin.prod_univ_three, Fin.sum_univ_three]
    norm_num
  · rw [hn₃, hp₃]
    simp only [betheEntropy, A₃, degree, ← Finset.filter_lt_eq_Ioi, Finset.sum_filter,
      Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
    ring
  · rw [hn₂, hp₂]
    simp only [sum_pi_fin_succ, sum_pi_fin_zero, Fin.sum_univ_two, betheForm, A₂, degree,
      ← Finset.filter_lt_eq_Ioi, Finset.prod_filter, Fin.prod_univ_two]
    norm_num
  · rw [hn₂, hp₂]
    simp only [betheEntropy, A₂, degree, ← Finset.filter_lt_eq_Ioi, Finset.sum_filter,
      Fin.sum_univ_two]
    norm_num
    ring
  · rw [hn₁, hp₁]
    simp only [sum_pi_fin_succ, sum_pi_fin_zero, Fin.sum_univ_two, betheForm, A₁, degree,
      ← Finset.filter_lt_eq_Ioi, Finset.prod_filter, Fin.prod_univ_one, Fin.sum_univ_one]
    norm_num
  · rw [hn₁, hp₁]
    simp only [betheEntropy, A₁, degree, ← Finset.filter_lt_eq_Ioi, Finset.sum_filter,
      Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num [negMulLog_half]

/-! ## The approximation of the evidence -/

/-- **Eq. (94)** (`peixoto2017:eq:free-energy-approx`). For a nonnegative joint `P` of the
hierarchical partitions of one shape with a positive sum `Z` (the evidence), whose posterior
`q = P / Z` has the form that Sec. VII assumes, the Bethe form (Eq. (91)) of the node and pair
marginals of its first level (Eqs. (92)-(93)) on a forest `G`, times the product of its node
marginals at the upper levels (Eq. (90)), the log-evidence is the average log-joint plus the
entropies of the levels (Eqs. (95)-(96)), exactly:
`ln Z = ∑ q ln P + H_1 + ∑_{l>1} H_l`. The paper writes `≈`, the form being an assumption; the
identity is Eq. (84) (`equation84`) with the entropy of the posterior computed from the form. The
evidence `Z` is that of one shape: for the joint of the hierarchical model it is the sum of the
joint over the hierarchical partitions with the numbers of groups `B 0, …, B L`, at most the
evidence `P(A)` (`equation94_nestedJoint`). The paper's `ln P(A)` sums over all the shapes, on which
no product form is defined. The forest `G` is any forest on the nodes; the paper's form is that of
the network, `A = G.adjMatrix ℕ`.

Proof: the paper's. Eq. (84) (`equation84`) writes `ln Z` as the average log-joint plus the entropy
of `q`. The first level of `q` is a distribution, so its node and pair marginals are consistent;
the Bethe form built from them is a distribution (`equation91`) with entropy `H_1` (`equation95`),
and the entropy of the assumed form is `H_1 + ∑_l H_l` (`equation90`, with Eq. (96)). -/
theorem equation94 {L : ℕ} {B : ℕ → ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (P : NestedConfig N L B → ℝ) (hP : ∀ z, 0 ≤ P z) (hZ : 0 < ∑ z, P z) :
    let q : NestedConfig N L B → ℝ := fun z => P z / ∑ w, P w
    (∀ z, q z = betheForm (G.adjMatrix ℕ) (pairMarginal (firstLevel q))
        (nodeMarginal (firstLevel q)) z.1 * ∏ l, ∏ i, upperMarginal q l i (z.2 l i)) →
      Real.log (∑ z, P z) = ∑ z, q z * Real.log (P z) +
        betheEntropy (G.adjMatrix ℕ) (pairMarginal (firstLevel q)) (nodeMarginal (firstLevel q)) +
        ∑ l, levelEntropy (upperMarginal q l) := by
  intro q hform
  -- the posterior is a distribution, and so is its first level `Q`
  have hq0 : ∀ z, 0 ≤ q z := fun z => div_nonneg (hP z) hZ.le
  have hq1 : ∑ z, q z = 1 := by
    simp only [q, ← Finset.sum_div, div_self hZ.ne']
  set Q := firstLevel q with hQ
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => Finset.sum_nonneg fun y _ => hq0 _
  have hQ1 : ∑ x, Q x = 1 := by
    rw [← hq1, Fintype.sum_prod_type]
    rfl
  -- the node and pair marginals of `Q` are consistent (Eqs. (92)-(93))
  have hqn0 : ∀ i r, 0 ≤ nodeMarginal Q i r := fun i r => Finset.sum_nonneg fun x _ => hQ0 x
  have hqn1 : ∀ i, ∑ r, nodeMarginal Q i r = 1 := fun i => by
    rw [← hQ1]
    exact Finset.sum_fiberwise _ (fun x => x i) Q
  have hqp0 : ∀ i j, i < j → G.Adj i j → ∀ r s, 0 ≤ pairMarginal Q i j r s :=
    fun i j _ _ r s => Finset.sum_nonneg fun x _ => hQ0 x
  have hleft : ∀ i j, i < j → G.Adj i j → ∀ r, ∑ s, pairMarginal Q i j r s = nodeMarginal Q i r :=
    fun i j _ _ r => sum_pairMarginal Q i j r
  have hright : ∀ i j, i < j → G.Adj i j → ∀ s, ∑ r, pairMarginal Q i j r s = nodeMarginal Q j s :=
    fun i j _ _ s => by simp only [← pairMarginal_swap Q i j, sum_pairMarginal]
  -- the Bethe form of these marginals is a distribution (Eq. (91)) with entropy `H_1` (Eq. (95))
  obtain ⟨hB0, hB1, -, -⟩ := equation91 G hG (nodeMarginal Q) hqn0 hqn1 (pairMarginal Q) hqp0 hleft
    hright
  have h95 := equation95 G hG (nodeMarginal Q) hqn0 hqn1 (pairMarginal Q) hqp0 hleft hright
  -- the node marginals of the upper levels are distributions
  have hqu0 : ∀ l i r, 0 ≤ upperMarginal q l i r := fun l i r => Finset.sum_nonneg fun z _ => hq0 z
  have hqu1 : ∀ l i, ∑ r, upperMarginal q l i r = 1 := fun l i => by
    rw [← hq1]
    exact Finset.sum_fiberwise _ (fun z => z.2 l i) q
  -- the entropy of the assumed form (Eqs. (90) and (96))
  obtain ⟨-, -, -, -, h90⟩ :=
    equation90 (betheForm (G.adjMatrix ℕ) (pairMarginal Q) (nodeMarginal Q))
      hB0 hB1 (upperMarginal q) hqu0 hqu1
  have hH : -∑ z, q z * Real.log (q z) = betheEntropy (G.adjMatrix ℕ) (pairMarginal Q)
      (nodeMarginal Q) + ∑ l, levelEntropy (upperMarginal q l) := by
    rw [← h95, ← h90, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    beta_reduce
    rw [← hform z, Real.negMulLog, neg_mul]
  -- Eq. (84)
  have h84 := equation84 P hP hZ
  change Real.log (∑ z, P z) = ∑ z, q z * Real.log (P z) - ∑ z, q z * Real.log (q z) at h84
  rw [h84, sub_eq_add_neg, hH, add_assoc]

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

/-- `upperHierarchy` is injective where it is defined. -/
private theorem upperHierarchy_injective : ∀ (L : ℕ) (B : ℕ → ℕ)
    (y y' : (l : Fin L) → Fin (B l) → Fin (B ((l : ℕ) + 1))) (h : Hierarchy (B 0)),
    upperHierarchy L B y = some h → upperHierarchy L B y' = some h → y = y'
  | 0, _, _, _, _, _, _ => funext fun l => l.elim0
  | L + 1, B, y, y', h, hy, hy' => by
    by_cases h2 : 2 ≤ B 0
    · rw [upperHierarchy, dite_eq_left h2] at hy hy'
      obtain ⟨h₁, hy₁, rfl⟩ := Option.map_eq_some_iff.1 hy
      obtain ⟨h₂, hy₂, he⟩ := Option.map_eq_some_iff.1 hy'
      injection he with _ _ hb hh
      subst hh
      have ih := upperHierarchy_injective L (fun l => B (l + 1)) (fun l => y l.succ)
        (fun l => y' l.succ) h₂ hy₁ hy₂
      funext l
      refine Fin.cases ?_ (fun l' => congrFun ih l') l
      exact hb.symm
    · rw [upperHierarchy, dite_eq_right h2] at hy
      exact absurd hy (by simp)

/-- **Eq. (94)** (`peixoto2017:eq:free-energy-approx`), for the joint of the hierarchical model.
The sum of the joint over the hierarchical partitions with the numbers of groups `B 0, …, B L`
(`shapeJoint`) is at most the evidence `P(A)` (`modelEvidence`, the sum over all the nested
states); when it is positive, and the posterior on these partitions has the form that Sec. VII
assumes, with the Bethe form on a forest `G` at the first level, its logarithm is the average
log-joint plus the entropies `H_1` and `H_l` of the levels (`equation94`). `G` is any forest on the
nodes; the paper's form is that of the network, `G` with `A = G.adjMatrix ℕ`.

Proof: the configurations whose upper levels form a hierarchy of the library map injectively to the
nested states `⟨B 0, b, h⟩` (`upperHierarchy` is injective where it is defined), and the joint is
summable over the nested states, since summed over the networks too it is `1` (Eq. (44),
`equation44_hasSum`); the other configurations have joint `0`. The identity is `equation94`. -/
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
  intro P q
  -- the joint of the hierarchical model is nonnegative
  have hJ0 : ∀ {n : ℕ} (b : Fin N → Fin n) (h : Hierarchy n), 0 ≤ nestedJoint kind E A b h :=
    fun b h => mul_nonneg (mul_nonneg (mul_nonneg (likelihood_nonneg _ _ _ _)
      (degreePrior_nonneg _ _ _ _)) (partitionPrior_nonneg _)) (hierarchyPrior_nonneg _ _ _)
  have hP : ∀ z, 0 ≤ P z := fun z => by
    simp only [P, shapeJoint]
    split
    · exact hJ0 _ _
    · exact le_rfl
  refine ⟨?_, equation94 G hG P hP hZ⟩
  -- the joint is summable over the nested states: summed over the networks too, it is `1`
  -- (Eq. (44)); with no node, it is zero (the prior of the partition is)
  have hsum : Summable fun x : (n : ℕ) × (Fin N → Fin n) × Hierarchy n =>
      nestedJoint kind E A x.2.1 x.2.2 := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have h0 : ∀ x : (n : ℕ) × (Fin 0 → Fin n) × Hierarchy n,
          nestedJoint kind E A x.2.1 x.2.2 = 0 := fun x => by
        simp [nestedJoint, partitionPrior]
      simp only [h0]
      exact summable_zero
    · let ι : (n : ℕ) × (Fin N → Fin n) × Hierarchy n →
          (n : ℕ) × (Fin N → Fin n) × Hierarchy n × (Fin N → Fin N → ℕ) :=
        fun x => ⟨x.1, x.2.1, x.2.2, A⟩
      have hι : Function.Injective ι := by
        rintro ⟨n₁, b₁, h₁⟩ ⟨n₂, b₂, h₂⟩ he
        simp only [ι, Sigma.mk.inj_iff] at he
        obtain ⟨rfl, he⟩ := he
        simp only [heq_eq_eq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, -⟩ := he
        rfl
      have h := (equation44_hasSum hN kind E).summable.comp_injective hι
      exact h.congr fun x => rfl
  -- the hierarchical partitions of the shape inject into the nested states
  let S := {z : NestedConfig N L B // (upperHierarchy L B z.2).isSome}
  let φ : S → (n : ℕ) × (Fin N → Fin n) × Hierarchy n :=
    fun z => ⟨B 0, z.1.1, (upperHierarchy L B z.1.2).get z.2⟩
  have hφ : Function.Injective φ := by
    rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ he
    simp only [φ, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at he
    obtain ⟨rfl, hg⟩ := he
    have hy := upperHierarchy_injective L B y₁ y₂ _ (Option.eq_some_of_isSome h₁)
      (by rw [Option.eq_some_of_isSome h₂, hg])
    subst hy
    rfl
  have hterm : ∀ z : S, P z.1 = nestedJoint kind E A (φ z).2.1 (φ z).2.2 := by
    rintro ⟨z, hz⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hz
    simp only [P, shapeJoint, φ, hg, Option.get_some]
  have hnone : ∀ z : {z : NestedConfig N L B // ¬ (upperHierarchy L B z.2).isSome}, P z.1 = 0 := by
    rintro ⟨z, hz⟩
    simp only [Option.not_isSome_iff_eq_none] at hz
    simp only [P, shapeJoint, hz]
  calc ∑ z, P z = ∑ z : S, P z.1 := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun z : NestedConfig N L B =>
          (upperHierarchy L B z.2).isSome) P]
        simp only [hnone, Finset.sum_const_zero, add_zero]
        rfl
    _ = ∑' z : S, nestedJoint kind E A (φ z).2.1 (φ z).2.2 := by
        rw [tsum_fintype]
        exact Finset.sum_congr rfl fun z _ => hterm z
    _ ≤ modelEvidence kind E A :=
        Summable.tsum_le_tsum_of_inj φ hφ (fun x _ => hJ0 _ _) (fun _ => le_rfl)
          (Summable.of_finite) hsum

end Peixoto2017
