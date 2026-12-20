module

public import Peixoto2017.Defs
import Peixoto2017.Model
import Peixoto2017.Bridges

/-! # graph-tool's description lengths

graph-tool (version 2.98) is the reference implementation of Peixoto 2017 (Sec. VI). This module
restates, term by term, the description lengths that its `BlockState.entropy()` and
`NestedBlockState.entropy()` compute with their default arguments for an undirected multigraph
(`dense=False`, `multigraph=True`, `exact=True`, `partition_dl=True`, `degree_dl=True`,
`edges_dl=True` at the flat level and at the top of the hierarchy), and states that each is minus
the natural logarithm of the joint probability of the paper (`flatJoint`, Eq. (4);
`nestedJoint`, Eq. (44)).

The source files of graph-tool that each definition follows:

* `eterm_exact`, `vterm_exact`: `src/graph/inference/blockmodel/graph_blockmodel_entropy.hh`;
  graph-tool counts the edges inside a group once, so its `m_rr` is `e_rr / 2`.
* `degEntropy`, `parallelEntropy`, `sparseEntropy`: `graph_blockmodel.hh`
  (`get_deg_entropy`, `get_parallel_entropy`, `sparse_entropy`).
* `denseEntropy` (`eterm_dense` with `multigraph=True`), `edgesDL` (`get_edges_dl`):
  `graph_blockmodel_entropy.hh`.
* `partitionDL` (`get_partition_dl`), `degreeDLUniform` (`get_deg_dl_uniform`),
  `degreeDLDistributed` (`get_deg_dl_dist`): `graph_blockmodel_partition.hh`.
* The levels of `NestedBlockState` (`level_entropy` in `nested_blockmodel.py`): the bottom level
  with `edges_dl=False`, the upper levels with `dense=True`, `multigraph=True`, `deg_corr=False`,
  and `edges_dl=True` only at the top.

graph-tool computes `ln q(m, n)` exactly, from the recurrence of Eq. (30), on its table, which
covers every `m ≤ min(10⁴, max(2 max(E, N), 100))`, and by the asymptotic formulas of
Eqs. (31)-(35) above it; the statements below are about the exact values, so they describe
graph-tool's output whenever every `e_r` is at most that bound. graph-tool's nested states may also
carry extra levels with one group above the top; each adds zero. -/

@[expose] public section

namespace Peixoto2017

/-- Whether the kind of prior is degree-corrected (graph-tool's `deg_corr`). -/
def DegreePriorKind.degCorr : DegreePriorKind → Bool
  | .ndc => false
  | _ => true

namespace GraphTool

open Finset Real
open scoped Nat

variable {N B : ℕ}

/-- `lbinom_fast(n, k) = ln C(n, k)`. -/
noncomputable def lbinom (n k : ℕ) : ℝ :=
  Real.log (n.choose k)

/-- `eterm_exact(r, s, m_rs)`: `-ln m_rs!` for `r ≠ s`, `-ln m_rr! - m_rr ln 2` for `r = s`, where
`m_rs` is graph-tool's count of edges between the groups (`e_rs` for `r ≠ s`, `e_rr / 2` for
`r = s`). -/
noncomputable def etermExact (diag : Bool) (m : ℕ) : ℝ :=
  -Real.log (m ! : ℝ) - if diag then m * Real.log 2 else 0

/-- `vterm_exact(e_r, n_r)`: `ln e_r!` with degree correction, `e_r ln n_r` without. -/
noncomputable def vtermExact (degCorr : Bool) (er nr : ℕ) : ℝ :=
  if degCorr then Real.log (er ! : ℝ) else er * Real.log nr

/-- `get_deg_entropy(v)` for an undirected graph: `-ln k_v!` (the in-degree of an undirected graph is
zero in graph-tool, `ln 0! = 0`). -/
noncomputable def degEntropy (k : ℕ) : ℝ :=
  -Real.log (k ! : ℝ)

/-- `get_parallel_entropy()`: for each unordered pair `i < j` with `A_ij > 1` parallel edges,
`ln A_ij!`; for each node with `m = A_ii > 1` (twice its self-loops),
`ln (m/2)! + (m/2) ln 2`. -/
noncomputable def parallelEntropy (A : Fin N → Fin N → ℕ) : ℝ :=
  (∑ i, ∑ j ∈ Ioi i, if 1 < A i j then Real.log ((A i j)! : ℝ) else 0) +
    ∑ i, if 1 < A i i then Real.log ((A i i / 2)! : ℝ) + (A i i / 2 : ℕ) * Real.log 2 else 0

/-- `sparse_entropy(multigraph=True, deg_entropy=True, exact=True)`: the sum of `eterm_exact` over
the pairs of groups `r ≤ s` joined by edges, of `vterm_exact` over the groups, of `get_deg_entropy`
over the nodes (with degree correction), and the parallel-edge term. -/
noncomputable def sparseEntropy (degCorr : Bool) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    ℝ :=
  let e := blockEdges A b
  (∑ r, ∑ s ∈ Ioi r, if e r s = 0 then 0 else etermExact false (e r s)) +
    (∑ r, if e r r = 0 then 0 else etermExact true (e r r / 2)) +
    (∑ r, vtermExact degCorr (edgeTotal e r) (blockSize b r)) +
    (if degCorr then ∑ i, degEntropy (degree A i) else 0) +
    parallelEntropy A

/-- `get_partition_dl()`: `ln C(N - 1, B - 1) + ln N! - ∑_r ln n_r! + ln N`, with `B` the number of
nonempty groups. -/
noncomputable def partitionDL (b : Fin N → Fin B) : ℝ :=
  open scoped Classical in
  lbinom (N - 1) (#{r | 0 < blockSize b r} - 1) + Real.log (N ! : ℝ) -
    (∑ r, Real.log ((blockSize b r)! : ℝ)) + Real.log N

/-- `get_deg_dl_uniform()`: `∑_r ln C(n_r + e_r - 1, e_r)`. -/
noncomputable def degreeDLUniform (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B) : ℝ :=
  ∑ r, lbinom (blockSize b r + edgeTotal e r - 1) (edgeTotal e r)

/-- `get_deg_dl_dist()` (undirected): `∑_r (ln q(e_r, n_r) + ln n_r! - ∑_d ln η_d^r!)`, with the
exact `q`. -/
noncomputable def degreeDLDistributed (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (k : Fin N → ℕ) : ℝ :=
  ∑ r, (Real.log (restrictedPartitionCount (edgeTotal e r) (blockSize b r)) +
    Real.log ((blockSize b r)! : ℝ) -
    ∑ d ∈ range (edgeTotal e r + 1), Real.log ((degreeCount k b r d)! : ℝ))

/-- graph-tool's description length of the degrees for each kind of prior: none for the model
without degree correction (`deg_corr=False`, whose degree term is in `vterm_exact`),
`degree_dl_kind="uniform"`, `degree_dl_kind="distributed"`. -/
noncomputable def degreeDL (kind : DegreePriorKind) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (k : Fin N → ℕ) : ℝ :=
  match kind with
  | .ndc => 0
  | .uniform => degreeDLUniform e b
  | .distributed => degreeDLDistributed e b k

/-- `get_edges_dl(B, E) = ln C(B(B+1)/2 + E - 1, E)`. -/
noncomputable def edgesDL (B E : ℕ) : ℝ :=
  lbinom (B * (B + 1) / 2 + E - 1) E

/-- `dense_entropy(multigraph=True)`: the sum over the pairs of groups `r ≤ s` joined by edges of
`eterm_dense`, `ln C(n_r n_s + m_rs - 1, m_rs)` with `n_r (n_r + 1)/2` in place of `n_r n_s` when
`r = s` (`m_rr = e_rr / 2`). -/
noncomputable def denseEntropy {n m : ℕ} (G : Fin n → Fin n → ℕ) (b : Fin n → Fin m) : ℝ :=
  let e := blockEdges G b
  (∑ r, ∑ s ∈ Ioi r, if e r s = 0 then 0 else
      lbinom (blockSize b r * blockSize b s + e r s - 1) (e r s)) +
    ∑ r, if e r r = 0 then 0 else
      lbinom (blockSize b r * (blockSize b r + 1) / 2 + e r r / 2 - 1) (e r r / 2)

/-- `BlockState.entropy()` with its default arguments: the sparse adjacency term, the partition,
degree and edge description lengths. -/
noncomputable def flatEntropy (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) : ℝ :=
  sparseEntropy kind.degCorr A b + partitionDL b + degreeDL kind (blockEdges A b) b (degree A) +
    edgesDL B (numEdges A)

/-- The entropy of the upper levels of `NestedBlockState`: at each level the dense term of the
multigraph of the level below given its partition, and the partition description length; at the
top, the edge description length of one group. -/
noncomputable def upperEntropy (E : ℕ) : {n : ℕ} → (Fin n → Fin n → ℕ) → Hierarchy n → ℝ
  | _, _, .top => edgesDL 1 E
  | _, e, .step _ b h => denseEntropy e b + partitionDL b + upperEntropy E (blockEdges e b) h

/-- `NestedBlockState.entropy()` with its default arguments: the bottom level without the edge
description length, and the upper levels. -/
noncomputable def nestedEntropy (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (h : Hierarchy B) : ℝ :=
  sparseEntropy kind.degCorr A b + partitionDL b + degreeDL kind (blockEdges A b) b (degree A) +
    upperEntropy (numEdges A) (blockEdges A b) h

end GraphTool

variable {N B : ℕ}

/-- Every partition of the hierarchy is onto its groups (no empty group), as in graph-tool, whose
levels have only nonempty groups. -/
def Hierarchy.AllSurjective : {n : ℕ} → Hierarchy n → Prop
  | _, .top => True
  | _, .step _ b h => Function.Surjective b ∧ h.AllSurjective

/-! ## Each term is minus the logarithm of a factor of the joint -/

open Finset
open scoped Nat

/-- The number `e_r` of half-edges of group `r` is the sum of the degrees of its nodes. -/
private theorem edgeTotal_blockEdges {n m : ℕ} (A : Fin n → Fin n → ℕ) (b : Fin n → Fin m)
    (r : Fin m) : edgeTotal (blockEdges A b) r = degreeTotal (degree A) b r := by
  simp only [edgeTotal, blockEdges, degreeTotal, degree]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_fiberwise univ b (A i)

/-- `∑_rs e_rs = ∑_ij A_ij`. -/
private theorem sum_blockEdges {n m : ℕ} (A : Fin n → Fin n → ℕ) (b : Fin n → Fin m) :
    ∑ r, ∑ s, blockEdges A b r s = ∑ i, ∑ j, A i j := by
  have h := fun r => edgeTotal_blockEdges A b r
  simp only [edgeTotal] at h
  simp only [h, degreeTotal, degree]
  exact sum_fiberwise univ b _

/-- The edge counts between the groups of a multigraph are the adjacency counts of a multigraph
on the groups. -/
private theorem isAdj_blockEdges {n m : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    (b : Fin n → Fin m) : IsAdj (blockEdges A b) := by
  refine ⟨fun r s => ?_, fun r => ?_⟩
  · rw [blockEdges_eq_ofAdj hA, blockEdges_eq_ofAdj hA]
    exact NetworkScience.Multigraph.blockEdges_comm _ _ _ _
  · rw [blockEdges_eq_ofAdj hA]
    exact NetworkScience.Multigraph.even_blockEdges_self _ _ _

/-- The handshake lemma: `∑_ij A_ij = 2E`. -/
private theorem sum_eq_two_mul_numEdges {n : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) :
    ∑ i, ∑ j, A i j = 2 * numEdges A := by
  have h : ∑ i, ∑ j, A i j = 2 * (NetworkScience.Multigraph.ofAdj A).numEdges := by
    rw [← NetworkScience.Multigraph.sum_adj_prod, adj_ofAdj hA, Fintype.sum_prod_type]
  rw [numEdges, h]
  omega

private theorem multichoose_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < Nat.multichoose n k := by
  rw [Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

private theorem half_succ_pos {n : ℕ} (hn : 0 < n) : 0 < n * (n + 1) / 2 :=
  Nat.div_pos (Nat.mul_le_mul hn (by omega : 2 ≤ n + 1)) two_pos

private theorem blockSize_pos {n m : ℕ} {b : Fin n → Fin m} (hb : Function.Surjective b)
    (r : Fin m) : 0 < blockSize b r := by
  obtain ⟨i, hi⟩ := hb r
  exact card_pos.2 ⟨i, by simp [hi]⟩

private theorem restrictedPartitionCount_pos (k : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < restrictedPartitionCount k n := by
  refine card_pos.2 ⟨Nat.Partition.indiscrete k, ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.Partition.indiscrete_parts hk.ne']
    simp only [Multiset.card_singleton]
    omega

/-- `ln (2m)!! = ln m! + m ln 2`. -/
private theorem log_doubleFactorial {x : ℕ} (hx : Even x) :
    Real.log (x‼ : ℝ) = Real.log ((x / 2)! : ℝ) + (x / 2 : ℕ) * Real.log 2 := by
  obtain ⟨m, rfl⟩ := hx
  rw [← two_mul, Nat.doubleFactorial_two_mul, Nat.mul_div_cancel_left m two_pos]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  ring

/-- `ln Ξ(A) = ∑_i ln k_i! - ∑_{i<j} ln A_ij! - ∑_i ln A_ii!!` (Eq. (2)). -/
private theorem log_xi {n : ℕ} (A : Fin n → Fin n → ℕ) :
    Real.log (xi A) = ∑ i, Real.log ((degree A i)! : ℝ) -
      ((∑ i, ∑ j ∈ Ioi i, Real.log ((A i j)! : ℝ)) + ∑ i, Real.log ((A i i)‼ : ℝ)) := by
  have hin : ∀ i, Real.log (∏ j ∈ Ioi i, ((A i j)! : ℝ)) =
      ∑ j ∈ Ioi i, Real.log ((A i j)! : ℝ) := fun i => Real.log_prod fun j _ => by positivity
  unfold xi
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_prod fun i _ => by positivity, Real.log_prod fun i _ => by positivity,
    Real.log_prod fun i _ => by positivity]
  simp only [hin]

/-- The likelihood of Eq. (3) at the network is `Ξ(A)/Ω(e)`. -/
private theorem likelihood_eq {A : Fin N → Fin N → ℕ} (hA : IsAdj A) (b : Fin N → Fin B) :
    likelihood (degree A) (blockEdges A b) b A = xi A / omega (blockEdges A b) := by
  rw [equation3, ite_eq_left ⟨hA, rfl, rfl⟩]

private theorem xi_pos {n : ℕ} (A : Fin n → Fin n → ℕ) : 0 < xi A := by
  unfold xi
  positivity

/-- `-ln P(A | k, e, b) = ln Ω(e) - ln Ξ(A)`. -/
private theorem neg_log_likelihood {A : Fin N → Fin N → ℕ} (hA : IsAdj A) (b : Fin N → Fin B) :
    -Real.log (likelihood (degree A) (blockEdges A b) b A) =
      (∑ r, Real.log ((edgeTotal (blockEdges A b) r)! : ℝ) -
        ((∑ r, ∑ s ∈ Ioi r, Real.log ((blockEdges A b r s)! : ℝ)) +
          ∑ r, Real.log ((blockEdges A b r r)‼ : ℝ))) -
      (∑ i, Real.log ((degree A i)! : ℝ) -
        ((∑ i, ∑ j ∈ Ioi i, Real.log ((A i j)! : ℝ)) + ∑ i, Real.log ((A i i)‼ : ℝ))) := by
  rw [likelihood_eq hA, Real.log_div (xi_pos A).ne' (by rw [omega_eq_xi]; exact (xi_pos _).ne'),
    omega_eq_xi, log_xi A, log_xi (blockEdges A b)]
  simp only [degree, edgeTotal]
  ring

/-- The sparse term of graph-tool: the edge terms `ln e_rs!`, `ln e_rr!!`, the group terms, the
node terms with degree correction, and the parallel-edge term `ln A_ij!`, `ln A_ii!!`. -/
private theorem sparseEntropy_eq (degCorr : Bool) {A : Fin N → Fin N → ℕ} (hA : IsAdj A)
    (b : Fin N → Fin B) :
    GraphTool.sparseEntropy degCorr A b =
      -((∑ r, ∑ s ∈ Ioi r, Real.log ((blockEdges A b r s)! : ℝ)) +
          ∑ r, Real.log ((blockEdges A b r r)‼ : ℝ)) +
        (∑ r, GraphTool.vtermExact degCorr (edgeTotal (blockEdges A b) r) (blockSize b r)) +
        (if degCorr then -∑ i, Real.log ((degree A i)! : ℝ) else 0) +
        ((∑ i, ∑ j ∈ Ioi i, Real.log ((A i j)! : ℝ)) + ∑ i, Real.log ((A i i)‼ : ℝ)) := by
  have hoff : ∀ x : ℕ, (if x = 0 then 0 else GraphTool.etermExact false x) =
      -Real.log (x ! : ℝ) := by
    intro x
    split_ifs with h
    · simp [h]
    · simp [GraphTool.etermExact]
  have hdiag : ∀ x : ℕ, Even x → (if x = 0 then 0 else GraphTool.etermExact true (x / 2)) =
      -Real.log (x‼ : ℝ) := by
    intro x hx
    split_ifs with h
    · simp [h]
    · simp only [GraphTool.etermExact, ite_true, log_doubleFactorial hx]
      ring
  have hpar : GraphTool.parallelEntropy A =
      (∑ i, ∑ j ∈ Ioi i, Real.log ((A i j)! : ℝ)) + ∑ i, Real.log ((A i i)‼ : ℝ) := by
    unfold GraphTool.parallelEntropy
    congr 1
    · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rfl
      · obtain h0 | h0 : A i j = 0 ∨ A i j = 1 := by omega
        all_goals simp [h0]
    · refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [log_doubleFactorial (hA.2 i)]
      · obtain h0 | h0 : A i i = 0 ∨ A i i = 1 := by omega
        all_goals simp [h0]
  have hE := isAdj_blockEdges hA b
  have hdeg : (if degCorr = true then ∑ i, GraphTool.degEntropy (degree A i) else 0) =
      (if degCorr = true then -∑ i, Real.log ((degree A i)! : ℝ) else 0) := by
    simp only [GraphTool.degEntropy, sum_neg_distrib]
  unfold GraphTool.sparseEntropy
  dsimp only
  rw [hpar, hdeg]
  simp only [hoff, sum_congr rfl fun r _ => hdiag _ (hE.2 r), sum_neg_distrib]
  ring

/-- The prior `P(b)` of Eq. (23) and graph-tool's partition description length. -/
private theorem partitionDL_eq {n m : ℕ} {b : Fin n → Fin m} (hb : Function.Surjective b)
    (hn : 1 ≤ n) : GraphTool.partitionDL b = -Real.log (partitionPrior b) := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_surjective b hb
  have hm : 0 < m := Fin.pos (b ⟨0, hn⟩)
  have hC : (0 : ℝ) < (n - 1).choose (m - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hcount : #({r | 0 < blockSize b r} : Finset (Fin m)) = m := by
    rw [filter_true_of_mem fun r _ => blockSize_pos hb r, card_univ, Fintype.card_fin]
  rw [GraphTool.partitionDL, hcount, partitionPrior, ite_eq_left hb, GraphTool.lbinom,
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) hC.ne',
    Real.log_div (by positivity) (by positivity), Real.log_prod fun r _ => by positivity]
  ring

/-- `-ln P(e) = ln ((B(B+1)/2 E))` (Eq. (40)) and graph-tool's edge description length. -/
private theorem edgesDL_eq (E : ℕ) {e : Fin B → Fin B → ℕ} (he : IsAdj e)
    (hs : ∑ r, ∑ s, e r s = 2 * E) :
    GraphTool.edgesDL B E = -Real.log (edgePriorUniform E e) := by
  rw [edgePriorUniform, ite_eq_left ⟨he, hs⟩, Real.log_inv, neg_neg, GraphTool.edgesDL,
    GraphTool.lbinom, Nat.multichoose_eq]

/-- `ln ((n k))`, written as graph-tool's `lbinom` guarded by `k ≠ 0`. -/
private theorem lbinom_guard (n k : ℕ) :
    (if k = 0 then 0 else GraphTool.lbinom (n + k - 1) k) =
      Real.log (Nat.multichoose n k : ℝ) := by
  split_ifs with h
  · simp [h, Nat.multichoose_zero_right]
  · rw [GraphTool.lbinom, Nat.multichoose_eq]

/-- `ln ((n x/2))`, written as graph-tool's `lbinom` guarded by `x ≠ 0`. -/
private theorem lbinom_guard_half (n x : ℕ) :
    (if x = 0 then 0 else GraphTool.lbinom (n + x / 2 - 1) (x / 2)) =
      Real.log (Nat.multichoose n (x / 2) : ℝ) := by
  split_ifs with h
  · simp [h, Nat.multichoose_zero_right]
  · rw [GraphTool.lbinom, Nat.multichoose_eq]

/-- The uniform multigraph SBM of Eq. (42) and graph-tool's dense term, for a partition into
nonempty groups. -/
private theorem denseEntropy_eq {n m : ℕ} {e : Fin n → Fin n → ℕ} (he : IsAdj e)
    {b : Fin n → Fin m} (hb : Function.Surjective b) :
    0 < multigraphSBM e b ∧ GraphTool.denseEntropy e b = -Real.log (multigraphSBM e b) := by
  have h1 : ∀ r s, (0 : ℝ) <
      Nat.multichoose (blockSize b r * blockSize b s) (blockEdges e b r s) := fun r s => by
    exact_mod_cast multichoose_pos (Nat.mul_pos (blockSize_pos hb r) (blockSize_pos hb s)) _
  have h2 : ∀ r, (0 : ℝ) <
      Nat.multichoose (blockSize b r * (blockSize b r + 1) / 2) (blockEdges e b r r / 2) :=
    fun r => by exact_mod_cast multichoose_pos (half_succ_pos (blockSize_pos hb r)) _
  have hX : (0 : ℝ) < ∏ r, ∏ s ∈ Ioi r,
      (Nat.multichoose (blockSize b r * blockSize b s) (blockEdges e b r s) : ℝ) :=
    prod_pos fun r _ => prod_pos fun s _ => h1 r s
  have hY : (0 : ℝ) < ∏ r,
      (Nat.multichoose (blockSize b r * (blockSize b r + 1) / 2) (blockEdges e b r r / 2) : ℝ) :=
    prod_pos fun r _ => h2 r
  have hM : multigraphSBM e b = ((∏ r, ∏ s ∈ Ioi r,
      (Nat.multichoose (blockSize b r * blockSize b s) (blockEdges e b r s) : ℝ)) *
      ∏ r, (Nat.multichoose (blockSize b r * (blockSize b r + 1) / 2)
        (blockEdges e b r r / 2) : ℝ))⁻¹ := by
    rw [multigraphSBM, ite_eq_left he, mul_inv]
    simp only [prod_inv_distrib]
  rw [hM]
  refine ⟨inv_pos.2 (mul_pos hX hY), ?_⟩
  rw [Real.log_inv, neg_neg, Real.log_mul hX.ne' hY.ne', Real.log_prod fun r _ => (h2 r).ne',
    Real.log_prod fun r _ => (prod_pos fun s _ => h1 r s).ne', GraphTool.denseEntropy]
  dsimp only
  simp only [lbinom_guard, lbinom_guard_half]
  congr 1
  exact sum_congr rfl fun r _ => (Real.log_prod fun s _ => (h1 r s).ne').symm

private theorem partitionPrior_pos {n m : ℕ} {b : Fin n → Fin m} (hb : Function.Surjective b)
    (hn : 1 ≤ n) : 0 < partitionPrior b := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_surjective b hb
  have hm : 0 < m := Fin.pos (b ⟨0, hn⟩)
  have hC : 0 < (n - 1).choose (m - 1) := Nat.choose_pos (by omega)
  unfold partitionPrior
  rw [ite_eq_left hb]
  exact div_pos (div_pos (div_pos (by positivity) (by positivity)) (by exact_mod_cast hC))
    (by exact_mod_cast hn)

/-- The upper levels of the hierarchy: graph-tool's entropy of the levels above the bottom is
minus the logarithm of their prior (Eqs. (42), (23) at each level, and the edge count `2E` at the
top), for a hierarchy whose partitions have no empty group. -/
private theorem upperEntropy_eq (E : ℕ) :
    ∀ {n : ℕ} (h : Hierarchy n) (e : Fin n → Fin n → ℕ), IsAdj e →
      ∑ r, ∑ s, e r s = 2 * E → h.AllSurjective →
      0 < hierarchyPrior E e h ∧
        GraphTool.upperEntropy E e h = -Real.log (hierarchyPrior E e h)
  | _, .top, e, _, hs, _ => by
      have h0 : e 0 0 = 2 * E := by simpa using hs
      rw [hierarchyPrior, ite_eq_left h0, GraphTool.upperEntropy, GraphTool.edgesDL,
        GraphTool.lbinom]
      refine ⟨one_pos, ?_⟩
      norm_num [Nat.choose_self]
  | _, .step hn b h, e, he, hs, hh => by
      obtain ⟨hb, hh⟩ := hh
      obtain ⟨hpos, heq⟩ := upperEntropy_eq E h (blockEdges e b) (isAdj_blockEdges he b)
        (by rw [sum_blockEdges]; exact hs) hh
      obtain ⟨h1, hd⟩ := denseEntropy_eq he hb
      have h2 : 0 < partitionPrior b := partitionPrior_pos hb (by omega)
      rw [hierarchyPrior, GraphTool.upperEntropy]
      refine ⟨mul_pos (mul_pos h1 h2) hpos, ?_⟩
      rw [Real.log_mul (mul_pos h1 h2).ne' hpos.ne', Real.log_mul h1.ne' h2.ne', heq, hd,
        partitionDL_eq hb (by omega)]
      ring

/-- graph-tool's group terms (`vterm_exact`), node terms (`get_deg_entropy`) and degree description
length add up to `∑_r ln e_r! - ∑_i ln k_i! - ln P(k | e, b)`, for the degree prior of each kind
(Eqs. (24), (26), (27)-(29)), which is positive on a partition into nonempty groups. -/
private theorem degreeDL_eq (kind : DegreePriorKind) {A : Fin N → Fin N → ℕ}
    {b : Fin N → Fin B} (hb : Function.Surjective b) :
    0 < degreePrior kind (blockEdges A b) b (degree A) ∧
      (∑ r, GraphTool.vtermExact kind.degCorr (edgeTotal (blockEdges A b) r) (blockSize b r)) +
          (if kind.degCorr then -∑ i, Real.log ((degree A i)! : ℝ) else 0) +
          GraphTool.degreeDL kind (blockEdges A b) b (degree A) =
        ∑ r, Real.log ((edgeTotal (blockEdges A b) r)! : ℝ) - ∑ i, Real.log ((degree A i)! : ℝ) -
          Real.log (degreePrior kind (blockEdges A b) b (degree A)) := by
  have hk : DegreesFit (degree A) b (blockEdges A b) := fun r => (edgeTotal_blockEdges A b r).symm
  have hn := fun r => blockSize_pos hb r
  have hfib : ∑ r, ∑ i with b i = r, Real.log ((degree A i)! : ℝ) =
      ∑ i, Real.log ((degree A i)! : ℝ) := sum_fiberwise univ b _
  cases kind
  · -- no degree correction: `P(k | e, b) = ∏_r e_r! / (n_r^{e_r} ∏_{i ∈ r} k_i!)`
    have hterm : ∀ r, (0 : ℝ) < (edgeTotal (blockEdges A b) r)! /
        ((blockSize b r : ℝ) ^ edgeTotal (blockEdges A b) r *
          ∏ i with b i = r, ((degree A i)! : ℝ)) := fun r =>
      div_pos (by positivity) (mul_pos (pow_pos (by exact_mod_cast hn r) _) (by positivity))
    have hD : degreePrior .ndc (blockEdges A b) b (degree A) = ∏ r,
        ((edgeTotal (blockEdges A b) r)! : ℝ) /
          ((blockSize b r : ℝ) ^ edgeTotal (blockEdges A b) r *
            ∏ i with b i = r, ((degree A i)! : ℝ)) := by
      rw [degreePrior, ite_eq_left hk]
    rw [hD]
    refine ⟨prod_pos fun r _ => hterm r, ?_⟩
    rw [Real.log_prod fun r _ => (hterm r).ne']
    have hlog : ∀ r, Real.log (((edgeTotal (blockEdges A b) r)! : ℝ) /
        ((blockSize b r : ℝ) ^ edgeTotal (blockEdges A b) r *
          ∏ i with b i = r, ((degree A i)! : ℝ))) =
        Real.log ((edgeTotal (blockEdges A b) r)! : ℝ) -
          (edgeTotal (blockEdges A b) r * Real.log (blockSize b r) +
            ∑ i with b i = r, Real.log ((degree A i)! : ℝ)) := by
      intro r
      rw [Real.log_div (by positivity) (mul_pos (pow_pos (by exact_mod_cast hn r) _)
        (by positivity)).ne', Real.log_mul (pow_pos (by exact_mod_cast hn r) _).ne'
        (by positivity), Real.log_pow, Real.log_prod fun i _ => by positivity]
    simp only [hlog, DegreePriorKind.degCorr, GraphTool.vtermExact, GraphTool.degreeDL,
      Bool.false_eq_true, ite_false, sum_sub_distrib, sum_add_distrib, hfib]
    ring
  · -- the uniform prior: `P(k | e, b) = ∏_r ((n_r e_r))⁻¹`
    have hterm : ∀ r, (0 : ℝ) <
        Nat.multichoose (blockSize b r) (edgeTotal (blockEdges A b) r) := fun r => by
      exact_mod_cast multichoose_pos (hn r) _
    have hD : degreePrior .uniform (blockEdges A b) b (degree A) =
        ∏ r, ((Nat.multichoose (blockSize b r) (edgeTotal (blockEdges A b) r) : ℕ) : ℝ)⁻¹ := by
      rw [degreePrior, ite_eq_left hk]
    rw [hD]
    refine ⟨prod_pos fun r _ => inv_pos.2 (hterm r), ?_⟩
    rw [Real.log_prod fun r _ => (inv_pos.2 (hterm r)).ne']
    simp only [Real.log_inv, sum_neg_distrib, DegreePriorKind.degCorr, GraphTool.vtermExact,
      GraphTool.degreeDL, GraphTool.degreeDLUniform, GraphTool.lbinom, ite_true,
      Nat.multichoose_eq]
    ring
  · -- the prior given the degree distribution: `P(k | e, b) = ∏_r ∏_d η_d^r! / n_r! q(e_r, n_r)⁻¹`
    have hq : ∀ r, (0 : ℝ) <
        restrictedPartitionCount (edgeTotal (blockEdges A b) r) (blockSize b r) := fun r => by
      exact_mod_cast restrictedPartitionCount_pos _ (hn r)
    have hterm : ∀ r, (0 : ℝ) <
        (∏ d ∈ range (edgeTotal (blockEdges A b) r + 1),
          ((degreeCount (degree A) b r d)! : ℝ)) / ((blockSize b r)! : ℝ) /
          (restrictedPartitionCount (edgeTotal (blockEdges A b) r) (blockSize b r) : ℝ) :=
      fun r => div_pos (by positivity) (hq r)
    have hD : degreePrior .distributed (blockEdges A b) b (degree A) = ∏ r,
        (∏ d ∈ range (edgeTotal (blockEdges A b) r + 1),
          ((degreeCount (degree A) b r d)! : ℝ)) / ((blockSize b r)! : ℝ) /
          (restrictedPartitionCount (edgeTotal (blockEdges A b) r) (blockSize b r) : ℝ) := by
      rw [degreePrior, ite_eq_left hk]
    rw [hD]
    refine ⟨prod_pos fun r _ => hterm r, ?_⟩
    rw [Real.log_prod fun r _ => (hterm r).ne']
    have hlog : ∀ r, Real.log ((∏ d ∈ range (edgeTotal (blockEdges A b) r + 1),
          ((degreeCount (degree A) b r d)! : ℝ)) / ((blockSize b r)! : ℝ) /
          (restrictedPartitionCount (edgeTotal (blockEdges A b) r) (blockSize b r) : ℝ)) =
        ∑ d ∈ range (edgeTotal (blockEdges A b) r + 1),
          Real.log ((degreeCount (degree A) b r d)! : ℝ) - Real.log ((blockSize b r)! : ℝ) -
          Real.log (restrictedPartitionCount (edgeTotal (blockEdges A b) r) (blockSize b r)) := by
      intro r
      rw [Real.log_div (by positivity) (hq r).ne', Real.log_div (by positivity) (by positivity),
        Real.log_prod fun d _ => by positivity]
    simp only [hlog, DegreePriorKind.degCorr, GraphTool.vtermExact, GraphTool.degreeDL,
      GraphTool.degreeDLDistributed, ite_true, sum_sub_distrib, sum_add_distrib]
    ring

open GraphTool in
/-- graph-tool's flat description length is minus the logarithm of the joint probability of the
flat model (Peixoto 2017, Eq. (4) with the priors of Eqs. (23), (40) and the degree prior of the
given kind), for a multigraph `A` with at least one node and a partition into nonempty groups. -/
theorem flatEntropy_eq_neg_log_flatJoint (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (hA : IsAdj A) (b : Fin N → Fin B) (hb : Function.Surjective b) (hN : 1 ≤ N) :
    flatEntropy kind A b = -Real.log (flatJoint kind (numEdges A) A b) := by
  have hB : 0 < B := Fin.pos (b ⟨0, hN⟩)
  have hL : 0 < likelihood (degree A) (blockEdges A b) b A := by
    rw [likelihood_eq hA]
    exact div_pos (xi_pos A) (by rw [omega_eq_xi]; exact xi_pos _)
  obtain ⟨hD, hdeg⟩ := degreeDL_eq kind (A := A) hb
  have hs : ∑ r, ∑ s, blockEdges A b r s = 2 * numEdges A := by
    rw [sum_blockEdges, sum_eq_two_mul_numEdges hA]
  have hPe : 0 < edgePriorUniform (numEdges A) (blockEdges A b) := by
    rw [edgePriorUniform, ite_eq_left ⟨isAdj_blockEdges hA b, hs⟩]
    exact inv_pos.2 (by exact_mod_cast (multichoose_pos (half_succ_pos hB) _))
  have hPb := partitionPrior_pos hb hN
  have hlik := neg_log_likelihood hA b
  rw [flatJoint, Real.log_mul (by positivity) hPb.ne', Real.log_mul (by positivity) hPe.ne',
    Real.log_mul hL.ne' hD.ne', flatEntropy, sparseEntropy_eq _ hA b, partitionDL_eq hb hN,
    edgesDL_eq _ (isAdj_blockEdges hA b) hs]
  linarith

open GraphTool in
/-- graph-tool's nested description length is minus the logarithm of the joint probability of the
hierarchical model (Peixoto 2017, Eqs. (44)-(45) with the degree prior of the given kind), for a
multigraph `A` with at least one node, a bottom partition into nonempty groups and a hierarchy
whose partitions have no empty group. -/
theorem nestedEntropy_eq_neg_log_nestedJoint (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (hA : IsAdj A) (b : Fin N → Fin B) (hb : Function.Surjective b) (h : Hierarchy B)
    (hh : h.AllSurjective) (hN : 1 ≤ N) :
    nestedEntropy kind A b h = -Real.log (nestedJoint kind (numEdges A) A b h) := by
  have hL : 0 < likelihood (degree A) (blockEdges A b) b A := by
    rw [likelihood_eq hA]
    exact div_pos (xi_pos A) (by rw [omega_eq_xi]; exact xi_pos _)
  obtain ⟨hD, hdeg⟩ := degreeDL_eq kind (A := A) hb
  have hs : ∑ r, ∑ s, blockEdges A b r s = 2 * numEdges A := by
    rw [sum_blockEdges, sum_eq_two_mul_numEdges hA]
  obtain ⟨hP, hup⟩ := upperEntropy_eq (numEdges A) h (blockEdges A b) (isAdj_blockEdges hA b) hs
    hh
  have hPb := partitionPrior_pos hb hN
  have hlik := neg_log_likelihood hA b
  rw [nestedJoint, Real.log_mul (by positivity) hP.ne', Real.log_mul (by positivity) hPb.ne',
    Real.log_mul hL.ne' hD.ne', nestedEntropy, sparseEntropy_eq _ hA b, partitionDL_eq hb hN, hup]
  linarith

end Peixoto2017
