module

public import Peixoto2017.Defs
public import NetworkScience.Multigraph.Blocks
public import NetworkScience.ForMathlib.Combinatorics.Pairing
public import NetworkScience.Count.Multigraphs
public import NetworkScience.Multigraph.Directed
public import IntegerPartitions.Basic
public import IntegerPartitions.Dilogarithm.Basic
public import Peixoto2017.AppendixA
public import NetSciSbm.Likelihood.Poisson
public import NetSciSbm.Prior.Simplex

/-! # The definitions of the Challenge and those of the libraries

The Challenge states its theorems with definitions of its own (`Peixoto2017.Defs`), which
import only Mathlib. This module states that each of them agrees with the corresponding
definition of the shared library `NetworkScience`, or of the library of the stochastic block
model `NetSciSbm`, one statement for each choice of representation:

* a multigraph is the matrix `A` of its adjacency counts with `IsAdj A`, where `NetworkScience`
  has `Multigraph`, the number of edges on each unordered pair of nodes; `Multigraph.adj` and
  `Multigraph.ofAdj` translate between them, and the degrees, the number of edges, the edge counts
  between groups, their row sums, and the matrix of edge counts read as a multigraph
  (`Multigraph.quotient`) agree;
* the group sizes `blockSize` are those of `NetworkScience`;
* a pairing of half-edges (`IsPairing`) is `Equiv.Perm.IsPairing`; the multigraph of a pairing
  (`pairingAdj`) is its class-pair count by the node of each half-edge
  (`Equiv.Perm.classPairCount`); `numPairings` and `numPairingsOf` count the pairings with given
  class-pair counts, which `Equiv.Perm.card_isPairing_classPairCount_mul` evaluates;
* the number of multigraphs with given edge counts between groups, in `equation42_card`, is the
  number of `NetworkScience.Multigraph`s with these block counts, which
  `NetworkScience.Multigraph.card_blockEdges_eq` evaluates (Peixoto 2012, Eqs. (22)-(23));
* the canonical DC-SBM of Eq. (46), `canonicalLikelihood`, is the likelihood of the Poisson
  degree-corrected stochastic block model of `NetSciSbm`, `NetSciSbm.poissonLikelihood`, of the
  multigraph `Multigraph.ofAdj A`;
* the free coordinates of the product of the simplices of the groups (`freeSimplex`) and the
  parameters `θ` they determine (`thetaOfFree`) are those of `NetSciSbm`
  (`NetSciSbm.simplexCoords`, `NetSciSbm.completeSimplex`), with the last node of each group as
  its base (`isFree_freeNode`). -/

@[expose] public section

namespace Peixoto2017

open Finset

variable {N B : ℕ}

/-! ## Multigraphs -/

/-- The adjacency counts of a multigraph of `NetworkScience` are those of a multigraph in the sense
of `IsAdj`: symmetric, with an even diagonal. -/
theorem isAdj_adj (G : NetworkScience.Multigraph (Fin N)) : IsAdj G.adj :=
  ⟨G.adj_comm, G.even_adj_self⟩

/-- A matrix `A` with `IsAdj A` is the matrix of adjacency counts of the multigraph
`Multigraph.ofAdj A` of `NetworkScience`. -/
theorem adj_ofAdj {A : Fin N → Fin N → ℕ} (hA : IsAdj A) :
    (NetworkScience.Multigraph.ofAdj A).adj = A :=
  NetworkScience.Multigraph.adj_ofAdj hA.1 hA.2

/-- The degree `degree A i` is the degree of `i` in the multigraph `Multigraph.ofAdj A`. -/
theorem degree_eq_ofAdj {A : Fin N → Fin N → ℕ} (hA : IsAdj A) (i : Fin N) :
    degree A i = (NetworkScience.Multigraph.ofAdj A).degree i := by
  simp only [degree, NetworkScience.Multigraph.degree, adj_ofAdj hA]

/-- The number of edges `numEdges A` is that of the multigraph `Multigraph.ofAdj A`. -/
theorem numEdges_eq_ofAdj {A : Fin N → Fin N → ℕ} (hA : IsAdj A) :
    numEdges A = (NetworkScience.Multigraph.ofAdj A).numEdges := by
  have h := (NetworkScience.Multigraph.ofAdj A).sum_adj_prod
  rw [adj_ofAdj hA, Fintype.sum_prod_type] at h
  rw [numEdges, h, Nat.mul_div_cancel_left _ two_pos]

/-- The edge counts `blockEdges A b` between the groups of `b` are the block counts of the
multigraph `Multigraph.ofAdj A`. -/
theorem blockEdges_eq_ofAdj {A : Fin N → Fin N → ℕ} (hA : IsAdj A) (b : Fin N → Fin B)
    (r s : Fin B) :
    blockEdges A b r s = (NetworkScience.Multigraph.ofAdj A).blockEdges b r s := by
  simp only [blockEdges, NetworkScience.Multigraph.blockEdges, adj_ofAdj hA]

/-- The number of half-edges `e_r` of group `r` is the block degree of `r` in the multigraph
`Multigraph.ofAdj A`. -/
theorem edgeTotal_blockEdges_eq_ofAdj {A : Fin N → Fin N → ℕ} (hA : IsAdj A) (b : Fin N → Fin B)
    (r : Fin B) :
    edgeTotal (blockEdges A b) r = (NetworkScience.Multigraph.ofAdj A).blockDegree b r := by
  simp only [edgeTotal, NetworkScience.Multigraph.blockDegree, blockEdges_eq_ofAdj hA]

/-- The matrix of edge counts between the groups of `b`, read as a multigraph on the groups, is
the quotient of the multigraph `Multigraph.ofAdj A` by `b`: the multigraph of the level above in a
hierarchy. -/
theorem ofAdj_blockEdges {A : Fin N → Fin N → ℕ} (hA : IsAdj A) (b : Fin N → Fin B) :
    NetworkScience.Multigraph.ofAdj (blockEdges A b) =
      (NetworkScience.Multigraph.ofAdj A).quotient b := by
  rw [← NetworkScience.Multigraph.ofAdj_adj ((NetworkScience.Multigraph.ofAdj A).quotient b)]
  congr 1
  funext r s
  rw [NetworkScience.Multigraph.adj_quotient, blockEdges_eq_ofAdj hA]

/-! ## Group sizes -/

/-- The group size `blockSize b r` is `NetworkScience.blockSize b r`. -/
theorem blockSize_eq_networkScience (b : Fin N → Fin B) (r : Fin B) :
    blockSize b r = NetworkScience.blockSize b r :=
  rfl

/-! ## Pairings of half-edges -/

/-- A pairing in the sense of `IsPairing` is a pairing in the sense of
`Equiv.Perm.IsPairing`. -/
theorem isPairing_iff {S : Type*} [Fintype S] [DecidableEq S] (σ : Equiv.Perm S) :
    IsPairing σ ↔ Equiv.Perm.IsPairing σ :=
  Iff.rfl

/-- The multigraph of a pairing, `pairingAdj k σ`, is the class-pair count of `σ` with the node
of each half-edge as its class. -/
theorem pairingAdj_eq_classPairCount (k : Fin N → ℕ) (σ : Equiv.Perm (Stub k)) (i j : Fin N) :
    pairingAdj k σ i j = Equiv.Perm.classPairCount Sigma.fst σ i j := by
  simp only [pairingAdj, Equiv.Perm.classPairCount]

/-- The multigraph of a pairing is its class-pair count by the node of each half-edge, as
matrices. -/
theorem pairingAdj_eq (k : Fin N → ℕ) (σ : Equiv.Perm (Stub k)) :
    pairingAdj k σ = Equiv.Perm.classPairCount Sigma.fst σ :=
  funext fun i => funext fun j => pairingAdj_eq_classPairCount k σ i j

/-- The edge counts between groups of the multigraph of a pairing are its class-pair counts, with
the group of the node of each half-edge as its class (`Equiv.Perm.classPairCount_comp`: coarsening
the classes from the nodes to their groups adds up the counts). -/
private theorem blockEdges_pairingAdj (k : Fin N → ℕ) (b : Fin N → Fin B)
    (σ : Equiv.Perm (Stub k)) :
    blockEdges (pairingAdj k σ) b = Equiv.Perm.classPairCount (b ∘ Sigma.fst) σ := by
  funext r s
  rw [Equiv.Perm.classPairCount_comp, blockEdges, pairingAdj_eq]

/-- `numPairings k b e` is the number of pairings of the half-edges of `k` whose class-pair count,
with the group of the node of each half-edge as its class, is `e`. -/
theorem numPairings_eq_card (k : Fin N → ℕ) (b : Fin N → Fin B) (e : Fin B → Fin B → ℕ) :
    numPairings k b e =
      Nat.card {σ : Equiv.Perm (Stub k) //
        Equiv.Perm.IsPairing σ ∧ Equiv.Perm.classPairCount (b ∘ Sigma.fst) σ = e} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, numPairings]
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and, isPairing_iff, blockEdges_pairingAdj]

/-- `numPairingsOf k A` is the number of pairings of the half-edges of `k` whose class-pair count,
with the node of each half-edge as its class, is `A`. -/
theorem numPairingsOf_eq_card (k : Fin N → ℕ) (A : Fin N → Fin N → ℕ) :
    numPairingsOf k A =
      Nat.card {σ : Equiv.Perm (Stub k) //
        Equiv.Perm.IsPairing σ ∧ Equiv.Perm.classPairCount Sigma.fst σ = A} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, numPairingsOf]
  simp only [isPairing_iff, pairingAdj_eq]

/-! ## The number of multigraphs with given edge counts -/

/-- The number of multigraphs on `Fin n` with edge counts `e` between the groups of `b`, as
`equation42_card` counts them, is the number of multigraphs of `NetworkScience` with block counts
`e`, which `NetworkScience.Multigraph.card_blockEdges_eq` evaluates: `Multigraph.ofAdj` and
`Multigraph.adj` translate between them. -/
theorem card_multigraph_eq_networkScience {n m : ℕ} (b : Fin n → Fin m) (e : Fin m → Fin m → ℕ) :
    Nat.card {G : Fin n → Fin n → ℕ // IsAdj G ∧ blockEdges G b = e} =
      Nat.card {M : NetworkScience.Multigraph (Fin n) // ∀ r s, M.blockEdges b r s = e r s} :=
  Nat.card_congr
    { toFun := fun G => ⟨NetworkScience.Multigraph.ofAdj G.1, fun r s => by
        rw [← blockEdges_eq_ofAdj G.2.1, G.2.2]⟩
      invFun := fun M => ⟨M.1.adj, isAdj_adj M.1, funext₂ fun r s => by
        rw [blockEdges_eq_ofAdj (isAdj_adj M.1), NetworkScience.Multigraph.ofAdj_adj, M.2]⟩
      left_inv := fun G => Subtype.ext (adj_ofAdj G.2.1)
      right_inv := fun M => Subtype.ext (NetworkScience.Multigraph.ofAdj_adj M.1) }

/-- `q(m, n)` (Eq. (29)) is the package's count of the partitions of `m` into at most `n` parts. -/
theorem restrictedPartitionCount_eq (m n : ℕ) :
    restrictedPartitionCount m n = Nat.partitionNumberAtMost m n :=
  rfl

/-- On `[-1, 1]`, the polylogarithm of order 2 (Appendix A) is the package's dilogarithm. -/
theorem polylog_two_eq_dilog {z : ℝ} (hz : |z| ≤ 1) : polylog 2 z = Real.dilog z := by
  rw [← (Real.hasSum_dilog hz).tsum_eq, polylog]
  congr 1
  funext n
  rw [Real.rpow_two]
  push_cast
  rfl

/-! ## The library of the stochastic block model -/

/-- The canonical DC-SBM of Eq. (46), `canonicalLikelihood`, is the likelihood of the Poisson
degree-corrected stochastic block model of `NetSciSbm` of the multigraph `Multigraph.ofAdj A`. -/
theorem canonicalLikelihood_eq_poissonLikelihood {A : Fin N → Fin N → ℕ} (hA : IsAdj A)
    (b : Fin N → Fin B) (θ : Fin N → ℝ) (lam : Fin B → Fin B → ℝ) :
    canonicalLikelihood A b θ lam =
      NetSciSbm.poissonLikelihood (NetworkScience.Multigraph.ofAdj A) b θ lam := by
  simp only [canonicalLikelihood, NetSciSbm.poissonLikelihood, adj_ofAdj hA, filter_lt_eq_Ioi,
    mul_comm (Real.exp _)]

/-- The free nodes of `FreeNode b`, those with a later node in their group, are free coordinates
of the groups in the sense of `NetSciSbm.IsFree`: the base of each group is its last node. -/
theorem isFree_freeNode (b : Fin N → Fin B) :
    NetSciSbm.IsFree b fun i => ∃ j, b j = b i ∧ i < j :=
  NetSciSbm.isFree_exists_lt b

/-- The free coordinates `freeSimplex b c` of the product of the simplices
`{θ ≥ 0, ∑_{i ∈ r} θ_i = c_r}` are those of `NetSciSbm`, with the last node of each group as its
base. -/
theorem freeSimplex_eq_simplexCoords (b : Fin N → Fin B) (c : Fin B → ℝ) :
    freeSimplex b c = NetSciSbm.simplexCoords b (fun i => ∃ j, b j = b i ∧ i < j) c :=
  rfl

/-- The parameters `thetaOfFree b c x` that the free coordinates `x` determine are those of
`NetSciSbm`, with the last node of each group as its base. -/
theorem thetaOfFree_eq_completeSimplex (b : Fin N → Fin B) (c : Fin B → ℝ) :
    thetaOfFree b c = NetSciSbm.completeSimplex b (fun i => ∃ j, b j = b i ∧ i < j) c :=
  rfl

end Peixoto2017
