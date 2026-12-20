module

public import Peixoto2017.Defs
import Peixoto2017.Model
import Peixoto2017.DegreePrior
import Peixoto2017.PartitionPrior
import Peixoto2017.Bridges
import NetworkScience.Count.Multigraphs
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Sym.Card
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Peixoto 2017, Sec. III D-E: the edge prior and the nested hierarchy

The uniform prior of the edge counts (Eq. (40)) and the count it rests on, the uniform multigraph
SBM of the upper levels (Eq. (42)), the hierarchical model (Eqs. (41)-(45)) and its relation to the
flat model, the prior of the depth, and the locality of a node move (Sec. III E).

## Levels

The paper's level indices are inconsistent between its Eqs. (41)-(45), (75)-(76) and Sec. III E.
In Eqs. (41)-(42), `b_l` partitions the groups of level `l` (its groups having the sizes `n^l`) and
generates their counts `e_l` from the counts `e_{l+1}` of the level above; in Eq. (43), `b_l`
partitions the `B_{l-1}` groups of level `l - 1` into the `B_l` groups of level `l` (`B_0 = N`).
Eq. (45) pairs the multigraph factor of the first reading with the partition prior of the second;
Eq. (75) follows the second reading (`P(e_{l-1}, b_l | e_l)`, `e_0 = A`) and Eq. (76) the first
(`P(e_l | e_{l+1}, b_l)`); and Sec. III E calls the bottom partition `b_0` where Eq. (44) calls it
`b_1`.

This library takes graph-tool's reading, that of Eq. (43), with `B_L = 1`, through `Hierarchy`:
the bottom partition `b : Fin N → Fin B` of the nodes is the paper's `b_1`, with `e_1 = ê(A, b)`;
a hierarchy `h : Hierarchy B` above it holds the paper's `b_2, …, b_L`, where `b_l` partitions the
`B_{l-1}` groups of level `l - 1` into `B_l` groups, `e_l = ê(e_{l-1}, b_l)`, and `B_L = 1` at the
top. Each upper partition `b_l` carries the factor `P(e_{l-1} | e_l, b_l) P(b_l)` (`multigraphSBM`
and `partitionPrior`). -/

@[expose] public section

namespace Peixoto2017

open Finset
open scoped Nat

variable {N B : ℕ}

/-! ## The edge counts between groups, and the factors of the joints -/

/-- `e_rs` as a double sum over all pairs of nodes. -/
private theorem blockEdges_eq_sum_ite {n m : ℕ} (A : Fin n → Fin n → ℕ) (b : Fin n → Fin m)
    (r s : Fin m) :
    blockEdges A b r s = ∑ i, ∑ j, if b i = r ∧ b j = s then A i j else 0 := by
  simp only [blockEdges, sum_filter, ite_and]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The degrees `k̂(A)` fit the edge counts `ê(A, b)`. -/
private theorem degreesFit_blockEdges {n m : ℕ} (A : Fin n → Fin n → ℕ) (b : Fin n → Fin m) :
    DegreesFit (degree A) b (blockEdges A b) :=
  fun r => (edgeTotal_blockEdges_eq_degreeTotal A b r).symm

private theorem likelihood_nonneg {n m : ℕ} (k : Fin n → ℕ) (e : Fin m → Fin m → ℕ)
    (b : Fin n → Fin m) (A : Fin n → Fin n → ℕ) : 0 ≤ likelihood k e b A := by
  unfold likelihood
  positivity

private theorem degreePrior_nonneg (kind : DegreePriorKind) (e : Fin B → Fin B → ℕ)
    (b : Fin N → Fin B) (k : Fin N → ℕ) : 0 ≤ degreePrior kind e b k := by
  unfold degreePrior
  split_ifs
  · cases kind <;> dsimp only <;> positivity
  · exact le_rfl

/-- Each prior of the degrees is positive at a degree sequence that fits the edge counts, for a
partition onto its groups. -/
theorem degreePrior_pos_of_surjective (kind : DegreePriorKind) {e : Fin B → Fin B → ℕ}
    {b : Fin N → Fin B} {k : Fin N → ℕ} (hb : Function.Surjective b) (hk : DegreesFit k b e) :
    0 < degreePrior kind e b k := by
  unfold degreePrior
  rw [ite_eq_left hk]
  have hn := fun r => blockSize_pos_of_surjective hb r
  cases kind
  · exact prod_pos fun r _ => div_pos (by positivity)
      (mul_pos (pow_pos (by exact_mod_cast hn r) _) (by positivity))
  · exact prod_pos fun r _ => inv_pos.2 (by exact_mod_cast Nat.multichoose_pos (hn r) _)
  · exact prod_pos fun r _ => div_pos (by positivity)
      (by exact_mod_cast restrictedPartitionCount_pos_of_pos _ (hn r))

private theorem edgePriorUniform_nonneg (E : ℕ) (e : Fin B → Fin B → ℕ) :
    0 ≤ edgePriorUniform E e := by
  unfold edgePriorUniform
  split_ifs <;> positivity

private theorem partitionPrior_nonneg {n m : ℕ} (b : Fin n → Fin m) : 0 ≤ partitionPrior b := by
  unfold partitionPrior
  split_ifs <;> positivity

/-- The prior of Eq. (23) is positive at a partition of `n ≥ 1` objects onto its groups. -/
theorem partitionPrior_pos_of_surjective {n m : ℕ} {b : Fin n → Fin m}
    (hb : Function.Surjective b) (hn : 1 ≤ n) : 0 < partitionPrior b := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_surjective b hb
  have hm : 0 < m := Fin.pos (b ⟨0, hn⟩)
  have hC : 0 < (n - 1).choose (m - 1) := Nat.choose_pos (by omega)
  unfold partitionPrior
  rw [ite_eq_left hb]
  exact div_pos (div_pos (div_pos (by positivity) (by positivity)) (by exact_mod_cast hC))
    (by exact_mod_cast hn)

private theorem multigraphSBM_nonneg {n m : ℕ} (G : Fin n → Fin n → ℕ) (b : Fin n → Fin m) :
    0 ≤ multigraphSBM G b := by
  unfold multigraphSBM
  split_ifs <;> positivity

private theorem hierarchyPrior_nonneg (E : ℕ) :
    ∀ {n : ℕ} (e : Fin n → Fin n → ℕ) (h : Hierarchy n), 0 ≤ hierarchyPrior E e h
  | _, e, .top => by
      simp only [hierarchyPrior]
      split_ifs <;> norm_num
  | _, e, .step _ b h => by
      simp only [hierarchyPrior]
      exact mul_nonneg (mul_nonneg (multigraphSBM_nonneg e b) (partitionPrior_nonneg b))
        (hierarchyPrior_nonneg E _ h)

/-- A matrix that is not the adjacency counts of a multigraph has probability zero under the
prior of the upper levels. -/
private theorem hierarchyPrior_eq_zero (E : ℕ) {n : ℕ} {e : Fin n → Fin n → ℕ} (he : ¬ IsAdj e)
    (h : Hierarchy n) : hierarchyPrior E e h = 0 := by
  cases h with
  | top =>
    simp only [hierarchyPrior]
    rw [ite_eq_right]
    intro h2
    refine he ⟨fun i j => by rw [Subsingleton.elim i j], fun i => ?_⟩
    rw [Subsingleton.elim i 0, h2]
    exact even_two_mul E
  | step hn b h => simp only [hierarchyPrior, multigraphSBM, ite_eq_right he, zero_mul]

/-- The upper levels at the top: one group, whose edge count is `2E`. -/
private theorem hierarchyPrior_top_eq (E : ℕ) (e : Fin 1 → Fin 1 → ℕ) :
    hierarchyPrior E e .top = edgePriorUniform E e := by
  simp only [hierarchyPrior, edgePriorUniform, Fin.sum_univ_one]
  by_cases h : e 0 0 = 2 * E
  · have hadj : IsAdj e := ⟨fun i j => by rw [Subsingleton.elim i j], fun i => by
      rw [Subsingleton.elim i 0, h]; exact even_two_mul E⟩
    rw [ite_eq_left h, ite_eq_left ⟨hadj, h⟩]
    norm_num [Nat.multichoose_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2)]

/-! ## Sums of nonnegative terms -/

/-- The uniform distribution on a finite nonempty set is a probability distribution. -/
private theorem hasSum_ite_inv_natCard {α : Type*} (P : α → Prop) [DecidablePred P]
    (h : Nat.card {x // P x} ≠ 0) :
    HasSum (fun x => if P x then ((Nat.card {x // P x} : ℕ) : ℝ)⁻¹ else 0) 1 := by
  have hfin : Set.Finite {x | P x} := by
    have : Finite {x // P x} := Nat.finite_of_card_ne_zero h
    exact Set.toFinite _
  have hcard : Nat.card {x // P x} = #hfin.toFinset := Nat.card_eq_card_finite_toFinset hfin
  have h1 : HasSum (fun x => if P x then ((Nat.card {x // P x} : ℕ) : ℝ)⁻¹ else 0)
      (∑ x ∈ hfin.toFinset, if P x then ((Nat.card {x // P x} : ℕ) : ℝ)⁻¹ else 0) :=
    hasSum_sum_of_ne_finset_zero fun x hx => ite_eq_right (by simpa using hx)
  rwa [sum_congr rfl fun x hx => ite_eq_left (by simpa using hx), sum_const, nsmul_eq_mul,
    ← hcard, mul_inv_cancel₀ (by exact_mod_cast h)] at h1

/-- A sum of nonnegative terms over a product, computed fiber by fiber. -/
private theorem hasSum_prod_nonneg {α β : Type*} {f : α × β → ℝ} {g : α → ℝ} {a : ℝ}
    (h0 : ∀ x, 0 ≤ f x) (hf : ∀ x, HasSum (fun y => f (x, y)) (g x)) (hg : HasSum g a) :
    HasSum f a := by
  have hsum : Summable f := (summable_prod_of_nonneg fun x => h0 x).2
    ⟨fun x => (hf x).summable, by simpa only [fun x => (hf x).tsum_eq] using hg.summable⟩
  rw [hg.unique (hsum.hasSum.prod_fiberwise hf)]
  exact hsum.hasSum

/-- A sum of nonnegative terms over a sigma type, computed fiber by fiber. -/
private theorem hasSum_sigma_nonneg {β : Type*} {γ : β → Type*} {f : (Σ x, γ x) → ℝ}
    {g : β → ℝ} {a : ℝ} (h0 : ∀ x, 0 ≤ f x) (hf : ∀ x, HasSum (fun y => f ⟨x, y⟩) (g x))
    (hg : HasSum g a) : HasSum f a :=
  hg.sigma_of_hasSum hf ((summable_sigma_of_nonneg h0).2
    ⟨fun x => (hf x).summable, by simpa only [fun x => (hf x).tsum_eq] using hg.summable⟩)

/-! ## The uniform multigraph SBM, Eq. (42) -/

/-- **Eq. (42)** (`peixoto2017:eq:multi_sbm`). Cited result of Peixoto 2012 (Phys. Rev. E 85,
056122), from which the paper obtains Eq. (42) "via basic enumeration": the multigraphs on `n`
nodes with edge counts `e` between the groups of `b` number
`∏_{r<s} ((n_r n_s  e_rs)) ∏_r ((n_r(n_r+1)/2  e_rr/2))`. Stated here in this paper's terms; its
proof is the count of `NetworkScience.Count` (`NetworkScience.Multigraph.card_blockEdges_eq`,
which acknowledges Peixoto 2012), through `card_multigraph_eq_networkScience`. -/
theorem equation42_card {n m : ℕ} (b : Fin n → Fin m) (e : Fin m → Fin m → ℕ) (he : IsAdj e) :
    Nat.card {G : Fin n → Fin n → ℕ // IsAdj G ∧ blockEdges G b = e} =
      (∏ r, ∏ s ∈ Ioi r, Nat.multichoose (blockSize b r * blockSize b s) (e r s)) *
        ∏ r, Nat.multichoose (blockSize b r * (blockSize b r + 1) / 2) (e r r / 2) := by
  rw [card_multigraph_eq_networkScience, NetworkScience.Multigraph.card_blockEdges_eq b he.1 he.2]
  simp only [← blockSize_eq_networkScience]
  congr 1
  · -- the pairs `s < r` of the count are the pairs `r < s`, by the symmetry of `e`
    rw [prod_comm' (s' := fun s => Ioi s) (t' := univ) (fun r s => by simp)]
    refine prod_congr rfl fun s _ => prod_congr rfl fun r _ => ?_
    rw [he.1 r s, mul_comm]
  · refine prod_congr rfl fun r _ => ?_
    rw [Nat.multichoose_eq (blockSize b r) 2, Nat.choose_two_right,
      show blockSize b r + 2 - 1 = blockSize b r + 1 by omega, Nat.add_sub_cancel, mul_comm]

open scoped Classical in
/-- **Eq. (42)** (`peixoto2017:eq:multi_sbm`). The uniform multigraph SBM `P(e_{l-1} | e_l, b_l)`
is a probability distribution over the multigraphs `G` on `n` nodes with the edge counts `e`
between the groups of `b`, when every empty group has no edges (otherwise no multigraph has these
counts). It rests on the count of `equation42_card` (`NetworkScience.Count`, which acknowledges
Peixoto 2012). -/
theorem equation42_hasSum {n m : ℕ} (b : Fin n → Fin m) (e : Fin m → Fin m → ℕ) (he : IsAdj e)
    (hemp : ∀ r, blockSize b r = 0 → edgeTotal e r = 0) :
    HasSum (fun G : Fin n → Fin n → ℕ => if blockEdges G b = e then multigraphSBM G b else 0) 1 := by
  -- every factor `((N, k))` of the count is positive: `N = 0` only for an empty group, which has
  -- no edges
  have hmc : ∀ {N k : ℕ}, (N = 0 → k = 0) → 0 < Nat.multichoose N k := by
    intro N k hNk
    rcases Nat.eq_zero_or_pos N with hN | hN
    · rw [hNk hN, Nat.multichoose_zero_right]
      exact one_pos
    · exact Nat.multichoose_pos hN k
  have hzero : ∀ r s, blockSize b r = 0 → e r s = 0 := by
    intro r s hr
    have := hemp r hr
    rw [edgeTotal, sum_eq_zero_iff] at this
    exact this s (mem_univ _)
  have hpos : Nat.card {G : Fin n → Fin n → ℕ // IsAdj G ∧ blockEdges G b = e} ≠ 0 := by
    rw [equation42_card b e he]
    refine Nat.mul_ne_zero (prod_ne_zero_iff.2 fun r _ => prod_ne_zero_iff.2 fun s _ =>
      (hmc fun h => ?_).ne') (prod_ne_zero_iff.2 fun r _ => (hmc fun h => ?_).ne')
    · rcases Nat.mul_eq_zero.1 h with h | h
      · exact hzero r s h
      · rw [he.1]
        exact hzero s r h
    · have : blockSize b r = 0 := by
        rcases Nat.eq_zero_or_pos (blockSize b r) with h0 | h0
        · exact h0
        · exact absurd h (Nat.div_pos (Nat.mul_le_mul h0 (by omega : 2 ≤ blockSize b r + 1))
            two_pos).ne'
      rw [hzero r r this]
  classical
  convert hasSum_ite_inv_natCard (fun G : Fin n → Fin n → ℕ => IsAdj G ∧ blockEdges G b = e)
    hpos using 2 with G
  by_cases hG : IsAdj G ∧ blockEdges G b = e
  · rw [ite_eq_left hG.2, ite_eq_left hG, multigraphSBM, ite_eq_left hG.1, equation42_card b e he,
      hG.2]
    push_cast
    simp only [mul_inv, prod_inv_distrib]
  · rw [ite_eq_right hG]
    by_cases h2 : blockEdges G b = e
    · rw [ite_eq_left h2, multigraphSBM, ite_eq_right fun h1 => hG ⟨h1, h2⟩]
    · rw [ite_eq_right h2]

/-! ## The uniform edge prior, Eq. (40), the case `L = 1` of Eq. (42) -/

/-- Alternative proof of the count of Eq. (40) (`equation40_card`), which no proof of a result
of the paper uses: the symmetric `B × B` matrices with even diagonal and `∑_{rs} e_rs = 2E` are
the multigraphs on the `B` groups, that is the counts on the `B(B+1)/2` unordered pairs of groups
(`Sym2 (Fin B)`) with sum `E`, which stars and bars counts. -/
theorem equation40_card_of_sym2 (B E : ℕ) :
    Nat.card {e : Fin B → Fin B → ℕ // IsAdj e ∧ ∑ r, ∑ s, e r s = 2 * E} =
      Nat.multichoose (B * (B + 1) / 2) E := by
  classical
  -- the upper triangle of `e` (`e_rs` for `r ≠ s`, `e_rr / 2`) is a count on the unordered pairs
  -- of groups, the multigraph whose adjacency counts are `e`
  have hsum : ∀ G : NetworkScience.Multigraph (Fin B),
      ∑ r, ∑ s, G.adj r s = 2 * ∑ z, G.mult z := by
    intro G
    rw [← Fintype.sum_prod_type', G.sum_adj_prod]
    rfl
  have hcard : Nat.card {e : Fin B → Fin B → ℕ // IsAdj e ∧ ∑ r, ∑ s, e r s = 2 * E} =
      Nat.card {x : Sym2 (Fin B) → ℕ // ∑ z, x z = E} := by
    refine Nat.card_congr
      { toFun := fun e => ⟨(NetworkScience.Multigraph.ofAdj e.1).mult, ?_⟩
        invFun := fun x => ⟨(⟨x.1⟩ : NetworkScience.Multigraph (Fin B)).adj, ?_⟩
        left_inv := fun e => Subtype.ext (adj_ofAdj e.2.1)
        right_inv := fun x => by
          ext1
          exact congrArg NetworkScience.Multigraph.mult
            (NetworkScience.Multigraph.ofAdj_adj ⟨x.1⟩) }
    · have h := hsum (NetworkScience.Multigraph.ofAdj e.1)
      rw [adj_ofAdj e.2.1, e.2.2] at h
      omega
    · refine ⟨isAdj_adj _, ?_⟩
      rw [hsum, x.2]
  -- stars and bars over the `B(B+1)/2` unordered pairs of groups
  have hpi : Nat.card {x : Sym2 (Fin B) → ℕ // ∑ z, x z = E} =
      #(piAntidiag (univ : Finset (Sym2 (Fin B))) E) := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [mem_piAntidiag])
  rw [hcard, hpi, ← map_sym_eq_piAntidiag, card_map, sym_univ, card_univ,
    Sym.card_sym_eq_multichoose, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

/-- **Eq. (40)** (`peixoto2017:eq:uniform_edge_prior`). `((B(B+1)/2 E))` counts the symmetric
`B × B` matrices of edge counts with `∑_{rs} e_rs = 2E`; their diagonal entries, twice the number
of edges inside a group, are even (implicit in the paper). Proof: the paper's remark after
Eq. (42), that Eq. (40) is its case `L = 1`. These matrices are the multigraphs on the `B` groups
whose edge count, for the partition of all of them into one group, is `2E`, and Eq. (42)
(`equation42_card`) counts them as `((B(B+1)/2  E))`. -/
theorem equation40_card (B E : ℕ) :
    Nat.card {e : Fin B → Fin B → ℕ // IsAdj e ∧ ∑ r, ∑ s, e r s = 2 * E} =
      Nat.multichoose (B * (B + 1) / 2) E := by
  -- one group above the `B` groups, with the edge count `2E`
  have htop : IsAdj (fun _ _ : Fin 1 => 2 * E) := ⟨fun _ _ => rfl, fun _ => even_two_mul E⟩
  have h42 := equation42_card (fun _ : Fin B => (0 : Fin 1)) (fun _ _ => 2 * E) htop
  have hIoi : Ioi (0 : Fin 1) = ∅ := by decide
  have hsize : blockSize (fun _ : Fin B => (0 : Fin 1)) 0 = B := by simp [blockSize]
  simp only [Fin.prod_univ_one, hIoi, prod_empty, one_mul, hsize,
    Nat.mul_div_cancel_left E two_pos] at h42
  rw [← h42]
  -- the edge count of the group is `∑_rs e_rs`
  have hedges : ∀ e : Fin B → Fin B → ℕ,
      blockEdges e (fun _ : Fin B => (0 : Fin 1)) 0 0 = ∑ r, ∑ s, e r s := fun e => by
    simp [blockEdges]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun e => ⟨fun ⟨he, hs⟩ => ⟨he, ?_⟩,
    fun ⟨he, hs⟩ => ⟨he, ?_⟩⟩)
  · funext r s
    rw [Subsingleton.elim r 0, Subsingleton.elim s 0, hedges, hs]
  · rw [← hedges, hs]

/-- **Eq. (40)** (`peixoto2017:eq:uniform_edge_prior`). The uniform prior of the edge counts is a
probability distribution: `((B(B+1)/2 E))` counts the symmetric matrices with even diagonal and
`∑_{rs} e_rs = 2E`. -/
theorem equation40_hasSum (hB : 1 ≤ B) (E : ℕ) :
    HasSum (fun e : Fin B → Fin B → ℕ => edgePriorUniform E e) 1 := by
  classical
  have hpos : Nat.card {e : Fin B → Fin B → ℕ // IsAdj e ∧ ∑ r, ∑ s, e r s = 2 * E} ≠ 0 := by
    rw [equation40_card]
    refine (Nat.multichoose_pos ?_ E).ne'
    exact Nat.div_pos (Nat.mul_le_mul hB (by omega : 2 ≤ B + 1)) two_pos
  convert hasSum_ite_inv_natCard _ hpos using 2 with e
  rw [edgePriorUniform, equation40_card]

/-! ## The generative process (Fig. 1)

The joints are normalized by summing in the order opposite to the generative process: first over
the network `A` given the degrees, the edge counts and the partition (Eq. (3)), then over the
degrees (Eqs. (24)-(29)), then over the edge counts (Eq. (40), or Eq. (42) level by level), and
last over the partitions (Eq. (23)). -/

/-- The bottom of the generative process: summed over the networks `A`, with `k = k̂(A)` and
`e = ê(A, b)`, the likelihood times the degree prior times any weight `w(e)` of the edge counts
that vanishes off the multigraphs gives the total weight of the edge counts. The sum over `A` is
the sum over the triples `(e, k, A)`, the likelihood vanishing unless `k = k̂(A)` and
`e = ê(A, b)` (Eq. (3)); it is computed over `A` (Eq. (3)), then over `k` (the degree prior),
then over `e`. -/
private theorem hasSum_bottom (kind : DegreePriorKind) {b : Fin N → Fin B}
    (hb : Function.Surjective b) (w : (Fin B → Fin B → ℕ) → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hadj : ∀ e, ¬ IsAdj e → w e = 0) {a : ℝ} (ha : HasSum w a) :
    HasSum (fun A : Fin N → Fin N → ℕ => likelihood (degree A) (blockEdges A b) b A *
      degreePrior kind (blockEdges A b) b (degree A) * w (blockEdges A b)) a := by
  let G : (Fin B → Fin B → ℕ) × (Fin N → ℕ) × (Fin N → Fin N → ℕ) → ℝ := fun p =>
    likelihood p.2.1 p.1 b p.2.2 * degreePrior kind p.1 b p.2.1 * w p.1
  have hG0 : ∀ p, 0 ≤ G p := fun p => mul_nonneg (mul_nonneg (likelihood_nonneg _ _ _ _)
    (degreePrior_nonneg _ _ _ _)) (hw _)
  have hG : HasSum G a := by
    refine hasSum_prod_nonneg hG0 (fun e => ?_) ha
    refine hasSum_prod_nonneg (fun q => hG0 (e, q))
      (g := fun k => degreePrior kind e b k * w e) (fun k => ?_) ?_
    · by_cases he : IsAdj e
      · by_cases hk : DegreesFit k b e
        · simpa only [G, mul_assoc, one_mul] using
            (equation3_hasSum k e b he hk).mul_right (degreePrior kind e b k * w e)
        · simp only [G, degreePrior, ite_eq_right hk, mul_zero, zero_mul]
          exact hasSum_zero
      · simp only [G, hadj e he, mul_zero]
        exact hasSum_zero
    · simpa only [one_mul] using (degreePrior_hasSum kind e b fun r hr =>
        absurd hr (blockSize_pos_of_surjective hb r).ne').mul_right (w e)
  have hinj : Function.Injective fun A : Fin N → Fin N → ℕ => (blockEdges A b, degree A, A) :=
    fun A A' h => (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2
  have hzero : ∀ p ∉ Set.range fun A : Fin N → Fin N → ℕ => (blockEdges A b, degree A, A),
      G p = 0 := by
    rintro ⟨e, k, A⟩ hp
    have hne : ¬ (IsAdj A ∧ degree A = k ∧ blockEdges A b = e) := by
      rintro ⟨-, rfl, rfl⟩
      exact hp ⟨A, rfl⟩
    simp only [G, equation3, ite_eq_right hne, zero_mul]
  exact (hinj.hasSum_iff hzero).2 hG

/-- The product of the partition priors of the levels of a hierarchy. -/
private noncomputable def levelsWeight : {n : ℕ} → Hierarchy n → ℝ
  | _, .top => 1
  | _, .step _ b h => partitionPrior b * levelsWeight h

private theorem levelsWeight_nonneg : ∀ {n : ℕ} (h : Hierarchy n), 0 ≤ levelsWeight h
  | _, .top => zero_le_one
  | _, .step _ b h => mul_nonneg (partitionPrior_nonneg b) (levelsWeight_nonneg h)

/-- The prior of the upper levels, summed over the edge counts `e` at the bottom of the hierarchy:
grouping `e` by the counts `e' = ê(e, b)` of the level above, the uniform multigraph SBM of
Eq. (42) sums to `1` over the `e` with the counts `e'`, and the sum over `e'` is that of the
hierarchy above, level by level up to the top, where the edge count `2E` is fixed. What remains
is the product of the partition priors of the levels. -/
private theorem hasSum_hierarchyPrior (E : ℕ) :
    ∀ {n : ℕ} (h : Hierarchy n),
      HasSum (fun e : Fin n → Fin n → ℕ => hierarchyPrior E e h) (levelsWeight h)
  | _, .top => by
      have hfun : (fun e : Fin 1 → Fin 1 → ℕ => hierarchyPrior E e .top) =
          fun e => if e = fun _ _ => 2 * E then 1 else 0 := by
        funext e
        simp only [hierarchyPrior]
        by_cases h2 : e 0 0 = 2 * E
        · rw [ite_eq_left h2, ite_eq_left]
          funext i j
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h2]
        · rw [ite_eq_right h2, ite_eq_right]
          rintro rfl
          exact h2 rfl
      rw [hfun]
      exact hasSum_ite_eq _ _
  | n, .step hn b h => by
      classical
      let G : ((_ → _ → ℕ) × (Fin n → Fin n → ℕ)) → ℝ := fun p =>
        (if blockEdges p.2 b = p.1 then multigraphSBM p.2 b else 0) *
          (partitionPrior b * hierarchyPrior E p.1 h)
      have hG0 : ∀ p, 0 ≤ G p := by
        intro p
        refine mul_nonneg ?_ (mul_nonneg (partitionPrior_nonneg b) (hierarchyPrior_nonneg E _ h))
        split_ifs
        · exact multigraphSBM_nonneg _ _
        · exact le_rfl
      have hG : HasSum G (partitionPrior b * levelsWeight h) := by
        refine hasSum_prod_nonneg hG0 (fun e' => ?_) ((hasSum_hierarchyPrior E h).mul_left _)
        by_cases hb : Function.Surjective b
        · by_cases he' : IsAdj e'
          · convert (equation42_hasSum b e' he' fun r hr => absurd hr
              (blockSize_pos_of_surjective hb r).ne').mul_right
              (partitionPrior b * hierarchyPrior E e' h) using 1
            rw [one_mul]
          · simp only [G, hierarchyPrior_eq_zero E he' h, mul_zero]
            exact hasSum_zero
        · simp only [G, partitionPrior, ite_eq_right hb, zero_mul, mul_zero]
          exact hasSum_zero
      have hinj : Function.Injective fun e : Fin n → Fin n → ℕ => (blockEdges e b, e) :=
        fun x y hxy => (Prod.ext_iff.1 hxy).2
      have hzero : ∀ p ∉ Set.range fun e : Fin n → Fin n → ℕ => (blockEdges e b, e), G p = 0 := by
        rintro ⟨e', e⟩ hp
        have hne : blockEdges e b ≠ e' := by
          rintro rfl
          exact hp ⟨e, rfl⟩
        simp only [G, ite_eq_right hne, zero_mul]
      have := (hinj.hasSum_iff hzero).2 hG
      convert this using 1
      · funext e
        simp only [Function.comp, G, hierarchyPrior, ite_true]
        ring
      · rfl

/-! ### The sum over the hierarchies

At each level above `n` groups, the partition prior sums to `1` over the partitions into
`m ∈ [1, n]` groups (Eq. (23)). A hierarchy may repeat a bijective level any number of times, so
there are infinitely many hierarchies above `n ≥ 2` groups; their total weight `S(n)` satisfies
`S(n) = ∑_m P_n(m) S(m)`, with `P_n(m)` the total prior of the partitions of `n` groups into `m`
groups, and `S(1) = 1`. By induction on `n`, `S(n) = (1 - P_n(n)) + P_n(n) S(n)`, where
`P_n(n) < 1` since the partition into one group has a positive prior; and `S(n) ≤ 1`, from the
bound `1` on the weight of the hierarchies of depth at most `d`, by induction on `d`. Hence
`S(n) = 1`. -/

/-- The number of partitions of a hierarchy. -/
private def depth : {n : ℕ} → Hierarchy n → ℕ
  | _, .top => 0
  | _, .step _ _ h => depth h + 1

/-- The hierarchies above `n ≥ 2` groups are the steps: a partition of the `n` groups into `m`
groups and a hierarchy above the `m` groups. -/
private def stepEquiv {n : ℕ} (hn : 2 ≤ n) :
    (Σ m, (Fin n → Fin m) × Hierarchy m) ≃ Hierarchy n where
  toFun x := .step hn x.2.1 x.2.2
  invFun h := match n, h, hn with
    | _, .top, h2 => absurd h2 (by decide)
    | _, .step _ b h, _ => ⟨_, b, h⟩
  left_inv _ := rfl
  right_inv h := by
    cases h with
    | top => exact absurd hn (by decide)
    | step _ b h => rfl

private theorem tsum_hierarchy_step {n : ℕ} (hn : 2 ≤ n) (F : Hierarchy n → ENNReal) :
    ∑' h, F h = ∑' m, ∑' b : Fin n → Fin m, ∑' h' : Hierarchy m, F (.step hn b h') := by
  rw [← (stepEquiv hn).tsum_eq, tsum_sigma']
  refine tsum_congr fun m => ?_
  exact tsum_prod (f := fun b h' => F (.step hn b h'))

private theorem hierarchy_one_eq_top : ∀ h : Hierarchy 1, h = .top
  | .top => rfl
  | .step hn _ _ => absurd hn (by decide)

private theorem tsum_hierarchy_one (F : Hierarchy 1 → ENNReal) : ∑' h, F h = F .top :=
  tsum_eq_single _ fun h hh => absurd (hierarchy_one_eq_top h) hh

private theorem hierarchy_zero_isEmpty : IsEmpty (Hierarchy 0) :=
  ⟨fun h => by cases h with | step hn _ _ => exact absurd hn (by decide)⟩

/-- No partition of `n ≥ 1` objects into `m ∉ [1, n]` groups has positive prior. -/
private theorem sum_partitionPrior_eq_zero {n m : ℕ} (hn : 1 ≤ n) (hm : m ∉ Icc 1 n) :
    ∑ b : Fin n → Fin m, partitionPrior b = 0 := by
  refine sum_eq_zero fun b _ => ?_
  have hm0 : 0 < m := Fin.pos (b ⟨0, hn⟩)
  have hb : ¬ Function.Surjective b := fun hb => hm (mem_Icc.2 ⟨hm0, by
    simpa using Fintype.card_le_of_surjective b hb⟩)
  rw [partitionPrior, ite_eq_right hb]

/-- The total prior of the partitions of `n ≥ 1` objects, over all numbers of groups, is `1`
(Eq. (23)). -/
private theorem tsum_ofReal_sum_partitionPrior {n : ℕ} (hn : 1 ≤ n) :
    ∑' m, ENNReal.ofReal (∑ b : Fin n → Fin m, partitionPrior b) = 1 := by
  rw [tsum_eq_sum (s := Icc 1 n) fun m hm => by rw [sum_partitionPrior_eq_zero hn hm,
    ENNReal.ofReal_zero], ← ENNReal.ofReal_sum_of_nonneg fun m _ =>
    sum_nonneg fun b _ => partitionPrior_nonneg b, equation23_sum hn, ENNReal.ofReal_one]

private theorem ofReal_levelsWeight_step {n m : ℕ} (hn : 2 ≤ n) (b : Fin n → Fin m)
    (h : Hierarchy m) :
    ENNReal.ofReal (levelsWeight (.step hn b h)) =
      ENNReal.ofReal (partitionPrior b) * ENNReal.ofReal (levelsWeight h) :=
  ENNReal.ofReal_mul (partitionPrior_nonneg b)

private theorem tsum_ofReal_partitionPrior {n m : ℕ} :
    ∑' b : Fin n → Fin m, ENNReal.ofReal (partitionPrior b) =
      ENNReal.ofReal (∑ b : Fin n → Fin m, partitionPrior b) := by
  rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun b _ => partitionPrior_nonneg b]

/-- The hierarchies of depth at most `d` above any number of groups weigh at most `1`. -/
private theorem tsum_levelsWeight_depth_le_one (d : ℕ) : ∀ n : ℕ,
    ∑' h : Hierarchy n, (if depth h ≤ d then ENNReal.ofReal (levelsWeight h) else 0) ≤ 1 := by
  induction d with
  | zero =>
    intro n
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
    · have := hierarchy_zero_isEmpty
      simp
    · rw [tsum_hierarchy_one]
      simp [depth, levelsWeight]
    · rw [tsum_hierarchy_step hn]
      simp [depth]
  | succ d ih =>
    intro n
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
    · have := hierarchy_zero_isEmpty
      simp
    · rw [tsum_hierarchy_one]
      simp [depth, levelsWeight]
    · rw [tsum_hierarchy_step hn]
      calc ∑' m, ∑' b : Fin n → Fin m, ∑' h' : Hierarchy m,
            (if depth (.step hn b h') ≤ d + 1 then
              ENNReal.ofReal (levelsWeight (.step hn b h')) else 0)
          = ∑' m, ∑' b : Fin n → Fin m, ENNReal.ofReal (partitionPrior b) *
              ∑' h' : Hierarchy m,
                (if depth h' ≤ d then ENNReal.ofReal (levelsWeight h') else 0) := by
            refine tsum_congr fun m => tsum_congr fun b => ?_
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun h' => ?_
            simp only [depth, add_le_add_iff_right, ofReal_levelsWeight_step, mul_ite, mul_zero]
        _ ≤ ∑' m, ∑' b : Fin n → Fin m, ENNReal.ofReal (partitionPrior b) * 1 :=
            tsum_le_tsum fun m => tsum_le_tsum fun b => by gcongr; exact ih m
        _ = 1 := by
            simp only [mul_one, tsum_ofReal_partitionPrior]
            exact tsum_ofReal_sum_partitionPrior (by omega)

/-- The hierarchies above any number of groups weigh at most `1`. -/
private theorem tsum_levelsWeight_le_one (n : ℕ) :
    ∑' h : Hierarchy n, ENNReal.ofReal (levelsWeight h) ≤ 1 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ h ∈ s, ENNReal.ofReal (levelsWeight h)
      = ∑ h ∈ s, (if depth h ≤ s.sup depth then ENNReal.ofReal (levelsWeight h) else 0) :=
        sum_congr rfl fun h hh => (ite_eq_left (le_sup hh)).symm
    _ ≤ ∑' h, (if depth h ≤ s.sup depth then ENNReal.ofReal (levelsWeight h) else 0) :=
        sum_le_tsum s
    _ ≤ 1 := tsum_levelsWeight_depth_le_one _ n

/-- A solution `S ≤ 1` of `S = a + q S` with `a + q = 1` and `a ≠ 0` is `1`. -/
private theorem eq_one_of_eq_add_mul {S a q : ENNReal} (hS : S ≤ 1) (ha : a ≠ 0)
    (haq : a + q = 1) (h : S = a + q * S) : S = 1 := by
  have hS' : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hS
  have ha' : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (haq ▸ le_self_add)
  have hq' : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (haq ▸ le_add_self)
  have h1 : S.toReal = a.toReal + q.toReal * S.toReal := by
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_add ha' (ENNReal.mul_ne_top hq' hS'), ← h]
  have h2 : a.toReal + q.toReal = 1 := by
    rw [← ENNReal.toReal_add ha' hq', haq, ENNReal.toReal_one]
  have hpos : 0 < a.toReal := ENNReal.toReal_pos ha ha'
  have h3 : a.toReal * (S.toReal - 1) = 0 := by linear_combination h1 + S.toReal * h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 hpos.ne'
  · exact (ENNReal.toReal_eq_one_iff S).1 (by linarith)

/-- The hierarchies above `n ≥ 1` groups weigh `1`. -/
private theorem tsum_levelsWeight_eq_one (n : ℕ) (hn : 1 ≤ n) :
    ∑' h : Hierarchy n, ENNReal.ofReal (levelsWeight h) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
    · rw [tsum_hierarchy_one]
      simp [levelsWeight]
    · set p : ℕ → ENNReal := fun m => ENNReal.ofReal (∑ b : Fin n → Fin m, partitionPrior b)
      have hstep : ∑' h : Hierarchy n, ENNReal.ofReal (levelsWeight h) =
          ∑ m ∈ Icc 1 n, p m * ∑' h : Hierarchy m, ENNReal.ofReal (levelsWeight h) := by
        rw [tsum_hierarchy_step hn2, tsum_eq_sum (s := Icc 1 n) fun m hm => ?_]
        · refine sum_congr rfl fun m _ => ?_
          simp only [ofReal_levelsWeight_step, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
            tsum_ofReal_partitionPrior, p]
        · simp only [ofReal_levelsWeight_step, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
            tsum_ofReal_partitionPrior, sum_partitionPrior_eq_zero hn hm, ENNReal.ofReal_zero,
            zero_mul]
      have htot : ∑ m ∈ Icc 1 n, p m = 1 := by
        rw [← tsum_ofReal_sum_partitionPrior hn]
        exact (tsum_eq_sum fun m hm => by
          simp only [p, sum_partitionPrior_eq_zero hn hm, ENNReal.ofReal_zero]).symm
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [sum_Icc_succ_top (by omega)] at hstep htot
      rw [sum_congr rfl fun m hm => by rw [ih m (by simp at hm; omega) (mem_Icc.1 hm).1, mul_one]]
        at hstep
      have hp1 : p 1 ≠ 0 := by
        have hpp := partitionPrior_pos_of_surjective
          (fun r : Fin 1 => ⟨⟨0, by omega⟩, Subsingleton.elim _ _⟩ :
            Function.Surjective (fun _ : Fin (n' + 1) => (0 : Fin 1))) hn
        refine (ENNReal.ofReal_pos.2 ?_).ne'
        exact lt_of_lt_of_le hpp (single_le_sum (fun b _ => partitionPrior_nonneg b) (mem_univ _))
      have ha : ∑ m ∈ Icc 1 n', p m ≠ 0 := fun h0 =>
        hp1 ((sum_eq_zero_iff.1 h0) 1 (mem_Icc.2 ⟨le_rfl, by omega⟩))
      exact eq_one_of_eq_add_mul (tsum_levelsWeight_le_one _) ha htot hstep

/-- The prior of the hierarchies above `n ≥ 1` groups is a probability distribution. -/
private theorem hasSum_levelsWeight {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun h : Hierarchy n => levelsWeight h) 1 := by
  have h2 : HasSum (fun h : Hierarchy n => ((levelsWeight h).toNNReal : ENNReal))
      ((1 : NNReal) : ENNReal) := by
    rw [ENNReal.coe_one, ← tsum_levelsWeight_eq_one n hn]
    exact CompleteLattice.summable.hasSum
  have h3 := NNReal.hasSum_coe.2 (ENNReal.hasSum_coe.1 h2)
  simpa [Real.coe_toNNReal _ (levelsWeight_nonneg _)] using h3

/-! ## The levels of the configuration model, and the level with one group -/

/-- The levels of the configuration model telescope: `Ω(e_l) = Ξ(e_l)`, so the product of the
ratios `Ξ(e_{l-1})/Ω(e_l)` above a matrix `e` is `Ξ(e)/Ξ(e_L)`, where `e_L` is the matrix of one
group with the total `T = ∑_rs e_rs`, and `Ξ(e_L) = T!/T!!`. -/
private theorem configChain_mul {n : ℕ} (h : Hierarchy n) :
    ∀ e : Fin n → Fin n → ℕ,
      configChain e h * (((∑ r, ∑ s, e r s)! : ℝ) / ((∑ r, ∑ s, e r s)‼ : ℝ)) = xi e := by
  induction h with
  | top =>
    intro e
    simp [configChain, xi, degree]
  | step hn b h ih =>
    intro e
    rw [configChain, mul_assoc, ← sum_sum_blockEdges e b, ih, omega_eq_xi,
      div_mul_cancel₀ _ (zero_lt_xi _).ne']

/-- The one-level hierarchy, all the `B` groups in one group: the uniform multigraph SBM of the
`B` groups given their total `2E` is the uniform prior of Eq. (40), and the partition into one
group has the prior `1/B`. -/
private theorem hierarchyPrior_oneLevel (E : ℕ) (hB : 2 ≤ B) (e : Fin B → Fin B → ℕ) :
    hierarchyPrior E e (.step hB (fun _ => (0 : Fin 1)) .top) = edgePriorUniform E e / B := by
  have hsize : blockSize (fun _ : Fin B => (0 : Fin 1)) 0 = B := by simp [blockSize]
  have hedges : blockEdges e (fun _ : Fin B => (0 : Fin 1)) 0 0 = ∑ r, ∑ s, e r s := by
    simp [blockEdges]
  have hsurj : Function.Surjective (fun _ : Fin B => (0 : Fin 1)) :=
    fun r => ⟨⟨0, by omega⟩, Subsingleton.elim _ _⟩
  have hpp : partitionPrior (fun _ : Fin B => (0 : Fin 1)) = (B : ℝ)⁻¹ := by
    rw [partitionPrior, ite_eq_left hsurj]
    simp only [Fin.prod_univ_one, hsize, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
      div_one]
    rw [div_self (by positivity), one_div]
  have hIoi : Ioi (0 : Fin 1) = ∅ := by decide
  simp only [hierarchyPrior, multigraphSBM, edgePriorUniform, Fin.prod_univ_one, hIoi,
    prod_empty, one_mul, hsize, hedges, hpp]
  by_cases hadj : IsAdj e <;> by_cases hs : ∑ r, ∑ s, e r s = 2 * E
  · rw [ite_eq_left hadj, ite_eq_left hs, ite_eq_left ⟨hadj, hs⟩, hs,
      Nat.mul_div_cancel_left E two_pos, mul_one, div_eq_mul_inv]
  all_goals simp [hadj, hs]

/-- With `B ≥ 1` groups and a network with `E` edges, the prior of Eq. (40) is positive at the
edge counts of the network. -/
private theorem edgePriorUniform_pos {A : Fin N → Fin N → ℕ} (hA : IsAdj A) (b : Fin N → Fin B)
    (hB : 1 ≤ B) : 0 < edgePriorUniform (numEdges A) (blockEdges A b) := by
  rw [edgePriorUniform, ite_eq_left ⟨isAdj_blockEdges_of_isAdj hA b, by
    rw [sum_sum_blockEdges, sum_sum_eq_two_mul_numEdges hA]⟩]
  have h2 : 0 < B * (B + 1) / 2 := Nat.div_pos (Nat.mul_le_mul hB (by omega : 2 ≤ B + 1)) two_pos
  exact inv_pos.2 (by exact_mod_cast (Nat.multichoose_pos h2 _))

/-- The flat joint is positive at a network, a partition into nonempty groups, and the number of
edges of the network. -/
private theorem flatJoint_pos (kind : DegreePriorKind) {A : Fin N → Fin N → ℕ} (hA : IsAdj A)
    {b : Fin N → Fin B} (hb : Function.Surjective b) (hN : 1 ≤ N) :
    0 < flatJoint kind (numEdges A) A b := by
  have hL : likelihood (degree A) (blockEdges A b) b A = xi A / omega (blockEdges A b) := by
    rw [equation3, ite_eq_left ⟨hA, rfl, rfl⟩]
  rw [flatJoint, hL]
  exact mul_pos (mul_pos (mul_pos (div_pos (zero_lt_xi A) (by rw [omega_eq_xi]; exact zero_lt_xi _))
    (degreePrior_pos_of_surjective kind hb (degreesFit_blockEdges A b)))
    (edgePriorUniform_pos hA b (Fin.pos (b ⟨0, hN⟩)))) (partitionPrior_pos_of_surjective hb hN)

/-! ## The flat and the hierarchical models -/

/-- **Eq. (4)** (`peixoto2017:eq:joint`). The flat model is a probability distribution: summed
over the partitions into any number `B ≤ N` of groups and over the multigraphs, its joint is 1. -/
theorem equation4_hasSum (hN : 1 ≤ N) (kind : DegreePriorKind) (E : ℕ) :
    HasSum (fun x : (B : Fin (N + 1)) × (Fin N → Fin B) × (Fin N → Fin N → ℕ) =>
      flatJoint kind E x.2.2 x.2.1) 1 := by
  have hJ0 : ∀ {B : ℕ} (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B), 0 ≤ flatJoint kind E A b :=
    fun A b => mul_nonneg (mul_nonneg (mul_nonneg (likelihood_nonneg _ _ _ _)
      (degreePrior_nonneg _ _ _ _)) (edgePriorUniform_nonneg _ _)) (partitionPrior_nonneg _)
  refine hasSum_sigma_nonneg (g := fun B : Fin (N + 1) => ∑ b : Fin N → Fin B, partitionPrior b)
    (fun x => hJ0 _ _) (fun B => ?_) ?_
  · refine hasSum_prod_nonneg (g := fun b => partitionPrior b) (fun x => hJ0 _ _) (fun b => ?_)
      (hasSum_fintype _)
    by_cases hb : Function.Surjective b
    · have hB : 1 ≤ (B : ℕ) := Fin.pos (b ⟨0, hN⟩)
      convert hasSum_bottom kind hb (fun e => edgePriorUniform E e * partitionPrior b)
        (fun e => mul_nonneg (edgePriorUniform_nonneg E e) (partitionPrior_nonneg b))
        (fun e he => by simp only [edgePriorUniform, he, false_and, ite_false, zero_mul])
        ((equation40_hasSum hB E).mul_right (partitionPrior b)) using 1
      · funext A
        simp only [flatJoint]
        ring
      · rw [one_mul]
    · simp only [flatJoint, partitionPrior, ite_eq_right hb, mul_zero]
      exact hasSum_zero
  · -- the partitions into `B ∈ [1, N]` groups (Eq. (23))
    have hsum : ∑ B : Fin (N + 1), ∑ b : Fin N → Fin B, partitionPrior b = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun B => ∑ b : Fin N → Fin B, partitionPrior b),
        ← equation23_sum hN]
      refine (sum_subset (fun B hB => mem_range.2 (by simp at hB; omega)) fun B hB hB' =>
        sum_partitionPrior_eq_zero hN hB').symm
    rw [← hsum]
    exact hasSum_fintype _

/-- **Eq. (44)** (`peixoto2017:eq:full_joint`). The hierarchical model is a probability
distribution: summed over the bottom partition, the hierarchies above it and the multigraphs, its
joint is 1. The sum runs over the hierarchies of every depth, with no prior on the depth: above
`B ≥ 1` groups, the products of the partition priors of the levels sum to `1` over all the
hierarchies, whatever their depth. The prior `P(L) = 1/L_max` of Sec. III D contributes only a
constant factor to the posterior (`sec3d_depthPrior`). -/
theorem equation44_hasSum (hN : 1 ≤ N) (kind : DegreePriorKind) (E : ℕ) :
    HasSum (fun x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B × (Fin N → Fin N → ℕ) =>
      nestedJoint kind E x.2.2.2 x.2.1 x.2.2.1) 1 := by
  have hJ0 : ∀ {B : ℕ} (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (h : Hierarchy B),
      0 ≤ nestedJoint kind E A b h :=
    fun A b h => mul_nonneg (mul_nonneg (mul_nonneg (likelihood_nonneg _ _ _ _)
      (degreePrior_nonneg _ _ _ _)) (partitionPrior_nonneg _)) (hierarchyPrior_nonneg _ _ _)
  refine hasSum_sigma_nonneg (g := fun B => ∑ b : Fin N → Fin B, partitionPrior b)
    (fun x => hJ0 _ _ _) (fun B => ?_) ?_
  · refine hasSum_prod_nonneg (g := fun b => partitionPrior b) (fun x => hJ0 _ _ _) (fun b => ?_)
      (hasSum_fintype _)
    refine hasSum_prod_nonneg (g := fun h => partitionPrior b * levelsWeight h)
      (fun x => hJ0 _ _ _) (fun h => ?_) ?_
    · -- the network, the degrees and the edge counts of every level
      by_cases hb : Function.Surjective b
      · convert hasSum_bottom kind hb (fun e => partitionPrior b * hierarchyPrior E e h)
          (fun e => mul_nonneg (partitionPrior_nonneg b) (hierarchyPrior_nonneg E e h))
          (fun e he => by rw [hierarchyPrior_eq_zero E he h, mul_zero])
          ((hasSum_hierarchyPrior E h).mul_left (partitionPrior b)) using 1
        funext A
        simp only [nestedJoint]
        ring
      · simp only [nestedJoint, partitionPrior, ite_eq_right hb, mul_zero, zero_mul]
        exact hasSum_zero
    · -- the hierarchies above the bottom partition
      by_cases hb : Function.Surjective b
      · have hB : 1 ≤ B := Fin.pos (b ⟨0, hN⟩)
        simpa only [mul_one] using (hasSum_levelsWeight hB).mul_left (partitionPrior b)
      · simp only [partitionPrior, ite_eq_right hb, zero_mul]
        exact hasSum_zero
  · -- the partitions into `B ∈ [1, N]` groups (Eq. (23))
    rw [← equation23_sum hN]
    exact hasSum_sum_of_ne_finset_zero fun B hB => sum_partitionPrior_eq_zero hN hB

/-- **Sec. III D** (`peixoto2017:sec3d:telescope`). Generating every level with the configuration
likelihood of Eq. (3) gives `Ξ(A)/Ω(e_L)` with `e_L = 2E` at the top: all the levels in between
cancel, and the result does not depend on the partitions. -/
theorem sec3d_telescope (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (h : Hierarchy N) :
    configChain A h * ((2 * numEdges A)! : ℝ) = xi A * ((2 * numEdges A)‼ : ℝ) := by
  rw [← sum_sum_eq_two_mul_numEdges hA, ← configChain_mul h A, mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

/-- **Sec. III D** (`peixoto2017:sec3d:L1`). A hierarchy with one level above the `B ≥ 2` groups
(all of them in one group) gives the flat model with the uniform edge prior of Eq. (40), times the
prior `1/B` of that top partition. The paper's indices of the levels are inconsistent (module
docstring); with `B_L = 1` enforced, its `L = 1` is read as this hierarchy, which has depth `L = 2`
in the convention of `Hierarchy.numLevels` (`L = numLevels + 1`). -/
theorem sec3d_oneLevel (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (hB : 2 ≤ B) :
    nestedJoint kind E A b (.step hB (fun _ => 0) .top) = flatJoint kind E A b / B := by
  rw [nestedJoint, hierarchyPrior_oneLevel E hB, flatJoint]
  ring

/-- **Sec. III D** (`peixoto2017:sec3d:L1`). With one group, the hierarchical and flat models
coincide: the hierarchy above the bottom partition is empty, depth `L = 1` with `B_1 = 1`. -/
theorem sec3d_oneGroup (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin 1) : nestedJoint kind E A b .top = flatJoint kind E A b := by
  rw [nestedJoint, hierarchyPrior_top_eq, flatJoint]
  ring

/-- **Sec. III E** (`peixoto2017:sec3e:flat`). The paper states that the non-hierarchical model is
recovered by a hierarchy with one level, `L = 1` (Sec. III E). In the reading of the levels that
this library takes (each upper partition carries its own prior, Eq. (43), up to the top partition
into one group), the edge prior of Eq. (40) is recovered (`sec3d_oneLevel`) but the top partition
contributes the factor `1/B`, so the hierarchical joint is not the flat joint: for two nodes joined
by one edge, each in its own group, with any prior of the degrees, the flat joint is positive and
the hierarchical one is half of it. The flat joint is positive by Eq. (3), as `Ξ(A)/Ω(e)` with
`Ω(e) = Ξ(e) > 0`, and by the positivity of the priors; the factor `1/2` is that of
`sec3d_oneLevel` with `B = 2`. -/
theorem sec3d_oneLevel_ne (kind : DegreePriorKind) :
    flatJoint kind 1 (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ) (id : Fin 2 → Fin 2) ≠ 0 ∧
      nestedJoint kind 1 (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ) (id : Fin 2 → Fin 2)
          (.step le_rfl (fun _ => 0) .top) ≠
        flatJoint kind 1 (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ) (id : Fin 2 → Fin 2) := by
  have hA : IsAdj (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ) := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> exact ⟨0, rfl⟩
  have hE : numEdges (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ) = 1 := by
    simp [numEdges, Fin.sum_univ_two]
  have hpos := flatJoint_pos kind hA Function.surjective_id (by norm_num)
  rw [hE] at hpos
  refine ⟨hpos.ne', ?_⟩
  rw [sec3d_oneLevel kind 1 _ _ le_rfl]
  push_cast
  intro h
  linarith

/-! ## The prior of the depth -/

/-- The number of partitions of a hierarchy, `0` for `top`. Above the bottom partition of the
nodes, a hierarchy `h` gives a nested model of depth `L = h.numLevels + 1` (the paper's `L`, with
`B_L = 1`). -/
def Hierarchy.numLevels : {n : ℕ} → Hierarchy n → ℕ
  | _, .top => 0
  | _, .step _ _ h => h.numLevels + 1

/-- The posterior of a joint `P` on a type of states: `P(x) / ∑_y P(y)` (Eqs. (5)-(6)). -/
noncomputable def normalizedPosterior {α : Type*} (P : α → ℝ) (x : α) : ℝ :=
  P x / ∑' y, P y

open scoped Classical in
/-- The joint of the hierarchical model with the prior `P(L) = 1/L_max` on the depth
`L ∈ [1, L_max]` (Sec. III D), as a function of the nested state: the number `B` of groups at the
bottom, the bottom partition and the hierarchy above it. -/
noncomputable def nestedJointWithDepth (kind : DegreePriorKind) (E Lmax : ℕ)
    (A : Fin N → Fin N → ℕ) (x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B) : ℝ :=
  (if x.2.2.numLevels + 1 ≤ Lmax then ((Lmax : ℝ))⁻¹ else 0) * nestedJoint kind E A x.2.1 x.2.2

open scoped Classical in
/-- **Sec. III D** (`peixoto2017:sec3d:depthprior`). The noninformative prior `P(L) = 1/L_max` on
the depth contributes only a constant factor: the posterior of the nested states with it equals
the posterior of the model without it, on the hierarchies of depth at most `L_max`. -/
theorem sec3d_depthPrior (kind : DegreePriorKind) (E Lmax : ℕ) (A : Fin N → Fin N → ℕ)
    (x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B) :
    normalizedPosterior (nestedJointWithDepth kind E Lmax A) x =
      normalizedPosterior (fun y : (B : ℕ) × (Fin N → Fin B) × Hierarchy B =>
        if y.2.2.numLevels + 1 ≤ Lmax then nestedJoint kind E A y.2.1 y.2.2 else 0) x := by
  have hfun : nestedJointWithDepth kind E Lmax A = fun y => ((Lmax : ℝ))⁻¹ *
      (if y.2.2.numLevels + 1 ≤ Lmax then nestedJoint kind E A y.2.1 y.2.2 else 0) := by
    funext y
    rw [nestedJointWithDepth]
    split_ifs <;> simp
  rw [normalizedPosterior, normalizedPosterior, hfun, tsum_mul_left]
  rcases Nat.eq_zero_or_pos Lmax with rfl | hL
  · simp
  · exact mul_div_mul_left _ _ (inv_ne_zero (by exact_mod_cast hL.ne'))

/-! ## The joint written out, Eq. (45) -/

open scoped Classical in
/-- The factor of one upper level in Eq. (45), for the matrix `e` of edge counts between the `n`
groups of the level below and the partition `b` of them into `m` groups: the uniform multigraph
SBM `∏_{r<s} ((n_r n_s  e'_rs))⁻¹ ∏_r ((n_r(n_r+1)/2  e'_rr/2))⁻¹` (Eq. (42)), `e' = ê(e, b)`,
times the partition prior `∏_r n_r! / n! ⋅ C(n - 1, m - 1)⁻¹ ⋅ 1/n` (Eq. (23) with `N → n`,
`B → m`), zero when a group of `b` is empty (the paper's `B_l` counts nonempty groups). -/
noncomputable def eq45LevelFactor {n m : ℕ} (e : Fin n → Fin n → ℕ) (b : Fin n → Fin m) : ℝ :=
  if Function.Surjective b then
    (∏ r, ∏ s ∈ Ioi r,
        ((Nat.multichoose (blockSize b r * blockSize b s) (blockEdges e b r s) : ℕ) : ℝ)⁻¹) *
      (∏ r, ((Nat.multichoose (blockSize b r * (blockSize b r + 1) / 2)
        (blockEdges e b r r / 2) : ℕ) : ℝ)⁻¹) *
      ((∏ r, ((blockSize b r)! : ℝ)) / (n ! : ℝ) * ((n - 1).choose (m - 1) : ℝ)⁻¹ * (n : ℝ)⁻¹)
  else 0

/-- The product over the upper levels in Eq. (45): for the matrix `e` of edge counts between the
`n` groups of a level and the hierarchy `h` above them, the product of `eq45LevelFactor` over the
partitions of `h`. -/
noncomputable def eq45Levels : {n : ℕ} → (Fin n → Fin n → ℕ) → Hierarchy n → ℝ
  | _, _, .top => 1
  | _, e, .step _ b h => eq45LevelFactor e b * eq45Levels (blockEdges e b) h

/-- The upper levels written out (Eq. (45)): the prior of a hierarchy above edge counts `e` of a
multigraph with `2E` half-edges is the product of the factors of its levels. -/
private theorem hierarchyPrior_eq_eq45Levels (E : ℕ) :
    ∀ {n : ℕ} (h : Hierarchy n) (e : Fin n → Fin n → ℕ), IsAdj e →
      ∑ r, ∑ s, e r s = 2 * E → hierarchyPrior E e h = eq45Levels e h
  | _, .top, e, _, hs => by
      simp only [hierarchyPrior, eq45Levels]
      rw [ite_eq_left]
      simpa using hs
  | _, .step _ b h, e, he, hs => by
      rw [hierarchyPrior, eq45Levels,
        hierarchyPrior_eq_eq45Levels E h _ (isAdj_blockEdges_of_isAdj he b)
          (by rw [sum_sum_blockEdges]; exact hs)]
      congr 1
      simp only [multigraphSBM, ite_eq_left he, partitionPrior, eq45LevelFactor]
      split_ifs
      · simp only [div_eq_mul_inv, mul_assoc]
      · simp

/-- **Eqs. (44)-(45)** (`peixoto2017:eq:full_joint_big`). The joint of the hierarchical
DC-SBM with the degree prior of Eqs. (27)-(29) is the explicit product of Eq. (45), for a network
`A` with `E` edges, a bottom partition `b` into nonempty groups and every hierarchy above it:
`∏_i k_i! ∏_{r<s} e_rs! ∏_r e_rr!! / (∏_r e_r! ∏_{i<j} A_ij! ∏_i A_ii!!)` times
`∏_r ∏_k η_k^r! / n_r! ⋅ q(e_r, n_r)⁻¹` times, for each partition, its factors of Eqs. (42) and
(23). In the paper's printed product the level `l` pairs the sizes `n^l` with the counts `e^{l+1}`
(the first reading of the levels, described in the module docstring); here the bottom partition
carries only its partition prior, and each upper partition `b_l` the multigraph factor with the
sizes of its groups and the counts `e_l` between them. -/
theorem equation45 (E : ℕ) (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (hE : numEdges A = E)
    (b : Fin N → Fin B) (hb : Function.Surjective b) (h : Hierarchy B) :
    let k := degree A
    let e := blockEdges A b
    let n := blockSize b
    nestedJoint .distributed E A b h =
      (∏ i, ((k i)! : ℝ)) * (∏ r, ∏ s ∈ Ioi r, ((e r s)! : ℝ)) * (∏ r, ((e r r)‼ : ℝ)) /
          ((∏ r, ((edgeTotal e r)! : ℝ)) * (∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) *
            ∏ i, ((A i i)‼ : ℝ)) *
        (∏ r, (∏ d ∈ range (edgeTotal e r + 1), ((degreeCount k b r d)! : ℝ)) / ((n r)! : ℝ) *
          (restrictedPartitionCount (edgeTotal e r) (n r) : ℝ)⁻¹) *
        ((∏ r, ((n r)! : ℝ)) / (N ! : ℝ) * ((N - 1).choose (B - 1) : ℝ)⁻¹ * (N : ℝ)⁻¹) *
        eq45Levels e h := by
  dsimp only
  have hL : likelihood (degree A) (blockEdges A b) b A = xi A / omega (blockEdges A b) := by
    rw [equation3, ite_eq_left ⟨hA, rfl, rfl⟩]
  rw [nestedJoint, hL, degreePrior, ite_eq_left (degreesFit_blockEdges A b), partitionPrior,
    ite_eq_left hb, hierarchyPrior_eq_eq45Levels E h _ (isAdj_blockEdges_of_isAdj hA b)
      (by rw [sum_sum_blockEdges, sum_sum_eq_two_mul_numEdges hA, hE])]
  have h1 : xi A / omega (blockEdges A b) =
      (∏ i, ((degree A i)! : ℝ)) * (∏ r, ∏ s ∈ Ioi r, ((blockEdges A b r s)! : ℝ)) *
        (∏ r, ((blockEdges A b r r)‼ : ℝ)) /
        ((∏ r, ((edgeTotal (blockEdges A b) r)! : ℝ)) * (∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) *
          ∏ i, ((A i i)‼ : ℝ)) := by
    rw [xi, omega, div_div_div_eq, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [h1]
  simp only [div_eq_mul_inv]

/-! ## The locality of a node move, Sec. III E -/

/-- **Sec. III E** (`peixoto2017:sec3e:locality`). Moving node `i` from group `r` to group `s`
changes only the entries `ê_tu` with `t ∈ {r, s}` and `u` the group of a neighbour of `i` (or `r`,
`s`), or symmetrically: the rows and columns of `r` and `s`, at the groups of `i`'s neighbours.
The statement is about the edge counts `ê` of the bottom level; the factors of the upper levels
are not covered. -/
theorem sec3e_locality_edges (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (i : Fin N) (r s : Fin B) (hr : b i = r) (t u : Fin B)
    (htu : blockEdges A (Function.update b i s) t u ≠ blockEdges A b t u) :
    ((t = r ∨ t = s) ∧ (u = r ∨ u = s ∨ ∃ j, A i j ≠ 0 ∧ b j = u)) ∨
      ((u = r ∨ u = s) ∧ (t = r ∨ t = s ∨ ∃ j, A i j ≠ 0 ∧ b j = t)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  -- every term `A_xy` whose membership in `(t, u)` changes vanishes
  have key : ∀ x y, ¬ ((Function.update b i s x = t ∧ Function.update b i s y = u) ↔
      (b x = t ∧ b y = u)) → A x y = 0 := by
    intro x y hne
    by_cases hx : x = i
    · subst hx
      by_cases hy : y = x
      · subst hy
        exfalso
        apply hne
        rw [Function.update_self, hr]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact absurd rfl (h1 (Or.inr rfl)).2.1
        · rintro ⟨rfl, rfl⟩
          exact absurd rfl (h1 (Or.inl rfl)).1
      · rw [Function.update_self, Function.update_of_ne hy, hr] at hne
        by_cases hby : b y = u
        · by_contra hA0
          have ht : t = r ∨ t = s := by
            by_contra h
            push Not at h
            exact hne ⟨fun h' => absurd h'.1.symm h.2, fun h' => absurd h'.1.symm h.1⟩
          exact (h1 ht).2.2 y hA0 hby
        · exact absurd ⟨fun h => absurd h.2 hby, fun h => absurd h.2 hby⟩ hne
    · by_cases hy : y = i
      · subst hy
        rw [Function.update_of_ne hx, Function.update_self, hr] at hne
        by_cases hbx : b x = t
        · by_contra hA0
          have hu : u = r ∨ u = s := by
            by_contra h
            push Not at h
            exact hne ⟨fun h' => absurd h'.2.symm h.2, fun h' => absurd h'.2.symm h.1⟩
          exact (h2 hu).2.2 x (by rwa [hA.1]) hbx
        · exact absurd ⟨fun h => absurd h.1 hbx, fun h => absurd h.1 hbx⟩ hne
      · rw [Function.update_of_ne hx, Function.update_of_ne hy] at hne
        exact absurd Iff.rfl hne
  apply htu
  rw [blockEdges_eq_sum_ite, blockEdges_eq_sum_ite]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hiff : (Function.update b i s x = t ∧ Function.update b i s y = u) ↔
      (b x = t ∧ b y = u)
  · exact if_congr hiff rfl rfl
  · rw [key x y hiff]
    simp

/-- **Sec. III E** (`peixoto2017:sec3e:locality`). Moving one node `i` changes at most
`4 (k_i + 2)` entries of the matrix `ê` of edge counts between the groups of the bottom level,
whatever the number `B` of groups: the number of these terms to update is `O(k_i)`. -/
theorem sec3e_locality_card (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (i : Fin N) (s : Fin B) :
    #{p : Fin B × Fin B |
        blockEdges A (Function.update b i s) p.1 p.2 ≠ blockEdges A b p.1 p.2} ≤
      4 * (degree A i + 2) := by
  classical
  set R : Finset (Fin B) := {b i, s}
  set U : Finset (Fin B) := R ∪ ({j | A i j ≠ 0} : Finset (Fin N)).image b
  have hsub : ({p : Fin B × Fin B |
      blockEdges A (Function.update b i s) p.1 p.2 ≠ blockEdges A b p.1 p.2} : Finset _) ⊆
      R ×ˢ U ∪ U ×ˢ R := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    have hmem : ∀ t, (t = b i ∨ t = s ∨ ∃ j, A i j ≠ 0 ∧ b j = t) → t ∈ U := by
      rintro t (rfl | rfl | ⟨j, hj, rfl⟩)
      · simp [U, R]
      · simp [U, R]
      · exact mem_union_right _ (mem_image.2 ⟨j, by simpa using hj, rfl⟩)
    rcases sec3e_locality_edges A hA b i (b i) s rfl p.1 p.2 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine mem_union_left _ (mem_product.2 ⟨?_, hmem _ h2⟩)
      simpa [R] using h1
    · refine mem_union_right _ (mem_product.2 ⟨hmem _ h2, ?_⟩)
      simpa [R] using h1
  have hR : #R ≤ 2 := card_le_two
  have hF : #({j | A i j ≠ 0} : Finset (Fin N)) ≤ degree A i := by
    calc #({j | A i j ≠ 0} : Finset (Fin N))
        = ∑ j ∈ ({j | A i j ≠ 0} : Finset (Fin N)), 1 := card_eq_sum_ones _
      _ ≤ ∑ j ∈ ({j | A i j ≠ 0} : Finset (Fin N)), A i j :=
          sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.2 (mem_filter.1 hj).2
      _ ≤ ∑ j, A i j := sum_le_sum_of_subset (filter_subset _ _)
  have hU : #U ≤ degree A i + 2 := by
    have h1 : #U ≤ #R + #(({j | A i j ≠ 0} : Finset (Fin N)).image b) := card_union_le _ _
    have h2 := card_image_le (s := ({j | A i j ≠ 0} : Finset (Fin N))) (f := b)
    omega
  calc #({p : Fin B × Fin B |
        blockEdges A (Function.update b i s) p.1 p.2 ≠ blockEdges A b p.1 p.2} : Finset _)
      ≤ #(R ×ˢ U ∪ U ×ˢ R) := card_le_card hsub
    _ ≤ #(R ×ˢ U) + #(U ×ˢ R) := card_union_le _ _
    _ = 2 * (#R * #U) := by rw [card_product, card_product]; ring
    _ ≤ 2 * (2 * (degree A i + 2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hR hU)
    _ = 4 * (degree A i + 2) := by ring

/-- **Sec. III E** (`peixoto2017:sec3e:locality`). Moving node `i` from group `r` to group `s`
leaves the size `n_t`, the number `e_t` of half-edges and the degree counts `η^t` of every other
group `t` of the bottom level unchanged. -/
theorem sec3e_locality_groups (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N)
    (r s : Fin B) (hr : b i = r) (t : Fin B) (htr : t ≠ r) (hts : t ≠ s) :
    blockSize (Function.update b i s) t = blockSize b t ∧
      edgeTotal (blockEdges A (Function.update b i s)) t = edgeTotal (blockEdges A b) t ∧
      ∀ (k : Fin N → ℕ) (d : ℕ),
        degreeCount k (Function.update b i s) t d = degreeCount k b t d := by
  have hupd : ∀ x, Function.update b i s x = t ↔ b x = t := by
    intro x
    by_cases hx : x = i
    · subst hx
      rw [Function.update_self, hr]
      exact ⟨fun h => absurd h.symm hts, fun h => absurd h.symm htr⟩
    · rw [Function.update_of_ne hx]
  refine ⟨?_, ?_, fun k d => ?_⟩
  · simp only [blockSize, hupd]
  · rw [edgeTotal_blockEdges_eq_degreeTotal, edgeTotal_blockEdges_eq_degreeTotal]
    simp only [degreeTotal, hupd]
  · simp only [degreeCount, hupd]

end Peixoto2017
