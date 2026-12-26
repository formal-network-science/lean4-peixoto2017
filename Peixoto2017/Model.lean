module

public import Peixoto2017.Defs
import Peixoto2017.Bridges
import NetSciSbm.ForMathlib.Combinatorics.Multichoose

/-! # Peixoto 2017, Sec. II: the microcanonical DC-SBM

The numbers of pairings `Ω(e)` and `Ξ(A)` of the half-edges (Eqs. (1)-(2)), the likelihood
`P(A | k, e, b) = Ξ(A)/Ω(e)` of the multigraph of a uniformly random pairing (Eq. (3)) and its
normalization, with the facts about pairings that their proofs use: the multigraph of a pairing is
a multigraph with the degrees `k`, `Ω(e)` is `Ξ(e)` for the matrix `e` seen as a multigraph on the
groups, and `2m` half-edges are paired in `(2m - 1)!!` ways. Also the facts about the counts that
the later sections use: the edge counts between the groups of a multigraph form a multigraph, with
the same total, which is twice the number of edges; `Ξ(A)`, `((n k))` for `n > 0`, the group
sizes of a partition onto its groups and `q(k, n)` for `n > 0` are positive; and the factors of
the joints are nonnegative, the priors of the degrees and of the partition positive at a partition
onto its groups.

Also the remark of Sec. III D that the likelihood of Eq. (3) does not give the same probability to
all the multigraphs that meet the constraints. -/

@[expose] public section

namespace Peixoto2017

open Finset
open scoped Nat

variable {N B : ℕ}

/-- Node `i` has `k_i` half-edges. -/
theorem card_stub_fst (k : Fin N → ℕ) (i : Fin N) :
    #{s : Stub k | s.1 = i} = k i := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype i), Fintype.card_fin]

/-- Group `r` has `∑_{i ∈ r} k_i` half-edges. -/
theorem card_stub_block (k : Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) :
    #{s : Stub k | b s.1 = r} = degreeTotal k b r := by
  rw [card_eq_sum_card_fiberwise (f := Sigma.fst) (t := {i | b i = r})
    (fun s hs => by simpa using hs), degreeTotal]
  refine sum_congr rfl fun i hi => ?_
  rw [filter_filter, ← card_stub_fst k i]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨hi, rfl⟩

/-- The count of the pairings of a finite set with prescribed class-pair counts
(`Equiv.Perm.card_isPairing_classPairCount_mul`), for classes in `Fin n`, solved for the number
of pairings: `∏_x d_x! / (∏_{x<y} M_xy! ∏_x M_xx!!)`, `d_x` the size of class `x`. -/
private theorem card_isPairing_classPairCount_eq {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (c : S → Fin n) {M : Fin n → Fin n → ℕ} (hM : IsAdj M) (d : Fin n → ℕ)
    (hrow : ∀ x, ∑ y, M x y = d x) (hd : ∀ x, #{s | c s = x} = d x) :
    (Nat.card {σ : Equiv.Perm S //
        Equiv.Perm.IsPairing σ ∧ Equiv.Perm.classPairCount c σ = M} : ℝ) =
      (∏ x, ((d x)! : ℝ)) / ((∏ x, ∏ y ∈ Ioi x, ((M x y)! : ℝ)) * ∏ x, ((M x x)‼ : ℝ)) := by
  have h := Equiv.Perm.card_isPairing_classPairCount_mul c hM.1 hM.2
    (fun x => (hrow x).trans (hd x).symm)
  simp only [hd, filter_lt_eq_Ioi] at h
  rw [eq_div_iff (mul_pos (prod_pos fun x _ => prod_pos fun y _ => by positivity)
    (prod_pos fun x _ => by exact_mod_cast Nat.doubleFactorial_pos _)).ne', ← mul_assoc]
  exact_mod_cast h

/-- **Eq. (1)** (`peixoto2017:eq:omega`). `Ω(e)` is the number of pairings of the distinguishable
half-edges with `e_rs` pairings between groups `r` and `s`. -/
theorem equation1 (k : Fin N → ℕ) (b : Fin N → Fin B) (e : Fin B → Fin B → ℕ) (he : IsAdj e)
    (hk : DegreesFit k b e) : (numPairings k b e : ℝ) = omega e := by
  rw [numPairings_eq_card, omega]
  exact card_isPairing_classPairCount_eq (b ∘ Sigma.fst) he (edgeTotal e) (fun _ => rfl)
    fun r => (card_stub_block k b r).trans (hk r)

/-- **Eq. (2)** (`peixoto2017:eq:xi`). `Ξ(A)` is the number of pairings of the half-edges whose
multigraph is `A`. -/
theorem equation2 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) :
    (numPairingsOf (degree A) A : ℝ) = xi A := by
  rw [numPairingsOf_eq_card, xi]
  exact card_isPairing_classPairCount_eq Sigma.fst hA (degree A) (fun _ => rfl)
    (card_stub_fst (degree A))

/-- The multigraph of a pairing is a multigraph: its class-pair counts by node are symmetric with
an even diagonal (`Equiv.Perm.classPairCount_symm`, `Equiv.Perm.even_classPairCount_self`). -/
private theorem isAdj_pairingAdj_aux (k : Fin N → ℕ) {σ : Equiv.Perm (Stub k)}
    (hσ : IsPairing σ) : IsAdj (pairingAdj k σ) := by
  rw [pairingAdj_eq]
  exact ⟨Equiv.Perm.classPairCount_symm Sigma.fst hσ,
    Equiv.Perm.even_classPairCount_self Sigma.fst hσ⟩

/-- The row of node `i` in the multigraph of a permutation of the half-edges adds up to the
number `k_i` of half-edges of `i` (`Equiv.Perm.sum_classPairCount`). -/
private theorem degree_pairingAdj_aux (k : Fin N → ℕ) (σ : Equiv.Perm (Stub k)) :
    degree (pairingAdj k σ) = k := by
  funext i
  rw [degree, pairingAdj_eq, Equiv.Perm.sum_classPairCount, card_stub_fst]

/-- The edge counts between groups of a multigraph are the adjacency counts of a multigraph on the
groups: symmetric with an even diagonal, as the block counts of `Multigraph.ofAdj A` are. -/
theorem isAdj_blockEdges_of_isAdj {n m : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    (b : Fin n → Fin m) : IsAdj (blockEdges A b) := by
  refine ⟨fun r s => ?_, fun r => ?_⟩
  · rw [blockEdges_eq_ofAdj hA, blockEdges_eq_ofAdj hA]
    exact NetworkScience.Multigraph.blockEdges_comm _ _ _ _
  · rw [blockEdges_eq_ofAdj hA]
    exact NetworkScience.Multigraph.even_blockEdges_self _ _ _

/-- The number `e_r` of half-edges of group `r` is the sum of the degrees of its nodes. -/
theorem edgeTotal_blockEdges_eq_degreeTotal {n m : ℕ} (A : Fin n → Fin n → ℕ)
    (b : Fin n → Fin m) (r : Fin m) :
    edgeTotal (blockEdges A b) r = degreeTotal (degree A) b r :=
  NetworkScience.Multigraph.Directed.blockOutDegree_eq_sum ⟨A⟩ b r

/-- Merging nodes into groups keeps the total of the counts: `∑_rs ê_rs(A, b) = ∑_ij A_ij`. -/
theorem sum_sum_blockEdges {n m : ℕ} (A : Fin n → Fin n → ℕ) (b : Fin n → Fin m) :
    ∑ r, ∑ s, blockEdges A b r s = ∑ i, ∑ j, A i j :=
  NetworkScience.Multigraph.Directed.sum_blockOutDegree ⟨A⟩ b

/-- Merging the groups of `b` by `f` adds up their edge counts: `ê(A, f ∘ b) = ê(ê(A, b), f)`. -/
theorem blockEdges_comp {n m q : ℕ} (A : Fin n → Fin n → ℕ) (b : Fin n → Fin m)
    (f : Fin m → Fin q) : blockEdges A (f ∘ b) = blockEdges (blockEdges A b) f :=
  funext fun t => funext fun u => NetworkScience.Multigraph.Directed.blockEdges_comp ⟨A⟩ b f t u

/-- The handshake lemma: `∑_ij A_ij = 2E` for a multigraph with `E` edges. -/
theorem sum_sum_eq_two_mul_numEdges {n : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) :
    ∑ i, ∑ j, A i j = 2 * numEdges A := by
  have h : ∑ i, ∑ j, A i j = 2 * (NetworkScience.Multigraph.ofAdj A).numEdges := by
    rw [← NetworkScience.Multigraph.sum_adj_prod, adj_ofAdj hA, Fintype.sum_prod_type]
  rw [numEdges, h]
  omega

/-- `Ξ(A) > 0`. -/
theorem zero_lt_xi {n : ℕ} (A : Fin n → Fin n → ℕ) : 0 < xi A := by
  unfold xi
  positivity

/-- A partition onto its groups has no empty group. -/
theorem blockSize_pos_of_surjective {n m : ℕ} {b : Fin n → Fin m} (hb : Function.Surjective b)
    (r : Fin m) : 0 < blockSize b r := by
  obtain ⟨i, hi⟩ := hb r
  exact card_pos.2 ⟨i, by simp [hi]⟩

/-- `q(k, n) > 0` for `n > 0`: the partition of `k` into one part (the empty partition for
`k = 0`). -/
theorem restrictedPartitionCount_pos_of_pos (k : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < restrictedPartitionCount k n := by
  refine card_pos.2 ⟨Nat.Partition.indiscrete k, ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.Partition.indiscrete_parts hk.ne']
    simp only [Multiset.card_singleton]
    omega

/-- The degrees of a matrix fit its edge counts between groups: `∑_{i ∈ r} k̂_i(A) = ê_r(A, b)`. -/
theorem degreesFit_blockEdges (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    DegreesFit (degree A) b (blockEdges A b) := by
  intro r
  simp only [degreeTotal, edgeTotal, blockEdges, degree]
  exact (sum_comm.trans (sum_congr rfl fun i _ => sum_fiberwise univ b (A i))).symm

/-- `Ω(e) > 0`. -/
private theorem omega_pos (e : Fin B → Fin B → ℕ) : 0 < omega e :=
  div_pos (prod_pos fun r _ => by positivity)
    (mul_pos (prod_pos fun r _ => prod_pos fun s _ => by positivity)
      (prod_pos fun r _ => by exact_mod_cast Nat.doubleFactorial_pos _))

/-- The likelihood of Eq. (3) is nonnegative. -/
theorem likelihood_nonneg {n m : ℕ} (k : Fin n → ℕ) (e : Fin m → Fin m → ℕ)
    (b : Fin n → Fin m) (A : Fin n → Fin n → ℕ) : 0 ≤ likelihood k e b A := by
  unfold likelihood
  positivity

/-- Each prior of the degrees is nonnegative. -/
theorem degreePrior_nonneg (kind : DegreePriorKind) (e : Fin B → Fin B → ℕ)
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

/-- The uniform prior of the edge counts (Eq. (40)) is nonnegative. -/
theorem edgePriorUniform_nonneg (E : ℕ) (e : Fin B → Fin B → ℕ) :
    0 ≤ edgePriorUniform E e := by
  unfold edgePriorUniform
  split_ifs <;> positivity

/-- The prior of Eq. (23) is nonnegative. -/
theorem partitionPrior_nonneg {n m : ℕ} (b : Fin n → Fin m) : 0 ≤ partitionPrior b := by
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

/-- The multigraph SBM of the upper levels (Eq. (42)) is nonnegative. -/
theorem multigraphSBM_nonneg {n m : ℕ} (G : Fin n → Fin n → ℕ) (b : Fin n → Fin m) :
    0 ≤ multigraphSBM G b := by
  unfold multigraphSBM
  split_ifs <;> positivity

/-- The prior of the upper levels of a hierarchy is nonnegative. -/
theorem hierarchyPrior_nonneg (E : ℕ) :
    ∀ {n : ℕ} (e : Fin n → Fin n → ℕ) (h : Hierarchy n), 0 ≤ hierarchyPrior E e h
  | _, e, .top => by
      simp only [hierarchyPrior]
      split_ifs <;> norm_num
  | _, e, .step _ b h => by
      simp only [hierarchyPrior]
      exact mul_nonneg (mul_nonneg (multigraphSBM_nonneg e b) (partitionPrior_nonneg b))
        (hierarchyPrior_nonneg E _ h)

open scoped Classical in
/-- **Eq. (3)** (`peixoto2017:eq:model_dc`). The microcanonical likelihood is `Ξ(A)/Ω(e)` when `A`
meets the hard constraints `k̂(A) = k`, `ê(A, b) = e`, and zero otherwise. -/
theorem equation3 (k : Fin N → ℕ) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (A : Fin N → Fin N → ℕ) :
    likelihood k e b A =
      if IsAdj A ∧ degree A = k ∧ blockEdges A b = e then xi A / omega e else 0 := by
  rw [likelihood]
  split_ifs with hA
  · obtain ⟨hA, rfl, rfl⟩ := hA
    have hnum : #{σ : Equiv.Perm (Stub (degree A)) | IsPairing σ ∧
        blockEdges (pairingAdj (degree A) σ) b = blockEdges A b ∧
          pairingAdj (degree A) σ = A} = numPairingsOf (degree A) A := by
      rw [numPairingsOf]
      congr 1
      ext σ
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, by rw [h3], h3⟩
    rw [hnum, equation2 A hA,
      equation1 (degree A) b (blockEdges A b) (isAdj_blockEdges_of_isAdj hA b)
        (degreesFit_blockEdges A b)]
  · rw [div_eq_zero_iff]
    left
    norm_cast
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro σ - ⟨hσ, he, rfl⟩
    exact hA ⟨isAdj_pairingAdj_aux k hσ, degree_pairingAdj_aux k σ, he⟩

/-- **Eq. (3)** (`peixoto2017:eq:model_dc`). The microcanonical likelihood is a probability
distribution of the multigraphs. -/
theorem equation3_hasSum (k : Fin N → ℕ) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (he : IsAdj e) (hk : DegreesFit k b e) :
    HasSum (fun A : Fin N → Fin N → ℕ => likelihood k e b A) 1 := by
  classical
  set P : Finset (Equiv.Perm (Stub k)) :=
    {σ | IsPairing σ ∧ blockEdges (pairingAdj k σ) b = e} with hP
  have hlik : ∀ A,
      likelihood k e b A = (#{σ ∈ P | pairingAdj k σ = A} : ℝ) / numPairings k b e := by
    intro A
    rw [likelihood, hP, filter_filter]
    congr 3
    ext σ
    simp only [mem_filter, mem_univ, true_and, and_assoc]
  have hcard : #P = numPairings k b e := by
    rw [hP, numPairings]
  have hsum : ∑ A ∈ P.image (pairingAdj k), likelihood k e b A = 1 := by
    simp only [hlik, ← sum_div]
    rw [← Nat.cast_sum, ← card_eq_sum_card_image, hcard, div_self]
    rw [equation1 k b e he hk]
    exact (omega_pos e).ne'
  refine hsum ▸ hasSum_sum_of_ne_finset_zero fun A hA => ?_
  rw [hlik, div_eq_zero_iff]
  left
  norm_cast
  rw [card_eq_zero, filter_eq_empty_iff]
  intro σ hσ h
  exact hA (mem_image.2 ⟨σ, hσ, h⟩)

/-- **Eq. (3)** (`peixoto2017:eq:model_dc`), the construction of the model. The multigraph of a
pairing of the half-edges is a multigraph: its adjacency counts are symmetric, and each self-loop
adds 2 to the diagonal. -/
theorem isAdj_pairingAdj (k : Fin N → ℕ) {σ : Equiv.Perm (Stub k)} (hσ : IsPairing σ) :
    IsAdj (pairingAdj k σ) :=
  isAdj_pairingAdj_aux k hσ

/-- **Eq. (3)** (`peixoto2017:eq:model_dc`), the construction of the model. The node `i` of the
multigraph of a pairing has the degree `k_i`, its number of half-edges. This holds for any
permutation of the half-edges. -/
theorem degree_pairingAdj (k : Fin N → ℕ) (σ : Equiv.Perm (Stub k)) :
    degree (pairingAdj k σ) = k :=
  degree_pairingAdj_aux k σ

/-- **Eqs. (1)-(2)** (`peixoto2017:eq:omega`). `Ω(e)` is `Ξ(e)`, the number of pairings of the
matrix `e` seen as the adjacency counts of a multigraph on the groups (Sec. III D), whose degrees
are the `e_r`. -/
theorem omega_eq_xi (e : Fin B → Fin B → ℕ) : omega e = xi e :=
  rfl

open scoped Classical in
/-- **Eq. (1)** (`peixoto2017:eq:omega`), with one group. The `2m` distinguishable half-edges of a
set `S` are paired in `Ω = (2m)!/(2m)!! = (2m - 1)!!` ways. This is the count of the pairings of a
set of size `2m` of `NetworkScience` (`Equiv.Perm.card_isPairing`), which is Eq. (1) with one
group; the proof uses that count directly, not `equation1`. -/
theorem card_isPairing {S : Type*} [Fintype S] {m : ℕ} (hS : Fintype.card S = 2 * m) :
    #{σ : Equiv.Perm S | IsPairing σ} = (2 * m - 1)‼ := by
  classical
  rw [← hS, ← Equiv.Perm.card_isPairing (hS ▸ even_two_mul m), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rfl

/-- **Sec. III D** (`peixoto2017:sec3d:nonuniform`). The likelihood of Eq. (3) does not generate
the multigraphs uniformly within the constraints: two nodes with two half-edges each, in one group
(`k = (2, 2)`, `e = (4)`), give the double edge between the nodes with probability `2/3` and the
two self-loops, which meet the same constraints, with probability `1/3`. -/
theorem sec3d_nonuniform :
    let k : Fin 2 → ℕ := ![2, 2]
    let e : Fin 1 → Fin 1 → ℕ := ![![4]]
    let b : Fin 2 → Fin 1 := fun _ => 0
    let doubleEdge : Fin 2 → Fin 2 → ℕ := ![![0, 2], ![2, 0]]
    let selfLoops : Fin 2 → Fin 2 → ℕ := ![![2, 0], ![0, 2]]
    IsAdj doubleEdge ∧ IsAdj selfLoops ∧ degree doubleEdge = k ∧ degree selfLoops = k ∧
      blockEdges doubleEdge b = e ∧ blockEdges selfLoops b = e ∧
      likelihood k e b doubleEdge = 2 / 3 ∧ likelihood k e b selfLoops = 1 / 3 := by
  intro k e b doubleEdge selfLoops
  have hD : IsAdj doubleEdge := by unfold IsAdj; decide
  have hS : IsAdj selfLoops := by unfold IsAdj; decide
  have hDk : degree doubleEdge = k := by decide
  have hSk : degree selfLoops = k := by decide
  have hDe : blockEdges doubleEdge b = e := by decide
  have hSe : blockEdges selfLoops b = e := by decide
  have h0 : Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Ioi (1 : Fin 2) = ∅ := by decide
  -- `Ω(e) = 4!/4!! = 3`, `Ξ(doubleEdge) = 2! 2!/2! = 2`, `Ξ(selfLoops) = 2! 2!/(2!! 2!!) = 1`
  have hω : omega e = 3 := by
    norm_num [e, omega, edgeTotal, Nat.factorial, Nat.doubleFactorial]
  have hξD : xi doubleEdge = 2 := by
    simp [doubleEdge, xi, degree, Fin.prod_univ_two, Fin.sum_univ_two, h0, h1]
  have hξS : xi selfLoops = 1 := by
    simp [selfLoops, xi, degree, Fin.prod_univ_two, Fin.sum_univ_two, h0, h1]
  refine ⟨hD, hS, hDk, hSk, hDe, hSe, ?_, ?_⟩
  · rw [equation3, ite_eq_left ⟨hD, hDk, hDe⟩, hξD, hω]
  · rw [equation3, ite_eq_left ⟨hS, hSk, hSe⟩, hξS, hω]

end Peixoto2017
