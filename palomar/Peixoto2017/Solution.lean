module

public import Peixoto2017.Defs
public import Peixoto2017.Model
public import Peixoto2017.Inference
public import Peixoto2017.PartitionPrior
public import Peixoto2017.DegreePrior
public import Peixoto2017.Hierarchy
public import Peixoto2017.Equivalence
public import Peixoto2017.Sampling
public import Peixoto2017.Comparison
public import Peixoto2017.Resolution
public import Peixoto2017.AppendixA
public import Peixoto2017.AppendixB
public import Peixoto2017.Bridges
public import Peixoto2017.GraphTool
public import IntegerPartitions.Recurrence.Basic

/-! # Peixoto 2017: the proofs of the statements of record

Restates each theorem of `Peixoto2017.Challenge` word for word, in the namespace
`Peixoto2017Challenge`, and proves it from the library, where each has a copy of the same name in
the namespace `Peixoto2017`; the compared theorems are computed here. It is the entry point of the
library. -/

@[expose] public section


namespace Peixoto2017Challenge

open Peixoto2017 Finset
open scoped Nat

variable {N B : ℕ}

/-- **Eq. (1)** (`peixoto2017:eq:omega`). `Ω(e)` is the number of pairings of the distinguishable
half-edges with `e_rs` pairings between groups `r` and `s`. -/
theorem equation1 (k : Fin N → ℕ) (b : Fin N → Fin B) (e : Fin B → Fin B → ℕ) (he : IsAdj e)
    (hk : DegreesFit k b e) : (numPairings k b e : ℝ) = omega e :=
  Peixoto2017.equation1 k b e he hk

/-- **Eq. (2)** (`peixoto2017:eq:xi`). `Ξ(A)` is the number of pairings of the half-edges whose
multigraph is `A`. -/
theorem equation2 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) :
    (numPairingsOf (degree A) A : ℝ) = xi A :=
  Peixoto2017.equation2 A hA

open scoped Classical in
/-- **Eq. (3)** (`peixoto2017:eq:model_dc`). The microcanonical likelihood is `Ξ(A)/Ω(e)` when `A`
meets the hard constraints `k̂(A) = k`, `ê(A, b) = e`, and zero otherwise. -/
theorem equation3 (k : Fin N → ℕ) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (A : Fin N → Fin N → ℕ) :
    likelihood k e b A =
      if IsAdj A ∧ degree A = k ∧ blockEdges A b = e then xi A / omega e else 0 :=
  Peixoto2017.equation3 k e b A

/-- **Eq. (3)** (`peixoto2017:eq:model_dc`). The microcanonical likelihood is a probability
distribution of the multigraphs. -/
theorem equation3_hasSum (k : Fin N → ℕ) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (he : IsAdj e) (hk : DegreesFit k b e) :
    HasSum (fun A : Fin N → Fin N → ℕ => likelihood k e b A) 1 :=
  Peixoto2017.equation3_hasSum k e b he hk

/-- **Eqs. (7)-(10)** (`peixoto2017:eq:joint-marginal`). Whatever the priors, the sum of the joint
`P(A | k, e, b) P(k | e, b) P(e | b) P(b)` over `k` and `e` is its value at `k = k̂(A)` and
`e = ê(A, b)`. -/
theorem equation7 (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (Pk : (Fin B → Fin B → ℕ) → (Fin N → ℕ) → ℝ) (Pe : (Fin B → Fin B → ℕ) → ℝ) (Pb : ℝ) :
    HasSum (fun p : (Fin N → ℕ) × (Fin B → Fin B → ℕ) =>
        likelihood p.1 p.2 b A * Pk p.2 p.1 * Pe p.2 * Pb)
      (likelihood (degree A) (blockEdges A b) b A * Pk (blockEdges A b) (degree A) *
        Pe (blockEdges A b) * Pb) :=
  Peixoto2017.equation7 A b Pk Pe Pb

/-- **Eq. (19)** (`peixoto2017:eq:canonical_b`). The canonical prior `∏_r p_r^{n_r}` integrated
against the uniform density `(B - 1)!` on the simplex `∑_r p_r = 1` (in the coordinates of all
groups but the last) is `∏_r n_r!/N! ⋅ ((B N))⁻¹`, the product of Eqs. (16) and (17). Here the
number of groups is `B + 1`. -/
theorem equation19 (b : Fin N → Fin (B + 1)) :
    (B ! : ℝ) * ∫ x in {x : Fin B → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1},
        (∏ i, x i ^ blockSize b i.castSucc) * (1 - ∑ i, x i) ^ blockSize b (Fin.last B) =
      (∏ r, ((blockSize b r)! : ℝ)) / (N ! : ℝ) / (Nat.multichoose (B + 1) N : ℝ) :=
  Peixoto2017.equation19 b

/-- **Eq. (23)** (`peixoto2017:eq:partition_prior`). The prior of the partitions into nonempty
groups is a probability distribution over all numbers of groups `B ∈ [1, N]`. -/
theorem equation23_sum (hN : 1 ≤ N) :
    ∑ B ∈ Icc 1 N, ∑ b : Fin N → Fin B, partitionPrior b = 1 :=
  Peixoto2017.equation23_sum hN

/-- **Eqs. (24), (26), (27)-(29)** (`peixoto2017:eq:k_dist_prior`). Each prior of the degrees is
a probability distribution of the degree sequences, when every empty group has no half-edges. -/
theorem degreePrior_hasSum (kind : DegreePriorKind) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (h : ∀ r, blockSize b r = 0 → edgeTotal e r = 0) :
    HasSum (fun k : Fin N → ℕ => degreePrior kind e b k) 1 :=
  Peixoto2017.degreePrior_hasSum kind e b h

/-- **Eq. (29)** (`peixoto2017:eq:k_dist_prior`). `q(m, n)` is the number of degree counts
`η_0, …, η_m` of `n` nodes with degree sum `m`: `∑_d η_d = n`, `∑_d d η_d = m`. The paper describes
`q(m, n)` as the number of degree counts with degree sum `m` "that have at most `n` non-zero
counts", which read literally counts too much: for `m = 3`, `n = 1` it admits both `η_3 = 1` and
`η_1 = 3` (all other counts zero), while `q(3, 1) = 1`. The statement takes the degree counts of
`n` nodes, which are the restricted partitions that the paper names. -/
theorem equation29 (m n : ℕ) :
    #{η ∈ Fintype.piFinset (fun _ : Fin (m + 1) => range (n + 1)) |
        ∑ d, η d = n ∧ ∑ d : Fin (m + 1), (d : ℕ) * η d = m} = restrictedPartitionCount m n :=
  Peixoto2017.equation29 m n

/-- **Eq. (30)** (`peixoto2017:eq:q-exact`). The recurrence `q(m, n) = q(m, n - 1) + q(m - n, n)`
for `1 ≤ n ≤ m`. -/
theorem equation30 (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    restrictedPartitionCount m n =
      restrictedPartitionCount m (n - 1) + restrictedPartitionCount (m - n) n :=
  Peixoto2017.equation30 m n hn hnm

/-- **Eq. (30)** (`peixoto2017:eq:q-exact`), the boundary values: `q(0, n) = 1`, `q(m, 1) = 1` and
`q(m, 0) = 0` for `m > 0`, and `q(m, n) = q(m, m)` for `n ≥ m`. Correction of a misprint: the paper
prints `q(m, n) = 0` for `m ≤ 0` or `n ≤ 0`, which is wrong whenever `m = 0`, at `(0, 0)` too:
`q(0, n) = 1` for every `n`, the empty partition having no parts. -/
theorem equation30_boundary :
    (∀ n, restrictedPartitionCount 0 n = 1) ∧
      (∀ m, 1 ≤ m → restrictedPartitionCount m 1 = 1) ∧
      (∀ m, 1 ≤ m → restrictedPartitionCount m 0 = 0) ∧
      ∀ m n, m ≤ n → restrictedPartitionCount m n = restrictedPartitionCount m m :=
  Peixoto2017.equation30_boundary

/-- **Eq. (37)** (`peixoto2017:eq37`). Euler's recurrence `p(m) = ∑_{k ≠ 0} (-1)^{k-1} p(m -
k(3k-1)/2)` for `m ≥ 1`, the sum running over all nonzero integers `k` (the generalized pentagonal
numbers). Correction of a misprint: the paper prints the sum over `k > 0`. -/
theorem equation37 (m : ℕ) (hm : 1 ≤ m) :
    (Fintype.card (Nat.Partition m) : ℤ) =
      ∑ k ∈ (Icc (-(m : ℤ)) m).erase 0,
        if k * (3 * k - 1) / 2 ≤ m then
          (-1) ^ (k - 1).natAbs *
            (Fintype.card (Nat.Partition (m - (k * (3 * k - 1) / 2).toNat)) : ℤ)
        else 0 :=
  Peixoto2017.equation37 m hm

/-- **Eq. (40)** (`peixoto2017:eq:uniform_edge_prior`). The uniform prior of the edge counts is a
probability distribution: `((B(B+1)/2 E))` counts the symmetric matrices with even diagonal and
`∑_{rs} e_rs = 2E`. -/
theorem equation40_hasSum (hB : 1 ≤ B) (E : ℕ) :
    HasSum (fun e : Fin B → Fin B → ℕ => edgePriorUniform E e) 1 :=
  Peixoto2017.equation40_hasSum hB E

/-- **Eq. (4)** (`peixoto2017:eq:joint`). The flat model is a probability distribution: summed
over the partitions into any number `B ≤ N` of groups and over the multigraphs, its joint is 1. -/
theorem equation4_hasSum (hN : 1 ≤ N) (kind : DegreePriorKind) (E : ℕ) :
    HasSum (fun x : (B : Fin (N + 1)) × (Fin N → Fin B) × (Fin N → Fin N → ℕ) =>
      flatJoint kind E x.2.2 x.2.1) 1 :=
  Peixoto2017.equation4_hasSum hN kind E

/-- **Eq. (44)** (`peixoto2017:eq:full_joint`). The hierarchical model is a probability
distribution: summed over the bottom partition, the hierarchies above it and the multigraphs, its
joint is 1. -/
theorem equation44_hasSum (hN : 1 ≤ N) (kind : DegreePriorKind) (E : ℕ) :
    HasSum (fun x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B × (Fin N → Fin N → ℕ) =>
      nestedJoint kind E x.2.2.2 x.2.1 x.2.2.1) 1 :=
  Peixoto2017.equation44_hasSum hN kind E

/-- **Sec. III D** (`peixoto2017:sec3d:telescope`). Generating every level with the configuration
likelihood of Eq. (3) gives `Ξ(A)/Ω(e_L)` with `e_L = 2E` at the top: all the levels in between
cancel, and the result does not depend on the partitions. -/
theorem sec3d_telescope (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (h : Hierarchy N) :
    configChain A h * ((2 * numEdges A)! : ℝ) = xi A * ((2 * numEdges A)‼ : ℝ) :=
  Peixoto2017.sec3d_telescope A hA h

/-- **Sec. III D** (`peixoto2017:sec3d:L1`). A hierarchy with one level above the `B ≥ 2` groups
(all of them in one group) gives the flat model with the uniform edge prior of Eq. (40), times the
prior `1/B` of that top partition. -/
theorem sec3d_oneLevel (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (hB : 2 ≤ B) :
    nestedJoint kind E A b (.step hB (fun _ => 0) .top) = flatJoint kind E A b / B :=
  Peixoto2017.sec3d_oneLevel kind E A b hB

/-- **Sec. III D** (`peixoto2017:sec3d:L1`). With one group, the hierarchical and flat models
coincide. -/
theorem sec3d_oneGroup (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin 1) : nestedJoint kind E A b .top = flatJoint kind E A b :=
  Peixoto2017.sec3d_oneGroup kind E A b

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
        xi A :=
  Peixoto2017.equation51 A hA b hb hE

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
        ∏ i, ((degree A i)! : ℝ) :=
  Peixoto2017.equation55 A hA b hb hE

/-- **Eq. (56)** (`peixoto2017:eq56`). The marginal likelihood of option 2 is the microcanonical
likelihood (Eq. (3)) times the uniform degree prior (Eq. (26)) times the edge counts as independent
geometric variables of mean `λ̄` (Eq. (57)). -/
theorem equation56 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) :
    marginalOption2 A b =
      likelihood (degree A) (blockEdges A b) b A *
        degreePrior .uniform (blockEdges A b) b (degree A) *
        edgePriorGeometric (2 * numEdges A / ((B : ℝ) * (B + 1))) (blockEdges A b) :=
  Peixoto2017.equation56 A hA b hb hE

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`). The Metropolis-Hastings step of Eq. (77) satisfies
detailed balance with respect to any positive target, whatever the proposal. -/
theorem sec6_detailedBalance {α : Type*} (π : α → ℝ) (Q : α → α → ℝ) (hπ : ∀ x, 0 < π x)
    (hQ : ∀ x y, 0 ≤ Q x y) (x y : α) :
    π x * mhStep π Q x y = π y * mhStep π Q y x :=
  Peixoto2017.sec6_detailedBalance π Q hπ hQ x y

/-- **Eq. (80)** (`peixoto2017:eq80`). The proposal is a probability distribution over the `B`
groups and the new one. -/
theorem equation80_sum (w : Fin B → ℝ) (hw : ∑ t, w t = 1) (e : Fin B → Fin B → ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∑ s, smartProposal w e ε s = 1 :=
  Peixoto2017.equation80_sum w hw e hε

/-- **Eq. (80)** (`peixoto2017:eq80`). Every group, the new one included, is proposed with
positive probability. -/
theorem equation80_pos (w : Fin B → ℝ) (hw0 : ∀ t, 0 ≤ w t) (hw : ∑ t, w t = 1)
    (e : Fin B → Fin B → ℕ) {ε : ℝ} (hε : 0 < ε) (s : Fin (B + 1)) :
    0 < smartProposal w e ε s :=
  Peixoto2017.equation80_pos w hw0 hw e hε s

/-- **Sec. VI** (`peixoto2017:sec6:steps`). Steps 1-3 (a neighbour's group `t` with frequency
`w t`, then a uniform group with probability `ε(B+1)/(e_t + ε(B+1))`, else a group `s` with
probability `e_ts/e_t`) sample the proposal of Eq. (80). -/
theorem sec6_steps (w : Fin B → ℝ) (e : Fin B → Fin B → ℕ) {ε : ℝ} (hε : 0 < ε)
    (s : Fin (B + 1)) :
    ∑ t, w t * proposalStep e ε t s = smartProposal w e ε s :=
  Peixoto2017.sec6_steps w e hε s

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
        ∑ i, P i / (∑ j, P j) * Real.log (P i / ∑ j, P j) :=
  Peixoto2017.equation84 P hP hS

/-- Compared theorem: the partitions of 6 into at most 3 parts are 6, 5+1, 4+2, 3+3, 4+1+1,
3+2+1, 2+2+2. -/
theorem restrictedPartitionCount_six_three : restrictedPartitionCount 6 3 = 7 := by
  rw [Peixoto2017.restrictedPartitionCount_eq]
  have ea : ∀ m n : ℕ, 1 ≤ n → n ≤ m → Nat.partitionNumberAtMost m n =
      Nat.partitionNumberAtMost m (n - 1) + Nat.partitionNumberAtMost (m - n) n :=
    fun m n h1 h2 => Nat.partitionNumberAtMost_eq_add h1 h2
  have q1 : ∀ m, Nat.partitionNumberAtMost m 1 = 1 := Nat.partitionNumberAtMost_one_right
  have q0 : ∀ n, Nat.partitionNumberAtMost 0 n = 1 := Nat.partitionNumberAtMost_zero_left
  have up : ∀ m n, m ≤ n → Nat.partitionNumberAtMost m n = Nat.partitionNumberAtMost m m :=
    fun m n h => by
      rw [Nat.partitionNumberAtMost_of_le h, Nat.partitionNumberAtMost_of_le le_rfl]
  have q11 : Nat.partitionNumberAtMost 1 1 = 1 := q1 1
  have q22 : Nat.partitionNumberAtMost 2 2 = 2 := by rw [ea 2 2 (by norm_num) (by norm_num)]; simp [q1, q0]
  have q32 : Nat.partitionNumberAtMost 3 2 = 2 := by
    rw [ea 3 2 (by norm_num) (by norm_num)]; simp [q1, up 1 2 (by norm_num)]
  have q33 : Nat.partitionNumberAtMost 3 3 = 3 := by rw [ea 3 3 (by norm_num) (by norm_num)]; simp [q32, q0]
  have q42 : Nat.partitionNumberAtMost 4 2 = 3 := by rw [ea 4 2 (by norm_num) (by norm_num)]; simp [q1, q22]
  have q62 : Nat.partitionNumberAtMost 6 2 = 4 := by rw [ea 6 2 (by norm_num) (by norm_num)]; simp [q1, q42]
  rw [ea 6 3 (by norm_num) (by norm_num)]
  simp [q62, q33]

/-- Compared theorem: `p(5) = 7`. -/
theorem card_partition_five : Fintype.card (Nat.Partition 5) = 7 := by
  change Nat.partitionNumber 5 = 7
  rw [← Nat.partitionNumberAtMost_of_le (le_refl 5)]
  have ea : ∀ m n : ℕ, 1 ≤ n → n ≤ m → Nat.partitionNumberAtMost m n =
      Nat.partitionNumberAtMost m (n - 1) + Nat.partitionNumberAtMost (m - n) n :=
    fun m n h1 h2 => Nat.partitionNumberAtMost_eq_add h1 h2
  have q1 : ∀ m, Nat.partitionNumberAtMost m 1 = 1 := Nat.partitionNumberAtMost_one_right
  have q0 : ∀ n, Nat.partitionNumberAtMost 0 n = 1 := Nat.partitionNumberAtMost_zero_left
  have up : ∀ m n, m ≤ n → Nat.partitionNumberAtMost m n = Nat.partitionNumberAtMost m m :=
    fun m n h => by
      rw [Nat.partitionNumberAtMost_of_le h, Nat.partitionNumberAtMost_of_le le_rfl]
  have q11 : Nat.partitionNumberAtMost 1 1 = 1 := q1 1
  have q22 : Nat.partitionNumberAtMost 2 2 = 2 := by rw [ea 2 2 (by norm_num) (by norm_num)]; simp [q1, q0]
  have q32 : Nat.partitionNumberAtMost 3 2 = 2 := by
    rw [ea 3 2 (by norm_num) (by norm_num)]; simp [q1, up 1 2 (by norm_num)]
  have q33 : Nat.partitionNumberAtMost 3 3 = 3 := by rw [ea 3 3 (by norm_num) (by norm_num)]; simp [q32, q0]
  have q42 : Nat.partitionNumberAtMost 4 2 = 3 := by rw [ea 4 2 (by norm_num) (by norm_num)]; simp [q1, q22]
  have q52 : Nat.partitionNumberAtMost 5 2 = 3 := by rw [ea 5 2 (by norm_num) (by norm_num)]; simp [q1, q32]
  have q53 : Nat.partitionNumberAtMost 5 3 = 5 := by
    rw [ea 5 3 (by norm_num) (by norm_num)]; simp [q52, up 2 3 (by norm_num), q22]
  have q54 : Nat.partitionNumberAtMost 5 4 = 6 := by
    rw [ea 5 4 (by norm_num) (by norm_num)]; simp [q53, up 1 4 (by norm_num), q11]
  rw [ea 5 5 (by norm_num) (by norm_num)]
  simp [q54, q0]

/-- Compared theorem: two nodes with two half-edges each, all in one group. Of the three
pairings of the four half-edges, two give the double edge between the nodes and one gives a
self-loop at each node. -/
theorem likelihood_doubleEdge :
    likelihood (N := 2) (B := 1) ![2, 2] ![![4]] (fun _ => 0) ![![0, 2], ![2, 0]] = 2 / 3 := by
  exact Peixoto2017.sec3d_nonuniform.2.2.2.2.2.2.1

end Peixoto2017Challenge
