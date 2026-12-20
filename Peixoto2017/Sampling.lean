module

public import Peixoto2017.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Peixoto2017.Bridges
import Peixoto2017.Model

/-! # Peixoto 2017, Sec. VI: the inference algorithm

The posterior of the hierarchical partition (Eq. (74)) and its factorization over the levels
(Eq. (75)), with a counterexample to the factorization into per-level posteriors that the paper
prints as its second equality, and the conditional distribution of one level given the others that
the Markov chain samples (Eq. (76)); the Metropolis-Hastings step (Eq. (77)), the move proposals
(Eqs. (79)-(80)) and the inverse temperature `β`.

## Levels

The paper's level indices are inconsistent between its Eqs. (41)-(45), (75)-(76) and Sec. III E:
Eq. (75) writes the factor of level `l` as `P(e_{l-1}, b_l | e_l)`, `b_l` partitioning the groups
of level `l - 1` as in Eq. (43), while Eq. (76), like Eqs. (41)-(42), writes it with
`P(e_l | e_{l+1}, b_l)`. This library takes graph-tool's reading, that of Eqs. (43) and (75), with
`B_L = 1`: the bottom partition `b : Fin N → Fin B` of the nodes is the paper's `b_1`, with
`e_1 = ê(A, b)` and `e_0 = A`; a hierarchy `h : Hierarchy B` holds the upper partitions
`b_2, …, b_L`, where `b_l` partitions the `B_{l-1}` groups of level `l - 1` into `B_l` groups and
`e_l = ê(e_{l-1}, b_l)`. The factor of an upper level is
`P(e_{l-1}, b_l | e_l) = P(e_{l-1} | e_l, b_l) P(b_l)`; that of the bottom level is
`P(A | k, e_1, b_1) P(k | e_1, b_1) P(b_1)` at `k = k̂(A)`. -/

@[expose] public section

namespace Peixoto2017

open Finset
open scoped Nat

variable {N B : ℕ}

/-! ## The posterior and its factorization, Eqs. (74)-(76) -/

/-- The posterior `P({b_l} | A) = P(A, {b_l}) / P(A)` of the hierarchical model (Peixoto 2017,
Eq. (74)), over the nested states: the number `B` of groups at the bottom, the bottom partition and
the hierarchy above it. The evidence `P(A)` is the sum of the joint over all nested states. -/
noncomputable def nestedPosterior (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B) : ℝ :=
  nestedJoint kind E A x.2.1 x.2.2 /
    ∑' y : (B : ℕ) × (Fin N → Fin B) × Hierarchy B, nestedJoint kind E A y.2.1 y.2.2

/-- An upper level of a hierarchy: the matrix `e_{l-1}` of edge counts between the `n` groups of
the level below and the partition `b_l` of them into `m` groups. -/
structure UpperLevel where
  /-- The number `B_{l-1}` of groups of the level below. -/
  n : ℕ
  /-- The number `B_l` of groups of this level. -/
  m : ℕ
  /-- The edge counts `e_{l-1}` between the groups of the level below. -/
  edges : Fin n → Fin n → ℕ
  /-- The partition `b_l` of the groups of the level below. -/
  part : Fin n → Fin m

/-- The upper levels of a hierarchy `h` above the matrix `e` of edge counts between the groups of
its lowest level, from the bottom up. -/
def Hierarchy.upperLevels : {n : ℕ} → Hierarchy n → (Fin n → Fin n → ℕ) → List UpperLevel
  | _, .top, _ => []
  | n, .step (m := m) _ b h, e => ⟨n, m, e, b⟩ :: h.upperLevels (blockEdges e b)

/-- The factor `P(e_{l-1}, b_l | e_l) = P(e_{l-1} | e_l, b_l) P(b_l)` of an upper level
(Eqs. (42), (23)). -/
noncomputable def UpperLevel.factor (x : UpperLevel) : ℝ :=
  multigraphSBM x.edges x.part * partitionPrior x.part

/-- The factor of the bottom level, `P(A, b_1 | e_1) = P(A | k, e_1, b_1) P(k | e_1, b_1) P(b_1)`
at `k = k̂(A)` and `e_1 = ê(A, b_1)`. -/
noncomputable def bottomFactor (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) : ℝ :=
  likelihood (degree A) (blockEdges A b) b A * degreePrior kind (blockEdges A b) b (degree A) *
    partitionPrior b

/-- The joint is the factor of the bottom level times the prior of the hierarchy above it. -/
private theorem nestedJoint_eq_bottomFactor (kind : DegreePriorKind) (E : ℕ)
    (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (h : Hierarchy B) :
    nestedJoint kind E A b h = bottomFactor kind A b * hierarchyPrior E (blockEdges A b) h :=
  rfl

/-- The prior of a hierarchy factorizes over its upper levels (Eqs. (41)-(43)): the product of
the factors `P(e_{l-1}, b_l | e_l)`, times the indicator that the edge count at the top is `2E`
(the total of the edge counts, which every level keeps). -/
private theorem hierarchyPrior_eq_prod (E : ℕ) {n : ℕ} (e : Fin n → Fin n → ℕ) (h : Hierarchy n) :
    hierarchyPrior E e h = (if ∑ r, ∑ s, e r s = 2 * E then 1 else 0) *
      ((h.upperLevels e).map UpperLevel.factor).prod := by
  induction h with
  | top => simp [hierarchyPrior, Hierarchy.upperLevels]
  | step hn b h ih =>
    rw [hierarchyPrior, ih, sum_sum_blockEdges]
    simp only [Hierarchy.upperLevels, List.map_cons, List.prod_cons, UpperLevel.factor]
    ring

/-- **Eq. (75)** (`peixoto2017:eq75`), first equality. The posterior of a hierarchical partition
is the product of the factors `P(e_{l-1}, b_l | e_l)` of its levels divided by the evidence
`P(A)`. -/
theorem equation75 (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B) :
    nestedPosterior kind E A x =
      bottomFactor kind A x.2.1 *
          ((x.2.2.upperLevels (blockEdges A x.2.1)).map UpperLevel.factor).prod /
        ∑' y : (B : ℕ) × (Fin N → Fin B) × Hierarchy B, nestedJoint kind E A y.2.1 y.2.2 := by
  rw [nestedPosterior]
  by_cases hS : ∑' y : (B : ℕ) × (Fin N → Fin B) × Hierarchy B,
      nestedJoint kind E A y.2.1 y.2.2 = 0
  · rw [hS, div_zero, div_zero]
  -- some nested state has a nonzero joint, so the edges of `A` add up to `2E`
  obtain ⟨y, hy⟩ : ∃ y : (B : ℕ) × (Fin N → Fin B) × Hierarchy B,
      nestedJoint kind E A y.2.1 y.2.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hS (by simp [h])
  have htot : ∑ i, ∑ j, A i j = 2 * E := by
    by_contra h
    apply hy
    rw [nestedJoint_eq_bottomFactor, hierarchyPrior_eq_prod, sum_sum_blockEdges, ite_eq_right h,
      zero_mul, mul_zero]
  rw [nestedJoint_eq_bottomFactor, hierarchyPrior_eq_prod, sum_sum_blockEdges, ite_eq_left htot,
    one_mul]

open scoped Classical in
/-- The per-level posterior of Eq. (76) at an upper level, `P(b_l | e_{l-1}, e_l)`: the factor
`P(e_{l-1} | e_l, b_l) P(b_l)` normalized over the partitions `c` of the same groups into `B_l`
groups with the same edge counts `ê(e_{l-1}, c) = e_l`. -/
noncomputable def UpperLevel.posterior (x : UpperLevel) : ℝ :=
  x.factor / ∑ c : Fin x.n → Fin x.m with blockEdges x.edges c = blockEdges x.edges x.part,
    multigraphSBM x.edges c * partitionPrior c

open scoped Classical in
/-- The per-level posterior of Eq. (76) at the bottom level, `P(b_1 | A, e_1)`: the factor
`P(A | k, e_1, b_1) P(k | e_1, b_1) P(b_1)` normalized over the partitions `c` of the nodes into
`B` groups with `ê(A, c) = e_1`. -/
noncomputable def bottomPosterior (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) : ℝ :=
  bottomFactor kind A b / ∑ c : Fin N → Fin B with blockEdges A c = blockEdges A b,
    bottomFactor kind A c

/-- The product `∏_l P(b_l | e_{l-1}, e_l)` of the per-level posteriors of a nested state, the
right-hand side of the second equality of Eq. (75). -/
noncomputable def levelPosteriorProduct (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B) : ℝ :=
  bottomPosterior kind A x.2.1 *
    ((x.2.2.upperLevels (blockEdges A x.2.1)).map UpperLevel.posterior).prod

/-- The hierarchies whose number of groups decreases strictly from each level to the next. -/
def Hierarchy.StrictlyCoarser : {n : ℕ} → Hierarchy n → Prop
  | _, .top => True
  | n, .step (m := m) _ _ h => m < n ∧ h.StrictlyCoarser

/-! ### The two nodes joined by one edge -/

local notation "A₂" => (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ)

/-- The partition of the two nodes into one group. -/
private def oneGroup : Fin 2 → Fin 1 := fun _ => 0

/-- The two nodes joined by one edge form a multigraph. -/
private theorem isAdj_A₂ : IsAdj A₂ := by unfold IsAdj; decide

/-- Each of the two nodes has degree `1`. -/
private theorem degree_A₂ : degree A₂ = fun _ => 1 := by decide

/-- `Ξ(A) = 1`: the two half-edges are paired in one way. -/
private theorem xi_A₂ : xi A₂ = 1 := by
  have h0 : Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Ioi (1 : Fin 2) = ∅ := by decide
  simp [xi, degree, Fin.prod_univ_two, Fin.sum_univ_two, h0, h1]

/-- The two partitions of the two nodes into two groups, `01` and `10`: each keeps the edge counts
`A`, has groups of size `1`, and fits the degrees. -/
private theorem split_facts {c : Fin 2 → Fin 2} (hc : c = ![0, 1] ∨ c = ![1, 0]) :
    blockEdges A₂ c = A₂ ∧ blockSize c = (fun _ => 1) ∧ Function.Surjective c ∧
      DegreesFit (fun _ => 1) c A₂ ∧
      ∀ r, degreeCount (fun _ => 1) c r 0 = 0 ∧ degreeCount (fun _ => 1) c r 1 = 1 := by
  unfold DegreesFit
  rcases hc with rfl | rfl <;> decide

/-- `P(b) = 1! 1!/2! ⋅ C(1, 1)⁻¹ ⋅ 1/2 = 1/4` for the partitions `01` and `10`. -/
private theorem partitionPrior_split {c : Fin 2 → Fin 2} (hc : c = ![0, 1] ∨ c = ![1, 0]) :
    partitionPrior c = 1 / 4 := by
  obtain ⟨-, hsize, hsurj, -⟩ := split_facts hc
  unfold partitionPrior
  rw [ite_eq_left hsurj]
  simp [hsize, Nat.factorial]
  norm_num

/-- `P(A | k, e, b) P(k | e, b) P(b) = 1 ⋅ 1 ⋅ 1/4` for the partitions `01` and `10`, with every
prior of the degrees. -/
private theorem bottomFactor_split (kind : DegreePriorKind) {c : Fin 2 → Fin 2}
    (hc : c = ![0, 1] ∨ c = ![1, 0]) : bottomFactor kind A₂ c = 1 / 4 := by
  obtain ⟨hbe, hsize, -, hfit, hdc⟩ := split_facts hc
  have hlik : likelihood (degree A₂) (blockEdges A₂ c) c A₂ = 1 := by
    rw [equation3, ite_eq_left ⟨isAdj_A₂, rfl, rfl⟩, hbe, omega_eq_xi, xi_A₂, div_one]
  have hdp : degreePrior kind (blockEdges A₂ c) c (degree A₂) = 1 := by
    rw [hbe, degree_A₂]
    unfold degreePrior
    rw [ite_eq_left hfit]
    have h11 : restrictedPartitionCount 1 1 = 1 := by decide
    cases kind <;> simp [edgeTotal, hsize, Fin.sum_univ_two, prod_range_succ, hdc, h11]
  rw [bottomFactor, hlik, hdp, partitionPrior_split hc, one_mul, one_mul]

/-- The factor of the bottom level is nonzero for the partition into one group. -/
private theorem bottomFactor_oneGroup_ne_zero (kind : DegreePriorKind) :
    bottomFactor kind A₂ oneGroup ≠ 0 := by
  have hbe : blockEdges A₂ oneGroup = ![![2]] := by decide
  have hsize : blockSize oneGroup = fun _ => 2 := by decide
  have hsurj : Function.Surjective oneGroup := by decide
  have hfit : DegreesFit (fun _ => 1) oneGroup ![![2]] := by unfold DegreesFit; decide
  have hlik : likelihood (degree A₂) (blockEdges A₂ oneGroup) oneGroup A₂ ≠ 0 := by
    rw [equation3, ite_eq_left ⟨isAdj_A₂, rfl, rfl⟩, hbe, xi_A₂]
    simp [omega, edgeTotal, Nat.doubleFactorial]
  have hpp : partitionPrior oneGroup ≠ 0 := by
    unfold partitionPrior
    rw [ite_eq_left hsurj]
    simp [hsize]
  have hdp : degreePrior kind (blockEdges A₂ oneGroup) oneGroup (degree A₂) ≠ 0 := by
    rw [hbe, degree_A₂]
    unfold degreePrior
    rw [ite_eq_left hfit]
    have hq := restrictedPartitionCount_pos_of_pos 2 (n := 2) (by norm_num)
    cases kind <;> simp [edgeTotal, hsize, prod_range_succ, Nat.factorial, hq.ne',
      Nat.factorial_ne_zero]
  exact mul_ne_zero (mul_ne_zero hlik hdp) hpp

/-- The partitions of the two nodes into two groups that keep the edge counts `A` are `01` and
`10`. -/
private theorem filter_split :
    ({c | blockEdges A₂ c = A₂} : Finset (Fin 2 → Fin 2)) = {![0, 1], ![1, 0]} := by
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  revert c
  decide

/-- `P(b_1 | A, e_1) = 1/2` for the partitions `01` and `10`, which have the same factor. -/
private theorem bottomPosterior_split (kind : DegreePriorKind) {c : Fin 2 → Fin 2}
    (hc : c = ![0, 1] ∨ c = ![1, 0]) : bottomPosterior kind A₂ c = 1 / 2 := by
  unfold bottomPosterior
  rw [(split_facts hc).1, filter_split, sum_pair (by decide), bottomFactor_split kind hc,
    bottomFactor_split kind (Or.inl rfl), bottomFactor_split kind (Or.inr rfl)]
  norm_num

/-- `P(A | A, c) = 1` for the relabellings `c` of the two groups. -/
private theorem multigraphSBM_split {c : Fin 2 → Fin 2} (hc : c = ![0, 1] ∨ c = ![1, 0]) :
    multigraphSBM A₂ c = 1 := by
  obtain ⟨hbe, hsize, -⟩ := split_facts hc
  unfold multigraphSBM
  rw [ite_eq_left isAdj_A₂, hbe, hsize]
  simp

/-- `P(c | e, e) = 1/2` for a level that relabels the two groups. -/
private theorem posterior_split {c : Fin 2 → Fin 2} (hc : c = ![0, 1] ∨ c = ![1, 0]) :
    UpperLevel.posterior ⟨2, 2, A₂, c⟩ = 1 / 2 := by
  unfold UpperLevel.posterior UpperLevel.factor
  dsimp only
  rw [(split_facts hc).1, filter_split, sum_pair (by decide), multigraphSBM_split hc,
    multigraphSBM_split (Or.inl rfl), multigraphSBM_split (Or.inr rfl), partitionPrior_split hc,
    partitionPrior_split (Or.inl rfl), partitionPrior_split (Or.inr rfl)]
  norm_num

/-- The per-level posterior of the partition into one group is `1`: it is the only partition of
two objects into one group. -/
private theorem posterior_oneGroup : UpperLevel.posterior ⟨2, 1, A₂, oneGroup⟩ = 1 := by
  have hbe : blockEdges A₂ oneGroup = ![![2]] := by decide
  have hsize : blockSize oneGroup = fun _ => 2 := by decide
  have hsurj : Function.Surjective oneGroup := by decide
  have hf : multigraphSBM A₂ oneGroup * partitionPrior oneGroup ≠ 0 := by
    unfold multigraphSBM partitionPrior
    rw [ite_eq_left isAdj_A₂, ite_eq_left hsurj, hbe, hsize]
    simp [Nat.multichoose_eq]
  unfold UpperLevel.posterior UpperLevel.factor
  dsimp only
  rw [sum_eq_single_of_mem oneGroup (by simp only [mem_filter, mem_univ, true_and])
    (fun c _ hc => absurd (Subsingleton.elim c oneGroup) hc)]
  exact div_self hf

/-- The per-level posterior of the bottom partition into one group is `1`. -/
private theorem bottomPosterior_oneGroup (kind : DegreePriorKind) :
    bottomPosterior kind A₂ oneGroup = 1 := by
  unfold bottomPosterior
  rw [sum_eq_single_of_mem oneGroup (by simp only [mem_filter, mem_univ, true_and])
    (fun c _ hc => absurd (Subsingleton.elim c oneGroup) hc)]
  exact div_self (bottomFactor_oneGroup_ne_zero kind)

/-- The per-level posteriors vanish unless the bottom partition has no empty group. -/
private theorem surjective_of_levelPosteriorProduct_ne_zero {kind : DegreePriorKind} {N : ℕ}
    {A : Fin N → Fin N → ℕ} {x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B}
    (hx : levelPosteriorProduct kind A x ≠ 0) : Function.Surjective x.2.1 := by
  by_contra hs
  have h0 : partitionPrior x.2.1 = 0 := by
    unfold partitionPrior
    exact ite_eq_right hs
  exact hx (by simp [levelPosteriorProduct, bottomPosterior, bottomFactor, h0])

open scoped Classical in
/-- **Eq. (75)** (`peixoto2017:eq75`), second equality. The paper states that the posterior is the
product `∏_l P(b_l | e_{l-1}, e_l)` of the per-level posteriors, which is false: the normalizers
`P(e_{l-1} | e_l)` depend on the partitions and their product is not `P(A)`. Counterexample (two
nodes joined by one edge): over the nested states whose upper levels have strictly fewer groups
(the bottom partition `00`, and `01` or `10` below `00`), the products sum to `2`, while the
posterior, a probability distribution, sums to at most `1` over any set of states. -/
theorem equation75_counterexample (kind : DegreePriorKind) :
    HasSum (fun x : (B : ℕ) × (Fin 2 → Fin B) × Hierarchy B =>
      if x.2.2.StrictlyCoarser then levelPosteriorProduct kind ![![0, 1], ![1, 0]] x else 0)
      2 := by
  classical
  set f := fun x : (B : ℕ) × (Fin 2 → Fin B) × Hierarchy B =>
    if x.2.2.StrictlyCoarser then levelPosteriorProduct kind A₂ x else 0 with hf
  set x₁ : (B : ℕ) × (Fin 2 → Fin B) × Hierarchy B := ⟨1, oneGroup, .top⟩ with hx₁
  set x₂ : (B : ℕ) × (Fin 2 → Fin B) × Hierarchy B := ⟨2, ![0, 1], .step le_rfl oneGroup .top⟩
    with hx₂
  set x₃ : (B : ℕ) × (Fin 2 → Fin B) × Hierarchy B := ⟨2, ![1, 0], .step le_rfl oneGroup .top⟩
    with hx₃
  -- the only strictly coarser nested states with a nonzero product: a nonzero product needs a
  -- bottom partition into nonempty groups, so `B ≤ 2`, and above two groups the only strictly
  -- coarser level is the partition into one group
  have hsupp : ∀ x ∉ ({x₁, x₂, x₃} : Finset _), f x = 0 := by
    rintro ⟨B, b, h⟩ hx
    by_contra hfx
    apply hx
    simp only [hf] at hfx
    by_cases hsc : h.StrictlyCoarser
    swap
    · exact absurd (ite_eq_right hsc) hfx
    rw [ite_eq_left hsc] at hfx
    have hsurj := surjective_of_levelPosteriorProduct_ne_zero hfx
    have hB : B ≤ 2 := by simpa using Fintype.card_le_of_surjective b hsurj
    rcases B with _ | _ | _ | B
    · exact (b 0).elim0
    · cases h with
      | top =>
        obtain rfl : b = oneGroup := funext fun i => Subsingleton.elim (α := Fin 1) _ _
        exact mem_insert_self _ _
      | step hn _ _ => exact absurd hn (by norm_num)
    · cases h with
      | @step n m hn c h' =>
        obtain ⟨hm, -⟩ := hsc
        rcases m with _ | _ | m
        · exact (c 0).elim0
        · cases h' with
          | top =>
            obtain rfl : c = oneGroup := funext fun i => Subsingleton.elim (α := Fin 1) _ _
            have hb : ∀ b : Fin 2 → Fin 2, Function.Surjective b → b = ![0, 1] ∨ b = ![1, 0] := by
              decide
            rcases hb b hsurj with rfl | rfl
            · exact mem_insert_of_mem (mem_insert_self _ _)
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          | step hn' _ _ => exact absurd hn' (by norm_num)
        · omega
    · omega
  have h12 : x₁ ≠ x₂ := fun h => absurd (congrArg Sigma.fst h) (by decide)
  have h13 : x₁ ≠ x₃ := fun h => absurd (congrArg Sigma.fst h) (by decide)
  have h23 : x₂ ≠ x₃ := by
    intro h
    simp only [hx₂, hx₃, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h
    exact absurd h.1 (by decide)
  have hsum := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) hsupp
  rw [sum_insert (by simp [h12, h13]), sum_pair h23] at hsum
  convert hsum using 1
  -- the products are `1`, `1/2 ⋅ 1` and `1/2 ⋅ 1`
  have hbe : ∀ c : Fin 2 → Fin 2, c = ![0, 1] ∨ c = ![1, 0] →
      levelPosteriorProduct kind A₂ ⟨2, c, .step le_rfl oneGroup .top⟩ = 1 / 2 := by
    intro c hc
    simp only [levelPosteriorProduct, Hierarchy.upperLevels, (split_facts hc).1, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, posterior_oneGroup,
      bottomPosterior_split kind hc]
    norm_num
  have v₁ : f x₁ = 1 := by
    simp [hf, hx₁, Hierarchy.StrictlyCoarser, levelPosteriorProduct, Hierarchy.upperLevels,
      bottomPosterior_oneGroup]
  have v₂ : f x₂ = 1 / 2 := by
    rw [hf, hx₂]
    dsimp only
    rw [ite_eq_left (by exact ⟨by norm_num, trivial⟩)]
    exact hbe _ (Or.inl rfl)
  have v₃ : f x₃ = 1 / 2 := by
    rw [hf, hx₃]
    dsimp only
    rw [ite_eq_left (by exact ⟨by norm_num, trivial⟩)]
    exact hbe _ (Or.inr rfl)
  rw [v₁, v₂, v₃]
  norm_num

/-- The partitions of the two groups into two groups: `splitOf false` keeps them, `splitOf true`
swaps them. -/
private def splitOf (β : Bool) : Fin 2 → Fin 2 := if β then ![1, 0] else ![0, 1]

/-- `splitOf` is one of the partitions `01` and `10`. -/
private theorem splitOf_split (β : Bool) : splitOf β = ![0, 1] ∨ splitOf β = ![1, 0] := by
  cases β <;> simp [splitOf]

/-- The hierarchy above two groups made of one relabelling level for each entry of the list, then
the partition into one group. -/
private def relabelChain : List Bool → Hierarchy 2
  | [] => .step le_rfl oneGroup .top
  | β :: l => .step le_rfl (splitOf β) (relabelChain l)

/-- Distinct lists give distinct hierarchies. -/
private theorem relabelChain_injective : Function.Injective relabelChain := by
  intro l l' h
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons β' l' => simp [relabelChain] at h
  | cons β l ih =>
    cases l' with
    | nil => simp [relabelChain] at h
    | cons β' l' =>
      simp only [relabelChain, Hierarchy.step.injEq, heq_eq_eq, true_and] at h
      have hsplit : Function.Injective splitOf := by
        intro β₁ β₂ hβ
        cases β₁ <;> cases β₂ <;> first | rfl | exact absurd hβ (by decide)
      rw [hsplit h.1, ih h.2]

/-- The product of the per-level posteriors of `relabelChain l` above the two groups is
`(1/2)^{|l|}`. -/
private theorem prod_posterior_relabelChain (l : List Bool) :
    (((relabelChain l).upperLevels A₂).map UpperLevel.posterior).prod = (1 / 2) ^ l.length := by
  induction l with
  | nil => simp [relabelChain, Hierarchy.upperLevels, posterior_oneGroup]
  | cons β l ih =>
    simp only [relabelChain, Hierarchy.upperLevels, List.map_cons, List.prod_cons,
      (split_facts (splitOf_split β)).1, ih, posterior_split (splitOf_split β), List.length_cons]
    ring

/-- The nested states with the bottom partition `![0, 1]` and the hierarchy `relabelChain` of
the list of a tuple. -/
private def relabelState (p : Σ n, Fin n → Bool) : (B : ℕ) × (Fin 2 → Fin B) × Hierarchy B :=
  ⟨2, ![0, 1], relabelChain (List.ofFn p.2)⟩

/-- **Eq. (75)** (`peixoto2017:eq75`), second equality, over all hierarchies. A level may have as
many groups as the level below (Eq. (23) gives such a partition a positive prior). For two nodes
joined by one edge, the levels that relabel the two groups (each of per-level posterior `1/2`) can
be repeated any number of times, and the products of the per-level posteriors are not summable
over the nested states, whereas the posterior sums to `1`. -/
theorem equation75_not_summable (kind : DegreePriorKind) :
    ¬ Summable (fun x : (B : ℕ) × (Fin 2 → Fin B) × Hierarchy B =>
      levelPosteriorProduct kind ![![0, 1], ![1, 0]] x) := by
  intro hs
  have hι : Function.Injective relabelState := by
    intro p p' h
    simp only [relabelState, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h
    exact List.equivSigmaTuple.symm.injective (relabelChain_injective h)
  have hval : ∀ p, levelPosteriorProduct kind A₂ (relabelState p) = (1 / 2) ^ (p.1 + 1) := by
    rintro ⟨n, v⟩
    simp only [relabelState, levelPosteriorProduct, (split_facts (Or.inl rfl)).1,
      prod_posterior_relabelChain, List.length_ofFn, bottomPosterior_split kind (Or.inl rfl)]
    ring
  have h2 := hs.comp_injective hι
  have hnn : ∀ p, 0 ≤ ((fun x => levelPosteriorProduct kind A₂ x) ∘ relabelState) p := fun p => by
    simp only [Function.comp, hval]
    positivity
  -- the `2^n` states with `n` relabelling levels have products `(1/2)^{n+1}`, `1/2` in all
  obtain ⟨-, h3⟩ := (summable_sigma_of_nonneg hnn).1 h2
  have hfib : ∀ n, ∑' v : Fin n → Bool,
      ((fun x => levelPosteriorProduct kind A₂ x) ∘ relabelState) ⟨n, v⟩ = 1 / 2 := by
    intro n
    simp only [Function.comp, hval]
    rw [tsum_fintype, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  simp only [hfib] at h3
  exact absurd h3 (by simp [summable_const_iff])

/-- The levels below a given level of a hierarchy: a chain of partitions from `n` objects up to
`p` groups, empty when the given level is the lowest. -/
inductive HierarchyPrefix : ℕ → ℕ → Type
  | nil (n : ℕ) : HierarchyPrefix n n
  | cons {n m p : ℕ} (hn : 2 ≤ n) (b : Fin n → Fin m) (c : HierarchyPrefix m p) :
      HierarchyPrefix n p

/-- The hierarchy made of the levels of a prefix followed by a hierarchy above its top. -/
def HierarchyPrefix.attach : {n p : ℕ} → HierarchyPrefix n p → Hierarchy p → Hierarchy n
  | _, _, .nil _, h => h
  | _, _, .cons hn b c, h => .step hn b (c.attach h)

/-- The edge counts between the groups at the top of a prefix, from the edge counts `e` at its
bottom. -/
def HierarchyPrefix.topEdges : {n p : ℕ} → HierarchyPrefix n p → (Fin n → Fin n → ℕ) →
    Fin p → Fin p → ℕ
  | _, _, .nil _, e => e
  | _, _, .cons _ b c, e => c.topEdges (blockEdges e b)

/-- The partition `c'` of the groups of a level with edge counts `e` keeps the edge counts
`e_{l+1}` of the level above the one of `c`, where `rest` is the hierarchy above `c` (whose lowest
partition `b_{l+1}` stays fixed, and with it the sizes of the groups of level `l + 1`). At the top
(`rest = top`, one group) there is no constraint. -/
def KeepsNextLevel {n m : ℕ} (e : Fin n → Fin n → ℕ) (c c' : Fin n → Fin m) :
    Hierarchy m → Prop
  | .top => True
  | .step _ b' _ => blockEdges (blockEdges e c') b' = blockEdges (blockEdges e c) b'

/-- A partition keeps the edge counts of the level above it. -/
private theorem keepsNextLevel_refl {n m : ℕ} (e : Fin n → Fin n → ℕ) (c : Fin n → Fin m)
    (rest : Hierarchy m) : KeepsNextLevel e c c rest := by
  cases rest with
  | top => trivial
  | step => rfl

/-- The factor `P(e_{l-1} | e_l, b_l)` of Eq. (42) depends on the multigraph `e_{l-1}` only
through its edge counts `e_l` between the groups of `b_l`. -/
private theorem multigraphSBM_congr {n m : ℕ} {G G' : Fin n → Fin n → ℕ} (hG : IsAdj G)
    (hG' : IsAdj G') (b : Fin n → Fin m) (h : blockEdges G b = blockEdges G' b) :
    multigraphSBM G b = multigraphSBM G' b := by
  unfold multigraphSBM
  rw [ite_eq_left hG, ite_eq_left hG', h]

/-- Over the partitions `c'` that keep the edge counts of the level above, the prior of the
hierarchy above `c'` does not depend on `c'`. -/
private theorem hierarchyPrior_keeps (E : ℕ) {n m : ℕ} {e : Fin n → Fin n → ℕ} (he : IsAdj e)
    {c c' : Fin n → Fin m} (rest : Hierarchy m) (hk : KeepsNextLevel e c c' rest) :
    hierarchyPrior E (blockEdges e c') rest = hierarchyPrior E (blockEdges e c) rest := by
  cases rest with
  | top =>
    have h1 : ∀ d : Fin n → Fin 1, blockEdges e d 0 0 = ∑ i, ∑ j, e i j := fun d => by
      rw [← sum_sum_blockEdges e d]
      simp
    simp only [hierarchyPrior, h1]
  | step hn b' rest =>
    simp only [KeepsNextLevel] at hk
    rw [hierarchyPrior, hierarchyPrior, hk,
      multigraphSBM_congr (isAdj_blockEdges_of_isAdj he c') (isAdj_blockEdges_of_isAdj he c) b' hk]

/-- The levels below a level contribute a factor that does not depend on the levels above. -/
private theorem hierarchyPrior_attach (E : ℕ) {n p : ℕ} (pre : HierarchyPrefix n p)
    (e : Fin n → Fin n → ℕ) :
    ∃ C : ℝ, ∀ h : Hierarchy p,
      hierarchyPrior E e (pre.attach h) = C * hierarchyPrior E (pre.topEdges e) h := by
  induction pre with
  | nil n => exact ⟨1, fun h => by simp [HierarchyPrefix.attach, HierarchyPrefix.topEdges]⟩
  | cons hn b c ih =>
    obtain ⟨C, hC⟩ := ih (blockEdges e b)
    refine ⟨multigraphSBM e b * partitionPrior b * C, fun h => ?_⟩
    simp only [HierarchyPrefix.attach, HierarchyPrefix.topEdges, hierarchyPrior, hC]
    ring

/-- The edge counts at the top of a prefix of a multigraph form a multigraph. -/
private theorem isAdj_topEdges {n p : ℕ} (pre : HierarchyPrefix n p) {e : Fin n → Fin n → ℕ}
    (he : IsAdj e) : IsAdj (pre.topEdges e) := by
  induction pre with
  | nil n => exact he
  | cons hn b c ih => exact ih (isAdj_blockEdges_of_isAdj he b)

/-- The factor of the bottom level vanishes unless `A` is a multigraph (Eq. (3)). -/
private theorem bottomFactor_eq_zero (kind : DegreePriorKind) {A : Fin N → Fin N → ℕ}
    (hA : ¬ IsAdj A) (b : Fin N → Fin B) : bottomFactor kind A b = 0 := by
  rw [bottomFactor, equation3, ite_eq_right fun h => hA h.1, zero_mul, zero_mul]

open scoped Classical in
/-- **Eq. (76)** (`peixoto2017:eq:l_posterior`), the form the Markov chain needs, at an upper level.
Given the network, the bottom partition, the levels below (`pre`) and the hierarchy above
(`rest`), the conditional distribution of the partition `b_l` of the level with edge counts
`e_{l-1}` below it, over the partitions that keep the edge counts `e_{l+1}` of the level above, is
proportional to `P(e_{l-1} | e_l, b_l) P(b_l)`. The hypothesis is that the conditioning event has
positive probability.

Departure from the paper: the paper reads the per-level posteriors of Eq. (76) off the second
equality of Eq. (75), which is false (`equation75_counterexample`, `equation75_not_summable`). The
proof computes the conditional from the factorization of the joint by levels, the numerator of the
first equality of Eq. (75): the factors of the levels below and above do not depend on the
partition of this level among those that keep `e_{l+1}`, and cancel in the ratio. -/
theorem sec6_levelConditional (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) {n m : ℕ} (pre : HierarchyPrefix B n) (hn : 2 ≤ n) (c : Fin n → Fin m)
    (rest : Hierarchy m)
    (hpos : ∑ c' : Fin n → Fin m with KeepsNextLevel (pre.topEdges (blockEdges A b)) c c' rest,
      nestedJoint kind E A b (pre.attach (.step hn c' rest)) ≠ 0) :
    nestedJoint kind E A b (pre.attach (.step hn c rest)) /
        ∑ c' : Fin n → Fin m with KeepsNextLevel (pre.topEdges (blockEdges A b)) c c' rest,
          nestedJoint kind E A b (pre.attach (.step hn c' rest)) =
      multigraphSBM (pre.topEdges (blockEdges A b)) c * partitionPrior c /
        ∑ c' : Fin n → Fin m with KeepsNextLevel (pre.topEdges (blockEdges A b)) c c' rest,
          multigraphSBM (pre.topEdges (blockEdges A b)) c' * partitionPrior c' := by
  set e' := pre.topEdges (blockEdges A b) with he'
  by_cases hA : IsAdj A
  swap
  · refine absurd (sum_eq_zero fun c' _ => ?_) hpos
    rw [nestedJoint_eq_bottomFactor, bottomFactor_eq_zero kind hA, zero_mul]
  obtain ⟨C, hC⟩ := hierarchyPrior_attach E pre (blockEdges A b)
  have hadj : IsAdj e' := isAdj_topEdges pre (isAdj_blockEdges_of_isAdj hA b)
  -- the joint is `P(e_{l-1} | e_l, c') P(c')` times factors that do not depend on `c'`
  set D := bottomFactor kind A b * C * hierarchyPrior E (blockEdges e' c) rest with hD
  have key : ∀ c' ∈ ({c' | KeepsNextLevel e' c c' rest} : Finset (Fin n → Fin m)),
      nestedJoint kind E A b (pre.attach (.step hn c' rest)) =
        D * (multigraphSBM e' c' * partitionPrior c') := by
    intro c' hc'
    rw [mem_filter] at hc'
    rw [nestedJoint_eq_bottomFactor, hC, ← he', hierarchyPrior,
      hierarchyPrior_keeps E hadj rest hc'.2]
    ring
  have hc : c ∈ ({c' | KeepsNextLevel e' c c' rest} : Finset (Fin n → Fin m)) :=
    mem_filter.2 ⟨mem_univ _, keepsNextLevel_refl e' c rest⟩
  rw [sum_congr rfl key, ← mul_sum] at hpos ⊢
  rw [key c hc]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hpos)

open scoped Classical in
/-- **Eq. (76)** (`peixoto2017:eq:l_posterior`), the form the Markov chain needs, at the bottom
level (`e_0 = A`). Given the network and the hierarchy `h` above, the conditional distribution of
the bottom partition, over the partitions that keep the edge counts `e_2` of the level above, is
proportional to `P(A | k, e_1, b_1) P(k | e_1, b_1) P(b_1)`. The hypothesis is that the
conditioning event has positive probability.

Departure from the paper: the paper reads the per-level posteriors of Eq. (76) off the second
equality of Eq. (75), which is false (`equation75_counterexample`, `equation75_not_summable`). The
proof computes the conditional from the factorization of the joint by levels, the numerator of the
first equality of Eq. (75): the prior of the hierarchy above does not depend on the bottom
partition among those that keep `e_2`, and cancels in the ratio. -/
theorem sec6_bottomConditional (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (h : Hierarchy B)
    (hpos : ∑ c : Fin N → Fin B with KeepsNextLevel A b c h, nestedJoint kind E A c h ≠ 0) :
    nestedJoint kind E A b h / ∑ c : Fin N → Fin B with KeepsNextLevel A b c h,
        nestedJoint kind E A c h =
      bottomFactor kind A b / ∑ c : Fin N → Fin B with KeepsNextLevel A b c h,
        bottomFactor kind A c := by
  by_cases hA : IsAdj A
  swap
  · refine absurd (sum_eq_zero fun c _ => ?_) hpos
    rw [nestedJoint_eq_bottomFactor, bottomFactor_eq_zero kind hA, zero_mul]
  -- the joint is `P(A, c | e_1)` times the prior of the hierarchy, which does not depend on `c`
  set K := hierarchyPrior E (blockEdges A b) h with hK
  have key : ∀ c ∈ ({c | KeepsNextLevel A b c h} : Finset (Fin N → Fin B)),
      nestedJoint kind E A c h = bottomFactor kind A c * K := by
    intro c hc
    rw [mem_filter] at hc
    rw [nestedJoint_eq_bottomFactor, hierarchyPrior_keeps E hA h hc.2]
  rw [sum_congr rfl key, ← sum_mul] at hpos ⊢
  rw [nestedJoint_eq_bottomFactor, ← hK]
  exact mul_div_mul_right _ _ (right_ne_zero_of_mul hpos)

/-! ## The Metropolis-Hastings step, Eq. (77) -/

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`). The Metropolis-Hastings step of Eq. (77) satisfies
detailed balance with respect to any positive target, whatever the proposal. The paper cites
Metropolis et al. (1953) and Hastings (1970); the standard argument: both sides are
`min(π x Q x y, π y Q y x)`, and both are `0` when one of the two proposals vanishes. -/
theorem sec6_detailedBalance {α : Type*} (π : α → ℝ) (Q : α → α → ℝ) (hπ : ∀ x, 0 < π x)
    (hQ : ∀ x y, 0 ≤ Q x y) (x y : α) :
    π x * mhStep π Q x y = π y * mhStep π Q y x := by
  unfold mhStep
  rcases (hQ x y).eq_or_lt with hxy | hxy
  · rw [← hxy]
    simp
  rcases (hQ y x).eq_or_lt with hyx | hyx
  · rw [← hyx]
    simp
  -- both sides are `min(π x Q x y, π y Q y x)`
  have ha : 0 < π x * Q x y := mul_pos (hπ x) hxy
  have hb : 0 < π y * Q y x := mul_pos (hπ y) hyx
  rw [← mul_assoc, ← mul_assoc, mul_min_of_nonneg _ _ ha.le, mul_min_of_nonneg _ _ hb.le,
    mul_one, mul_one, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', min_comm]

/-! ## The move proposals, Eqs. (79)-(80) -/

/-- The uniform move proposal of Peixoto 2017, Eq. (79): each of the `B` groups and one new group
(`s = B`) with probability `1/(B + 1)`. -/
noncomputable def uniformProposal (B : ℕ) (_s : Fin (B + 1)) : ℝ :=
  1 / (B + 1)

/-- **Eq. (79)** (`peixoto2017:eq79`). The uniform proposal is a probability distribution over the
`B` groups and the new one. -/
theorem equation79_sum (B : ℕ) : ∑ s, uniformProposal B s = 1 := by
  simp only [uniformProposal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Eq. (79)** (`peixoto2017:eq79`). The uniform proposal gives every group, the new one
included, a positive probability. -/
theorem equation79_pos (B : ℕ) (s : Fin (B + 1)) : 0 < uniformProposal B s := by
  unfold uniformProposal
  positivity

/-- The numerators of Eq. (80) for a neighbour's group `t` add up, over the `B` groups and the new
one, to the denominator: `∑_s (e_ts + ε) = e_t + ε(B + 1)`. -/
private theorem sum_proposalNumerator (e : Fin B → Fin B → ℕ) (ε : ℝ) (t : Fin B) :
    ∑ s : Fin (B + 1), ((((if h : (s : ℕ) < B then e t ⟨s, h⟩ else 0 : ℕ) : ℝ) + ε)) =
      (edgeTotal e t : ℝ) + ε * (B + 1) := by
  rw [Fin.sum_univ_castSucc]
  simp [edgeTotal, sum_add_distrib]
  ring

/-- **Eq. (80)** (`peixoto2017:eq80`). The proposal is a probability distribution over the `B`
groups and the new one. -/
theorem equation80_sum (w : Fin B → ℝ) (hw : ∑ t, w t = 1) (e : Fin B → Fin B → ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∑ s, smartProposal w e ε s = 1 := by
  unfold smartProposal
  rw [sum_comm]
  refine (sum_congr rfl fun t _ => ?_).trans hw
  have hD : (0 : ℝ) < (edgeTotal e t : ℝ) + ε * (B + 1) := by positivity
  rw [← sum_div, ← mul_sum, sum_proposalNumerator, mul_div_assoc, div_self hD.ne', mul_one]

/-- **Eq. (80)** (`peixoto2017:eq80`). Every group, the new one included, is proposed with
positive probability. -/
theorem equation80_pos (w : Fin B → ℝ) (hw0 : ∀ t, 0 ≤ w t) (hw : ∑ t, w t = 1)
    (e : Fin B → Fin B → ℕ) {ε : ℝ} (hε : 0 < ε) (s : Fin (B + 1)) :
    0 < smartProposal w e ε s := by
  obtain ⟨t, -, ht⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ)) (g := w)
    (by simp [hw])
  refine sum_pos' (fun t _ => by have := hw0 t; positivity) ⟨t, mem_univ _, ?_⟩
  have := hw0 t
  positivity

/-- **Sec. VI** (`peixoto2017:sec6:steps`). Steps 1-3 (a neighbour's group `t` with frequency
`w t`, then a uniform group with probability `ε(B+1)/(e_t + ε(B+1))`, else a group `s` with
probability `e_ts/e_t`) sample the proposal of Eq. (80). -/
theorem sec6_steps (w : Fin B → ℝ) (e : Fin B → Fin B → ℕ) {ε : ℝ} (hε : 0 < ε)
    (s : Fin (B + 1)) :
    ∑ t, w t * proposalStep e ε t s = smartProposal w e ε s := by
  unfold smartProposal
  refine sum_congr rfl fun t _ => ?_
  rw [mul_div_assoc]
  congr 1
  set x : ℕ := if h : (s : ℕ) < B then e t ⟨s, h⟩ else 0 with hx
  have hxe : x ≤ edgeTotal e t := by
    rw [hx]
    split_ifs with h
    · exact single_le_sum (f := e t) (fun _ _ => Nat.zero_le _) (mem_univ _)
    · exact Nat.zero_le _
  unfold proposalStep
  rw [← hx]
  have hB : (B : ℝ) + 1 ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos (edgeTotal e t) with h0 | h0
  · -- `e_t = 0`: step 3 never happens, and `e_ts = 0`
    have : x = 0 := Nat.le_zero.1 (h0 ▸ hxe)
    rw [h0, this]
    field_simp
    ring
  · have : (edgeTotal e t : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- The fraction `P(t | i) = ∑_j A_ij δ(b_j, t) / k_i` of the neighbours of node `i` in group `t`
(Peixoto 2017, Sec. VI), the weights of the proposal of Eq. (80). -/
noncomputable def neighbourFraction (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N)
    (t : Fin B) : ℝ :=
  (∑ j with b j = t, (A i j : ℝ)) / degree A i

/-- **Eq. (80)** (`peixoto2017:eq80`). With all the weights zero, the expression of Eq. (80) sums
to `0` over the groups: it is not a probability distribution. These are the weights `P(t | i)` of
a node `i` without neighbours, for which the paper's `P(t | i) = ∑_j A_ij δ(b_j, t) / k_i` is
`0/0`. -/
theorem equation80_zeroWeights (e : Fin B → Fin B → ℕ) (ε : ℝ) :
    ∑ s, smartProposal (fun _ => 0) e ε s = 0 := by
  simp [smartProposal]

/-- **Eq. (80)** (`peixoto2017:eq80`). For a node `i` without neighbours (`k_i = 0`), the
neighbour fractions `P(t | i)`, read with `0/0 = 0`, are all zero, and the expression of Eq. (80)
sums to `0` over the groups: Eq. (80) does not define a proposal for such a node. -/
theorem equation80_noNeighbours (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N)
    (hi : degree A i = 0) (e : Fin B → Fin B → ℕ) (ε : ℝ) :
    ∑ s, smartProposal (neighbourFraction A b i) e ε s = 0 := by
  have : neighbourFraction A b i = fun _ => 0 := by
    funext t
    simp [neighbourFraction, hi]
  rw [this, equation80_zeroWeights]

/-! ## The inverse temperature -/

/-- The acceptance probability of Eq. (77) with the inverse temperature `β`
(`Δ ln P_l → β Δ ln P_l`, Sec. VI): `min{1, e^{β Δ} ρ}`, where `Δ` is the difference of the
log-probabilities (Eq. (78)) and `ρ = P(s → r) / P(r → s)` the ratio of the proposal
probabilities. -/
noncomputable def temperedAcceptance (β Δ ρ : ℝ) : ℝ :=
  min 1 (Real.exp (β * Δ) * ρ)

/-- **Sec. VI** (`peixoto2017:sec6:beta`). As `β → ∞`, a move that increases the log-probability
(`Δ > 0`) is accepted with probability tending to `1`, whatever the positive ratio of the
proposals. -/
theorem sec6_beta_increase {Δ ρ : ℝ} (hΔ : 0 < Δ) (hρ : 0 < ρ) :
    Filter.Tendsto (fun β => temperedAcceptance β Δ ρ) Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun β => Real.exp (β * Δ) * ρ) Filter.atTop Filter.atTop :=
    (Real.tendsto_exp_atTop.comp (Filter.tendsto_id.atTop_mul_const hΔ)).atTop_mul_const hρ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.tendsto_atTop.1 h 1] with β hβ
  exact (min_eq_left hβ).symm

/-- **Sec. VI** (`peixoto2017:sec6:beta`). As `β → ∞`, a move that decreases the log-probability
(`Δ < 0`) is accepted with probability tending to `0`: the algorithm becomes greedy. -/
theorem sec6_beta_decrease {Δ : ℝ} (ρ : ℝ) (hΔ : Δ < 0) :
    Filter.Tendsto (fun β => temperedAcceptance β Δ ρ) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun β => Real.exp (β * Δ)) Filter.atTop (nhds 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.atTop_mul_const (neg_pos.2 hΔ))
    refine this.congr fun β => ?_
    simp
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).min (h.mul_const ρ)
  simpa [temperedAcceptance] using h2

/-- **Sec. VI** (`peixoto2017:sec6:beta`). The replacement `Δ ln P → β Δ ln P` in the acceptance
of Eq. (77) gives the Metropolis-Hastings step of the target `π^β`: for a positive `π`, the step of
`mhStep` with the target `π^β` proposes with `Q` and accepts with `temperedAcceptance β Δ ρ`, where
`Δ = ln π y - ln π x` and `ρ = Q y x / Q x y`, since `e^{β Δ} = π y^β / π x^β`; and it satisfies
detailed balance with respect to `π^β` (`sec6_detailedBalance` with the target `π^β`). -/
theorem sec6_beta_detailedBalance {α : Type*} (π : α → ℝ) (Q : α → α → ℝ) (hπ : ∀ x, 0 < π x)
    (hQ : ∀ x y, 0 ≤ Q x y) (β : ℝ) (x y : α) :
    mhStep (fun z => π z ^ β) Q x y =
        Q x y * temperedAcceptance β (Real.log (π y) - Real.log (π x)) (Q y x / Q x y) ∧
      π x ^ β * mhStep (fun z => π z ^ β) Q x y = π y ^ β * mhStep (fun z => π z ^ β) Q y x := by
  refine ⟨?_, sec6_detailedBalance (fun z => π z ^ β) Q (fun z => Real.rpow_pos_of_pos (hπ z) β)
    hQ x y⟩
  -- `e^{β (ln π y - ln π x)} = π y^β / π x^β`
  have hexp : Real.exp (β * (Real.log (π y) - Real.log (π x))) = π y ^ β / π x ^ β := by
    rw [Real.rpow_def_of_pos (hπ y), Real.rpow_def_of_pos (hπ x), ← Real.exp_sub]
    congr 1
    ring
  simp only [mhStep, temperedAcceptance]
  rw [hexp, div_mul_div_comm]

open scoped Classical in
/-- **Sec. VI** (`peixoto2017:sec6:beta`). On a nonempty finite set of states with `π > 0`, as
`β → ∞` the law `π^β / ∑ π^β` gives the set of the maximizers of `π` a mass tending to `1`. The
chain with the acceptance `temperedAcceptance` (the replacement `Δ ln P → β Δ ln P`) is the
Metropolis-Hastings chain of the target `π^β`, which satisfies detailed balance with respect to
this law (`sec6_beta_detailedBalance`); at large `β` the law is concentrated on the maximum. -/
theorem sec6_beta_concentration {α : Type*} [Fintype α] [Nonempty α] (π : α → ℝ)
    (hπ : ∀ x, 0 < π x) :
    Filter.Tendsto (fun β : ℝ => ∑ x with ∀ y, π y ≤ π x, π x ^ β / ∑ y, π y ^ β)
      Filter.atTop (nhds 1) := by
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max π
  set M := π x₀ with hM
  have hMpos : 0 < M := hπ x₀
  set S : Finset α := {x | ∀ y, π y ≤ π x} with hS
  have hmemS : ∀ x, x ∈ S ↔ π x = M := by
    intro x
    simp only [hS, mem_filter, mem_univ, true_and]
    exact ⟨fun h => le_antisymm (hx₀ x) (h x₀), fun h y => h ▸ hx₀ y⟩
  have hk : (0 : ℝ) < #S := by exact_mod_cast card_pos.2 ⟨x₀, (hmemS x₀).2 rfl⟩
  have hlt : ∀ y ∈ univ.filter (· ∉ S), π y / M < 1 := by
    intro y hy
    rw [mem_filter] at hy
    rw [div_lt_one hMpos]
    exact lt_of_le_of_ne (hx₀ y) (fun h => hy.2 ((hmemS y).2 h))
  -- divided by `M^β`, the mass of the maximizers is `#S / (#S + ∑_{y ∉ S} (π y / M)^β)`
  have hlim : Filter.Tendsto (fun β : ℝ => (#S : ℝ) /
      (#S + ∑ y ∈ univ.filter (· ∉ S), (π y / M) ^ β)) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun β : ℝ => ∑ y ∈ univ.filter (· ∉ S), (π y / M) ^ β)
        Filter.atTop (nhds 0) := by
      rw [← sum_const_zero (s := univ.filter (· ∉ S))]
      refine tendsto_finsetSum _ fun y hy => ?_
      exact tendsto_rpow_atTop_of_base_lt_one _
        (lt_of_lt_of_le neg_one_lt_zero (div_pos (hπ y) hMpos).le) (hlt y hy)
    have := (tendsto_const_nhds (x := (#S : ℝ))).div (tendsto_const_nhds.add h0)
      (by rw [add_zero]; exact hk.ne')
    rwa [add_zero, div_self hk.ne'] at this
  refine hlim.congr fun β => ?_
  have hMβ : 0 < M ^ β := Real.rpow_pos_of_pos hMpos β
  have hnum : ∑ x ∈ S, π x ^ β = #S * M ^ β := by
    rw [sum_congr rfl fun x hx => by rw [(hmemS x).1 hx], sum_const, nsmul_eq_mul]
  have hden : ∑ y, π y ^ β = #S * M ^ β + ∑ y ∈ univ.filter (· ∉ S), π y ^ β := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ S), filter_mem_eq_inter, univ_inter, hnum]
  rw [← sum_div, hnum, hden]
  simp_rw [Real.div_rpow (hπ _).le hMpos.le, ← sum_div]
  field_simp

end Peixoto2017
