module

public import Peixoto2017.Hierarchy
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Instances.Real.Lemmas
import Peixoto2017.Bridges
import Peixoto2017.Model
import Peixoto2017.Sampling

/-! # Peixoto 2017, Sec. VI: irreducibility and convergence of the Markov chain

The Markov chain of Sec. VI changes the group of one object of one level at a time, only between
groups with the same group at the next level (`peixoto2017:sec6:constraint`), and accepts the
proposed move with the Metropolis-Hastings probability of Eq. (77). The paper states that this
constraint "does not break ergodicity", and that proposals with nonzero probability for every
target group, with the Metropolis-Hastings acceptance, "guarantee that hierarchical partitions
are eventually sampled from the correct posterior distribution" (`peixoto2017:sec6:ergodic`).

## The states

For a network on the nodes `Fin N` and a depth `L`, the states are the labelled hierarchies of
depth `L`, `LabelledHierarchy N L`: partitions `b_1, …, b_L`, where `b_l` maps the `B_{l-1}`
groups of level `l - 1` (the `B_0 = N` nodes at level `0`) onto the groups `0, …, B_l - 1` of
level `l`, with no empty group, and `B_L = 1`. The partitions are labelled, as in the prior of
Eq. (23). A level with one group may lie below the top, and then every level above it has one
group: these are the hierarchies of depth at most `L` of the library (`Hierarchy`, whose levels
below the top have two groups or more), padded with levels of one group
(`LabelledHierarchy.toNested`). The posterior on them is the posterior of the model with the prior
`P(L) = 1/L_max` on the depth of Sec. III D, at `L_max = L` (`hierarchyPosterior_eq`), and a
level of one group below the top contributes the factor `1` to the joint of Eq. (45).

## The moves

A move at level `l`, `1 ≤ l < L`, takes an object of level `l - 1` (a node when `l = 1`, a group
of level `l - 1` otherwise) from its group `r` of level `l` to a group `s` of level `l` that has
the same group at level `l + 1` as `r`, or to a new group. The new group takes the next label,
`B_l` (the labels counting from `0`), and its group at level `l + 1` is that of `r`. When the move
empties `r`, the labels above `r` decrease by one, so that the labels stay `0, …, B_l - 1`. The
proposal `s = r` leaves the state unchanged. The top level does not move: a new group there would
break `B_L = 1`.

Since a new group always takes the last label, a move that empties a group other than the last is
in general not undone by a single move, and a proposal that proposes only moves gives it the
acceptance `0`. The moves that such a chain accepts are those whose reverse is a move, and the
irreducibility that the chain needs is that of these moves (`sec6_constraint`). The rule for the
labels matters on the hierarchies of depth exactly `L` (every level below the top with two groups
or more): there, if an emptied group took the label of the last group instead, the two labelled
partitions of `N = 2` nodes into two groups would not be joined at depth `2`, while with the rule
above the moves join any two states for `N ≤ 4, L ≤ 4`, for `N = 5, L ≤ 3` and for `N = 6, L = 2`
(by enumeration).

## The chain

The Metropolis-Hastings matrix (`mhMatrix`) of a proposal matrix `Q` that is positive on every
move is row-stochastic, irreducible (from `sec6_constraint`), has a positive diagonal (the
proposal of the current group, `s = r`, is a move that stays), hence is primitive, and has the
posterior as its stationary law (detailed balance, `sec6_detailedBalance`). Its powers converge to
the posterior by Fréchet 1938's convergence theorem for regular finite chains, taken here as the
hypothesis `Frechet1938Convergence`. Here the chain picks a level, an object and a target at
random at each step; a sweep that visits the levels and the objects in a fixed order composes
kernels that each keep the posterior stationary, and is not covered.

Each acceptance of Eq. (77) needs only the ratio `π(y)/π(x)`; a move at level `l` changes only
the partition of that level, and the ratio of the posteriors is that of the conditional
distribution of the level given the others, Eq. (76) (`sec6_levelConditional`,
`sec6_bottomConditional`). -/

@[expose] public section

namespace Peixoto2017

open Finset Filter Topology

/-! ## Labelled hierarchies of fixed depth -/

/-- The labelled hierarchies of depth `L` above `n` objects: for `L = 0`, the single object
(`n = 1`); for depth `L + 1`, a number `m ≤ n` of groups, a partition of the `n` objects onto the
groups `0, …, m - 1` with no empty group, and a labelled hierarchy of depth `L` above the `m`
groups. -/
def LabelledHierarchy : ℕ → ℕ → Type
  | n, 0 => PLift (n = 1)
  | n, L + 1 =>
    (m : Fin (n + 1)) × {b : Fin n → Fin m // Function.Surjective b} × LabelledHierarchy m L

/-- The labelled hierarchies of a given depth above a given number of objects form a finite
type. -/
@[instance_reducible]
def LabelledHierarchy.fintype : (n L : ℕ) → Fintype (LabelledHierarchy n L)
  | n, 0 => inferInstanceAs (Fintype (PLift (n = 1)))
  | n, L + 1 =>
    letI := fun m : ℕ => LabelledHierarchy.fintype m L
    inferInstanceAs (Fintype ((m : Fin (n + 1)) ×
      {b : Fin n → Fin m // Function.Surjective b} × LabelledHierarchy m L))

instance (n L : ℕ) : Fintype (LabelledHierarchy n L) := LabelledHierarchy.fintype n L

/-- Equality of labelled hierarchies is decidable. -/
@[instance_reducible]
def LabelledHierarchy.decEq : (n L : ℕ) → DecidableEq (LabelledHierarchy n L)
  | _, 0 => fun a b => isTrue (by cases a; cases b; rfl)
  | n, L + 1 =>
    letI := fun m : ℕ => LabelledHierarchy.decEq m L
    inferInstanceAs (DecidableEq ((m : Fin (n + 1)) ×
      {b : Fin n → Fin m // Function.Surjective b} × LabelledHierarchy m L))

instance (n L : ℕ) : DecidableEq (LabelledHierarchy n L) := LabelledHierarchy.decEq n L

namespace LabelledHierarchy

variable {N L : ℕ}

/-- A labelled hierarchy is above at least one object. -/
theorem pos : {n L : ℕ} → LabelledHierarchy n L → 0 < n
  | _, 0, x => by rw [x.down]; exact Nat.one_pos
  | _, _ + 1, x => by
    obtain ⟨i, -⟩ := x.2.1.2 ⟨0, x.2.2.pos⟩
    exact i.pos

/-- The hierarchy of the library (`Hierarchy`) of a labelled hierarchy: its partitions up to the
first level with one group, where the library's hierarchy stops (`Hierarchy.top`). -/
def toHierarchy : {n L : ℕ} → LabelledHierarchy n L → Hierarchy n
  | _, 0, x => x.down ▸ Hierarchy.top
  | n, _ + 1, x =>
    if h : n = 1 then h ▸ Hierarchy.top
    else Hierarchy.step (by have := x.pos; omega) x.2.1.1 x.2.2.toHierarchy

/-- The nested state of the library (the number of groups at the bottom, the bottom partition and
the hierarchy above it) of a labelled hierarchy of the nodes. At depth `0` (one node), the nested
state of one group. -/
def toNested : {L : ℕ} → LabelledHierarchy N L → (B : ℕ) × (Fin N → Fin B) × Hierarchy B
  | 0, _ => ⟨1, fun _ => 0, Hierarchy.top⟩
  | _ + 1, x => ⟨x.1, x.2.1.1, x.2.2.toHierarchy⟩

/-- The label of the group of level `l` that holds the object `i` of level `0`: `i` itself at
level `0`, and `0` above the top. -/
def label : {n L : ℕ} → LabelledHierarchy n L → ℕ → Fin n → ℕ
  | _, _, _, 0, i => i
  | _, 0, _, _ + 1, _ => 0
  | _, _ + 1, x, l + 1, i => x.2.2.label l (x.2.1.1 i)

/-- The number `B_l` of groups of level `l`. -/
def numGroups (x : LabelledHierarchy N L) (l : ℕ) : ℕ :=
  #(univ.image (x.label l))

/-- The label at level `l` of the node `i` after the move, at level `l`, of the object of level
`l - 1` that holds the node `i₀` to the group `t` of level `l` (`t = B_l` for a new group): the
nodes of that object take the label `t`, and when the move empties the group `r` of `i₀`, the
labels above `r` decrease by one. -/
def movedLabel (x : LabelledHierarchy N L) (l : ℕ) (i₀ : Fin N) (t : ℕ)
    (i : Fin N) : ℕ :=
  let r := x.label l i₀
  let raw := if x.label (l - 1) i = x.label (l - 1) i₀ then t else x.label l i
  if t ≠ r ∧ (∀ j, x.label (l - 1) j ≠ x.label (l - 1) i₀ → x.label l j ≠ r) ∧ r < raw
  then raw - 1 else raw

/-- A move of Peixoto 2017, Sec. VI, from `x` to `y`: at a level `l` with `1 ≤ l < L`, the object
of level `l - 1` that holds the node `i₀` goes to the group `t` of level `l`, which is either a
group with the same group at level `l + 1` as the group of `i₀`, or the new group `t = B_l`; the
labels of `y` are those of `x` at every level but `l`, and `movedLabel` at level `l`. With
`t` the group of `i₀`, the move stays at `x`. -/
def Move (x y : LabelledHierarchy N L) : Prop :=
  ∃ l, 1 ≤ l ∧ l < L ∧ ∃ (i₀ : Fin N) (t : ℕ), t ≤ x.numGroups l ∧
    (t < x.numGroups l → ∃ j, x.label l j = t ∧ x.label (l + 1) j = x.label (l + 1) i₀) ∧
    ∀ k i, y.label k i = if k = l then x.movedLabel l i₀ t i else x.label k i

/-! ### The labels -/

/-- At level `0`, the group of an object is the object itself. -/
@[simp] theorem label_zero {n L : ℕ} (x : LabelledHierarchy n L) (i : Fin n) :
    x.label 0 i = i := by
  cases L <;> rfl

/-- The label at level `l + 1` of an object is the label at level `l`, in the hierarchy above, of
its group of level `1`. -/
theorem label_succ_succ {n L : ℕ} (x : LabelledHierarchy n (L + 1)) (l : ℕ) (i : Fin n) :
    x.label (l + 1) i = x.2.2.label l (x.2.1.1 i) := rfl

/-- Above the top, every label is `0`. -/
theorem label_eq_zero_of_le : ∀ {n L : ℕ} (x : LabelledHierarchy n L) {k : ℕ}, L ≤ k →
    ∀ i, x.label k i = 0
  | _, 0, x, 0, _, i => by
    obtain ⟨rfl⟩ := x
    exact Fin.val_eq_zero i
  | _, 0, _, _ + 1, _, _ => rfl
  | _, _ + 1, x, k + 1, hk, i => by
    rw [label_succ_succ]
    exact label_eq_zero_of_le x.2.2 (by omega) _

/-- Two objects in one group of level `k` are in one group of level `k + 1`. -/
theorem label_succ_eq_of_label_eq : ∀ {n L : ℕ} (x : LabelledHierarchy n L) {k : ℕ} {i j : Fin n},
    x.label k i = x.label k j → x.label (k + 1) i = x.label (k + 1) j
  | _, 0, _, _, _, _, _ => rfl
  | _, _ + 1, x, 0, i, j, h => by
    rw [label_zero, label_zero, Fin.val_inj] at h
    rw [h]
  | _, _ + 1, x, k + 1, i, j, h => by
    rw [label_succ_succ, label_succ_succ] at h ⊢
    exact label_succ_eq_of_label_eq x.2.2 h

/-- The labels of a level have no gap: every label below a label is the label of a group. -/
theorem exists_label_eq_of_lt : ∀ {n L : ℕ} (x : LabelledHierarchy n L) {k : ℕ} {i : Fin n}
    {a : ℕ}, a < x.label k i → ∃ j, x.label k j = a
  | _, _, _, 0, i, a, h => by
    rw [label_zero] at h
    exact ⟨⟨a, h.trans i.isLt⟩, by rw [label_zero]⟩
  | _, 0, _, _ + 1, _, _, h => absurd h (Nat.not_lt_zero _)
  | _, _ + 1, x, k + 1, i, a, h => by
    rw [label_succ_succ] at h
    obtain ⟨j', hj'⟩ := exists_label_eq_of_lt x.2.2 h
    obtain ⟨j, rfl⟩ := x.2.1.2 j'
    exact ⟨j, hj'⟩

/-- A finite set of natural numbers that contains every number below each of its elements is the
range of its cardinality. -/
private theorem finset_eq_range_card {S : Finset ℕ} (h : ∀ a ∈ S, ∀ b < a, b ∈ S) :
    S = range #S := by
  refine eq_of_subset_of_card_le (fun a ha => mem_range.2 ?_) (by rw [card_range])
  have hsub : range (a + 1) ⊆ S := fun b hb => by
    rcases (Nat.lt_succ_iff.1 (mem_range.1 hb)).lt_or_eq with hb | rfl
    · exact h a ha b hb
    · exact ha
  simpa using card_le_card hsub

/-- The labels of level `l` are `0, …, B_l - 1`. -/
theorem image_label (x : LabelledHierarchy N L) (l : ℕ) :
    univ.image (x.label l) = range (x.numGroups l) :=
  finset_eq_range_card fun a ha b hb => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j, hj⟩ := x.exists_label_eq_of_lt hb
    exact mem_image.2 ⟨j, mem_univ _, hj⟩

/-- The labels below `B_l` are those of the groups of level `l`. -/
theorem lt_numGroups_iff (x : LabelledHierarchy N L) (l a : ℕ) :
    a < x.numGroups l ↔ ∃ j, x.label l j = a := by
  rw [← mem_range, ← image_label]
  simp

/-- Every label of level `l` is below `B_l`. -/
theorem label_lt_numGroups (x : LabelledHierarchy N L) (l : ℕ) (i : Fin N) :
    x.label l i < x.numGroups l :=
  (x.lt_numGroups_iff l _).2 ⟨i, rfl⟩

/-! ### Labelled hierarchies from their labels -/

/-- Two objects in one group of level `1` are in one group of every level above, for labels that
are functions of the labels below. -/
private theorem eq_of_eq_one {n : ℕ} {f : ℕ → Fin n → ℕ}
    (hfac : ∀ k i j, f k i = f k j → f (k + 1) i = f (k + 1) j) {i j : Fin n}
    (h : f 1 i = f 1 j) : ∀ k, f (k + 1) i = f (k + 1) j
  | 0 => h
  | k + 1 => hfac _ _ _ (eq_of_eq_one hfac h k)

/-- Labels that start from the objects themselves at level `0`, are at each level a function of
the labels of the level below, have no gap at any level, and are `0` from level `L` on, are the
labels of a labelled hierarchy of depth `L`. -/
theorem exists_label_eq : ∀ {L n : ℕ}, 0 < n → ∀ f : ℕ → Fin n → ℕ, (∀ i, f 0 i = i) →
    (∀ k i j, f k i = f k j → f (k + 1) i = f (k + 1) j) →
    (∀ k i a, a < f k i → ∃ j, f k j = a) → (∀ k i, L ≤ k → f k i = 0) →
    ∃ x : LabelledHierarchy n L, ∀ k i, x.label k i = f k i
  | 0, n, hn, f, h0, _, _, htop => by
    have hn1 : n = 1 := by
      by_contra hne
      have h1 := htop 0 ⟨1, by omega⟩ le_rfl
      rw [h0] at h1
      exact one_ne_zero h1
    subst hn1
    refine ⟨⟨rfl⟩, fun k i => ?_⟩
    cases k with
    | zero => exact (h0 i).symm
    | succ k => exact (htop _ _ (Nat.zero_le _)).symm
  | L + 1, n, hn, f, h0, hfac, hseg, htop => by
    classical
    set S := univ.image (f 1) with hS
    have hSr : S = range #S := finset_eq_range_card fun a ha b hb => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 ha
      obtain ⟨j, hj⟩ := hseg 1 i b hb
      exact mem_image.2 ⟨j, mem_univ _, hj⟩
    have hlt : ∀ i, f 1 i < #S := fun i => by
      rw [← mem_range, ← hSr]
      exact mem_image_of_mem _ (mem_univ _)
    have hmn : #S ≤ n := card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    let b : Fin n → Fin #S := fun i => ⟨f 1 i, hlt i⟩
    have hb : Function.Surjective b := fun j => by
      have hj : (j : ℕ) ∈ S := by
        have h := mem_range.2 j.isLt
        rwa [← hSr] at h
      obtain ⟨i, -, hi⟩ := mem_image.1 hj
      exact ⟨i, Fin.ext hi⟩
    let σ : Fin #S → Fin n := fun j => (hb j).choose
    have hσ : ∀ j, b (σ j) = j := fun j => (hb j).choose_spec
    have hσ1 : ∀ i, f 1 (σ (b i)) = f 1 i := fun i => congrArg Fin.val (hσ (b i))
    have hm : 0 < #S := Fin.pos (b ⟨0, hn⟩)
    obtain ⟨y, hy⟩ := exists_label_eq (L := L) hm (fun k j => f (k + 1) (σ j))
      (fun j => congrArg Fin.val (hσ j))
      (fun k j j' h => hfac _ _ _ h)
      (fun k j a ha => by
        obtain ⟨i, hi⟩ := hseg _ _ _ ha
        exact ⟨b i, by rw [eq_of_eq_one hfac (hσ1 i) k, hi]⟩)
      (fun k j hk => htop _ _ (by omega))
    refine ⟨⟨⟨#S, Nat.lt_succ_of_le hmn⟩, ⟨b, hb⟩, y⟩, fun k i => ?_⟩
    cases k with
    | zero => exact (h0 i).symm
    | succ k => exact (hy k (b i)).trans (eq_of_eq_one hfac (hσ1 i) k)

/-- A labelled hierarchy is determined by the labels of the groups that hold each node. -/
theorem eq_of_label (x y : LabelledHierarchy N L) (h : ∀ k i, x.label k i = y.label k i) :
    x = y := by
  induction L generalizing N with
  | zero =>
    obtain ⟨hx⟩ := x
    obtain ⟨hy⟩ := y
    rfl
  | succ L ih =>
    obtain ⟨m, ⟨b, hb⟩, x'⟩ := x
    obtain ⟨m', ⟨b', hb'⟩, y'⟩ := y
    have hbb : ∀ i, (b i : ℕ) = b' i := fun i => by
      have h1 : x'.label 0 (b i) = y'.label 0 (b' i) := h 1 i
      rwa [label_zero, label_zero] at h1
    have hle : ∀ {p q : ℕ} (c : Fin N → Fin p) (c' : Fin N → Fin q),
        Function.Surjective c' → (∀ i, (c i : ℕ) = c' i) → q ≤ p := by
      intro p q c c' hc' hcc
      by_contra hlt
      obtain ⟨i, hi⟩ := hc' ⟨p, by omega⟩
      have := (c i).isLt
      rw [hcc i, hi] at this
      exact lt_irrefl _ this
    have hm : m = m' := Fin.ext (le_antisymm (hle b' b hb fun i => (hbb i).symm) (hle b b' hb' hbb))
    subst hm
    have hbe : b = b' := funext fun i => Fin.ext (hbb i)
    subst hbe
    have : x' = y' := ih x' y' fun k j => by
      obtain ⟨i, rfl⟩ := hb j
      exact h (k + 1) i
    rw [this]

/-- Over one object, there is one labelled hierarchy of each depth. -/
theorem subsingleton_one (x y : LabelledHierarchy 1 L) : x = y :=
  eq_of_label x y fun k i => by
    have hz : ∀ z : LabelledHierarchy 1 L, z.label k i = 0 := fun z => by
      by_contra hne
      obtain ⟨j, hj⟩ := z.exists_label_eq_of_lt (Nat.pos_of_ne_zero hne)
      rw [Subsingleton.elim j i] at hj
      exact hne hj
    rw [hz x, hz y]

/-- The library's hierarchy of a labelled hierarchy over one object is `top`. -/
theorem toHierarchy_of_one : ∀ {L : ℕ} (x : LabelledHierarchy 1 L), x.toHierarchy = .top
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- Above two objects or more, the library's hierarchy of a labelled hierarchy starts with its
bottom partition. -/
theorem toHierarchy_succ_of_ne {n L : ℕ} (x : LabelledHierarchy n (L + 1)) (hn : n ≠ 1) :
    x.toHierarchy = Hierarchy.step (by have := x.pos; omega) x.2.1.1 x.2.2.toHierarchy := by
  rw [toHierarchy, dite_eq_right hn]

/-- The library's hierarchy of a labelled hierarchy determines it. -/
theorem toHierarchy_injective : ∀ {n L : ℕ} {x y : LabelledHierarchy n L},
    x.toHierarchy = y.toHierarchy → x = y
  | _, 0, x, y, _ => by
    obtain ⟨hx⟩ := x
    obtain ⟨hy⟩ := y
    rfl
  | n, L + 1, x, y, h => by
    by_cases hn : n = 1
    · subst hn
      exact subsingleton_one x y
    rw [toHierarchy_succ_of_ne x hn, toHierarchy_succ_of_ne y hn] at h
    obtain ⟨m, ⟨b, hb⟩, x'⟩ := x
    obtain ⟨m', ⟨b', hb'⟩, y'⟩ := y
    obtain ⟨hm, hbb, hxy⟩ := Hierarchy.step.inj h
    have hm' : m = m' := Fin.ext hm
    subst hm'
    obtain rfl : b = b' := eq_of_heq hbb
    obtain rfl : x' = y' := toHierarchy_injective (eq_of_heq hxy)
    rfl

/-- The labelled hierarchies of the nodes are distinct nested states of the library. -/
theorem toNested_injective : Function.Injective (toNested : LabelledHierarchy N L → _) := by
  intro x y h
  cases L with
  | zero =>
    obtain ⟨hx⟩ := x
    obtain ⟨hy⟩ := y
    rfl
  | succ L =>
    obtain ⟨m, ⟨b, hb⟩, x'⟩ := x
    obtain ⟨m', ⟨b', hb'⟩, y'⟩ := y
    simp only [toNested, Sigma.mk.inj_iff] at h
    obtain ⟨hm, hrest⟩ := h
    have hm' : m = m' := Fin.ext hm
    subst hm'
    obtain ⟨rfl, hxy⟩ := Prod.mk.inj (eq_of_heq hrest)
    obtain rfl : x' = y' := toHierarchy_injective hxy
    rfl

/-- The library's hierarchy of a labelled hierarchy of depth `L` has at most `L` partitions. -/
theorem numLevels_toHierarchy_le : ∀ {n L : ℕ} (x : LabelledHierarchy n L),
    x.toHierarchy.numLevels ≤ L
  | _, 0, x => by
    obtain ⟨rfl⟩ := x
    exact le_rfl
  | n, L + 1, x => by
    by_cases hn : n = 1
    · subst hn
      rw [toHierarchy_of_one]
      exact Nat.zero_le _
    · rw [toHierarchy_succ_of_ne x hn]
      exact Nat.succ_le_succ (numLevels_toHierarchy_le x.2.2)

/-- A hierarchy of the library with at most `L` partitions and a nonzero prior of its upper
levels (no partition with an empty group) is that of a labelled hierarchy of depth `L`, padded
with levels of one group. -/
theorem exists_toHierarchy_eq {E : ℕ} : ∀ {n : ℕ} (h : Hierarchy n) {e : Fin n → Fin n → ℕ},
    hierarchyPrior E e h ≠ 0 → ∀ {L : ℕ}, h.numLevels ≤ L →
      ∃ x : LabelledHierarchy n L, x.toHierarchy = h
  | _, .top, _, _, L, _ => by
    obtain ⟨x, -⟩ := exists_label_eq (L := L) one_pos (fun _ _ => 0)
      (fun i => (Fin.val_eq_zero i).symm) (fun _ _ _ _ => rfl)
      (fun _ _ _ ha => absurd ha (Nat.not_lt_zero _)) (fun _ _ _ => rfl)
    exact ⟨x, toHierarchy_of_one x⟩
  | _, .step hn b h, e, he, L, hL => by
    rw [hierarchyPrior] at he
    have hb : Function.Surjective b := by
      by_contra hb
      apply he
      rw [partitionPrior, ite_eq_right hb, mul_zero, zero_mul]
    have hL' : h.numLevels + 1 ≤ L := hL
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    obtain ⟨x', hx'⟩ := exists_toHierarchy_eq h (right_ne_zero_of_mul he) (L := L) (by omega)
    have hmn := Fintype.card_le_of_surjective b hb
    simp only [Fintype.card_fin] at hmn
    exact ⟨⟨⟨_, Nat.lt_succ_of_le hmn⟩, ⟨b, hb⟩, x'⟩,
      (toHierarchy_succ_of_ne _ (by omega)).trans (congrArg _ hx')⟩

/-! ### The merges -/

/-- The merge move at a level `l`, `1 ≤ l < L`, whose level above has one group: the object of
level `l - 1` that holds the node `i₀`, in the last group `r ≠ 0` of level `l`, goes to the group
`0`. The move empties at most the last group, so no label decreases; its reverse, the object back
to `r` (an existing group, or the new group `B_l - 1 = r` when the move emptied `r`), is a move;
the labels of the other levels do not change, and the sum of the labels of level `l` decreases. -/
private theorem exists_merge (x : LabelledHierarchy N L) {l : ℕ} (hl1 : 1 ≤ l) (hlL : l < L)
    (htop : ∀ i, x.label (l + 1) i = 0) {i₀ : Fin N}
    (hmax : ∀ i, x.label l i ≤ x.label l i₀) (hr : x.label l i₀ ≠ 0) :
    ∃ y : LabelledHierarchy N L, x.Move y ∧ y.Move x ∧
      (∀ k, k ≠ l → ∀ i, y.label k i = x.label k i) ∧ ∑ i, y.label l i < ∑ i, x.label l i := by
  classical
  -- the nodes of the moved object are in the group `r` of level `l`
  have hobj : ∀ i, x.label (l - 1) i = x.label (l - 1) i₀ → x.label l i = x.label l i₀ :=
    fun i h => by
      have h' := x.label_succ_eq_of_label_eq h
      rwa [Nat.sub_add_cancel hl1] at h'
  obtain ⟨raw, hraw⟩ : ∃ raw : Fin N → ℕ, ∀ i, raw i =
      if x.label (l - 1) i = x.label (l - 1) i₀ then 0 else x.label l i := ⟨_, fun _ => rfl⟩
  have hraw_le : ∀ i, raw i ≤ x.label l i := fun i => by
    rw [hraw]
    split_ifs <;> omega
  have hraw₀ : raw i₀ = 0 := by rw [hraw, ite_eq_left rfl]
  have hraw_ne : ∀ i, ¬ x.label (l - 1) i = x.label (l - 1) i₀ → raw i = x.label l i :=
    fun i h => by rw [hraw, ite_eq_right h]
  -- a node of a group of level `l` other than `r` is not in the moved object
  have hnobj : ∀ j, x.label l j ≠ x.label l i₀ → ¬ x.label (l - 1) j = x.label (l - 1) i₀ :=
    fun j hj h => hj (hobj j h)
  obtain ⟨j₀, hj₀⟩ := x.exists_label_eq_of_lt (Nat.pos_of_ne_zero hr)
  have hmoved : ∀ i, x.movedLabel l i₀ 0 i = raw i := fun i => by
    unfold movedLabel
    rw [← hraw, ite_eq_right fun h => absurd h.2.2 (not_lt.2 ((hraw_le i).trans (hmax i)))]
  -- the labels of the moved state
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Fin N → ℕ, ∀ k i, f k i = if k = l then raw i else x.label k i :=
    ⟨_, fun _ _ => rfl⟩
  have hf_ne : ∀ k, k ≠ l → ∀ i, f k i = x.label k i := fun k hk i => by
    rw [hf, ite_eq_right hk]
  have hf_eq : ∀ i, f l i = raw i := fun i => by rw [hf, ite_eq_left rfl]
  obtain ⟨y, hy⟩ := exists_label_eq (L := L) x.pos f
    (fun i => by rw [hf_ne 0 (by omega), label_zero])
    (fun k i j h => by
      by_cases hk : k = l
      · subst hk
        rw [hf_ne _ (by omega), hf_ne _ (by omega), htop, htop]
      by_cases hk1 : k + 1 = l
      · rw [hf_ne k hk, hf_ne k hk] at h
        have hk' : k = l - 1 := by omega
        rw [hk1, hf_eq, hf_eq]
        by_cases hi : x.label (l - 1) i = x.label (l - 1) i₀
        · have hj : x.label (l - 1) j = x.label (l - 1) i₀ := by rw [← hk', ← h, hk', hi]
          rw [hraw, hraw, ite_eq_left hi, ite_eq_left hj]
        · have hj : ¬ x.label (l - 1) j = x.label (l - 1) i₀ := by rwa [← hk', ← h, hk']
          rw [hraw_ne i hi, hraw_ne j hj, ← hk1]
          exact x.label_succ_eq_of_label_eq h
      · rw [hf_ne k hk, hf_ne k hk] at h
        rw [hf_ne _ hk1, hf_ne _ hk1]
        exact x.label_succ_eq_of_label_eq h)
    (fun k i a ha => by
      by_cases hk : k = l
      · subst hk
        rw [hf_eq] at ha
        have hi : ¬ x.label (k - 1) i = x.label (k - 1) i₀ := fun h => by
          rw [hraw, ite_eq_left h] at ha
          exact Nat.not_lt_zero _ ha
        rw [hraw_ne i hi] at ha
        obtain ⟨j, hj⟩ := x.exists_label_eq_of_lt ha
        have hj' : x.label k j ≠ x.label k i₀ := fun h => by
          have := hmax i
          omega
        exact ⟨j, by rw [hf_eq, hraw_ne j (hnobj j hj'), hj]⟩
      · rw [hf_ne k hk] at ha
        obtain ⟨j, hj⟩ := x.exists_label_eq_of_lt ha
        exact ⟨j, by rw [hf_ne k hk, hj]⟩)
    (fun k i hk => by rw [hf_ne k (by omega), x.label_eq_zero_of_le hk])
  have hy_ne : ∀ k, k ≠ l → ∀ i, y.label k i = x.label k i := fun k hk i => by
    rw [hy, hf_ne k hk]
  have hy_eq : ∀ i, y.label l i = raw i := fun i => by rw [hy, hf_eq]
  refine ⟨y, ⟨l, hl1, hlL, i₀, 0, Nat.zero_le _, fun _ => ⟨j₀, hj₀, by rw [htop, htop]⟩,
    fun k i => ?_⟩, ⟨l, hl1, hlL, i₀, x.label l i₀, ?_, fun hlt => ?_, fun k i => ?_⟩, hy_ne, ?_⟩
  · -- the move
    by_cases hk : k = l
    · rw [ite_eq_left hk, hk, hy_eq, hmoved]
    · rw [ite_eq_right hk, hy_ne k hk]
  · -- the target of the reverse move is an existing group or the new one
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj⟩ := x.exists_label_eq_of_lt hlt
    have hj' : x.label l j ≠ x.label l i₀ := by omega
    have := y.label_lt_numGroups l j
    rw [hy_eq, hraw_ne j (hnobj j hj'), hj] at this
    exact lt_irrefl _ this
  · obtain ⟨j, hj⟩ := (y.lt_numGroups_iff l _).1 hlt
    exact ⟨j, hj, by rw [hy_ne _ (by omega), hy_ne _ (by omega), htop, htop]⟩
  · -- the reverse move
    by_cases hk : k = l
    · rw [ite_eq_left hk, hk]
      unfold movedLabel
      simp only [hy_ne (l - 1) (by omega), hy_eq, hraw₀]
      have hj₀' : x.label l j₀ ≠ x.label l i₀ := by omega
      rw [ite_eq_right fun h => h.2.1 j₀ (hnobj j₀ hj₀') (by rw [hraw_ne j₀ (hnobj j₀ hj₀'), hj₀])]
      by_cases hi : x.label (l - 1) i = x.label (l - 1) i₀
      · rw [ite_eq_left hi, hobj i hi]
      · rw [ite_eq_right hi, hraw_ne i hi]
    · rw [ite_eq_right hk, hy_ne k hk]
  · -- the sum of the labels of level `l` decreases
    simp only [hy_eq]
    exact sum_lt_sum (fun i _ => hraw_le i) ⟨i₀, mem_univ _, by rw [hraw₀]; omega⟩

/-- The merges at a level `l`, `1 ≤ l < L`, whose level above has one group, lead to a state with
one group at level `l`, by moves whose reverses are moves, without changing the other levels. -/
private theorem exists_merge_level {l : ℕ} (hl1 : 1 ≤ l) (hlL : l < L) :
    ∀ (s : ℕ) (x : LabelledHierarchy N L), ∑ i, x.label l i = s →
      (∀ i, x.label (l + 1) i = 0) →
      ∃ z, Relation.ReflTransGen (fun a b : LabelledHierarchy N L => a.Move b ∧ b.Move a) x z ∧
        (∀ i, z.label l i = 0) ∧ ∀ k, k ≠ l → ∀ i, z.label k i = x.label k i := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro x hs htop
  by_cases h0 : ∀ i, x.label l i = 0
  · exact ⟨x, .refl, h0, fun _ _ _ => rfl⟩
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  obtain ⟨i₀, -, hmax⟩ := exists_max_image univ (x.label l) ⟨i, mem_univ _⟩
  obtain ⟨y, hxy, hyx, hyk, hlt⟩ := exists_merge x hl1 hlL htop (fun j => hmax j (mem_univ _))
    (by have := hmax i (mem_univ _); omega)
  obtain ⟨z, hyz, hz0, hzk⟩ := ih _ (hs ▸ hlt) y rfl fun j => by rw [hyk _ (by omega), htop]
  exact ⟨z, .head ⟨hxy, hyx⟩ hyz, hz0, fun k hk j => (hzk k hk j).trans (hyk k hk j)⟩

/-- Every state leads, by moves whose reverses are moves, to a state with one group at every
level above the nodes: the merges, from the top level down. -/
private theorem exists_merge_all (x : LabelledHierarchy N L) :
    ∃ z, Relation.ReflTransGen (fun a b : LabelledHierarchy N L => a.Move b ∧ b.Move a) x z ∧
      ∀ k, 1 ≤ k → ∀ i, z.label k i = 0 := by
  have key : ∀ d, ∃ z, Relation.ReflTransGen
      (fun a b : LabelledHierarchy N L => a.Move b ∧ b.Move a) x z ∧
      ∀ k, max 1 (L - d) ≤ k → ∀ i, z.label k i = 0 := by
    intro d
    induction d with
    | zero => exact ⟨x, .refl, fun k hk i => x.label_eq_zero_of_le (by omega) i⟩
    | succ d ih =>
      obtain ⟨z, hxz, hz⟩ := ih
      by_cases hd : L - d ≤ 1
      · exact ⟨z, hxz, fun k hk => hz k (by omega)⟩
      obtain ⟨w, hzw, hw0, hwk⟩ := exists_merge_level (l := L - d - 1) (by omega) (by omega) _ z
        rfl (hz _ (by omega))
      refine ⟨w, hxz.trans hzw, fun k hk i => ?_⟩
      by_cases hkl : k = L - d - 1
      · rw [hkl]
        exact hw0 i
      · rw [hwk k hkl]
        exact hz k (by omega) i
  obtain ⟨z, hxz, hz⟩ := key L
  exact ⟨z, hxz, fun k hk => hz k (by omega)⟩

end LabelledHierarchy

/-- The reflexive transitive closure of a symmetric relation is symmetric. -/
private theorem reflTransGen_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a)
    {a b : α} (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (hr _ _ hbc) ih

variable {N L : ℕ}

/-- **Sec. VI** (`peixoto2017:sec6:constraint`). The constraint on the moves "does not break
ergodicity": any two labelled hierarchies of depth `L` of the nodes are joined by a finite
sequence of moves, each of whose reverse is a move too (the moves that the Metropolis-Hastings
chain can accept). The partitions are labelled: a new group takes the next label and an emptied
group's label is removed with the labels above it decreasing by one (`LabelledHierarchy.Move`).
From any state, the groups of each level, from the top down, can be merged into the group `0` by
moves that empty only the last group, which reaches the hierarchy with one group at every level;
the paper's reason, that "all partitions in the upper levels will be allowed to change at some
point", is that these merges at a level are possible once the level above has one group. -/
theorem sec6_constraint (x y : LabelledHierarchy N L) :
    Relation.ReflTransGen (fun a b : LabelledHierarchy N L => a.Move b ∧ b.Move a) x y := by
  obtain ⟨zx, hx, hzx⟩ := x.exists_merge_all
  obtain ⟨zy, hy, hzy⟩ := y.exists_merge_all
  obtain rfl : zx = zy := LabelledHierarchy.eq_of_label _ _ fun k i => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [LabelledHierarchy.label_zero, LabelledHierarchy.label_zero]
    · rw [hzx k hk, hzy k hk]
  exact hx.trans (reflTransGen_symm (fun _ _ h => h.symm) hy)

/-- Every state can stay: at a depth `L ≥ 2`, the proposal of the current group is a move from a
state to itself. -/
theorem LabelledHierarchy.move_self (hL : 2 ≤ L) (x : LabelledHierarchy N L) : x.Move x := by
  obtain ⟨i₀⟩ : Nonempty (Fin N) := ⟨⟨0, x.pos⟩⟩
  refine ⟨1, le_rfl, by omega, i₀, x.label 1 i₀, (x.label_lt_numGroups 1 i₀).le,
    fun _ => ⟨i₀, rfl, rfl⟩, fun k i => ?_⟩
  by_cases hk : k = 1
  · rw [ite_eq_left hk, hk]
    unfold movedLabel
    rw [ite_eq_right fun h => h.1 rfl]
    by_cases hi : x.label (1 - 1) i = x.label (1 - 1) i₀
    · rw [ite_eq_left hi]
      exact x.label_succ_eq_of_label_eq hi
    · rw [ite_eq_right hi]
  · rw [ite_eq_right hk]

/-! ## The posterior on the labelled hierarchies -/

/-- The joint `P(A, k, {e_l}, {b_l})` of the hierarchical model (Eqs. (44)-(45)) at a labelled
hierarchy of the nodes, through the library's nested state. -/
noncomputable def hierarchyJoint (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    {L : ℕ} (x : LabelledHierarchy N L) : ℝ :=
  nestedJoint kind E A x.toNested.2.1 x.toNested.2.2

/-- The posterior `P({b_l} | A)` (Eq. (74)) on the labelled hierarchies of depth `L` of the
nodes: the joint normalized over them. -/
noncomputable def hierarchyPosterior (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    {L : ℕ} (x : LabelledHierarchy N L) : ℝ :=
  hierarchyJoint kind E A x / ∑ y : LabelledHierarchy N L, hierarchyJoint kind E A y

/-! ### The factors of the joint -/

private theorem xi_pos {n : ℕ} (A : Fin n → Fin n → ℕ) : 0 < xi A := by
  unfold xi
  positivity

private theorem multichoose_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < Nat.multichoose n k := by
  rw [Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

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

private theorem degreePrior_pos (kind : DegreePriorKind) {n m : ℕ} {e : Fin m → Fin m → ℕ}
    {b : Fin n → Fin m} {k : Fin n → ℕ} (hb : Function.Surjective b) (hk : DegreesFit k b e) :
    0 < degreePrior kind e b k := by
  unfold degreePrior
  rw [ite_eq_left hk]
  have hn := fun r => blockSize_pos hb r
  cases kind
  · exact prod_pos fun r _ => div_pos (by positivity)
      (mul_pos (pow_pos (by exact_mod_cast hn r) _) (by positivity))
  · exact prod_pos fun r _ => inv_pos.2 (by exact_mod_cast multichoose_pos (hn r) _)
  · exact prod_pos fun r _ => div_pos (by positivity)
      (by exact_mod_cast restrictedPartitionCount_pos _ (hn r))

private theorem partitionPrior_pos {n m : ℕ} {b : Fin n → Fin m} (hb : Function.Surjective b)
    (hn : 1 ≤ n) : 0 < partitionPrior b := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_surjective b hb
  have hm : 0 < m := Fin.pos (b ⟨0, hn⟩)
  have hC : 0 < (n - 1).choose (m - 1) := Nat.choose_pos (by omega)
  unfold partitionPrior
  rw [ite_eq_left hb]
  exact div_pos (div_pos (div_pos (by positivity) (by positivity)) (by exact_mod_cast hC))
    (by exact_mod_cast hn)

private theorem multigraphSBM_pos {n m : ℕ} {G : Fin n → Fin n → ℕ} (hG : IsAdj G)
    {b : Fin n → Fin m} (hb : Function.Surjective b) : 0 < multigraphSBM G b := by
  rw [multigraphSBM, ite_eq_left hG]
  have hn := fun r => blockSize_pos hb r
  refine mul_pos (prod_pos fun r _ => prod_pos fun s _ => inv_pos.2 ?_)
    (prod_pos fun r _ => inv_pos.2 ?_)
  · exact_mod_cast multichoose_pos (Nat.mul_pos (hn r) (hn s)) _
  · have h2 : 2 ≤ blockSize b r * (blockSize b r + 1) := by
      have := hn r
      nlinarith
    exact_mod_cast multichoose_pos (Nat.div_pos h2 two_pos) _

/-- The prior of the top level, one group holding the `2E` half-edges, is `1`. -/
private theorem hierarchyPrior_top_pos (E : ℕ) {e : Fin 1 → Fin 1 → ℕ}
    (he : ∑ r, ∑ s, e r s = 2 * E) : 0 < hierarchyPrior E e .top := by
  simp only [Fin.sum_univ_one] at he
  rw [hierarchyPrior, ite_eq_left he]
  exact one_pos

/-- The prior of the upper levels of a labelled hierarchy, above a multigraph on its objects with
`E` edges, is positive. -/
private theorem hierarchyPrior_toHierarchy_pos (E : ℕ) : ∀ {n L : ℕ} (x : LabelledHierarchy n L)
    {e : Fin n → Fin n → ℕ}, IsAdj e → ∑ r, ∑ s, e r s = 2 * E →
      0 < hierarchyPrior E e x.toHierarchy
  | _, 0, x, e, _, hs => by
    obtain ⟨rfl⟩ := x
    exact hierarchyPrior_top_pos E hs
  | n, L + 1, x, e, he, hs => by
    by_cases hn : n = 1
    · subst hn
      rw [LabelledHierarchy.toHierarchy_of_one]
      exact hierarchyPrior_top_pos E hs
    rw [LabelledHierarchy.toHierarchy_succ_of_ne x hn, hierarchyPrior]
    exact mul_pos (mul_pos (multigraphSBM_pos he x.2.1.2) (partitionPrior_pos x.2.1.2 x.pos))
      (hierarchyPrior_toHierarchy_pos E x.2.2 (isAdj_blockEdges he _)
        (by rw [sum_blockEdges, hs]))

/-- The posterior on the labelled hierarchies of depth `L ≥ 1` is the posterior of the nested
states of the library with the prior `P(L') = 1/L` on the depth `L' ≤ L` (Sec. III D,
`nestedJointWithDepth`): the nested states of depth at most `L` with nonzero joint are those of the
labelled hierarchies, the others having an empty group and the prior `0` of Eq. (23). -/
theorem hierarchyPosterior_eq (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    {L : ℕ} (hL : 1 ≤ L) (x : LabelledHierarchy N L) :
    hierarchyPosterior kind E A x =
      normalizedPosterior (nestedJointWithDepth kind E L A) x.toNested := by
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hval : ∀ y : LabelledHierarchy N (L + 1),
      nestedJointWithDepth kind E (L + 1) A y.toNested =
        (((L + 1 : ℕ) : ℝ))⁻¹ * hierarchyJoint kind E A y := fun y => by
    have hle : y.toNested.2.2.numLevels + 1 ≤ L + 1 :=
      Nat.succ_le_succ (LabelledHierarchy.numLevels_toHierarchy_le y.2.2)
    rw [nestedJointWithDepth, ite_eq_left hle]
    rfl
  -- the nested states of depth at most `L + 1` with nonzero joint are labelled hierarchies
  have hsupp : Function.support (nestedJointWithDepth kind E (L + 1) A) ⊆
      Set.range (LabelledHierarchy.toNested (N := N) (L := L + 1)) := by
    rintro ⟨B, b, h⟩ hz
    rw [Function.mem_support, nestedJointWithDepth] at hz
    have hlev : h.numLevels + 1 ≤ L + 1 := by
      by_contra hc
      rw [ite_eq_right hc, zero_mul] at hz
      exact hz rfl
    have hJ : nestedJoint kind E A b h ≠ 0 := right_ne_zero_of_mul hz
    rw [nestedJoint] at hJ
    have hb : Function.Surjective b := by
      by_contra hb
      apply hJ
      rw [partitionPrior, ite_eq_right hb, mul_zero, zero_mul]
    obtain ⟨x', hx'⟩ := LabelledHierarchy.exists_toHierarchy_eq h (right_ne_zero_of_mul hJ)
      (L := L) (by omega)
    have hBN := Fintype.card_le_of_surjective b hb
    simp only [Fintype.card_fin] at hBN
    refine ⟨⟨⟨B, Nat.lt_succ_of_le hBN⟩, ⟨b, hb⟩, x'⟩, ?_⟩
    change (⟨B, b, x'.toHierarchy⟩ : (B : ℕ) × (Fin N → Fin B) × Hierarchy B) = ⟨B, b, h⟩
    rw [hx']
  have hsum : ∑' z, nestedJointWithDepth kind E (L + 1) A z =
      (((L + 1 : ℕ) : ℝ))⁻¹ * ∑ y : LabelledHierarchy N (L + 1), hierarchyJoint kind E A y := by
    rw [← LabelledHierarchy.toNested_injective.tsum_eq hsupp, tsum_fintype, mul_sum]
    exact sum_congr rfl fun y _ => hval y
  rw [normalizedPosterior, hsum, hval, hierarchyPosterior]
  exact (mul_div_mul_left _ _ (inv_ne_zero (by positivity))).symm

/-- For a multigraph `A` with `E` edges, the joint is positive at every labelled hierarchy: every
factor of Eq. (45) is positive when no group is empty. -/
theorem hierarchyJoint_pos (kind : DegreePriorKind) {E : ℕ} {A : Fin N → Fin N → ℕ}
    (hA : IsAdj A) (hE : numEdges A = E) {L : ℕ} (x : LabelledHierarchy N L) :
    0 < hierarchyJoint kind E A x := by
  have hN : 1 ≤ N := x.pos
  have key : ∀ {B : ℕ} (b : Fin N → Fin B) (h : Hierarchy B), Function.Surjective b →
      0 < hierarchyPrior E (blockEdges A b) h → 0 < nestedJoint kind E A b h := by
    intro B b h hb hh
    have hL : likelihood (degree A) (blockEdges A b) b A = xi A / omega (blockEdges A b) := by
      rw [equation3, ite_eq_left ⟨hA, rfl, rfl⟩]
    rw [nestedJoint, hL]
    exact mul_pos (mul_pos (mul_pos (div_pos (xi_pos A) (by rw [omega_eq_xi]; exact xi_pos _))
      (degreePrior_pos kind hb fun r => (edgeTotal_blockEdges A b r).symm))
      (partitionPrior_pos hb hN)) hh
  have hs : ∀ {B : ℕ} (b : Fin N → Fin B), ∑ r, ∑ s, blockEdges A b r s = 2 * E := fun b => by
    rw [sum_blockEdges, sum_eq_two_mul_numEdges hA, hE]
  cases L with
  | zero =>
    have hsurj : Function.Surjective (fun _ : Fin N => (0 : Fin 1)) :=
      fun r => ⟨⟨0, hN⟩, Subsingleton.elim _ _⟩
    exact key _ .top hsurj (hierarchyPrior_top_pos E (hs _))
  | succ L =>
    exact key x.2.1.1 x.2.2.toHierarchy x.2.1.2
      (hierarchyPrior_toHierarchy_pos E x.2.2 (isAdj_blockEdges hA _) (hs _))

/-- For a multigraph `A` with `E` edges, the posterior on the labelled hierarchies is a positive
probability vector. -/
theorem hierarchyPosterior_pos (kind : DegreePriorKind) {E : ℕ} {A : Fin N → Fin N → ℕ}
    (hA : IsAdj A) (hE : numEdges A = E) {L : ℕ} (x : LabelledHierarchy N L) :
    0 < hierarchyPosterior kind E A x :=
  div_pos (hierarchyJoint_pos kind hA hE x)
    (sum_pos (fun y _ => hierarchyJoint_pos kind hA hE y) ⟨x, mem_univ _⟩)

/-- For a multigraph `A` with `E` edges, the posterior sums to `1` over the labelled hierarchies,
when there is one. -/
theorem sum_hierarchyPosterior (kind : DegreePriorKind) {E : ℕ} {A : Fin N → Fin N → ℕ}
    (hA : IsAdj A) (hE : numEdges A = E) {L : ℕ} [Nonempty (LabelledHierarchy N L)] :
    ∑ x : LabelledHierarchy N L, hierarchyPosterior kind E A x = 1 := by
  simp only [hierarchyPosterior]
  rw [← sum_div, div_self (sum_pos (fun y _ => hierarchyJoint_pos kind hA hE y)
    univ_nonempty).ne']

/-! ## Finite Markov chains

Stationary laws and detailed balance for a transition matrix on a finite set of states, and the
statement of Fréchet 1938's convergence theorem for regular finite chains
(`Frechet1938Convergence`). -/

section FiniteChains

variable {S : Type*} [Fintype S]

/-- `π` is a stationary law of `P`: a probability vector with `π P = π`. -/
def IsStationary (P : Matrix S S ℝ) (π : S → ℝ) : Prop :=
  (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1 ∧ Matrix.vecMul π P = π

/-- The detailed balance equations `π x P x y = π y P y x`. -/
def IsReversible (P : Matrix S S ℝ) (π : S → ℝ) : Prop :=
  ∀ x y, π x * P x y = π y * P y x

/-- **Detailed balance implies stationarity.** A probability vector in detailed balance with a
row-stochastic matrix is a stationary law of it. -/
theorem IsReversible.isStationary [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1)
    (hrev : IsReversible P π) : IsStationary P π := by
  refine ⟨hπ0, hπ1, ?_⟩
  funext y
  calc Matrix.vecMul π P y = ∑ x, π x * P x y := rfl
    _ = ∑ x, π y * P y x := Finset.sum_congr rfl fun x _ ↦ hrev x y
    _ = π y * ∑ x, P y x := (Finset.mul_sum _ _ _).symm
    _ = π y := by rw [Matrix.sum_row_of_mem_rowStochastic hP y, mul_one]

end FiniteChains

/-- **Fréchet's convergence theorem for regular finite chains** (Fréchet 1938), the result that
the convergence of the chain of Sec. VI rests on: for a row-stochastic matrix `P` on a finite
nonempty set of states that is regular (primitive: some power has all entries positive;
equivalently, irreducible with circuits of lengths of greatest common divisor one) and a
stationary law `π` of `P`, the `N`-step transition probabilities `(P ^ N) i j` tend to `π j`. -/
def Frechet1938Convergence : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ),
    P ∈ Matrix.rowStochastic ℝ S → P.IsPrimitive → ∀ {π : S → ℝ}, IsStationary P π →
      ∀ i j, Tendsto (fun N : ℕ ↦ (P ^ N) i j) atTop (𝓝 (π j))

/-- For a nonnegative matrix, a positive entry `(P ^ k) i j` and a positive entry `P j l` give a
positive entry `(P ^ (k + 1)) i l`. -/
private theorem pow_succ_apply_pos {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {k : ℕ} {i j l : S} (hk : 0 < (P ^ k) i j) (hjl : 0 < P j l) :
    0 < (P ^ (k + 1)) i l := by
  rw [pow_succ, Matrix.mul_apply]
  exact (mul_pos hk hjl).trans_le (single_le_sum (f := fun x => (P ^ k) i x * P x l)
    (fun x _ => mul_nonneg (Matrix.pow_apply_nonneg hP k i x) (hP x l)) (mem_univ j))

/-- An irreducible nonnegative matrix with a positive diagonal is primitive: a path of positive
entries from `i` to `j` can be lengthened by the loop at `j` to any greater length, so the power
whose exponent exceeds the lengths of such paths chosen for all the pairs has all its entries
positive. -/
theorem isPrimitive_of_isIrreducible_of_diag_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : P.IsIrreducible) (hdiag : ∀ x, 0 < P x x) : P.IsPrimitive := by
  choose k _ hk using (Matrix.isIrreducible_iff_exists_pow_pos hP.nonneg).1 hP
  have hmono : ∀ i j m, k i j ≤ m → 0 < (P ^ m) i j := by
    intro i j m hm
    induction m, hm using Nat.le_induction with
    | base => exact hk i j
    | succ m _ ih => exact pow_succ_apply_pos hP.nonneg ih (hdiag j)
  refine ⟨hP.nonneg, (univ : Finset (S × S)).sup (fun p => k p.1 p.2) + 1, Nat.succ_pos _,
    fun i j => hmono i j _ ?_⟩
  exact (le_sup (f := fun p : S × S => k p.1 p.2) (mem_univ (i, j))).trans (Nat.le_succ _)

/-! ## The Metropolis-Hastings matrix -/

section Metropolis

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The transition matrix of the Metropolis-Hastings chain (Eq. (77)) with target `π` and proposal
matrix `Q` (`Q x y` the probability that the proposal from `x` leads to `y`): off the diagonal,
`P x y = Q x y min(1, π y Q y x / (π x Q x y))` (`mhStep`); on the diagonal, the mass of the
rejected proposals and of the proposals that stay, `1 - ∑_{y ≠ x} P x y`. -/
noncomputable def mhMatrix (π : S → ℝ) (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y => if x = y then 1 - ∑ z ∈ univ.erase x, mhStep π Q x z else mhStep π Q x y

omit [Fintype S] [DecidableEq S] in
/-- The Metropolis-Hastings step is nonnegative. -/
private theorem mhStep_nonneg {π : S → ℝ} (hπ : ∀ x, 0 < π x) {Q : Matrix S S ℝ}
    (hQ : ∀ x y, 0 ≤ Q x y) (x y : S) : 0 ≤ mhStep π Q x y :=
  mul_nonneg (hQ x y) (le_min zero_le_one
    (div_nonneg (mul_nonneg (hπ y).le (hQ y x)) (mul_nonneg (hπ x).le (hQ x y))))

/-- The accepted mass of the proposals that leave a row is at most the mass of those proposals,
`1 - Q x x`. -/
private theorem sum_mhStep_le {π : S → ℝ} {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) (x : S) :
    ∑ z ∈ univ.erase x, mhStep π Q x z ≤ 1 - Q x x := by
  have h := Matrix.sum_row_of_mem_rowStochastic hQ x
  rw [← add_sum_erase _ _ (mem_univ x)] at h
  have hle : ∑ z ∈ univ.erase x, mhStep π Q x z ≤ ∑ z ∈ univ.erase x, Q x z :=
    sum_le_sum fun z _ => mul_le_of_le_one_right (hQ.1 x z) (min_le_left _ _)
  linarith

private theorem mhMatrix_self {π : S → ℝ} {Q : Matrix S S ℝ} (x : S) :
    mhMatrix π Q x x = 1 - ∑ z ∈ univ.erase x, mhStep π Q x z := by
  rw [mhMatrix, Matrix.of_apply, ite_eq_left rfl]

private theorem mhMatrix_of_ne {π : S → ℝ} {Q : Matrix S S ℝ} {x y : S} (h : x ≠ y) :
    mhMatrix π Q x y = mhStep π Q x y := by
  rw [mhMatrix, Matrix.of_apply, ite_eq_right h]

/-- The Metropolis-Hastings matrix of a row-stochastic proposal is row-stochastic: the acceptance
is at most `1`, so the accepted mass of a row is at most `1`. -/
theorem mhMatrix_mem_rowStochastic {π : S → ℝ} (hπ : ∀ x, 0 < π x) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) : mhMatrix π Q ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · by_cases hxy : x = y
    · subst hxy
      have := sum_mhStep_le (π := π) hQ x
      rw [mhMatrix_self]
      linarith [hQ.1 x x]
    · rw [mhMatrix_of_ne hxy]
      exact mhStep_nonneg hπ hQ.1 x y
  · rw [← add_sum_erase _ _ (mem_univ x),
      sum_congr rfl fun y hy => mhMatrix_of_ne fun h => ne_of_mem_erase hy h.symm, mhMatrix_self]
    ring

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), detailed balance of the matrix: the
Metropolis-Hastings matrix is in detailed balance with its positive target, whatever the
nonnegative proposal (`sec6_detailedBalance` off the diagonal). -/
theorem mhMatrix_isReversible {π : S → ℝ} (hπ : ∀ x, 0 < π x) {Q : Matrix S S ℝ}
    (hQ : ∀ x y, 0 ≤ Q x y) : IsReversible (mhMatrix π Q) π := by
  intro x y
  by_cases hxy : x = y
  · rw [hxy]
  · simp only [mhMatrix, Matrix.of_apply, hxy, Ne.symm hxy, ↓reduceIte]
    exact sec6_detailedBalance π Q hπ hQ x y

/-- The diagonal of the Metropolis-Hastings matrix is at least that of the proposal: a proposal
to stay is always accepted. -/
theorem le_mhMatrix_self {π : S → ℝ} (hπ : ∀ x, 0 < π x) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) (x : S) : Q x x ≤ mhMatrix π Q x x := by
  have := sum_mhStep_le (π := π) hQ x
  rw [mhMatrix_self]
  linarith

end Metropolis

/-! ## The chain of Sec. VI -/

section Chain

variable {N L : ℕ} {π : LabelledHierarchy N L → ℝ}
  {Q : Matrix (LabelledHierarchy N L) (LabelledHierarchy N L) ℝ}

/-- The diagonal of the Metropolis-Hastings matrix is positive: at depth `L ≥ 2` the proposal to
stay is a move, always accepted; at depth `L ≤ 1` there is one state at most, which stays with
probability `1`. -/
private theorem mhMatrix_self_pos (hπ : ∀ x, 0 < π x) (hQ : Q ∈ Matrix.rowStochastic ℝ _)
    (hmove : ∀ x y, x.Move y → 0 < Q x y) (x : LabelledHierarchy N L) :
    0 < mhMatrix π Q x x := by
  by_cases hL : 2 ≤ L
  · exact (hmove x x (x.move_self hL)).trans_le (le_mhMatrix_self hπ hQ x)
  have hsub : ∀ y : LabelledHierarchy N L, y = x := fun y =>
    LabelledHierarchy.eq_of_label _ _ fun k i => by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [LabelledHierarchy.label_zero, LabelledHierarchy.label_zero]
      · rw [y.label_eq_zero_of_le (by omega), x.label_eq_zero_of_le (by omega)]
  have he : univ.erase x = ∅ := by
    ext y
    simp [hsub y]
  rw [mhMatrix_self, he, sum_empty, sub_zero]
  exact one_pos

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), irreducibility. For a positive target and a
row-stochastic proposal that gives every move a positive probability ("any choice with nonzero
probability for all values of `s`", such as Eqs. (79)-(80), `equation79_pos`,
`equation80_pos`), the Metropolis-Hastings matrix is irreducible: a move whose reverse is a move
has a positive probability, and these moves join any two states (`sec6_constraint`). -/
theorem sec6_ergodic_irreducible (hπ : ∀ x, 0 < π x) (hQ : Q ∈ Matrix.rowStochastic ℝ _)
    (hmove : ∀ x y, x.Move y → 0 < Q x y) : (mhMatrix π Q).IsIrreducible := by
  have hP := mhMatrix_mem_rowStochastic hπ hQ
  -- a move whose reverse is a move has a positive probability
  have hR : ∀ a b : LabelledHierarchy N L, a.Move b ∧ b.Move a → 0 < mhMatrix π Q a b := by
    rintro a b ⟨hab, hba⟩
    by_cases h : a = b
    · subst h
      exact mhMatrix_self_pos hπ hQ hmove a
    · rw [mhMatrix_of_ne h]
      have h1 := hmove a b hab
      exact mul_pos h1 (lt_min one_pos
        (div_pos (mul_pos (hπ b) (hmove b a hba)) (mul_pos (hπ a) h1)))
  rw [Matrix.isIrreducible_iff_exists_pow_pos hP.1]
  intro x y
  -- the moves that join `x` to `y` give a positive entry of a power
  have hpath : ∀ z, Relation.ReflTransGen (fun a b : LabelledHierarchy N L => a.Move b ∧ b.Move a)
      x z → ∃ k, 0 < (mhMatrix π Q ^ k) x z := by
    intro z hz
    induction hz with
    | refl => exact ⟨0, by simp⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, pow_succ_apply_pos hP.1 hk (hR _ _ hbc)⟩
  obtain ⟨k, hk⟩ := hpath y (sec6_constraint x y)
  exact ⟨k + 1, Nat.succ_pos _, pow_succ_apply_pos hP.1 hk (mhMatrix_self_pos hπ hQ hmove y)⟩

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), aperiodicity, which the convergence needs beyond
the paper's "ergodicity": every state has a positive probability of staying, since the proposal of
the current group (`s = r`) is a move that stays (`LabelledHierarchy.move_self`), always
accepted; at depth `L ≤ 1` there is at most one state. -/
theorem sec6_ergodic_stay (hπ : ∀ x, 0 < π x) (hQ : Q ∈ Matrix.rowStochastic ℝ _)
    (hmove : ∀ x y, x.Move y → 0 < Q x y) (x : LabelledHierarchy N L) :
    0 < mhMatrix π Q x x :=
  mhMatrix_self_pos hπ hQ hmove x

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), primitivity: irreducible with a positive diagonal,
the Metropolis-Hastings matrix is primitive. -/
theorem sec6_ergodic_primitive (hπ : ∀ x, 0 < π x) (hQ : Q ∈ Matrix.rowStochastic ℝ _)
    (hmove : ∀ x y, x.Move y → 0 < Q x y) : (mhMatrix π Q).IsPrimitive :=
  isPrimitive_of_isIrreducible_of_diag_pos (sec6_ergodic_irreducible hπ hQ hmove)
    (sec6_ergodic_stay hπ hQ hmove)

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), stationarity: for a multigraph `A` with `E` edges,
the posterior on the labelled hierarchies is a stationary law of the Metropolis-Hastings matrix,
by detailed balance (`mhMatrix_isReversible`). -/
theorem sec6_ergodic_stationary (kind : DegreePriorKind) {E : ℕ} {A : Fin N → Fin N → ℕ}
    (hA : IsAdj A) (hE : numEdges A = E) [Nonempty (LabelledHierarchy N L)]
    (hQ : Q ∈ Matrix.rowStochastic ℝ _) :
    IsStationary (mhMatrix (hierarchyPosterior kind E A) Q) (hierarchyPosterior kind E A) :=
  have hπ : ∀ z : LabelledHierarchy N L, 0 < hierarchyPosterior kind E A z :=
    hierarchyPosterior_pos kind hA hE
  IsReversible.isStationary (mhMatrix_mem_rowStochastic hπ hQ) (fun x => (hπ x).le)
    (sum_hierarchyPosterior kind hA hE) (mhMatrix_isReversible hπ fun _ _ => hQ.1 _ _)

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`). The Metropolis-Hastings chain on the labelled
hierarchies of depth `L` of a multigraph `A` with `E` edges, with a row-stochastic proposal that
gives every move a positive probability and the posterior as its target, samples the posterior
eventually: from every state `x`, the probability of being at `y` after `n` steps tends to the
posterior of `y`. Fréchet 1938's convergence theorem for regular finite chains is the
hypothesis `Frechet1938Convergence`. -/
theorem sec6_ergodic (hconv : Frechet1938Convergence) (kind : DegreePriorKind) {E : ℕ}
    {A : Fin N → Fin N → ℕ} (hA : IsAdj A) (hE : numEdges A = E)
    (hQ : Q ∈ Matrix.rowStochastic ℝ _) (hmove : ∀ x y, x.Move y → 0 < Q x y)
    (x y : LabelledHierarchy N L) :
    Tendsto (fun n : ℕ ↦ (mhMatrix (hierarchyPosterior kind E A) Q ^ n) x y) atTop
      (𝓝 (hierarchyPosterior kind E A y)) := by
  have : Nonempty (LabelledHierarchy N L) := ⟨x⟩
  have hπ : ∀ z : LabelledHierarchy N L, 0 < hierarchyPosterior kind E A z :=
    hierarchyPosterior_pos kind hA hE
  exact hconv _ _ (mhMatrix_mem_rowStochastic hπ hQ) (sec6_ergodic_primitive hπ hQ hmove)
    (sec6_ergodic_stationary kind hA hE hQ) x y

end Chain

end Peixoto2017
