module

public import Peixoto2017.Asymptotics.Ergodicity
public import Peixoto2017.Sampling
public import Mathlib.Order.Partition.Finpartition
import Peixoto2017.Basic.Data.Finset
import MarkovChains.Period.Basic
import Peixoto2017.Bridges
import IntegerPartitions.EulerRecurrence.Basic
import IntegerPartitions.Recurrence.Basic
import Peixoto2017.Model

/-! # Peixoto 2017, Sec. VI: what the chain of Eqs. (77)-(80) samples

The paper states that the Markov chain of Sec. VI samples the posterior of Eq. (74): moves are
accepted "so that after a sufficiently long equilibration time, the hierarchical partitions are
sampled according to Eq. (74)"; "if the moves at the individual levels are reversible, the
overall distribution will correspond to the desired full posterior of Eq. (74)"; and move
proposals with nonzero probability for every target, with the Metropolis-Hastings criterion, "are
sufficient to guarantee that hierarchical partitions are eventually sampled from the correct
posterior distribution" (`peixoto2017:sec6:ergodic`). Sec. VII takes the posterior
`P(A, {b_l})/P(A)` to be the law of the partitions that the algorithm gives. The printed claim
fails: the chain as printed does not sample Eq. (74) (`sec6_ergodic_printed_false`,
`sec6_ergodic_printed_false_labelled`, `sec6_ergodic_printed_false_sweep`). This module states the
chain as printed, its stationary law, the counterexample, and the corrected chain, which samples
Eq. (74).

## Labelled and unlabelled partitions

Eq. (74) is a law on the labelled partitions: the prior of Eq. (23), with `P(b | n) = ∏_r n_r!/N!`,
`P(n | B)` and `P(B) = 1/N`, sums to one over the numbers `B` from `1` to `N` and the maps of the
nodes onto `Fin B` (`equation23_sum`), each labelling of a partition being counted apart
(`labelledLaw`, `hierarchyPosterior_eq_labelledLaw`). The joint does not depend on the labels
(`depthTwoJoint_relabelInvariant`), and a partition into `B` groups has `B!` labellings
(`UnlabelledPartition.card_labellings`), so the law that Eq. (74) gives to the unlabelled
partitions (`labelledLawImage`, `depthTwoPosterior`) weighs a partition into `B` groups by `B!`
times the joint of one labelling.

## The chain as printed

For a node `i` in the group `r`, the proposals of Eqs. (79)-(80) offer the `B` groups and one new
group, and Eq. (77) accepts the move to `s` with the probability
`min{1, e^{Δ ln P} P(b_i = s → r) / P(b_i = r → s)}`, where `Δ ln P` is the difference of the
logarithms of the joint at the current labelling (Eq. (78)) and `P(b_i = r → s)`,
`P(b_i = s → r)` are the probabilities of Eqs. (79)-(80) of the move and of its reverse. The
paper does not say which label the new group takes, nor how the labels change when a group
empties: the move on the labelled partitions is stated for every deterministic rule for the labels
(`LabelRule`, `printedLabelledKernel`), among them the library's rule, whose moves are those of
`sec6_ergodic` (`LabelRule.library`, `LabelRule.library_move_iff`). The joint and the proposals
do not depend on the labels (`depthTwoJoint_relabelInvariant`, `MoveProposal.uniform_equivariant`,
`MoveProposal.smart_equivariant`), so, whatever the rule, the probability that the move of a node
leads from a labelled partition to the labellings of an unlabelled partition depends only on the
two unlabelled partitions: the move of each node, and the chain that moves a node chosen at
random, lump onto chains on the unlabelled partitions (`printedLabelledKernel_lump`,
`printedLabelledChain_lump`; `printedKernel`, `printedChain`, `printedKernel_apply_of_ne`). These
are Metropolis-Hastings chains of the joint of one labelling, reversible with respect to the law
proportional to it (`sec6_ergodic_printedChain`), and the chain converges to that law, by
Fréchet's theorem as in `sec6_ergodic` (`sec6_ergodic_printedChain_tendsto`). That law is the
one that Eq. (74) gives when the joint of a partition into `B` groups is divided by `B!`
(`oneLabellingLaw_eq`).

## The counterexample

For two nodes joined by one edge, at depth two (the bottom partition, and above it the top level
with one group), the law proportional to the joint of one labelling gives the partition into two
groups the probability `1/7` (`1/5` with the uniform prior of the degrees), and Eq. (74) gives it
`1/4` (`1/3`): the odds of the partition into two groups against the partition into one are twice
as large under Eq. (74). Eq. (74) is a stationary law neither of the move of either node nor of
the chain that picks a node at random, on the unlabelled partitions (`sec6_ergodic_printed_false`)
and on the labelled ones, whatever the rule for the labels (`sec6_ergodic_printed_false_labelled`),
nor of any sweep, that is any composition of the moves of the nodes in any order
(`sec6_ergodic_printed_false_sweep`).

## The corrected chain

Multiplying the ratio of Eq. (77) by `B'!/B!`, where `B` and `B'` are the numbers of groups before
and after the move (the factor `B + 1` for a move that creates a group, `1/B` for a move that
empties one, `1` otherwise), that is running the chain as printed with the joint multiplied by `B!`
(`correctedKernel_eq_printedKernel`), gives a chain reversible with respect to the law that
Eq. (74) gives to the unlabelled partitions (`sec6_ergodic_correctedChain`), which converges to it
(`sec6_ergodic_corrected`).

## Scope

One level moves, freely: a level whose joint, as a function of its labelled partition, does not
depend on the labels, every group and the new one being a possible target; for the model, the
bottom level at depth two, below a top level with one group (`depthTwoJoint`). A level below a
level with several groups is not covered: its moves are constrained (`sec6_constraint`), and
relabelling it relabels the level above. The general results are stated for the move of each node
and for the chain that picks a node uniformly at random at each step; the paper attempts one move
for each node in turn, in sweeps, and sweeps are covered by the counterexample at two nodes. The
library's `sec6_ergodic` states a different reading, at every depth: a Metropolis-Hastings chain on
the labelled hierarchies with the same moves, whose acceptance uses the probabilities of the
labelled moves (zero for a move that no single move undoes) instead of those of Eqs. (79)-(80),
and whose stationary law is Eq. (74) on the labelled hierarchies. -/

@[expose] public section

namespace Peixoto2017

open Finset Filter Topology
open scoped Nat

variable {N : ℕ}

/-! ## Unlabelled partitions -/

/-- The unlabelled partitions of the nodes `Fin N`: their groups as nonempty disjoint sets of
nodes that cover the nodes, with no labels (Mathlib's `Finpartition` of `univ`). -/
abbrev UnlabelledPartition (N : ℕ) : Type :=
  Finpartition (univ : Finset (Fin N))

/-- The unlabelled partition of a labelling `b`: the nodes `i` and `j` are in one group when
`b i = b j` (the kernel of `b`). The labels are forgotten, and so are the labels that no node
has. -/
def forgetLabels {B : ℕ} (b : Fin N → Fin B) : UnlabelledPartition N :=
  haveI : DecidableRel (Setoid.ker b).r := fun i j =>
    decidable_of_iff (b i = b j) Setoid.ker_def.symm
  Finpartition.ofSetoid (Setoid.ker b)

/-- A labelling of an unlabelled partition `P` into `B` groups: its groups numbered
`0, …, B - 1` in some order (`Finset.equivFin`), each node labelled by its group. -/
noncomputable def UnlabelledPartition.labelling (P : UnlabelledPartition N) (i : Fin N) :
    Fin #P.parts :=
  P.parts.equivFin ⟨P.part i, P.part_mem.2 (mem_univ i)⟩

/-- The labelled partitions of the nodes into nonempty groups, those of the prior of Eq. (23): a
number `B ≤ N` of groups and a map of the nodes onto `Fin B`. -/
abbrev LabelledPartition (N : ℕ) : Type :=
  (B : Fin (N + 1)) × {b : Fin N → Fin B // Function.Surjective b}

/-! ### Kernels of labellings -/

/-- The group of a node in the unlabelled partition of a labelling: the nodes with its label. -/
private theorem mem_part_forgetLabels {B : ℕ} (b : Fin N → Fin B) (i j : Fin N) :
    j ∈ (forgetLabels b).part i ↔ b i = b j := by
  unfold forgetLabels
  let _ : DecidableRel (Setoid.ker b).r := fun i j =>
    decidable_of_iff (b i = b j) Setoid.ker_def.symm
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- The groups of an unlabelled partition are the groups of its nodes. -/
private theorem parts_eq_image_part (P : UnlabelledPartition N) :
    P.parts = univ.image P.part := by
  ext p
  constructor
  · intro hp
    obtain ⟨j, hj⟩ := P.nonempty_of_mem_parts hp
    exact mem_image.2 ⟨j, mem_univ _, P.part_eq_of_mem hp hj⟩
  · intro hp
    obtain ⟨j, -, rfl⟩ := mem_image.1 hp
    exact P.part_mem.2 (mem_univ j)

/-- An unlabelled partition is determined by the groups of its nodes. -/
private theorem ext_part {P Q : UnlabelledPartition N}
    (h : ∀ i j, j ∈ P.part i ↔ j ∈ Q.part i) : P = Q := by
  have hpq : P.part = Q.part := funext fun i => Finset.ext (h i)
  exact Finpartition.ext (by rw [parts_eq_image_part, parts_eq_image_part, hpq])

/-- Two labellings give the same unlabelled partition if and only if they have the same kernel. -/
private theorem forgetLabels_eq_iff {B B' : ℕ} {b : Fin N → Fin B} {c : Fin N → Fin B'} :
    forgetLabels b = forgetLabels c ↔ ∀ i j, b i = b j ↔ c i = c j := by
  constructor
  · intro h i j
    rw [← mem_part_forgetLabels, ← mem_part_forgetLabels, h]
  · intro h
    exact ext_part fun i j => by rw [mem_part_forgetLabels, mem_part_forgetLabels, h]

/-- Composing a labelling with an injective map of the labels keeps its unlabelled partition. -/
private theorem forgetLabels_comp {B B' : ℕ} {f : Fin B → Fin B'} (hf : Function.Injective f)
    (b : Fin N → Fin B) : forgetLabels (f ∘ b) = forgetLabels b :=
  forgetLabels_eq_iff.2 fun _ _ => hf.eq_iff

/-- Two nodes have the same label in the labelling of `P` when they are in one group of `P`. -/
private theorem labelling_eq_iff (P : UnlabelledPartition N) (i j : Fin N) :
    P.labelling i = P.labelling j ↔ j ∈ P.part i := by
  unfold UnlabelledPartition.labelling
  rw [Equiv.apply_eq_iff_eq, Subtype.mk.injEq, eq_comm,
    P.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)]

/-- The labelling of an unlabelled partition is one of its labellings: forgetting its labels gives
the partition back. -/
theorem UnlabelledPartition.forgetLabels_labelling (P : UnlabelledPartition N) :
    forgetLabels P.labelling = P :=
  ext_part fun i j => by rw [mem_part_forgetLabels, labelling_eq_iff]

/-- The labelling of an unlabelled partition into `B` groups uses each of the `B` labels. -/
theorem UnlabelledPartition.labelling_surjective (P : UnlabelledPartition N) :
    Function.Surjective P.labelling := by
  intro k
  obtain ⟨j, hj⟩ := P.nonempty_of_mem_parts (P.parts.equivFin.symm k).2
  refine ⟨j, ?_⟩
  unfold UnlabelledPartition.labelling
  rw [show (⟨P.part j, P.part_mem.2 (mem_univ j)⟩ : P.parts) = P.parts.equivFin.symm k from
    Subtype.ext (P.part_eq_of_mem (P.parts.equivFin.symm k).2 hj), Equiv.apply_symm_apply]

/-- Two labellings onto their labels with the same unlabelled partition differ by a bijection of
the labels. -/
private theorem exists_equiv_of_forgetLabels_eq {B B' : ℕ} {b : Fin N → Fin B}
    {c : Fin N → Fin B'} (hb : Function.Surjective b) (hc : Function.Surjective c)
    (h : forgetLabels b = forgetLabels c) : ∃ σ : Fin B ≃ Fin B', ∀ j, c j = σ (b j) := by
  rw [forgetLabels_eq_iff] at h
  set f : Fin B → Fin B' := fun r => c (Function.surjInv hb r) with hf_def
  have hf : ∀ j, f (b j) = c j := fun j => (h _ _).1 (Function.surjInv_eq hb (b j))
  have hinj : Function.Injective f := by
    intro r r' hrr
    have := (h _ _).2 hrr
    rwa [Function.surjInv_eq hb, Function.surjInv_eq hb] at this
  have hsurj : Function.Surjective f := fun t => by
    obtain ⟨j, rfl⟩ := hc t
    exact ⟨b j, hf j⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun j => (hf j).symm⟩

/-- A labelling of `P` onto its labels is the labelling of `P` composed with a permutation. -/
private theorem exists_perm_of_labelling {P : UnlabelledPartition N} {B : ℕ}
    {c : Fin N → Fin B} (hc : Function.Surjective c) (hcP : forgetLabels c = P) :
    ∃ h : #P.parts = B, ∃ σ : Equiv.Perm (Fin B), c = σ ∘ (Fin.cast h ∘ P.labelling) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_forgetLabels_eq P.labelling_surjective hc
    (by rw [P.forgetLabels_labelling, hcP])
  have h : #P.parts = B := by simpa using Fintype.card_congr σ
  subst h
  exact ⟨rfl, σ, funext hσ⟩

/-- An unlabelled partition into `B` groups has `B!` labellings: the maps of the nodes onto
`Fin B` whose groups are those of the partition. -/
theorem UnlabelledPartition.card_labellings (P : UnlabelledPartition N) :
    #{b : Fin N → Fin #P.parts | Function.Surjective b ∧ forgetLabels b = P} = (#P.parts)! := by
  have himage : ({b : Fin N → Fin #P.parts | Function.Surjective b ∧ forgetLabels b = P} :
      Finset _) = univ.image fun σ : Equiv.Perm (Fin #P.parts) => σ ∘ P.labelling := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hc, hcP⟩
      obtain ⟨σ, hσ⟩ := exists_equiv_of_forgetLabels_eq P.labelling_surjective hc
        (by rw [P.forgetLabels_labelling, hcP])
      exact ⟨σ, funext fun j => (hσ j).symm⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.surjective.comp P.labelling_surjective,
        (forgetLabels_comp σ.injective _).trans P.forgetLabels_labelling⟩
  have hinj : Function.Injective fun σ : Equiv.Perm (Fin #P.parts) => σ ∘ P.labelling := by
    intro σ τ h
    ext r : 1
    obtain ⟨j, rfl⟩ := P.labelling_surjective r
    exact congrFun h j
  rw [himage, card_image_of_injective _ hinj, card_univ, Fintype.card_perm, Fintype.card_fin]

/-! ## The joint of a level and the move proposals -/

/-- The joint of one level as a function of its labelled partition, the other levels being fixed:
for each number `B` of groups and each map `b` of the `N` objects of the level below to `Fin B`,
the joint `P(A, {b_l})` with the partition `b` at this level. -/
abbrev LevelJoint (N : ℕ) : Type :=
  (B : ℕ) → (Fin N → Fin B) → ℝ

/-- The joint of a level does not depend on the labels of the groups: `J (σ ∘ b) = J b` for every
permutation `σ` of the labels. -/
def LevelJoint.RelabelInvariant (J : LevelJoint N) : Prop :=
  ∀ (B : ℕ) (σ : Equiv.Perm (Fin B)) (b : Fin N → Fin B), J B (σ ∘ b) = J B b

/-- The joint at an unlabelled partition: the joint at its labelling. -/
noncomputable def UnlabelledPartition.joint (J : LevelJoint N) (P : UnlabelledPartition N) : ℝ :=
  J #P.parts P.labelling

/-- A move proposal of Sec. VI (Eqs. (79)-(80)): for a labelled partition `b` into `B` groups and
a node `i`, the probability `P(b_i = r → s)` of proposing each target `s`, one of the `B` groups
(`s < B`) or a new group (`s = B`). -/
abbrev MoveProposal (N : ℕ) : Type :=
  (B : ℕ) → (Fin N → Fin B) → Fin N → Fin (B + 1) → ℝ

/-- The proposal does not depend on the labels: relabelling the groups by `σ` proposes the group
`σ s` with the probability of `s`, and the new group with the same probability. -/
def MoveProposal.Equivariant (q : MoveProposal N) : Prop :=
  ∀ (B : ℕ) (σ : Equiv.Perm (Fin B)) (b : Fin N → Fin B) (i : Fin N),
    (∀ s : Fin B, q B (σ ∘ b) i (σ s).castSucc = q B b i s.castSucc) ∧
      q B (σ ∘ b) i (Fin.last B) = q B b i (Fin.last B)

/-- The proposal of Eq. (79): each of the `B` groups and the new group with probability
`1/(B + 1)` (`uniformProposal`). -/
noncomputable def MoveProposal.uniform : MoveProposal N :=
  fun B _ _ s => uniformProposal B s

/-- The proposal of Eq. (80) at the bottom level of the network `A`: the target `s` with
probability `∑_t P(t | i) (e_ts + ε)/(e_t + ε(B + 1))`, the fractions `P(t | i)` of the neighbours
of `i` in each group (`neighbourFraction`) and the edge counts `e_ts` between the groups being
those of the labelled partition (`smartProposal`). -/
noncomputable def MoveProposal.smart (A : Fin N → Fin N → ℕ) (ε : ℝ) : MoveProposal N :=
  fun _ b i s => smartProposal (neighbourFraction A b i) (blockEdges A b) ε s

/-- **Eq. (79)** (`peixoto2017:eq79`). The proposal of Eq. (79) does not depend on the labels. -/
theorem MoveProposal.uniform_equivariant : (MoveProposal.uniform : MoveProposal N).Equivariant :=
  fun _ _ _ _ => ⟨fun _ => rfl, rfl⟩

/-! ### Relabelling the groups -/

section Relabel

variable {B : ℕ} (σ : Equiv.Perm (Fin B))

private theorem blockEdges_perm (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r t : Fin B) :
    blockEdges A (σ ∘ b) r t = blockEdges A b (σ.symm r) (σ.symm t) := by
  simp only [blockEdges, Function.comp_apply, ← Equiv.eq_symm_apply]

private theorem blockEdges_perm' (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    blockEdges A (σ ∘ b) = fun r t => blockEdges A b (σ.symm r) (σ.symm t) :=
  funext fun r => funext fun t => blockEdges_perm σ A b r t

private theorem edgeTotal_perm (e : Fin B → Fin B → ℕ) (r : Fin B) :
    edgeTotal (fun r t => e (σ.symm r) (σ.symm t)) r = edgeTotal e (σ.symm r) := by
  unfold edgeTotal
  exact Equiv.sum_comp σ.symm (e (σ.symm r))

private theorem blockSize_perm (b : Fin N → Fin B) (r : Fin B) :
    blockSize (σ ∘ b) r = blockSize b (σ.symm r) := by
  simp only [blockSize, Function.comp_apply, ← Equiv.eq_symm_apply]

private theorem neighbourFraction_perm (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N)
    (t : Fin B) : neighbourFraction A (σ ∘ b) i t = neighbourFraction A b i (σ.symm t) := by
  simp only [neighbourFraction, Function.comp_apply, ← Equiv.eq_symm_apply]

end Relabel

private theorem smartProposal_castSucc {B : ℕ} (w : Fin B → ℝ) (e : Fin B → Fin B → ℕ) (ε : ℝ)
    (u : Fin B) : smartProposal w e ε u.castSucc =
      ∑ t, w t * ((e t u : ℝ) + ε) / ((edgeTotal e t : ℝ) + ε * (B + 1)) := by
  simp [smartProposal]

private theorem smartProposal_last {B : ℕ} (w : Fin B → ℝ) (e : Fin B → Fin B → ℕ) (ε : ℝ) :
    smartProposal w e ε (Fin.last B) =
      ∑ t, w t * ε / ((edgeTotal e t : ℝ) + ε * (B + 1)) := by
  simp [smartProposal]

/-- **Eq. (80)** (`peixoto2017:eq80`). The proposal of Eq. (80) does not depend on the labels:
relabelling the groups relabels the neighbour fractions and the edge counts with them. -/
theorem MoveProposal.smart_equivariant (A : Fin N → Fin N → ℕ) (ε : ℝ) :
    (MoveProposal.smart A ε).Equivariant := by
  intro B σ b i
  simp only [MoveProposal.smart, smartProposal_castSucc, smartProposal_last, blockEdges_perm',
    edgeTotal_perm, neighbourFraction_perm, Equiv.symm_apply_apply]
  exact ⟨fun u => Fintype.sum_equiv σ.symm _ _ fun t => rfl,
    Fintype.sum_equiv σ.symm _ _ fun t => rfl⟩

/-- **Eq. (79)** (`peixoto2017:eq79`). The proposal of Eq. (79) gives every group and the new one a
positive probability, and sums to one over them. -/
theorem MoveProposal.uniform_pos_sum :
    (∀ (B : ℕ) (b : Fin N → Fin B) (i : Fin N) (s : Fin (B + 1)),
        0 < (MoveProposal.uniform : MoveProposal N) B b i s) ∧
      ∀ (B : ℕ) (b : Fin N → Fin B) (i : Fin N),
        ∑ s, (MoveProposal.uniform : MoveProposal N) B b i s = 1 :=
  ⟨fun B _ _ s => equation79_pos B s, fun B _ _ => equation79_sum B⟩

/-- **Eq. (80)** (`peixoto2017:eq80`). On a network without isolated nodes, for `ε > 0`, the
proposal of Eq. (80) gives every group and the new one a positive probability, and sums to one
over them. -/
theorem MoveProposal.smart_pos_sum {A : Fin N → Fin N → ℕ} (hA : ∀ i, 0 < degree A i) {ε : ℝ}
    (hε : 0 < ε) :
    (∀ (B : ℕ) (b : Fin N → Fin B) (i : Fin N) (s : Fin (B + 1)),
        0 < MoveProposal.smart A ε B b i s) ∧
      ∀ (B : ℕ) (b : Fin N → Fin B) (i : Fin N), ∑ s, MoveProposal.smart A ε B b i s = 1 := by
  have hw : ∀ (B : ℕ) (b : Fin N → Fin B) (i : Fin N), ∑ t, neighbourFraction A b i t = 1 := by
    intro B b i
    simp only [neighbourFraction, ← sum_div]
    rw [Finset.sum_fiberwise univ b (fun j => (A i j : ℝ)), div_eq_one_iff_eq]
    · simp [degree]
    · exact_mod_cast (hA i).ne'
  have hw0 : ∀ (B : ℕ) (b : Fin N → Fin B) (i : Fin N) t, 0 ≤ neighbourFraction A b i t :=
    fun _ _ _ _ => by unfold neighbourFraction; positivity
  exact ⟨fun B b i s => equation80_pos _ (hw0 B b i) (hw B b i) _ hε s,
    fun B b i => equation80_sum _ (hw B b i) _ hε⟩

/-! ## The chain as printed -/

/-- The labels after the move of node `i` to the target `s` of Sec. VI, from the labelled
partition `b` into `B` groups: `s` is one of the `B` groups (`s < B`) or the new group (`s = B`),
and the other nodes keep their labels. The labels are in `Fin (B + 1)`; a group that the move
empties keeps no node, and `forgetLabels` forgets it. -/
def moveLabel {B : ℕ} (b : Fin N → Fin B) (i : Fin N) (s : Fin (B + 1)) : Fin N → Fin (B + 1) :=
  Function.update (fun j => (b j).castSucc) i s

open scoped Classical in
/-- The target of the reverse of the move of node `i` from the labelled partition `b`, in a
labelling `c` of the partition after the move: the label in `c` of the nodes that `i` left (the
other nodes of its group in `b`), or the new group if it left none. -/
noncomputable def reverseTarget {B B' : ℕ} (b : Fin N → Fin B) (i : Fin N) (c : Fin N → Fin B') :
    Fin (B' + 1) :=
  if h : ∃ j, j ≠ i ∧ b j = b i then (c h.choose).castSucc else Fin.last B'

private theorem moveLabel_self {B : ℕ} (b : Fin N → Fin B) (i : Fin N) (s : Fin (B + 1)) :
    moveLabel b i s i = s :=
  Function.update_self _ _ _

private theorem moveLabel_of_ne {B : ℕ} (b : Fin N → Fin B) {i j : Fin N} (h : j ≠ i)
    (s : Fin (B + 1)) : moveLabel b i s j = (b j).castSucc :=
  Function.update_of_ne h _ _

/-- Two moves of node `i` give the same unlabelled partition when the other nodes are grouped
alike and `i` joins the same of them. -/
private theorem forgetLabels_moveLabel_congr {B B' : ℕ} {b : Fin N → Fin B} {c : Fin N → Fin B'}
    {i : Fin N} {s : Fin (B + 1)} {t : Fin (B' + 1)}
    (h1 : ∀ j k, j ≠ i → k ≠ i → (b j = b k ↔ c j = c k))
    (h2 : ∀ k, k ≠ i → (s = (b k).castSucc ↔ t = (c k).castSucc)) :
    forgetLabels (moveLabel b i s) = forgetLabels (moveLabel c i t) := by
  rw [forgetLabels_eq_iff]
  intro j k
  by_cases hj : j = i <;> by_cases hk : k = i
  · rw [hj, hk]
    simp
  · rw [hj, moveLabel_self, moveLabel_self, moveLabel_of_ne _ hk, moveLabel_of_ne _ hk]
    exact h2 k hk
  · rw [hk, moveLabel_self, moveLabel_self, moveLabel_of_ne _ hj, moveLabel_of_ne _ hj, eq_comm,
      h2 j hj, eq_comm]
  · rw [moveLabel_of_ne _ hj, moveLabel_of_ne _ hj, moveLabel_of_ne _ hk, moveLabel_of_ne _ hk,
      Fin.castSucc_inj, Fin.castSucc_inj]
    exact h1 j k hj hk

/-- The move to the own group of `i` leaves the partition. -/
private theorem forgetLabels_moveLabel_self {B : ℕ} (b : Fin N → Fin B) (i : Fin N) :
    forgetLabels (moveLabel b i (b i).castSucc) = forgetLabels b := by
  rw [← forgetLabels_comp (Fin.castSucc_injective B) b]
  congr 1
  funext j
  by_cases hj : j = i
  · rw [hj, moveLabel_self]
    rfl
  · rw [moveLabel_of_ne _ hj]
    rfl

/-- Relabelling the groups by `σ` and moving `i` to `σ t` gives the partition of the move to `t`. -/
private theorem forgetLabels_moveLabel_perm {B : ℕ} (σ : Equiv.Perm (Fin B)) (b : Fin N → Fin B)
    (i : Fin N) (t : Fin B) :
    forgetLabels (moveLabel (σ ∘ b) i (σ t).castSucc) = forgetLabels (moveLabel b i t.castSucc) :=
  forgetLabels_moveLabel_congr (fun _ _ _ _ => by simp)
    (fun _ _ => by simp [Fin.castSucc_inj])

/-- Relabelling the groups by `σ` and moving `i` to the new group gives the same partition. -/
private theorem forgetLabels_moveLabel_perm_last {B : ℕ} (σ : Equiv.Perm (Fin B))
    (b : Fin N → Fin B) (i : Fin N) :
    forgetLabels (moveLabel (σ ∘ b) i (Fin.last B)) = forgetLabels (moveLabel b i (Fin.last B)) :=
  forgetLabels_moveLabel_congr (fun _ _ _ _ => by simp)
    (fun _ _ => by simp [eq_comm (a := Fin.last B)])

/-- The targets of a move of node `i` that change the partition: one target for each result. -/
private theorem moveLabel_target_unique {B : ℕ} {b : Fin N → Fin B} (hb : Function.Surjective b)
    {i : Fin N} {s t : Fin (B + 1)}
    (h : forgetLabels (moveLabel b i s) = forgetLabels (moveLabel b i t))
    (hne : forgetLabels (moveLabel b i s) ≠ forgetLabels b) : s = t := by
  rw [forgetLabels_eq_iff] at h
  by_contra hst
  have key : ∀ j, j ≠ i → (s = (b j).castSucc ↔ t = (b j).castSucc) := fun j hj => by
    have := h i j
    rwa [moveLabel_self, moveLabel_self, moveLabel_of_ne _ hj, moveLabel_of_ne _ hj] at this
  have hs : ∀ j, j ≠ i → s ≠ (b j).castSucc := fun j hj hsj =>
    hst (hsj.trans ((key j hj).1 hsj).symm)
  have ht : ∀ j, j ≠ i → t ≠ (b j).castSucc := fun j hj htj =>
    hst (((key j hj).2 htj).trans htj.symm)
  -- a target that is the label of no other node is the new group or the group of `i`
  have hone : ∀ u : Fin (B + 1), (∀ j, j ≠ i → u ≠ (b j).castSucc) →
      u = Fin.last B ∨ u = (b i).castSucc := by
    intro u hu
    rcases Fin.eq_castSucc_or_eq_last u with ⟨r, rfl⟩ | rfl
    · obtain ⟨j, rfl⟩ := hb r
      by_cases hji : j = i
      · rw [hji]
        exact Or.inr rfl
      · exact absurd rfl (hu j hji)
    · exact Or.inl rfl
  -- so one of `s`, `t` is the group of `i`, and `i` is alone in its group
  have halone : ∀ j, j ≠ i → b j ≠ b i := by
    intro j hj hji
    rcases hone s hs with h1 | h1 <;> rcases hone t ht with h2 | h2
    · exact hst (h1.trans h2.symm)
    · exact ht j hj (h2.trans (by rw [hji]))
    · exact hs j hj (h1.trans (by rw [hji]))
    · exact hst (h1.trans h2.symm)
  apply hne
  rw [← forgetLabels_moveLabel_self b i]
  refine forgetLabels_moveLabel_congr (fun _ _ _ _ => Iff.rfl) fun k hk => ?_
  rw [Fin.castSucc_inj]
  exact ⟨fun h' => absurd h' (hs k hk), fun h' => absurd h'.symm (halone k hk)⟩

/-- The reverse of a move: in a labelling `c` of the partition after the move, the move of `i` to
`reverseTarget b i c` gives back the partition of `b`. -/
private theorem forgetLabels_moveLabel_reverseTarget {B B' : ℕ} {b : Fin N → Fin B} {i : Fin N}
    {s : Fin (B + 1)} {c : Fin N → Fin B'}
    (hc : forgetLabels c = forgetLabels (moveLabel b i s)) :
    forgetLabels (moveLabel c i (reverseTarget b i c)) = forgetLabels b := by
  rw [forgetLabels_eq_iff] at hc
  have hck : ∀ j k, j ≠ i → k ≠ i → (c j = c k ↔ b j = b k) := fun j k hj hk => by
    rw [hc, moveLabel_of_ne _ hj, moveLabel_of_ne _ hk, Fin.castSucc_inj]
  rw [← forgetLabels_moveLabel_self b i]
  refine forgetLabels_moveLabel_congr (fun j k hj hk => hck j k hj hk) fun k hk => ?_
  rw [Fin.castSucc_inj]
  unfold reverseTarget
  split_ifs with h
  · obtain ⟨hj, hji⟩ := h.choose_spec
    rw [Fin.castSucc_inj, hck _ _ hj hk, hji]
  · push Not at h
    exact ⟨fun h' => absurd h' (Fin.castSucc_ne_last _).symm, fun h' => absurd h'.symm (h k hk)⟩

/-- The proposal matrix of node `i` on the unlabelled partitions: from `P`, with its labelling `b`
into `B` groups, the target `s` among the `B` groups and the new one is proposed with probability
`q B b i s`, and leads to the unlabelled partition of `moveLabel b i s`. The entry `(P, P')` is
the probability that the proposal leads to `P'`. -/
noncomputable def moveProposalMatrix (q : MoveProposal N) (i : Fin N) :
    Matrix (UnlabelledPartition N) (UnlabelledPartition N) ℝ :=
  Matrix.of fun P P' => ∑ s : Fin (#P.parts + 1),
    if forgetLabels (moveLabel P.labelling i s) = P' then q #P.parts P.labelling i s else 0

/-- The proposal matrix is row-stochastic when the proposal is a probability distribution over
the `B` groups and the new one. -/
theorem moveProposalMatrix_mem_rowStochastic {q : MoveProposal N}
    (hq0 : ∀ (B : ℕ) (b : Fin N → Fin B) i s, Function.Surjective b → 0 ≤ q B b i s)
    (hq1 : ∀ (B : ℕ) (b : Fin N → Fin B) i, Function.Surjective b → ∑ s, q B b i s = 1)
    (i : Fin N) : moveProposalMatrix q i ∈ Matrix.rowStochastic ℝ (UnlabelledPartition N) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun P P' => ?_, fun P => ?_⟩
  · simp only [moveProposalMatrix, Matrix.of_apply]
    refine sum_nonneg fun s _ => ?_
    split_ifs
    exacts [hq0 _ _ _ _ P.labelling_surjective, le_rfl]
  · simp only [moveProposalMatrix, Matrix.of_apply]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]
    exact hq1 _ _ _ P.labelling_surjective

/-- The entry of the proposal matrix from `P` to a partition `P' ≠ P` is the probability of the
one target that leads to `P'`, in any labelling of `P`, or `0`. -/
private theorem sum_moveLabel_eq_of_ne {q : MoveProposal N} {B : ℕ} {b : Fin N → Fin B}
    (hb : Function.Surjective b) (i : Fin N) {P' : UnlabelledPartition N}
    {s : Fin (B + 1)} (hs : forgetLabels (moveLabel b i s) = P') (hne : P' ≠ forgetLabels b) :
    (∑ t : Fin (B + 1), if forgetLabels (moveLabel b i t) = P' then q B b i t else 0) =
      q B b i s := by
  rw [sum_eq_single s, ite_eq_left hs]
  · intro t _ hts
    rw [ite_eq_right_iff]
    intro ht
    exact absurd (moveLabel_target_unique hb (hs.trans ht.symm) (by rw [hs]; exact hne)) hts.symm
  · intro h
    exact absurd (mem_univ s) h

/-- The probabilities of the moves at two labellings of a partition that differ by `σ`. -/
private theorem sum_moveLabel_perm {q : MoveProposal N} (hq : q.Equivariant) {B : ℕ}
    (σ : Equiv.Perm (Fin B)) (b : Fin N → Fin B) (i : Fin N) (P' : UnlabelledPartition N) :
    (∑ s : Fin (B + 1), if forgetLabels (moveLabel (σ ∘ b) i s) = P' then q B (σ ∘ b) i s else 0) =
      ∑ s : Fin (B + 1), if forgetLabels (moveLabel b i s) = P' then q B b i s else 0 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, forgetLabels_moveLabel_perm_last,
    (hq B σ b i).2]
  congr 1
  exact Fintype.sum_equiv σ.symm _ _ fun t => by
    rw [← forgetLabels_moveLabel_perm σ b i (σ.symm t), Equiv.apply_symm_apply,
      ← (hq B σ b i).1 (σ.symm t), Equiv.apply_symm_apply]

/-- One target per move. A target `s` of node `i` that changes the partition `P` into `P'` is the
only target of `i` that leads from `P` to `P'`, so the entry `(P, P')` of the proposal matrix is
its probability, the `P(b_i = r → s)` of Eq. (77). From `P'`, a target `s'` of `i` leads back to
`P` (the group of the nodes that `i` left, or the new group if it left none), and the entry
`(P', P)` is its probability, the `P(b_i = s → r)` of Eq. (77). -/
theorem moveProposalMatrix_apply_of_ne (q : MoveProposal N) (i : Fin N)
    {P P' : UnlabelledPartition N} {s : Fin (#P.parts + 1)}
    (hs : forgetLabels (moveLabel P.labelling i s) = P') (hne : P' ≠ P) :
    moveProposalMatrix q i P P' = q #P.parts P.labelling i s ∧
      ∃ s' : Fin (#P'.parts + 1), forgetLabels (moveLabel P'.labelling i s') = P ∧
        moveProposalMatrix q i P' P = q #P'.parts P'.labelling i s' := by
  refine ⟨sum_moveLabel_eq_of_ne P.labelling_surjective i hs
    (by rwa [P.forgetLabels_labelling]), reverseTarget P.labelling i P'.labelling, ?_, ?_⟩
  · rw [forgetLabels_moveLabel_reverseTarget (by rw [P'.forgetLabels_labelling, hs]),
      P.forgetLabels_labelling]
  · exact sum_moveLabel_eq_of_ne P'.labelling_surjective i
      (by rw [forgetLabels_moveLabel_reverseTarget (by rw [P'.forgetLabels_labelling, hs]),
        P.forgetLabels_labelling])
      (by rw [P'.forgetLabels_labelling]; exact hne.symm)

/-- The joint at an unlabelled partition is the joint at any of its labellings, for a joint that
does not depend on the labels: Eq. (78) computed at the current labelling of the chain. -/
theorem UnlabelledPartition.joint_eq_of_labelling {J : LevelJoint N} (hJ : J.RelabelInvariant)
    (P : UnlabelledPartition N) {B : ℕ} {c : Fin N → Fin B} (hc : Function.Surjective c)
    (hcP : forgetLabels c = P) : P.joint J = J B c := by
  obtain ⟨h, σ, rfl⟩ := exists_perm_of_labelling hc hcP
  subst h
  exact (hJ _ σ _).symm

/-- The proposal matrix computed with any labelling of the partition: for a proposal that does not
depend on the labels, the probability that the proposal from `P` leads to `P'` is the same with
every labelling `c` of `P`, the targets being the groups of `c` and the new group. -/
theorem moveProposalMatrix_eq_of_labelling {q : MoveProposal N} (hq : q.Equivariant) (i : Fin N)
    (P P' : UnlabelledPartition N) {B : ℕ} {c : Fin N → Fin B} (hc : Function.Surjective c)
    (hcP : forgetLabels c = P) :
    moveProposalMatrix q i P P' =
      ∑ s : Fin (B + 1), if forgetLabels (moveLabel c i s) = P' then q B c i s else 0 := by
  obtain ⟨h, σ, rfl⟩ := exists_perm_of_labelling hc hcP
  subst h
  exact (sum_moveLabel_perm hq σ _ i P').symm

/-! ### Finite chains: averages of kernels -/

section Average

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem mhMatrix_apply_ne {π : S → ℝ} {Q : Matrix S S ℝ} {x y : S} (h : x ≠ y) :
    mhMatrix π Q x y = mhStep π Q x y := by
  simp [mhMatrix, h]

/-- The kernel chosen uniformly among `N` kernels is row-stochastic. -/
private theorem smul_sum_mem_rowStochastic (hN : 0 < N) {M : Fin N → Matrix S S ℝ}
    (hM : ∀ i, M i ∈ Matrix.rowStochastic ℝ S) :
    (N : ℝ)⁻¹ • ∑ i, M i ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => (hM i).1 x y)
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_sum]
    rw [sum_comm]
    simp only [Matrix.sum_row_of_mem_rowStochastic (hM _), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by positivity)

omit [Fintype S] [DecidableEq S] in
/-- The kernel chosen uniformly among kernels in detailed balance with `π` is in detailed balance
with `π`. -/
private theorem isReversible_smul_sum {M : Fin N → Matrix S S ℝ} {π : S → ℝ}
    (hM : ∀ i, MarkovChain.IsReversible (M i) π) (c : ℝ) :
    MarkovChain.IsReversible (c • ∑ i, M i) π := by
  intro x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_left_comm, hM i x y, mul_left_comm]

omit [Fintype S] [DecidableEq S] in
/-- Detailed balance with `π` is detailed balance with `π` normalized. -/
private theorem isReversible_div_const {M : Matrix S S ℝ} {π : S → ℝ}
    (hM : MarkovChain.IsReversible M π) (Z : ℝ) : MarkovChain.IsReversible M fun x => π x / Z := by
  intro x y
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hM x y]

/-- A kernel in detailed balance with a positive weight is stationary for the weight normalized. -/
private theorem isStationary_of_isReversible {M : Matrix S S ℝ} (hM : M ∈ Matrix.rowStochastic ℝ S)
    {w : S → ℝ} (hw : ∀ x, 0 < w x) [Nonempty S] (hrev : MarkovChain.IsReversible M w) :
    MarkovChain.IsStationary M (fun x => w x / ∑ y, w y) ∧
      MarkovChain.IsReversible M (fun x => w x / ∑ y, w y) := by
  have hZ : 0 < ∑ y, w y := sum_pos (fun y _ => hw y) univ_nonempty
  refine ⟨MarkovChain.IsReversible.isStationary hM (fun x => (div_pos (hw x) hZ).le) ?_
    (isReversible_div_const hrev _), isReversible_div_const hrev _⟩
  rw [← sum_div, div_self hZ.ne']

end Average

/-- **The chain of Sec. VI as printed**, the move of node `i` (Eqs. (77)-(80)): the
Metropolis-Hastings matrix (`mhMatrix`) on the unlabelled partitions with the proposal matrix of
node `i`, the acceptance of Eq. (77) taking the ratio of the joints at the labellings (Eq. (78))
and the probabilities of the move and of its reverse (`moveProposalMatrix_apply_of_ne`). -/
noncomputable def printedKernel (J : LevelJoint N) (q : MoveProposal N) (i : Fin N) :
    Matrix (UnlabelledPartition N) (UnlabelledPartition N) ℝ :=
  mhMatrix (UnlabelledPartition.joint J) (moveProposalMatrix q i)

/-- The move of node `i` in the chain as printed: a target `s` that changes the partition `P`
into `P'` leads to `P'` with the probability of proposing `s` times the acceptance of Eq. (77),
`min{1, e^{Δ ln P} P(b_i = s → r) / P(b_i = r → s)}`, where `e^{Δ ln P}` is the ratio of the
joints of `P'` and `P` at their labellings (Eq. (78)) and `P(b_i = s → r)` is the probability of
the target `s'` that leads back from `P'` to `P`. -/
theorem printedKernel_apply_of_ne (J : LevelJoint N) (q : MoveProposal N) (i : Fin N)
    {P P' : UnlabelledPartition N} {s : Fin (#P.parts + 1)}
    (hs : forgetLabels (moveLabel P.labelling i s) = P') (hne : P' ≠ P) :
    ∃ s' : Fin (#P'.parts + 1), forgetLabels (moveLabel P'.labelling i s') = P ∧
      printedKernel J q i P P' = q #P.parts P.labelling i s *
        min 1 (P'.joint J * q #P'.parts P'.labelling i s' /
          (P.joint J * q #P.parts P.labelling i s)) := by
  obtain ⟨h1, s', hs', h2⟩ := moveProposalMatrix_apply_of_ne q i hs hne
  refine ⟨s', hs', ?_⟩
  rw [printedKernel, mhMatrix_apply_ne (Ne.symm hne)]
  unfold mhStep
  rw [h1, h2]

/-- The chain that moves a node chosen uniformly at random at each step, each move being that of
Sec. VI as printed. The random choice of the node is this formalization's: the paper attempts one
move for each node in turn, in sweeps, which the counterexample covers at two nodes
(`sec6_ergodic_printed_false_sweep`). -/
noncomputable def printedChain (J : LevelJoint N) (q : MoveProposal N) :
    Matrix (UnlabelledPartition N) (UnlabelledPartition N) ℝ :=
  (N : ℝ)⁻¹ • ∑ i, printedKernel J q i

/-- The law on the unlabelled partitions proportional to the joint of one labelling. -/
noncomputable def oneLabellingLaw (J : LevelJoint N) (P : UnlabelledPartition N) : ℝ :=
  P.joint J / ∑ P' : UnlabelledPartition N, P'.joint J

/-- The law on the labelled partitions proportional to `J`. With the joint of the model, this is
Eq. (74) (`hierarchyPosterior_eq_labelledLaw`). -/
noncomputable def labelledLaw (J : LevelJoint N) (x : LabelledPartition N) : ℝ :=
  J x.1 x.2.1 / ∑ y : LabelledPartition N, J y.1 y.2.1

/-- The law that the law proportional to `J` on the labelled partitions gives to the unlabelled
partitions: the weight of `P` is the sum of `J` over the labellings of `P`. With the joint of the
model, this is Eq. (74) on the unlabelled partitions (`depthTwoPosterior_eq`). -/
noncomputable def labelledLawImage (J : LevelJoint N) (P : UnlabelledPartition N) : ℝ :=
  (∑ x : LabelledPartition N with forgetLabels x.2.1 = P, J x.1 x.2.1) /
    ∑ x : LabelledPartition N, J x.1 x.2.1

/-- The labellings of an unlabelled partition into `B` groups, among the labelled partitions:
`B!` of them, each with the joint of the partition. -/
private theorem sum_labellings {J : LevelJoint N} (hJ : J.RelabelInvariant)
    (P : UnlabelledPartition N) :
    ∑ x : LabelledPartition N with forgetLabels x.2.1 = P, J x.1 x.2.1 =
      (#P.parts)! * P.joint J := by
  rw [sum_congr rfl fun x hx =>
    (P.joint_eq_of_labelling hJ x.2.2 (mem_filter.1 hx).2).symm, sum_const, nsmul_eq_mul]
  congr 1
  rw [← P.card_labellings]
  have hlt : #P.parts < N + 1 :=
    Nat.lt_succ_of_le (P.card_parts_le_card.trans (by rw [card_univ, Fintype.card_fin]))
  norm_cast
  symm
  refine card_bij (fun b hb => (⟨⟨#P.parts, hlt⟩, ⟨b, (mem_filter.1 hb).2.1⟩⟩ :
    LabelledPartition N)) (fun b hb => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hb).2.2⟩) ?_ ?_
  · intro b hb c hc h
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Subtype.mk.injEq, true_and] at h
    exact h
  · rintro ⟨⟨B, hB⟩, ⟨c, hc⟩⟩ hx
    obtain ⟨h, -⟩ := exists_perm_of_labelling hc (mem_filter.1 hx).2
    subst h
    exact ⟨c, mem_filter.2 ⟨mem_univ _, hc, (mem_filter.1 hx).2⟩, rfl⟩

/-- For a joint that does not depend on the labels, the law that the law proportional to `J` on
the labelled partitions gives to the unlabelled partitions weighs a partition into `B` groups by
`B!` times the joint of one labelling. -/
theorem labelledLawImage_eq {J : LevelJoint N} (hJ : J.RelabelInvariant)
    (P : UnlabelledPartition N) :
    labelledLawImage J P =
      (#P.parts)! * P.joint J / ∑ P' : UnlabelledPartition N, (#P'.parts)! * P'.joint J := by
  rw [labelledLawImage, sum_labellings hJ P, ← sum_fiberwise univ (fun x => forgetLabels x.2.1)]
  simp only [sum_labellings hJ]

/-- The law of the chain as printed is the law that Eq. (74) gives to the unlabelled partitions
when the joint of a partition into `B` groups is divided by `B!`, the number of its labellings:
for a joint that does not depend on the labels, the law proportional to the joint of one
labelling. -/
theorem oneLabellingLaw_eq {J : LevelJoint N} (hJ : J.RelabelInvariant) :
    oneLabellingLaw J = labelledLawImage (fun B b => J B b / (B ! : ℝ)) := by
  have hJ' : LevelJoint.RelabelInvariant (fun B b => J B b / (B ! : ℝ)) := fun B σ b => by
    simp only [hJ B σ b]
  funext P
  rw [labelledLawImage_eq hJ', oneLabellingLaw]
  simp only [UnlabelledPartition.joint]
  have hcancel : ∀ Q : UnlabelledPartition N,
      ((#Q.parts)! : ℝ) * (J #Q.parts Q.labelling / ((#Q.parts)! : ℝ)) = J #Q.parts Q.labelling :=
    fun Q => mul_div_cancel₀ _ (by positivity)
  simp only [hcancel]

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), the chain as printed. For a joint that is positive at
the labelled partitions with no empty group and a proposal that is a probability distribution over
the `B` groups and the new one, the move of each node, and the chain that moves a node chosen
uniformly at random, are row-stochastic and in detailed balance with the law proportional to the
joint of one labelling (`oneLabellingLaw`), which is a stationary law of the chain. -/
theorem sec6_ergodic_printedChain (hN : 0 < N) {J : LevelJoint N}
    (hJ : ∀ (B : ℕ) (b : Fin N → Fin B), Function.Surjective b → 0 < J B b) {q : MoveProposal N}
    (hq0 : ∀ (B : ℕ) (b : Fin N → Fin B) i s, Function.Surjective b → 0 ≤ q B b i s)
    (hq1 : ∀ (B : ℕ) (b : Fin N → Fin B) i, Function.Surjective b → ∑ s, q B b i s = 1) :
    (∀ i, printedKernel J q i ∈ Matrix.rowStochastic ℝ (UnlabelledPartition N) ∧
        MarkovChain.IsReversible (printedKernel J q i) (oneLabellingLaw J)) ∧
      printedChain J q ∈ Matrix.rowStochastic ℝ (UnlabelledPartition N) ∧
      MarkovChain.IsReversible (printedChain J q) (oneLabellingLaw J) ∧
      MarkovChain.IsStationary (printedChain J q) (oneLabellingLaw J) := by
  have : Nonempty (UnlabelledPartition N) := ⟨⊥⟩
  have hπ : ∀ P : UnlabelledPartition N, 0 < P.joint J := fun P => hJ _ _ P.labelling_surjective
  have hQ := moveProposalMatrix_mem_rowStochastic hq0 hq1
  have hK : ∀ i, printedKernel J q i ∈ Matrix.rowStochastic ℝ (UnlabelledPartition N) :=
    fun i => mhMatrix_mem_rowStochastic hπ (hQ i)
  have hrev : ∀ i, MarkovChain.IsReversible (printedKernel J q i) (UnlabelledPartition.joint J) :=
    fun i => mhMatrix_isReversible hπ (hQ i).1
  have hC := smul_sum_mem_rowStochastic hN hK
  exact ⟨fun i => ⟨hK i, (isStationary_of_isReversible (hK i) hπ (hrev i)).2⟩, hC,
    (isStationary_of_isReversible hC hπ (isReversible_smul_sum hrev _)).2,
    (isStationary_of_isReversible hC hπ (isReversible_smul_sum hrev _)).1⟩

/-- The moves of single nodes join every unlabelled partition to the partition into one group, and
a move whose target and reverse have positive probabilities is accepted with positive probability:
the chain that moves a node chosen uniformly at random is primitive, for every positive target
`π` of the acceptance. -/
private theorem randomScan_isPrimitive (hN : 0 < N) {π : UnlabelledPartition N → ℝ}
    (hπ : ∀ P, 0 < π P) {q : MoveProposal N}
    (hqpos : ∀ (B : ℕ) (b : Fin N → Fin B) i s, Function.Surjective b → 0 < q B b i s)
    (hq1 : ∀ (B : ℕ) (b : Fin N → Fin B) i, Function.Surjective b → ∑ s, q B b i s = 1) :
    ((N : ℝ)⁻¹ • ∑ i, mhMatrix π (moveProposalMatrix q i)).IsPrimitive := by
  set M := (N : ℝ)⁻¹ • ∑ i, mhMatrix π (moveProposalMatrix q i) with hM_def
  have hQ := moveProposalMatrix_mem_rowStochastic (fun B b i s hb => (hqpos B b i s hb).le) hq1
  have hK : ∀ i, mhMatrix π (moveProposalMatrix q i) ∈ Matrix.rowStochastic ℝ _ :=
    fun i => mhMatrix_mem_rowStochastic hπ (hQ i)
  have hM := smul_sum_mem_rowStochastic hN hK
  have hM0 : ∀ x y, 0 ≤ M x y := hM.1
  -- an entry of the chain is at least `1/N` times the entry of each node's kernel
  have hle : ∀ i x y, (N : ℝ)⁻¹ * mhMatrix π (moveProposalMatrix q i) x y ≤ M x y := by
    intro i x y
    simp only [hM_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun j => mhMatrix π (moveProposalMatrix q j) x y) (fun j _ => (hK j).1 x y)
      (mem_univ i)) (by positivity)
  -- a move that changes the partition has a positive probability, and so has its reverse
  have hmove : ∀ (P : UnlabelledPartition N) (i : Fin N) (s : Fin (#P.parts + 1)),
      forgetLabels (moveLabel P.labelling i s) ≠ P →
        0 < M P (forgetLabels (moveLabel P.labelling i s)) ∧
          0 < M (forgetLabels (moveLabel P.labelling i s)) P := by
    intro P i s hne
    obtain ⟨h1, s', -, h2⟩ := moveProposalMatrix_apply_of_ne q i rfl hne
    have hq₁ : 0 < moveProposalMatrix q i P (forgetLabels (moveLabel P.labelling i s)) :=
      h1 ▸ hqpos _ _ _ _ P.labelling_surjective
    have hq₂ : 0 < moveProposalMatrix q i (forgetLabels (moveLabel P.labelling i s)) P :=
      h2 ▸ hqpos _ _ _ _ (UnlabelledPartition.labelling_surjective _)
    have hpos : ∀ x y, x ≠ y → 0 < moveProposalMatrix q i x y →
        0 < moveProposalMatrix q i y x → 0 < mhMatrix π (moveProposalMatrix q i) x y := by
      intro x y hxy hxy' hyx
      rw [mhMatrix_apply_ne hxy]
      exact mul_pos hxy' (lt_min one_pos (div_pos (mul_pos (hπ y) hyx) (mul_pos (hπ x) hxy')))
    exact ⟨(mul_pos (by positivity) (hpos _ _ (Ne.symm hne) hq₁ hq₂)).trans_le (hle i _ _),
      (mul_pos (by positivity) (hpos _ _ hne hq₂ hq₁)).trans_le (hle i _ _)⟩
  -- the diagonal is positive: the move of a node to its own group stays
  set i₀ : Fin N := ⟨0, hN⟩ with hi₀_def
  have hdiag : ∀ P, 0 < M P P := by
    intro P
    have hstay : forgetLabels (moveLabel P.labelling i₀ (P.labelling i₀).castSucc) = P := by
      rw [forgetLabels_moveLabel_self, P.forgetLabels_labelling]
    have hQP : q _ P.labelling i₀ (P.labelling i₀).castSucc ≤ moveProposalMatrix q i₀ P P := by
      simp only [moveProposalMatrix, Matrix.of_apply]
      calc q _ P.labelling i₀ (P.labelling i₀).castSucc
          = if forgetLabels (moveLabel P.labelling i₀ (P.labelling i₀).castSucc) = P
            then q _ P.labelling i₀ (P.labelling i₀).castSucc else 0 := (ite_eq_left hstay).symm
        _ ≤ _ := single_le_sum (f := fun s => if forgetLabels (moveLabel P.labelling i₀ s) = P
            then q _ P.labelling i₀ s else 0)
            (fun s _ => by
              split_ifs
              exacts [(hqpos _ _ _ _ P.labelling_surjective).le, le_rfl]) (mem_univ _)
    exact (mul_pos (by positivity) ((hqpos _ _ _ _ P.labelling_surjective).trans_le
      (hQP.trans (le_mhMatrix_self (hQ i₀) P)))).trans_le (hle i₀ P P)
  -- a move of a node into the group of `i₀` decreases the number of nodes outside it
  have hstep : ∀ P : UnlabelledPartition N, (∃ j, j ∉ P.part i₀) →
      ∃ P', (0 < M P P' ∧ 0 < M P' P) ∧ #{j | j ∉ P'.part i₀} < #{j | j ∉ P.part i₀} := by
    rintro P ⟨i, hi⟩
    have hi₀ : i₀ ∈ P.part i₀ := P.mem_part (mem_univ _)
    have hii₀ : i ≠ i₀ := fun h => hi (h ▸ hi₀)
    have hmem : ∀ j,
        j ∈ (forgetLabels (moveLabel P.labelling i (P.labelling i₀).castSucc)).part i₀ ↔
        j = i ∨ j ∈ P.part i₀ := by
      intro j
      rw [mem_part_forgetLabels, moveLabel_of_ne _ hii₀.symm]
      by_cases hj : j = i
      · rw [hj, moveLabel_self]
        simp
      · rw [moveLabel_of_ne _ hj, Fin.castSucc_inj, labelling_eq_iff]
        simp [hj]
    have hne : forgetLabels (moveLabel P.labelling i (P.labelling i₀).castSucc) ≠ P := fun h =>
      hi (by rw [← h, hmem]; exact Or.inl rfl)
    refine ⟨_, hmove P i _ hne, card_lt_card ?_⟩
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp [hi], by simp [hmem]⟩
    · intro j hj
      simp only [mem_filter, mem_univ, true_and, hmem, not_or] at hj ⊢
      exact hj.2
  have hreach : ∀ n (P : UnlabelledPartition N), #{j | j ∉ P.part i₀} = n →
      ∃ T : UnlabelledPartition N, (∀ j, j ∈ T.part i₀) ∧
        Relation.ReflTransGen (fun x y => 0 < M x y ∧ 0 < M y x) P T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hP
      by_cases h : ∃ j, j ∉ P.part i₀
      · obtain ⟨P', hPP', hlt⟩ := hstep P h
        obtain ⟨T, hT, hP'T⟩ := ih _ (hP ▸ hlt) P' rfl
        exact ⟨T, hT, .head hPP' hP'T⟩
      · push Not at h
        exact ⟨P, h, .refl⟩
  have huniq : ∀ T T' : UnlabelledPartition N, (∀ j, j ∈ T.part i₀) →
      (∀ j, j ∈ T'.part i₀) → T = T' := by
    intro T T' hT hT'
    refine ext_part fun i j => ?_
    rw [(T.mem_part_iff_part_eq_part (mem_univ i) (mem_univ i₀)).1 (hT i),
      (T'.mem_part_iff_part_eq_part (mem_univ i) (mem_univ i₀)).1 (hT' i)]
    exact iff_of_true (hT j) (hT' j)
  have hconn : ∀ P Q, Relation.ReflTransGen (fun x y => 0 < M x y ∧ 0 < M y x) P Q := by
    intro P Q
    obtain ⟨T, hT, hPT⟩ := hreach _ P rfl
    obtain ⟨T', hT', hQT'⟩ := hreach _ Q rfl
    rw [huniq T T' hT hT'] at hPT
    have : Std.Symm (fun x y : UnlabelledPartition N => 0 < M x y ∧ 0 < M y x) :=
      ⟨fun _ _ h => h.symm⟩
    exact hPT.trans (Std.Symm.symm _ _ hQT')
  have hirr : M.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hM0]
    intro x y
    have hpath : ∀ z, Relation.ReflTransGen (fun a b => 0 < M a b ∧ 0 < M b a) x z →
        ∃ k, 0 < (M ^ k) x z := by
      intro z hz
      induction hz with
      | refl => exact ⟨0, by simp⟩
      | tail _ hbc ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, Matrix.pow_add_apply_pos hM0 hk (by rw [pow_one]; exact hbc.1)⟩
    obtain ⟨k, hk⟩ := hpath y (hconn x y)
    exact ⟨k + 1, Nat.succ_pos _, Matrix.pow_add_apply_pos hM0 hk (by rw [pow_one]; exact hdiag y)⟩
  exact isPrimitive_of_isIrreducible_of_diag_pos hirr hdiag

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), the chain as printed. For a joint that is positive at
the labelled partitions with no empty group and a proposal that gives every group and the new one
a positive probability ("any choice with nonzero probability for all values of `s`", such as
Eqs. (79)-(80), `MoveProposal.uniform_pos_sum`, `MoveProposal.smart_pos_sum`), the chain as
printed converges to the law proportional to the joint of one labelling: from every unlabelled
partition `P`, the probability of being at `P'` after `n` steps tends to `oneLabellingLaw J P'`.

Proof: the moves of single nodes join any two unlabelled partitions through the partition into
one group, and a move whose reverse is proposed with positive probability is accepted with
positive probability, so the chain is irreducible; the proposal of the current group stays, so its
diagonal is positive (aperiodicity, which the convergence needs beyond the paper's argument); it
is primitive, its stationary law is `oneLabellingLaw J`
(`sec6_ergodic_printedChain`), and Fréchet 1938's convergence theorem for regular finite chains
(`External.Frechet1938.convergence`) gives the convergence. -/
theorem sec6_ergodic_printedChain_tendsto (hN : 0 < N) {J : LevelJoint N}
    (hJ : ∀ (B : ℕ) (b : Fin N → Fin B), Function.Surjective b → 0 < J B b) {q : MoveProposal N}
    (hqpos : ∀ (B : ℕ) (b : Fin N → Fin B) i s, Function.Surjective b → 0 < q B b i s)
    (hq1 : ∀ (B : ℕ) (b : Fin N → Fin B) i, Function.Surjective b → ∑ s, q B b i s = 1)
    (P P' : UnlabelledPartition N) :
    Tendsto (fun n : ℕ ↦ (printedChain J q ^ n) P P') atTop (𝓝 (oneLabellingLaw J P')) := by
  have : Nonempty (UnlabelledPartition N) := ⟨⊥⟩
  have hπ : ∀ P : UnlabelledPartition N, 0 < P.joint J := fun P => hJ _ _ P.labelling_surjective
  obtain ⟨-, hC, -, hstat⟩ :=
    sec6_ergodic_printedChain hN hJ (fun B b i s hb => (hqpos B b i s hb).le) hq1
  exact External.Frechet1938.convergence _ _ hC (randomScan_isPrimitive hN hπ hqpos hq1) hstat P P'

/-! ## The chain as printed, on the labelled partitions -/

/-- A deterministic rule for the labels after a move of Sec. VI: from the labelled partition `x`,
the move of node `i` to the target `s` (one of the groups of `x`, or the new group) gives a
labelled partition whose groups are those of the move. The paper does not fix the rule: which
label the new group takes, and how the labels change when a group empties. -/
structure LabelRule (N : ℕ) where
  /-- The labelled partition after the move of node `i` to the target `s`. -/
  next : (x : LabelledPartition N) → Fin N → Fin (x.1 + 1) → LabelledPartition N
  /-- Its groups are those of the move. -/
  forgetLabels_next : ∀ x i s, forgetLabels (next x i s).2.1 = forgetLabels (moveLabel x.2.1 i s)

/-- The probability that the move of node `i` in the chain as printed leads from the labelled
partition `x` to `y`, for the rule `R`: over the targets `s` that the rule takes to `y`, the
probability `q` of proposing `s` times the acceptance of Eq. (77), whose ratio is that of the
joints at `y` and `x` (Eq. (78)) times the probability of the reverse target in `y` over that of
`s` in `x` (Eqs. (79)-(80)). -/
noncomputable def printedLabelledStep (J : LevelJoint N) (q : MoveProposal N) (R : LabelRule N)
    (i : Fin N) (x y : LabelledPartition N) : ℝ :=
  ∑ s : Fin (x.1 + 1), if R.next x i s = y then
    q x.1 x.2.1 i s * min 1 (J y.1 y.2.1 * q y.1 y.2.1 i (reverseTarget x.2.1 i y.2.1) /
      (J x.1 x.2.1 * q x.1 x.2.1 i s)) else 0

/-- **The chain of Sec. VI as printed, on the labelled partitions**, the move of node `i`
(Eqs. (77)-(80)) with the rule `R` for the labels: off the diagonal, `printedLabelledStep`; on
the diagonal, the mass of the rejected proposals and of the proposals that stay. -/
noncomputable def printedLabelledKernel (J : LevelJoint N) (q : MoveProposal N) (R : LabelRule N)
    (i : Fin N) : Matrix (LabelledPartition N) (LabelledPartition N) ℝ :=
  Matrix.of fun x y => if x = y then 1 - ∑ z ∈ univ.erase x, printedLabelledStep J q R i x z
    else printedLabelledStep J q R i x y

/-- The chain on the labelled partitions that moves a node chosen uniformly at random at each step,
each move being that of Sec. VI as printed with the rule `R` for the labels. -/
noncomputable def printedLabelledChain (J : LevelJoint N) (q : MoveProposal N) (R : LabelRule N) :
    Matrix (LabelledPartition N) (LabelledPartition N) ℝ :=
  (N : ℝ)⁻¹ • ∑ i, printedLabelledKernel J q R i

/-- Each row of a kernel whose diagonal is one minus the rest sums to one. -/
private theorem sum_row_of_diag {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    {f : S → S → ℝ} (hM : ∀ x y, M x y = if x = y then 1 - ∑ z ∈ univ.erase x, f x z else f x y)
    (x : S) : ∑ y, M x y = 1 := by
  rw [← add_sum_erase _ _ (mem_univ x), hM x x, ite_eq_left rfl,
    sum_congr rfl fun y hy => (hM x y).trans (ite_eq_right (Ne.symm (ne_of_mem_erase hy)))]
  ring

/-- Two functions with the same sum that agree off a point agree at it. -/
private theorem eq_of_sum_eq_of_ne {α : Type*} [Fintype α] [DecidableEq α] {f g : α → ℝ}
    (h : ∑ a, f a = ∑ a, g a) {a₀ : α} (hne : ∀ a, a ≠ a₀ → f a = g a) : f a₀ = g a₀ := by
  rw [← add_sum_erase _ _ (mem_univ a₀), ← add_sum_erase _ _ (mem_univ a₀),
    sum_congr rfl fun a ha => hne a (ne_of_mem_erase ha)] at h
  linarith

/-- The lumping off the class of `x`: the probability of the moves from `x` to the labellings of
`P'' ≠ P` is the entry of `printedKernel`. -/
private theorem lump_of_ne {J : LevelJoint N} (hJ : J.RelabelInvariant)
    {q : MoveProposal N} (hq : q.Equivariant) (R : LabelRule N) (i : Fin N)
    (x : LabelledPartition N) {P'' : UnlabelledPartition N} (hne : P'' ≠ forgetLabels x.2.1) :
    ∑ y : LabelledPartition N with forgetLabels y.2.1 = P'', printedLabelledKernel J q R i x y =
      printedKernel J q i (forgetLabels x.2.1) P'' := by
  have hy : ∀ y ∈ (univ.filter fun y : LabelledPartition N => forgetLabels y.2.1 = P''),
      printedLabelledKernel J q R i x y = printedLabelledStep J q R i x y := by
    intro y hy
    have hxy : x ≠ y := fun h => hne (by rw [← (mem_filter.1 hy).2, ← h])
    simp only [printedLabelledKernel, Matrix.of_apply, hxy, ite_false]
  rw [printedKernel, mhMatrix_apply_ne (Ne.symm hne), sum_congr rfl hy]
  unfold mhStep printedLabelledStep
  rw [Finset.sum_comm]
  simp only [sum_ite_eq, mem_filter, mem_univ, true_and, R.forgetLabels_next]
  rw [moveProposalMatrix_eq_of_labelling hq i _ P'' x.2.2 rfl]
  by_cases hex : ∃ s, forgetLabels (moveLabel x.2.1 i s) = P''
  · obtain ⟨s₀, hs₀⟩ := hex
    rw [sum_moveLabel_eq_of_ne x.2.2 i hs₀ hne, sum_eq_single s₀, ite_eq_left hs₀]
    · have hyP : forgetLabels (R.next x i s₀).2.1 = P'' := (R.forgetLabels_next x i s₀).trans hs₀
      have hrev : forgetLabels (moveLabel (R.next x i s₀).2.1 i
          (reverseTarget x.2.1 i (R.next x i s₀).2.1)) = forgetLabels x.2.1 :=
        forgetLabels_moveLabel_reverseTarget (R.forgetLabels_next x i s₀)
      rw [moveProposalMatrix_eq_of_labelling hq i P'' _ (R.next x i s₀).2.2 hyP,
        sum_moveLabel_eq_of_ne (R.next x i s₀).2.2 i hrev (by rw [hyP]; exact hne.symm),
        UnlabelledPartition.joint_eq_of_labelling hJ _ x.2.2 rfl,
        UnlabelledPartition.joint_eq_of_labelling hJ P'' (R.next x i s₀).2.2 hyP]
    · intro t _ hts
      rw [ite_eq_right_iff]
      intro ht
      exact absurd (moveLabel_target_unique x.2.2 (hs₀.trans ht.symm)
        (by rw [hs₀]; exact hne)) hts.symm
    · intro h
      exact absurd (mem_univ s₀) h
  · push Not at hex
    simp [hex]

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), the labels do not matter. For a joint and a proposal
that do not depend on the labels, and whatever the rule for the labels, the probability that the
move of node `i` in the chain as printed leads from the labelled partition `x` to some labelling
of `P'` is the entry of `printedKernel` from the unlabelled partition of `x` to `P'`: the chain
on the labelled partitions lumps onto `printedKernel`. -/
theorem printedLabelledKernel_lump {J : LevelJoint N} (hJ : J.RelabelInvariant)
    {q : MoveProposal N} (hq : q.Equivariant) (R : LabelRule N) (i : Fin N)
    (x : LabelledPartition N) (P' : UnlabelledPartition N) :
    ∑ y : LabelledPartition N with forgetLabels y.2.1 = P', printedLabelledKernel J q R i x y =
      printedKernel J q i (forgetLabels x.2.1) P' := by
  by_cases hP' : P' = forgetLabels x.2.1
  · subst P'
    have hrow1 : ∑ y, printedLabelledKernel J q R i x y = 1 :=
      sum_row_of_diag (f := printedLabelledStep J q R i) (fun _ _ => rfl) x
    have hrow2 : ∑ P'', printedKernel J q i (forgetLabels x.2.1) P'' = 1 :=
      sum_row_of_diag (f := mhStep (UnlabelledPartition.joint J) (moveProposalMatrix q i))
        (fun _ _ => rfl) _
    have hsum : ∑ P'' : UnlabelledPartition N, (∑ y : LabelledPartition N with
        forgetLabels y.2.1 = P'', printedLabelledKernel J q R i x y) =
          ∑ P'', printedKernel J q i (forgetLabels x.2.1) P'' := by
      rw [sum_fiberwise univ (fun y : LabelledPartition N => forgetLabels y.2.1), hrow1, hrow2]
    exact eq_of_sum_eq_of_ne hsum fun P'' hne => lump_of_ne hJ hq R i x hne
  · exact lump_of_ne hJ hq R i x hP'

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), the labels do not matter, for the chain that moves a
node chosen uniformly at random. For a joint and a proposal that do not depend on the labels, and
whatever the rule for the labels, the chain on the labelled partitions lumps onto `printedChain`. -/
theorem printedLabelledChain_lump {J : LevelJoint N} (hJ : J.RelabelInvariant)
    {q : MoveProposal N} (hq : q.Equivariant) (R : LabelRule N) (x : LabelledPartition N)
    (P' : UnlabelledPartition N) :
    ∑ y : LabelledPartition N with forgetLabels y.2.1 = P', printedLabelledChain J q R x y =
      printedChain J q (forgetLabels x.2.1) P' := by
  simp only [printedLabelledChain, printedChain, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    ← mul_sum]
  rw [sum_comm]
  simp only [printedLabelledKernel_lump hJ hq R]

/-- The labelled partition with the labels `f j : ℕ` renumbered `0, 1, …` in increasing order:
the groups are those of `f`, and the labels keep their order. -/
def LabelledPartition.ofLabels (f : Fin N → ℕ) : LabelledPartition N :=
  ⟨⟨#(univ.image f), Nat.lt_succ_of_le (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))⟩,
    ⟨fun j => ((univ.image f).orderIsoOfFin rfl).symm ⟨f j, mem_image_of_mem f (mem_univ j)⟩,
      fun k => by
        obtain ⟨j, -, hj⟩ := mem_image.1 ((univ.image f).orderIsoOfFin rfl k).2
        refine ⟨j, ?_⟩
        simp only [hj, Subtype.coe_eta, OrderIso.symm_apply_apply]⟩⟩

/-- The library's labels after a move (`LabelledHierarchy.movedLabel` at level one): from the
labelled partition `b` into `B` groups, node `i` takes the label `s` (`B` for the new group) and
the other nodes keep theirs; when the move empties the group `r` of `i`, the labels above `r`
decrease by one. -/
def libraryMovedLabel {B : ℕ} (b : Fin N → Fin B) (i : Fin N) (s : Fin (B + 1)) (j : Fin N) :
    ℕ :=
  if (s : ℕ) ≠ b i ∧ (∀ k, k ≠ i → b k ≠ b i) ∧ (b i : ℕ) < (if j = i then (s : ℕ) else b j)
  then (if j = i then (s : ℕ) else b j) - 1 else (if j = i then (s : ℕ) else b j)

/-- Two nodes have the same renumbered label when they have the same label. -/
private theorem ofLabels_apply_eq_iff (f : Fin N → ℕ) (j k : Fin N) :
    (LabelledPartition.ofLabels f).2.1 j = (LabelledPartition.ofLabels f).2.1 k ↔ f j = f k := by
  simp [LabelledPartition.ofLabels]

/-- Labels with no gap are not renumbered. -/
private theorem ofLabels_val {f : Fin N → ℕ} (hf : ∀ j a, a < f j → ∃ k, f k = a) (j : Fin N) :
    ((LabelledPartition.ofLabels f).2.1 j : ℕ) = f j := by
  have hS : univ.image f = range #(univ.image f) :=
    eq_range_card_of_forall_lt_mem fun a ha b hb => by
      obtain ⟨j', -, rfl⟩ := mem_image.1 ha
      obtain ⟨k, hk⟩ := hf j' b hb
      exact mem_image.2 ⟨k, mem_univ _, hk⟩
  have hemb : ∀ k : Fin #(univ.image f), (univ.image f).orderEmbOfFin rfl k = k := by
    intro k
    rw [← orderEmbOfFin_unique (s := univ.image f) rfl (f := fun k => (k : ℕ))
      (fun k => (Finset.ext_iff.1 hS _).2 (mem_range.2 k.isLt)) Fin.val_strictMono]
  show (((univ.image f).orderIsoOfFin rfl).symm ⟨f j, mem_image_of_mem f (mem_univ j)⟩ : ℕ) = f j
  have hk := congrArg Subtype.val (((univ.image f).orderIsoOfFin rfl).apply_symm_apply
    ⟨f j, mem_image_of_mem f (mem_univ j)⟩)
  rw [coe_orderIsoOfFin_apply, hemb] at hk
  exact hk

/-- Two labelled partitions with the same labels are equal. -/
private theorem LabelledPartition.ext_val {x y : LabelledPartition N}
    (h : ∀ j, (x.2.1 j : ℕ) = y.2.1 j) : x = y := by
  obtain ⟨⟨B, hB⟩, ⟨b, hb⟩⟩ := x
  obtain ⟨⟨B', hB'⟩, ⟨c, hc⟩⟩ := y
  have hle : ∀ {p q : ℕ} (u : Fin N → Fin p) (v : Fin N → Fin q), Function.Surjective v →
      (∀ j, (u j : ℕ) = v j) → q ≤ p := by
    intro p q u v hv huv
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj⟩ := hv ⟨p, hlt⟩
    have := (u j).isLt
    rw [huv j, hj] at this
    exact lt_irrefl _ this
  have hBB : B = B' := le_antisymm (hle c b hb fun j => (h j).symm) (hle b c hc h)
  subst hBB
  have hbc : b = c := funext fun j => Fin.ext (h j)
  subst hbc
  rfl

private theorem LabelledPartition.val_congr {x y : LabelledPartition N} (h : x = y) (j : Fin N) :
    (x.2.1 j : ℕ) = y.2.1 j := by
  subst h
  rfl

private theorem moveLabel_val {B : ℕ} (b : Fin N → Fin B) (i : Fin N) (s : Fin (B + 1))
    (j : Fin N) : ((moveLabel b i s j : Fin (B + 1)) : ℕ) = if j = i then (s : ℕ) else b j := by
  by_cases hj : j = i
  · rw [hj, moveLabel_self, ite_eq_left rfl]
  · rw [moveLabel_of_ne _ hj, ite_eq_right hj, Fin.val_castSucc]

private theorem libraryMovedLabel_eq {B : ℕ} (b : Fin N → Fin B) (i : Fin N) (s : Fin (B + 1))
    (j : Fin N) : libraryMovedLabel b i s j =
      if ((s : ℕ) ≠ b i ∧ ∀ k, k ≠ i → b k ≠ b i) ∧ (b i : ℕ) < (moveLabel b i s j : ℕ)
      then (moveLabel b i s j : ℕ) - 1 else moveLabel b i s j := by
  simp only [moveLabel_val, libraryMovedLabel, and_assoc]

private theorem libraryMovedLabel_of_cond {B : ℕ} (b : Fin N → Fin B) (i : Fin N)
    (s : Fin (B + 1)) (hc : (s : ℕ) ≠ b i ∧ ∀ k, k ≠ i → b k ≠ b i) (j : Fin N) :
    libraryMovedLabel b i s j = if (b i : ℕ) < (moveLabel b i s j : ℕ)
      then (moveLabel b i s j : ℕ) - 1 else moveLabel b i s j := by
  rw [libraryMovedLabel_eq]
  exact if_congr (and_iff_right hc) rfl rfl

private theorem libraryMovedLabel_of_not_cond {B : ℕ} (b : Fin N → Fin B) (i : Fin N)
    (s : Fin (B + 1)) (hc : ¬ ((s : ℕ) ≠ b i ∧ ∀ k, k ≠ i → b k ≠ b i)) (j : Fin N) :
    libraryMovedLabel b i s j = moveLabel b i s j := by
  rw [libraryMovedLabel_eq]
  exact ite_eq_right fun h => hc h.1

/-- The library's labels after a move group the nodes as the move does. -/
private theorem libraryMovedLabel_eq_iff {B : ℕ} (b : Fin N → Fin B) (i : Fin N) (s : Fin (B + 1))
    (j k : Fin N) :
    libraryMovedLabel b i s j = libraryMovedLabel b i s k ↔
      moveLabel b i s j = moveLabel b i s k := by
  rw [← Fin.val_inj]
  by_cases hc : (s : ℕ) ≠ b i ∧ ∀ k, k ≠ i → b k ≠ b i
  · rw [libraryMovedLabel_of_cond b i s hc, libraryMovedLabel_of_cond b i s hc]
    have hr : ∀ l, ((moveLabel b i s l : Fin (B + 1)) : ℕ) ≠ b i := by
      intro l
      rw [moveLabel_val]
      split_ifs with hl
      · exact hc.1
      · exact fun h => hc.2 l hl (Fin.ext h)
    have h1 := hr j
    have h2 := hr k
    split_ifs <;> constructor <;> intro <;> omega
  · rw [libraryMovedLabel_of_not_cond b i s hc, libraryMovedLabel_of_not_cond b i s hc]

/-- The library's labels after a move give the groups of the move. -/
theorem forgetLabels_ofLabels_libraryMovedLabel (x : LabelledPartition N) (i : Fin N)
    (s : Fin (x.1 + 1)) :
    forgetLabels (LabelledPartition.ofLabels (libraryMovedLabel x.2.1 i s)).2.1 =
      forgetLabels (moveLabel x.2.1 i s) :=
  forgetLabels_eq_iff.2 fun j k =>
    (ofLabels_apply_eq_iff _ j k).trans (libraryMovedLabel_eq_iff x.2.1 i s j k)

/-- The library's labels after a move have no gap. -/
private theorem libraryMovedLabel_contig {B : ℕ} {b : Fin N → Fin B} (hb : Function.Surjective b)
    (i : Fin N) (s : Fin (B + 1)) (j : Fin N) (a : ℕ) (ha : a < libraryMovedLabel b i s j) :
    ∃ k, libraryMovedLabel b i s k = a := by
  have hv : ∀ l, ((moveLabel b i s l : Fin (B + 1)) : ℕ) ≤ B := fun l =>
    Nat.lt_succ_iff.1 (Fin.isLt _)
  have hvi : ∀ l, l ≠ i → ((moveLabel b i s l : Fin (B + 1)) : ℕ) = b l := fun l hl => by
    rw [moveLabel_val, ite_eq_right hl]
  have hvi' : ((moveLabel b i s i : Fin (B + 1)) : ℕ) = s := by rw [moveLabel_self]
  by_cases hc : (s : ℕ) ≠ b i ∧ ∀ k, k ≠ i → b k ≠ b i
  · rw [libraryMovedLabel_of_cond b i s hc] at ha
    have hr : ∀ l, ((moveLabel b i s l : Fin (B + 1)) : ℕ) ≠ b i := by
      intro l
      rw [moveLabel_val]
      split_ifs with hl
      · exact hc.1
      · exact fun h => hc.2 l hl (Fin.ext h)
    have hrj := hr j
    have hvj := hv j
    by_cases har : a < b i
    · obtain ⟨k, hk⟩ := hb ⟨a, har.trans (b i).isLt⟩
      have hki : k ≠ i := fun h => by rw [h] at hk; rw [hk] at har; exact lt_irrefl _ har
      refine ⟨k, ?_⟩
      rw [libraryMovedLabel_of_cond b i s hc, hvi k hki, hk]
      rw [ite_eq_right (by simpa using har.le)]
    · push Not at har
      have hlt : a + 1 < B := by split_ifs at ha <;> omega
      obtain ⟨k, hk⟩ := hb ⟨a + 1, hlt⟩
      have hki : k ≠ i := fun h => by
        rw [h] at hk
        have : ((b i : Fin B) : ℕ) = a + 1 := by rw [hk]
        omega
      refine ⟨k, ?_⟩
      rw [libraryMovedLabel_of_cond b i s hc, hvi k hki, hk]
      rw [ite_eq_left (by simp; omega)]
      simp
  · rw [libraryMovedLabel_of_not_cond b i s hc] at ha
    have haB : a < B := lt_of_lt_of_le ha (hv j)
    obtain ⟨k, hk⟩ := hb ⟨a, haB⟩
    have hL : ∀ l, libraryMovedLabel b i s l = (moveLabel b i s l : ℕ) :=
      libraryMovedLabel_of_not_cond b i s hc
    by_cases hki : k = i
    · rw [hki] at hk
      by_cases hs : (s : ℕ) = b i
      · exact ⟨i, by rw [hL, hvi', hs, hk]⟩
      · have : ¬ ∀ k, k ≠ i → b k ≠ b i := fun h => hc ⟨hs, h⟩
        push Not at this
        obtain ⟨k₀, hk₀, hbk₀⟩ := this
        exact ⟨k₀, by rw [hL, hvi k₀ hk₀, hbk₀, hk]⟩
    · exact ⟨k, by rw [hL, hvi k hki, hk]⟩

/-- The library's rule for the labels, that of `LabelledHierarchy.Move` and `sec6_ergodic`: the
new group takes the label `B`, and the labels above an emptied group decrease by one
(`libraryMovedLabel`). -/
def LabelRule.library : LabelRule N where
  next x i s := LabelledPartition.ofLabels (libraryMovedLabel x.2.1 i s)
  forgetLabels_next := forgetLabels_ofLabels_libraryMovedLabel

/-- At depth two, the label of a node at level one is its label in the bottom partition. -/
private theorem label_one (x : LabelledHierarchy N 2) (j : Fin N) : x.label 1 j = x.2.1.1 j :=
  (LabelledHierarchy.label_succ_succ x 0 j).trans (LabelledHierarchy.label_zero _ _)

/-- At depth two, the number of groups at level one is that of the bottom partition. -/
private theorem numGroups_one (x : LabelledHierarchy N 2) : x.numGroups 1 = x.1 := by
  have key : ∀ a, a < x.numGroups 1 ↔ a < (x.1 : ℕ) := fun a => by
    rw [x.lt_numGroups_iff]
    constructor
    · rintro ⟨j, hj⟩
      rw [← hj, label_one]
      exact (x.2.1.1 j).isLt
    · intro ha
      obtain ⟨j, hj⟩ := x.2.1.2 ⟨a, ha⟩
      exact ⟨j, by rw [label_one, hj]⟩
  exact le_antisymm (not_lt.1 fun h => lt_irrefl _ ((key _).1 h))
    (not_lt.1 fun h => lt_irrefl _ ((key _).2 h))

/-- At depth two, the library's labels after a move at level one are `libraryMovedLabel`. -/
private theorem movedLabel_one (x : LabelledHierarchy N 2) (i₀ : Fin N) (s : Fin (x.1 + 1))
    (j : Fin N) : x.movedLabel 1 i₀ s j = libraryMovedLabel x.2.1.1 i₀ s j := by
  unfold LabelledHierarchy.movedLabel libraryMovedLabel
  simp only [Nat.sub_self, LabelledHierarchy.label_zero, label_one, Fin.val_inj, ne_eq]

/-- The moves of the library's rule are those of `sec6_ergodic`: at depth two, a labelled hierarchy
`x` moves to `y` (`LabelledHierarchy.Move`, the moves to which the chain of `sec6_ergodic` gives
positive proposals) if and only if the bottom partition of `y` is the library's rule applied to a
move of a node of `x`. -/
theorem LabelRule.library_move_iff (x y : LabelledHierarchy N 2) :
    x.Move y ↔ ∃ (i : Fin N) (s : Fin (x.1 + 1)),
      (⟨y.1, y.2.1⟩ : LabelledPartition N) = LabelRule.library.next ⟨x.1, x.2.1⟩ i s := by
  constructor
  · rintro ⟨l, hl1, hl2, i₀, t, ht, -, hy⟩
    obtain rfl : l = 1 := by omega
    rw [numGroups_one] at ht
    refine ⟨i₀, ⟨t, Nat.lt_succ_of_le ht⟩, LabelledPartition.ext_val fun j => ?_⟩
    have hj := hy 1 j
    rw [ite_eq_left rfl, label_one, movedLabel_one x i₀ ⟨t, Nat.lt_succ_of_le ht⟩ j] at hj
    exact hj.trans (ofLabels_val (libraryMovedLabel_contig x.2.1.2 _ _) j).symm
  · rintro ⟨i, s, h⟩
    refine ⟨1, le_rfl, by norm_num, i, s, by rw [numGroups_one]; exact Nat.lt_succ_iff.1 s.isLt,
      fun hlt => ?_, fun k j => ?_⟩
    · rw [numGroups_one] at hlt
      obtain ⟨j, hj⟩ := x.2.1.2 ⟨s, hlt⟩
      exact ⟨j, by rw [label_one, hj], by
        rw [LabelledHierarchy.label_eq_zero_of_le x le_rfl,
          LabelledHierarchy.label_eq_zero_of_le x le_rfl]⟩
    · rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
      · simp
      · rw [ite_eq_left rfl, label_one, movedLabel_one x i s j]
        exact (LabelledPartition.val_congr h j).trans
          (ofLabels_val (libraryMovedLabel_contig x.2.1.2 _ _) j)
      · rw [ite_eq_right (by omega), LabelledHierarchy.label_eq_zero_of_le y hk,
          LabelledHierarchy.label_eq_zero_of_le x hk]

/-! ## The model at depth two, and Eq. (74) on the unlabelled partitions -/

/-- The joint of Eq. (45) at depth two, as a function of the labelled bottom partition `b` into
`B` groups: the hierarchy above `b` is the top level, which puts the `B ≥ 2` groups in one group,
or `top` when `B = 1` (a level with one group below the top contributes the factor `1`, as in
`LabelledHierarchy.toHierarchy`); `0` when `B = 0`, a partition into no group, which exists only
without nodes. -/
noncomputable def depthTwoJoint (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ) :
    LevelJoint N
  | 0, _ => 0
  | 1, b => nestedJoint kind E A b .top
  | B + 2, b => nestedJoint kind E A b (.step (by omega) (fun _ => 0) .top)

/-- Eq. (74) on the unlabelled bottom partitions at depth two: the image of the posterior on the
labelled hierarchies of depth two (`hierarchyPosterior`, Eq. (74)), whose top level has one group,
under forgetting the labels of the bottom partition. -/
noncomputable def depthTwoPosterior (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (P : UnlabelledPartition N) : ℝ :=
  ∑ x : LabelledHierarchy N 2 with forgetLabels x.toNested.2.1 = P, hierarchyPosterior kind E A x

/-! ### Relabelling the groups in the joint -/

section RelabelJoint

variable {B : ℕ} (σ : Equiv.Perm (Fin B))

private theorem blockEdges_perm_eq_iff (A G : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    blockEdges G (σ ∘ b) = blockEdges A (σ ∘ b) ↔ blockEdges G b = blockEdges A b := by
  rw [blockEdges_perm', blockEdges_perm']
  constructor
  · intro h
    funext r t
    simpa using congrFun (congrFun h (σ r)) (σ t)
  · intro h
    rw [h]

private theorem likelihood_perm (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    likelihood (degree A) (blockEdges A (σ ∘ b)) (σ ∘ b) A =
      likelihood (degree A) (blockEdges A b) b A := by
  classical
  simp only [likelihood, numPairings, blockEdges_perm_eq_iff]

private theorem degreePrior_perm (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (k : Fin N → ℕ) :
    degreePrior kind (blockEdges A (σ ∘ b)) (σ ∘ b) k = degreePrior kind (blockEdges A b) b k := by
  classical
  have hfit : DegreesFit k (σ ∘ b) (blockEdges A (σ ∘ b)) ↔ DegreesFit k b (blockEdges A b) := by
    unfold DegreesFit
    rw [blockEdges_perm']
    simp only [edgeTotal_perm, degreeTotal, Function.comp_apply, ← Equiv.eq_symm_apply]
    exact ⟨fun h r => by simpa using h (σ r), fun h r => h _⟩
  unfold degreePrior
  by_cases h : DegreesFit k b (blockEdges A b)
  · rw [ite_eq_left (hfit.2 h), ite_eq_left h, blockEdges_perm']
    cases kind <;>
    · simp only [edgeTotal_perm, blockSize, degreeCount, Function.comp_apply,
        ← Equiv.eq_symm_apply]
      exact Fintype.prod_equiv σ.symm _ _ fun r => rfl
  · rw [ite_eq_right (mt hfit.1 h), ite_eq_right h]

private theorem partitionPrior_perm (b : Fin N → Fin B) :
    partitionPrior (σ ∘ b) = partitionPrior b := by
  classical
  unfold partitionPrior
  by_cases h : Function.Surjective b
  · rw [ite_eq_left (σ.surjective.comp h), ite_eq_left h]
    simp only [blockSize_perm]
    congr 3
    exact Fintype.prod_equiv σ.symm _ _ fun r => rfl
  · rw [ite_eq_right (fun h' => h (by simpa using σ.symm.surjective.comp h')), ite_eq_right h]

private theorem isAdj_conj (e : Fin B → Fin B → ℕ) :
    IsAdj (fun r t => e (σ.symm r) (σ.symm t)) ↔ IsAdj e :=
  ⟨fun h => ⟨fun r t => by simpa using h.1 (σ r) (σ t), fun r => by simpa using h.2 (σ r)⟩,
    fun h => ⟨fun r t => h.1 _ _, fun r => h.2 _⟩⟩

private theorem blockEdges_conj {m : ℕ} (e : Fin B → Fin B → ℕ) (c : Fin B → Fin m) :
    blockEdges (fun r t => e (σ.symm r) (σ.symm t)) c = blockEdges e (c ∘ σ) := by
  funext u v
  simp only [blockEdges, sum_filter, Function.comp_apply]
  refine Fintype.sum_equiv σ.symm _ _ fun r => ?_
  simp only [Equiv.apply_symm_apply]
  split_ifs
  · exact Fintype.sum_equiv σ.symm _ _ fun t => by simp only [Equiv.apply_symm_apply]
  · rfl

private theorem multigraphSBM_conj (e : Fin B → Fin B → ℕ) :
    multigraphSBM (fun r t => e (σ.symm r) (σ.symm t)) (fun _ : Fin B => (0 : Fin 1)) =
      multigraphSBM e (fun _ : Fin B => (0 : Fin 1)) := by
  unfold multigraphSBM
  rw [blockEdges_conj]
  by_cases h : IsAdj e
  · rw [ite_eq_left ((isAdj_conj σ e).2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (mt (isAdj_conj σ e).1 h), ite_eq_right h]

end RelabelJoint

/-- The joint at depth two does not depend on the labels of the groups: the likelihood, the
priors of the degrees and of the partition, and the prior of the top level are invariant under a
permutation of the groups. -/
theorem depthTwoJoint_relabelInvariant (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ) :
    (depthTwoJoint kind E A).RelabelInvariant := by
  intro B σ b
  match B, σ, b with
  | 0, _, _ => rfl
  | 1, σ, b =>
    rw [Subsingleton.elim σ 1]
    rfl
  | B + 2, σ, b =>
    simp only [depthTwoJoint, nestedJoint]
    rw [likelihood_perm, degreePrior_perm, partitionPrior_perm, blockEdges_perm']
    congr 1
    simp only [hierarchyPrior]
    rw [multigraphSBM_conj, blockEdges_conj]
    rfl

/-- The labelled hierarchy of depth two with the bottom partition `b` onto `B ≥ 1` groups and the
top level that puts them in one group. -/
private def toDepthTwo {B : ℕ} (b : Fin N → Fin B) (hb : Function.Surjective b) (hBN : B < N + 1)
    (hB : 1 ≤ B) : LabelledHierarchy N 2 :=
  ⟨⟨B, hBN⟩, ⟨b, hb⟩, ⟨⟨1, Nat.lt_succ_of_le hB⟩,
    ⟨fun _ => 0, fun _ => ⟨⟨0, hB⟩, Subsingleton.elim _ _⟩⟩, ⟨rfl⟩⟩⟩

/-- The hierarchy above `m ≥ 2` groups of a labelled hierarchy of depth one puts them in one
group. -/
private theorem toHierarchy_depthOne {m : ℕ} (t : LabelledHierarchy m 1) (hm : 2 ≤ m) :
    t.toHierarchy = .step hm (fun _ => 0) .top := by
  obtain ⟨⟨m', hm'⟩, ⟨c, hc⟩, ⟨h1⟩⟩ := t
  simp only at h1
  subst h1
  refine (LabelledHierarchy.toHierarchy_succ_of_ne
    (⟨⟨1, hm'⟩, ⟨c, hc⟩, ⟨rfl⟩⟩ : LabelledHierarchy m 1) (by omega)).trans ?_
  have hc0 : c = fun _ => (0 : Fin 1) := funext fun _ => Subsingleton.elim _ _
  subst hc0
  rfl

/-- The joint of a labelled hierarchy of depth two is `depthTwoJoint` at its bottom partition. -/
private theorem hierarchyJoint_eq_depthTwoJoint (kind : DegreePriorKind) (E : ℕ)
    (A : Fin N → Fin N → ℕ) (x : LabelledHierarchy N 2) :
    hierarchyJoint kind E A x = depthTwoJoint kind E A x.1 x.2.1.1 := by
  obtain ⟨⟨m, hm⟩, ⟨b, hb⟩, t⟩ := x
  show nestedJoint kind E A b t.toHierarchy = depthTwoJoint kind E A m b
  rcases m with _ | _ | B
  · exact absurd t.pos (lt_irrefl 0)
  · exact (congrArg (nestedJoint kind E A b) (LabelledHierarchy.toHierarchy_of_one t)).trans rfl
  · exact (congrArg (nestedJoint kind E A b)
      (toHierarchy_depthOne t (by show 2 ≤ B + 1 + 1; omega))).trans rfl

/-- At depth two, a labelled hierarchy is determined by its bottom partition. -/
private theorem bottom_injective :
    Function.Injective fun y : LabelledHierarchy N 2 => (⟨y.1, y.2.1⟩ : LabelledPartition N) := by
  rintro ⟨m, b, t⟩ ⟨m', b', t'⟩ h
  simp only [Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  obtain rfl := eq_of_heq h
  obtain rfl : t = t' := LabelledHierarchy.eq_of_label t t' fun k i => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [LabelledHierarchy.label_zero, LabelledHierarchy.label_zero]
    · rw [LabelledHierarchy.label_eq_zero_of_le t hk, LabelledHierarchy.label_eq_zero_of_le t' hk]
  rfl

/-- At depth two, a labelled partition that is not the bottom partition of a labelled hierarchy has
no group, and the joint `0`. -/
private theorem depthTwoJoint_of_not_mem_range (kind : DegreePriorKind) (E : ℕ)
    (A : Fin N → Fin N → ℕ) (z : LabelledPartition N)
    (hz : z ∉ Set.range fun y : LabelledHierarchy N 2 => (⟨y.1, y.2.1⟩ : LabelledPartition N)) :
    depthTwoJoint kind E A z.1 z.2.1 = 0 := by
  obtain ⟨⟨B, hB⟩, ⟨b, hb⟩⟩ := z
  rcases Nat.eq_zero_or_pos B with rfl | hpos
  · rfl
  · exact absurd ⟨toDepthTwo b hb hB hpos, rfl⟩ hz

/-- For a multigraph `A` with `E` edges on `N ≥ 1` nodes, the joint at depth two is positive at
every labelled partition with no empty group. -/
theorem depthTwoJoint_pos (kind : DegreePriorKind) {E : ℕ} {A : Fin N → Fin N → ℕ}
    (hA : IsAdj A) (hE : numEdges A = E) (hN : 0 < N) (B : ℕ) (b : Fin N → Fin B)
    (hb : Function.Surjective b) : 0 < depthTwoJoint kind E A B b := by
  have hB : 1 ≤ B := Fin.pos (b ⟨0, hN⟩)
  have hBN : B < N + 1 := Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_surjective b hb)
  have h := hierarchyJoint_pos kind hA hE (toDepthTwo b hb hBN hB)
  rwa [hierarchyJoint_eq_depthTwoJoint] at h

/-- At depth two, Eq. (74) on the labelled hierarchies is the law proportional to `depthTwoJoint`
on the labelled bottom partitions: a labelled hierarchy of depth two is its bottom partition, with
the top level that puts its groups in one group, and its joint is `depthTwoJoint` at its bottom
partition. -/
theorem hierarchyPosterior_eq_labelledLaw (kind : DegreePriorKind) (E : ℕ)
    (A : Fin N → Fin N → ℕ) (x : LabelledHierarchy N 2) :
    hierarchyPosterior kind E A x = labelledLaw (depthTwoJoint kind E A) ⟨x.1, x.2.1⟩ := by
  unfold hierarchyPosterior labelledLaw
  rw [hierarchyJoint_eq_depthTwoJoint]
  congr 1
  exact Fintype.sum_of_injective _ bottom_injective _ _
    (depthTwoJoint_of_not_mem_range kind E A) fun y => hierarchyJoint_eq_depthTwoJoint kind E A y

/-- At depth two, Eq. (74) on the unlabelled bottom partitions is the image of the law
proportional to `depthTwoJoint` on the labelled partitions: the labelled hierarchies of depth two
are the labelled bottom partitions, each with the top level that puts its groups in one group,
and the joint of each is `depthTwoJoint` at its bottom partition. -/
theorem depthTwoPosterior_eq (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ) :
    depthTwoPosterior kind E A = labelledLawImage (depthTwoJoint kind E A) := by
  funext P
  unfold depthTwoPosterior labelledLawImage
  simp only [hierarchyPosterior_eq_labelledLaw, labelledLaw, ← sum_div]
  congr 1
  rw [sum_filter, sum_filter]
  refine Fintype.sum_of_injective _ bottom_injective _ _ (fun z hz => ?_) fun y => rfl
  rw [depthTwoJoint_of_not_mem_range kind E A z hz, ite_self]

/-! ## The counterexample -/

/-- The two nodes joined by one edge. -/
local notation "A₂" => (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ)

private theorem isAdj_A₂ : IsAdj A₂ := ⟨by decide, by decide⟩
private theorem degree_A₂ : degree A₂ = fun _ => 1 := by decide
private theorem xi_A₂ : xi A₂ = 1 := by
  have h0 : Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Ioi (1 : Fin 2) = ∅ := by decide
  simp [xi, degree, Fin.prod_univ_two, Fin.sum_univ_two, h0, h1]

/-- The joint of the partition into one group. -/
private theorem depthTwoJoint_A₂_one (kind : DegreePriorKind) :
    depthTwoJoint kind 1 A₂ 1 (fun _ => 0) = (if kind = .uniform then 1 / 3 else 1 / 2) / 2 := by
  have hbe : blockEdges A₂ (fun _ : Fin 2 => (0 : Fin 1)) = ![![2]] := by decide
  have hsize : blockSize (fun _ : Fin 2 => (0 : Fin 1)) = fun _ => 2 := by decide
  have hsurj : Function.Surjective (fun _ : Fin 2 => (0 : Fin 1)) := by decide
  have hfit : DegreesFit (fun _ => 1) (fun _ : Fin 2 => (0 : Fin 1)) ![![2]] := by
    unfold DegreesFit; decide
  have hlik : likelihood (degree A₂) (blockEdges A₂ (fun _ : Fin 2 => (0 : Fin 1)))
      (fun _ => 0) A₂ = 1 := by
    rw [equation3, ite_eq_left ⟨isAdj_A₂, rfl, rfl⟩, hbe, xi_A₂]
    simp [omega, edgeTotal, Nat.doubleFactorial]
  have hpp : partitionPrior (fun _ : Fin 2 => (0 : Fin 1)) = 1 / 2 := by
    unfold partitionPrior
    rw [ite_eq_left hsurj]
    simp [hsize, Nat.factorial]
  have hq : restrictedPartitionCount 2 2 = 2 := by
    rw [restrictedPartitionCount_eq, Nat.partitionNumberAtMost_self, Nat.partitionNumber_two]
  have hdc : ∀ d, degreeCount (fun _ => 1) (fun _ : Fin 2 => (0 : Fin 1)) 0 d =
      if d = 1 then 2 else 0 := by
    intro d
    unfold degreeCount
    rcases eq_or_ne d 1 with rfl | hd
    · decide
    · rw [ite_eq_right hd]
      simp [hd.symm]
  have hdp : degreePrior kind (blockEdges A₂ (fun _ : Fin 2 => (0 : Fin 1))) (fun _ => 0)
      (degree A₂) = if kind = .uniform then 1 / 3 else 1 / 2 := by
    rw [hbe, degree_A₂]
    unfold degreePrior
    rw [ite_eq_left hfit]
    cases kind <;> simp [edgeTotal, hsize, prod_range_succ, hdc, hq, Nat.factorial]
    norm_num
  have htop : hierarchyPrior 1 (blockEdges A₂ (fun _ : Fin 2 => (0 : Fin 1))) .top = 1 := by
    rw [hbe]
    simp [hierarchyPrior]
  show nestedJoint kind 1 A₂ (fun _ => 0) .top = _
  rw [nestedJoint, hlik, hdp, hpp, htop]
  ring

/-- The joint of each labelling of the partition into two groups. -/
private theorem depthTwoJoint_A₂_two (kind : DegreePriorKind) :
    depthTwoJoint kind 1 A₂ 2 ![0, 1] = 1 / 24 := by
  have hbe : blockEdges A₂ (![0, 1] : Fin 2 → Fin 2) = A₂ := by decide
  have hsize : blockSize (![0, 1] : Fin 2 → Fin 2) = fun _ => 1 := by decide
  have hsurj : Function.Surjective (![0, 1] : Fin 2 → Fin 2) := by decide
  have hfit : DegreesFit (fun _ => 1) (![0, 1] : Fin 2 → Fin 2) A₂ := by unfold DegreesFit; decide
  have hdc : ∀ r, degreeCount (fun _ => 1) (![0, 1] : Fin 2 → Fin 2) r 0 = 0 ∧
      degreeCount (fun _ => 1) (![0, 1] : Fin 2 → Fin 2) r 1 = 1 := by decide
  have hlik : likelihood (degree A₂) (blockEdges A₂ (![0, 1] : Fin 2 → Fin 2)) ![0, 1] A₂ = 1 := by
    rw [equation3, ite_eq_left ⟨isAdj_A₂, rfl, rfl⟩, hbe, omega_eq_xi, xi_A₂, div_one]
  have h11 : restrictedPartitionCount 1 1 = 1 := by decide
  have hdp :
      degreePrior kind (blockEdges A₂ (![0, 1] : Fin 2 → Fin 2)) ![0, 1] (degree A₂) = 1 := by
    rw [hbe, degree_A₂]
    unfold degreePrior
    rw [ite_eq_left hfit]
    cases kind <;> simp [edgeTotal, hsize, Fin.sum_univ_two, prod_range_succ, hdc, h11]
  have hpp : partitionPrior (![0, 1] : Fin 2 → Fin 2) = 1 / 4 := by
    unfold partitionPrior
    rw [ite_eq_left hsurj]
    simp [hsize, Nat.factorial]
    norm_num
  have hbe1 : blockEdges A₂ (fun _ : Fin 2 => (0 : Fin 1)) = ![![2]] := by decide
  have hsize1 : blockSize (fun _ : Fin 2 => (0 : Fin 1)) = fun _ => 2 := by decide
  have hsurj1 : Function.Surjective (fun _ : Fin 2 => (0 : Fin 1)) := by decide
  have hsbm : multigraphSBM A₂ (fun _ : Fin 2 => (0 : Fin 1)) = 1 / 3 := by
    unfold multigraphSBM
    rw [ite_eq_left isAdj_A₂, hbe1, hsize1]
    simp [Nat.multichoose_eq]
  have hpp1 : partitionPrior (fun _ : Fin 2 => (0 : Fin 1)) = 1 / 2 := by
    unfold partitionPrior
    rw [ite_eq_left hsurj1]
    simp [hsize1, Nat.factorial]
  have htop : hierarchyPrior 1 A₂ (.step le_rfl (fun _ => 0) .top) = 1 / 6 := by
    rw [hierarchyPrior, hsbm, hpp1, hbe1]
    simp [hierarchyPrior]
    norm_num
  show nestedJoint kind 1 A₂ ![0, 1] (.step le_rfl (fun _ => 0) .top) = _
  rw [nestedJoint, hlik, hdp, hpp, hbe, htop]
  norm_num

/-- The partition of two nodes into one group. -/
private def onePart : UnlabelledPartition 2 := forgetLabels (fun _ : Fin 2 => (0 : Fin 1))

/-- The partition of two nodes into two groups. -/
private def twoParts : UnlabelledPartition 2 := forgetLabels (![0, 1] : Fin 2 → Fin 2)

private theorem univ_two : (univ : Finset (UnlabelledPartition 2)) = {onePart, twoParts} := by
  decide

private theorem onePart_ne_twoParts : onePart ≠ twoParts := by decide

private theorem sum_two (f : UnlabelledPartition 2 → ℝ) : ∑ P, f P = f onePart + f twoParts := by
  rw [univ_two, sum_pair onePart_ne_twoParts]

private theorem card_onePart : #onePart.parts = 1 := by decide

private theorem card_twoParts : #twoParts.parts = 2 := by decide

private theorem eq_onePart_of_ne {P : UnlabelledPartition 2} (h : P ≠ twoParts) : P = onePart := by
  have hP := mem_univ P
  rw [univ_two, mem_insert, mem_singleton] at hP
  exact hP.resolve_right h

private theorem joint_onePart (kind : DegreePriorKind) :
    onePart.joint (depthTwoJoint kind 1 A₂) = (if kind = .uniform then 1 / 3 else 1 / 2) / 2 := by
  rw [UnlabelledPartition.joint_eq_of_labelling (depthTwoJoint_relabelInvariant kind 1 A₂) onePart
    (c := fun _ : Fin 2 => (0 : Fin 1)) (by decide) rfl, depthTwoJoint_A₂_one]

private theorem joint_twoParts (kind : DegreePriorKind) :
    twoParts.joint (depthTwoJoint kind 1 A₂) = 1 / 24 := by
  rw [UnlabelledPartition.joint_eq_of_labelling (depthTwoJoint_relabelInvariant kind 1 A₂) twoParts
    (c := (![0, 1] : Fin 2 → Fin 2)) (by decide) rfl, depthTwoJoint_A₂_two]

private theorem moveProposalMatrix_nonneg {q : MoveProposal N}
    (hq0 : ∀ (B : ℕ) (b : Fin N → Fin B) i s, Function.Surjective b → 0 ≤ q B b i s) (i : Fin N)
    (P P' : UnlabelledPartition N) : 0 ≤ moveProposalMatrix q i P P' := by
  simp only [moveProposalMatrix, Matrix.of_apply]
  refine sum_nonneg fun s _ => ?_
  split_ifs
  exacts [hq0 _ _ _ _ P.labelling_surjective, le_rfl]

/-- From the partition into one group, the move of either node to the new group leads to the
partition into two groups, and the move back is accepted with positive probability. -/
private theorem mhMatrix_twoParts_onePart {π : UnlabelledPartition 2 → ℝ} (hπ : ∀ P, 0 < π P)
    {q : MoveProposal 2}
    (hqpos : ∀ (B : ℕ) (b : Fin 2 → Fin B) i s, Function.Surjective b → 0 < q B b i s)
    (i : Fin 2) : 0 < mhMatrix π (moveProposalMatrix q i) twoParts onePart := by
  obtain ⟨j, hji⟩ : ∃ j : Fin 2, j ≠ i := by
    revert i
    decide
  have hlab : onePart.labelling i = onePart.labelling j := by
    rw [labelling_eq_iff]
    exact (mem_part_forgetLabels _ i j).2 rfl
  have hne : forgetLabels (moveLabel onePart.labelling i (Fin.last _)) ≠ onePart := by
    intro h
    have := (forgetLabels_eq_iff.1 (h.trans onePart.forgetLabels_labelling.symm) i j).2 hlab
    rw [moveLabel_self, moveLabel_of_ne _ hji] at this
    exact Fin.castSucc_ne_last _ this.symm
  have hP' : forgetLabels (moveLabel onePart.labelling i (Fin.last _)) = twoParts := by
    by_contra h
    exact hne (eq_onePart_of_ne h)
  obtain ⟨h1, s', -, h2⟩ := moveProposalMatrix_apply_of_ne q i hP' (hP' ▸ hne)
  have hq₁ : 0 < moveProposalMatrix q i onePart twoParts :=
    h1 ▸ hqpos _ _ _ _ onePart.labelling_surjective
  have hq₂ : 0 < moveProposalMatrix q i twoParts onePart :=
    h2 ▸ hqpos _ _ _ _ twoParts.labelling_surjective
  rw [mhMatrix_apply_ne onePart_ne_twoParts.symm]
  exact mul_pos hq₂ (lt_min one_pos (div_pos (mul_pos (hπ _) hq₁) (mul_pos (hπ _) hq₂)))

/-- On the two partitions of two nodes, a kernel whose rows sum to one, in detailed balance with
the joints `j₁`, `j₂` and with a positive move from the partition into two groups, does not have
the law proportional to `j₁` and `2 j₂` as a stationary law. -/
private theorem not_isStationary_two {K : Matrix (UnlabelledPartition 2) (UnlabelledPartition 2) ℝ}
    (hrow : ∑ P, K twoParts P = 1) {j₁ j₂ : ℝ} (hj₂ : 0 < j₂)
    (hrev : j₁ * K onePart twoParts = j₂ * K twoParts onePart) (hK : 0 < K twoParts onePart)
    {π : UnlabelledPartition 2 → ℝ} {Z : ℝ} (hZ : 0 < Z) (hπ₁ : π onePart = j₁ / Z)
    (hπ₂ : π twoParts = 2 * j₂ / Z) : ¬ MarkovChain.IsStationary K π := by
  rintro ⟨-, -, hst⟩
  have h : ∑ P, π P * K P twoParts = π twoParts := congrFun hst twoParts
  rw [sum_two, hπ₁, hπ₂, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_left_inj₀ hZ.ne'] at h
  rw [sum_two] at hrow
  have hrow' := congrArg (j₂ * ·) hrow
  simp only [mul_add, mul_one] at hrow'
  nlinarith [mul_pos hj₂ hK]

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), the printed claim fails. The paper states that the
chain samples Eq. (74), and that "if the moves at the individual levels are reversible, the
overall distribution will correspond to the desired full posterior of Eq. (74)". For two nodes
joined by one edge, at depth two, with any prior of the degrees and any proposal that gives every
group and the new one a positive probability, the chain as printed does not sample Eq. (74). The
partition into two groups has the probability `1/7` (`1/5` with the uniform prior of the degrees)
under the law of the chain, the law proportional to the joint of one labelling
(`sec6_ergodic_printedChain`), and `1/4` (`1/3`) under Eq. (74), which counts its two
labellings; and Eq. (74) is a stationary law neither of the move of either node nor of the chain
that picks a node at random.

The joints: the partition into one group has the joint `d/2`, where `d` is the prior of the
degrees `(1, 1)` in one group of two nodes (`1/2` without degree correction, `1/3` with the
uniform prior, `1/2` with the prior conditioned on the degree distribution), and each labelling of
the partition into two groups has the joint `1/24` (likelihood `1`, prior of the degrees `1`,
prior of the partition `1/4`, prior of the edge counts between the two groups `1/3`, Eq. (42)
under the top group, and prior of the top partition `1/2`). The odds of the partition into two
groups are `1/(12 d)` under the chain and `1/(6 d)` under Eq. (74). The chain on the labelled
partitions, whatever the rule for the labels, fails too (`sec6_ergodic_printed_false_labelled`). -/
theorem sec6_ergodic_printed_false (kind : DegreePriorKind) {q : MoveProposal 2}
    (hqpos : ∀ (B : ℕ) (b : Fin 2 → Fin B) i s, Function.Surjective b → 0 < q B b i s) :
    oneLabellingLaw (depthTwoJoint kind 1 A₂) (forgetLabels (![0, 1] : Fin 2 → Fin 2)) =
        (if kind = .uniform then 1 / 5 else 1 / 7) ∧
      depthTwoPosterior kind 1 A₂ (forgetLabels (![0, 1] : Fin 2 → Fin 2)) =
        (if kind = .uniform then 1 / 3 else 1 / 4) ∧
      (∀ i, ¬ MarkovChain.IsStationary (printedKernel (depthTwoJoint kind 1 A₂) q i)
        (depthTwoPosterior kind 1 A₂)) ∧
      ¬ MarkovChain.IsStationary (printedChain (depthTwoJoint kind 1 A₂) q)
        (depthTwoPosterior kind 1 A₂) := by
  set J := depthTwoJoint kind 1 A₂ with hJ_def
  have hJinv := depthTwoJoint_relabelInvariant kind 1 A₂
  have hj₁ := joint_onePart kind
  have hj₂ := joint_twoParts kind
  have hπ : ∀ P : UnlabelledPartition 2, 0 < P.joint J := fun P =>
    depthTwoJoint_pos kind isAdj_A₂ (by decide) (by norm_num) _ _ P.labelling_surjective
  have hZ : (0 : ℝ) < (#onePart.parts)! * onePart.joint J + (#twoParts.parts)! * twoParts.joint J :=
    add_pos (mul_pos (by positivity) (hπ _)) (mul_pos (by positivity) (hπ _))
  have hpost : ∀ P, depthTwoPosterior kind 1 A₂ P = (#P.parts)! * P.joint J /
      ((#onePart.parts)! * onePart.joint J + (#twoParts.parts)! * twoParts.joint J) := fun P => by
    rw [depthTwoPosterior_eq, labelledLawImage_eq hJinv, sum_two]
  have hQ0 := moveProposalMatrix_nonneg (fun B b i s hb => (hqpos B b i s hb).le)
  -- each node's kernel, and the chain
  have hrowK : ∀ i (P : UnlabelledPartition 2), ∑ P', printedKernel J q i P P' = 1 := fun i =>
    sum_row_of_diag (f := mhStep (UnlabelledPartition.joint J) (moveProposalMatrix q i))
      (fun _ _ => rfl)
  have hrevK : ∀ i, MarkovChain.IsReversible (printedKernel J q i) (UnlabelledPartition.joint J) :=
    fun i => mhMatrix_isReversible hπ (hQ0 i)
  have hposK : ∀ i, 0 < printedKernel J q i twoParts onePart := fun i =>
    mhMatrix_twoParts_onePart hπ hqpos i
  have key : ∀ K : Matrix (UnlabelledPartition 2) (UnlabelledPartition 2) ℝ,
      ∑ P, K twoParts P = 1 → MarkovChain.IsReversible K (UnlabelledPartition.joint J) →
        0 < K twoParts onePart → ¬ MarkovChain.IsStationary K (depthTwoPosterior kind 1 A₂) := by
    intro K hrow hrev hK
    refine not_isStationary_two hrow (hπ twoParts) (hrev onePart twoParts) hK hZ ?_ ?_
    · rw [hpost, card_onePart]
      simp
    · rw [hpost, card_twoParts]
      norm_num
  refine ⟨?_, ?_, fun i => key _ (hrowK i twoParts) (hrevK i) (hposK i), key _ ?_
    (isReversible_smul_sum hrevK _) ?_⟩
  · show oneLabellingLaw J twoParts = _
    unfold oneLabellingLaw
    rw [sum_two, hj₁, hj₂]
    cases kind <;> norm_num
  · show depthTwoPosterior kind 1 A₂ twoParts = _
    rw [hpost, card_onePart, card_twoParts, hj₁, hj₂]
    cases kind <;> norm_num
  · simp only [printedChain, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_sum]
    rw [sum_comm]
    simp only [hrowK, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · simp only [printedChain, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact mul_pos (by norm_num) (sum_pos (fun i _ => hposK i) univ_nonempty)

/-- A stationary law of a chain on the labelled partitions that lumps onto a chain on the unlabelled
ones gives a stationary law of the latter. -/
private theorem isStationary_lump {K : Matrix (LabelledPartition N) (LabelledPartition N) ℝ}
    {Ku : Matrix (UnlabelledPartition N) (UnlabelledPartition N) ℝ}
    (hlump : ∀ x P', ∑ y : LabelledPartition N with forgetLabels y.2.1 = P', K x y =
      Ku (forgetLabels x.2.1) P')
    {π : LabelledPartition N → ℝ} (hπ : MarkovChain.IsStationary K π) :
    MarkovChain.IsStationary Ku
      fun P => ∑ x : LabelledPartition N with forgetLabels x.2.1 = P, π x := by
  obtain ⟨h0, h1, h2⟩ := hπ
  refine ⟨fun P => sum_nonneg fun x _ => h0 x, ?_, ?_⟩
  · rw [sum_fiberwise univ (fun x : LabelledPartition N => forgetLabels x.2.1) π]
    exact h1
  · funext P'
    calc ∑ P, (∑ x : LabelledPartition N with forgetLabels x.2.1 = P, π x) * Ku P P'
        = ∑ P, ∑ x : LabelledPartition N with forgetLabels x.2.1 = P,
            π x * Ku (forgetLabels x.2.1) P' := sum_congr rfl fun P _ => by
          rw [sum_mul]
          exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
      _ = ∑ x, π x * Ku (forgetLabels x.2.1) P' :=
          sum_fiberwise univ (fun x : LabelledPartition N => forgetLabels x.2.1) _
      _ = ∑ x, π x * ∑ y : LabelledPartition N with forgetLabels y.2.1 = P', K x y := by
          simp only [hlump]
      _ = ∑ y : LabelledPartition N with forgetLabels y.2.1 = P', ∑ x, π x * K x y := by
          simp only [mul_sum]
          exact sum_comm
      _ = ∑ y : LabelledPartition N with forgetLabels y.2.1 = P', π y :=
          sum_congr rfl fun y _ => congrFun h2 y

/-- The law that Eq. (74) on the labelled partitions gives to the unlabelled partitions. -/
private theorem sum_labelledLaw (J : LevelJoint N) :
    (fun P => ∑ x : LabelledPartition N with forgetLabels x.2.1 = P, labelledLaw J x) =
      labelledLawImage J := by
  funext P
  rw [labelledLawImage]
  simp only [labelledLaw, ← sum_div]

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), the printed claim fails on the labelled partitions.
The paper's chain moves labels, and does not say which label the new group takes or how the labels
change when a group empties. For two nodes joined by one edge, at depth two, with any prior of the
degrees, any deterministic rule for the labels (the library's rule `LabelRule.library`, whose
moves are those of `sec6_ergodic` by `LabelRule.library_move_iff`, among them) and any proposal
that does not depend on the labels and gives every group and the new one a positive probability,
Eq. (74) on the labelled partitions (`labelledLaw`, `hierarchyPosterior_eq_labelledLaw`) is a
stationary law neither of the move of either node nor of the chain that moves a node chosen at
random: the chain as printed does not sample Eq. (74) on the labelled partitions either. The
labelled chains lump onto the unlabelled ones (`printedLabelledKernel_lump`,
`printedLabelledChain_lump`), so a stationary law of a labelled chain gives one of the unlabelled
chain, and Eq. (74) gives `depthTwoPosterior`, which is not one (`sec6_ergodic_printed_false`).
The chain of `sec6_ergodic`, with the same moves at depth two, samples Eq. (74): its acceptance
uses the probabilities of the labelled moves instead of those of Eqs. (79)-(80). -/
theorem sec6_ergodic_printed_false_labelled (kind : DegreePriorKind) (R : LabelRule 2)
    {q : MoveProposal 2} (hq : q.Equivariant)
    (hqpos : ∀ (B : ℕ) (b : Fin 2 → Fin B) i s, Function.Surjective b → 0 < q B b i s) :
    (∀ i, ¬ MarkovChain.IsStationary (printedLabelledKernel (depthTwoJoint kind 1 A₂) q R i)
        (labelledLaw (depthTwoJoint kind 1 A₂))) ∧
      ¬ MarkovChain.IsStationary (printedLabelledChain (depthTwoJoint kind 1 A₂) q R)
        (labelledLaw (depthTwoJoint kind 1 A₂)) := by
  have hJinv := depthTwoJoint_relabelInvariant kind 1 A₂
  obtain ⟨-, -, hker, hchain⟩ := sec6_ergodic_printed_false kind hqpos
  have himage :=
    (sum_labelledLaw (depthTwoJoint kind 1 A₂)).trans (depthTwoPosterior_eq kind 1 A₂).symm
  exact ⟨fun i h => hker i (himage ▸ isStationary_lump (printedLabelledKernel_lump hJinv hq R i) h),
    fun h => hchain (himage ▸ isStationary_lump (printedLabelledChain_lump hJinv hq R) h)⟩

/-! ### Sweeps -/

/-- The identity matrix lumps onto the identity matrix. -/
private theorem lump_one (x : LabelledPartition N) (P' : UnlabelledPartition N) :
    ∑ y : LabelledPartition N with forgetLabels y.2.1 = P',
        (1 : Matrix (LabelledPartition N) (LabelledPartition N) ℝ) x y =
      (1 : Matrix (UnlabelledPartition N) (UnlabelledPartition N) ℝ) (forgetLabels x.2.1) P' := by
  simp only [Matrix.one_apply, sum_ite_eq, mem_filter, mem_univ, true_and]

/-- A product of chains that lump lumps onto the product. -/
private theorem lump_mul {K₁ K₂ : Matrix (LabelledPartition N) (LabelledPartition N) ℝ}
    {U₁ U₂ : Matrix (UnlabelledPartition N) (UnlabelledPartition N) ℝ}
    (h₁ : ∀ x P', ∑ y : LabelledPartition N with forgetLabels y.2.1 = P', K₁ x y =
      U₁ (forgetLabels x.2.1) P')
    (h₂ : ∀ x P', ∑ y : LabelledPartition N with forgetLabels y.2.1 = P', K₂ x y =
      U₂ (forgetLabels x.2.1) P')
    (x : LabelledPartition N) (P' : UnlabelledPartition N) :
    ∑ y : LabelledPartition N with forgetLabels y.2.1 = P', (K₁ * K₂) x y =
      (U₁ * U₂) (forgetLabels x.2.1) P' := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp only [← mul_sum, h₂]
  rw [← sum_fiberwise univ (fun z : LabelledPartition N => forgetLabels z.2.1)]
  refine sum_congr rfl fun P'' _ => ?_
  rw [sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2], ← sum_mul, h₁]

/-- The composition of the moves of the nodes of a list lumps onto the composition of their
unlabelled moves. -/
private theorem lump_list_prod {K : Fin N → Matrix (LabelledPartition N) (LabelledPartition N) ℝ}
    {U : Fin N → Matrix (UnlabelledPartition N) (UnlabelledPartition N) ℝ}
    (h : ∀ i x P', ∑ y : LabelledPartition N with forgetLabels y.2.1 = P', K i x y =
      U i (forgetLabels x.2.1) P') (l : List (Fin N)) (x : LabelledPartition N)
    (P' : UnlabelledPartition N) :
    ∑ y : LabelledPartition N with forgetLabels y.2.1 = P', (l.map K).prod x y =
      (l.map U).prod (forgetLabels x.2.1) P' := by
  induction l generalizing x P' with
  | nil => exact lump_one x P'
  | cons i l ih => exact lump_mul (h i) (fun x P' => ih x P') x P'

/-- The proposal to stay in the own group gives the diagonal of the proposal matrix a positive
entry. -/
private theorem moveProposalMatrix_self_pos {q : MoveProposal N}
    (hqpos : ∀ (B : ℕ) (b : Fin N → Fin B) i s, Function.Surjective b → 0 < q B b i s)
    (i : Fin N) (P : UnlabelledPartition N) : 0 < moveProposalMatrix q i P P := by
  have hstay : forgetLabels (moveLabel P.labelling i (P.labelling i).castSucc) = P := by
    rw [forgetLabels_moveLabel_self, P.forgetLabels_labelling]
  simp only [moveProposalMatrix, Matrix.of_apply]
  refine (hqpos _ P.labelling i (P.labelling i).castSucc P.labelling_surjective).trans_le ?_
  calc q _ P.labelling i (P.labelling i).castSucc
      = if forgetLabels (moveLabel P.labelling i (P.labelling i).castSucc) = P
        then q _ P.labelling i (P.labelling i).castSucc else 0 := (ite_eq_left hstay).symm
    _ ≤ _ := single_le_sum (f := fun s => if forgetLabels (moveLabel P.labelling i s) = P
        then q _ P.labelling i s else 0)
        (fun s _ => by
          split_ifs
          exacts [(hqpos _ _ _ _ P.labelling_surjective).le, le_rfl]) (mem_univ _)

private theorem cases_two (P : UnlabelledPartition 2) : P = onePart ∨ P = twoParts := by
  have hP := mem_univ P
  rw [univ_two, mem_insert, mem_singleton] at hP
  exact hP

/-- A product of matrices with positive entries has positive entries. -/
private theorem list_prod_pos {S ι : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {K : ι → Matrix S S ℝ} (hK : ∀ i x y, 0 < K i x y) :
    ∀ l : List ι, l ≠ [] → ∀ x y, 0 < (l.map K).prod x y
  | [], hl, _, _ => absurd rfl hl
  | [i], _, x, y => by simpa using hK i x y
  | i :: j :: l, _, x, y => by
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact sum_pos (fun z _ => mul_pos (hK i x z) (list_prod_pos hK (j :: l) (by simp) z y))
      univ_nonempty

/-- A law that each matrix keeps is kept by their products. -/
private theorem vecMul_list_prod {S ι : Type*} [Fintype S] [DecidableEq S]
    {K : ι → Matrix S S ℝ} {π : S → ℝ} (h : ∀ i, Matrix.vecMul π (K i) = π) :
    ∀ l : List ι, Matrix.vecMul π (l.map K).prod = π
  | [] => by simp
  | i :: l => by rw [List.map_cons, List.prod_cons, ← Matrix.vecMul_vecMul, h, vecMul_list_prod h l]

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), the printed claim fails for sweeps. The paper attempts
"one move for each node in the network, such a 'sweep'". For two nodes joined by one edge, at
depth two, with any prior of the degrees and any proposal that is a probability distribution
giving every group and the new one a positive probability, no composition of the moves of the
nodes, in any order and with any repetitions (the moves of the nodes of a nonempty list, applied
in its order), has Eq. (74) as a stationary law: on the unlabelled partitions, and on the labelled
ones for every rule for the labels when the proposal does not depend on the labels.

Proof: on the two unlabelled partitions, each node's move has all its entries positive and keeps
the law proportional to the joint of one labelling (`sec6_ergodic_printedChain`), so a
composition has positive entries, and that law, which differs from Eq. (74), is its only
stationary law; the labelled compositions lump onto the unlabelled ones. -/
theorem sec6_ergodic_printed_false_sweep (kind : DegreePriorKind) {q : MoveProposal 2}
    (hqpos : ∀ (B : ℕ) (b : Fin 2 → Fin B) i s, Function.Surjective b → 0 < q B b i s)
    (hq1 : ∀ (B : ℕ) (b : Fin 2 → Fin B) i, Function.Surjective b → ∑ s, q B b i s = 1)
    (l : List (Fin 2)) (hl : l ≠ []) :
    ¬ MarkovChain.IsStationary (l.map (printedKernel (depthTwoJoint kind 1 A₂) q)).prod
        (depthTwoPosterior kind 1 A₂) ∧
      (q.Equivariant → ∀ R : LabelRule 2,
        ¬ MarkovChain.IsStationary
          (l.map (printedLabelledKernel (depthTwoJoint kind 1 A₂) q R)).prod
          (labelledLaw (depthTwoJoint kind 1 A₂))) := by
  set J := depthTwoJoint kind 1 A₂ with hJ_def
  have hJinv := depthTwoJoint_relabelInvariant kind 1 A₂
  have hJ : ∀ (B : ℕ) (b : Fin 2 → Fin B), Function.Surjective b → 0 < J B b :=
    depthTwoJoint_pos kind isAdj_A₂ (by decide) (by norm_num)
  have hπ : ∀ P : UnlabelledPartition 2, 0 < P.joint J := fun P => hJ _ _ P.labelling_surjective
  have hq0 : ∀ (B : ℕ) (b : Fin 2 → Fin B) i s, Function.Surjective b → 0 ≤ q B b i s :=
    fun B b i s hb => (hqpos B b i s hb).le
  obtain ⟨hK, -⟩ := sec6_ergodic_printedChain (by norm_num) hJ hq0 hq1
  have hQ := moveProposalMatrix_mem_rowStochastic hq0 hq1
  -- each node's move has all its entries positive
  have hpos : ∀ i (P P' : UnlabelledPartition 2), 0 < printedKernel J q i P P' := by
    have h21 : ∀ i, 0 < printedKernel J q i twoParts onePart := fun i =>
      mhMatrix_twoParts_onePart hπ hqpos i
    have h12 : ∀ i, 0 < printedKernel J q i onePart twoParts := fun i => by
      have h : onePart.joint J * printedKernel J q i onePart twoParts =
          twoParts.joint J * printedKernel J q i twoParts onePart :=
        mhMatrix_isReversible hπ (hQ i).1 onePart twoParts
      have h' : 0 < onePart.joint J * printedKernel J q i onePart twoParts := by
        rw [h]
        exact mul_pos (hπ _) (h21 i)
      exact pos_of_mul_pos_right h' (hπ _).le
    have hdiag : ∀ i P, 0 < printedKernel J q i P P := fun i P =>
      (moveProposalMatrix_self_pos hqpos i P).trans_le (le_mhMatrix_self (hQ i) P)
    intro i P P'
    rcases cases_two P with rfl | rfl <;> rcases cases_two P' with rfl | rfl
    · exact hdiag i _
    · exact h12 i
    · exact h21 i
    · exact hdiag i _
  -- the composition: row-stochastic, positive, and keeping the law of one labelling
  set M := (l.map (printedKernel J q)).prod with hM_def
  have hMs : M ∈ Matrix.rowStochastic ℝ (UnlabelledPartition 2) :=
    Submonoid.list_prod_mem _ fun K hK' => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hK'
      exact (hK i).1
  have hMpos : ∀ P P', 0 < M P P' := list_prod_pos hpos l hl
  have hstatK : ∀ i, Matrix.vecMul (oneLabellingLaw J) (printedKernel J q i) =
      oneLabellingLaw J := fun i => (isStationary_of_isReversible (hK i).1 hπ
        (mhMatrix_isReversible hπ (hQ i).1)).1.2.2
  have hstatM : Matrix.vecMul (oneLabellingLaw J) M = oneLabellingLaw J :=
    vecMul_list_prod hstatK l
  -- the balance at the partition into two groups
  have hZ : 0 < onePart.joint J + twoParts.joint J := add_pos (hπ _) (hπ _)
  have hrow : ∑ P, M twoParts P = 1 := Matrix.sum_row_of_mem_rowStochastic hMs twoParts
  have hrev : onePart.joint J * M onePart twoParts = twoParts.joint J * M twoParts onePart := by
    have h : ∑ P, oneLabellingLaw J P * M P twoParts = oneLabellingLaw J twoParts :=
      congrFun hstatM twoParts
    have hrow' := hrow
    rw [sum_two] at h hrow'
    simp only [oneLabellingLaw, sum_two] at h
    field_simp at h
    have h2 := congrArg (fun t => twoParts.joint J * t) hrow'
    simp only [mul_add, mul_one] at h2
    linarith
  have hZ' :
      (0 : ℝ) < (#onePart.parts)! * onePart.joint J + (#twoParts.parts)! * twoParts.joint J :=
    add_pos (mul_pos (by positivity) (hπ _)) (mul_pos (by positivity) (hπ _))
  have hpost : ∀ P, depthTwoPosterior kind 1 A₂ P = (#P.parts)! * P.joint J /
      ((#onePart.parts)! * onePart.joint J + (#twoParts.parts)! * twoParts.joint J) := fun P => by
    rw [depthTwoPosterior_eq, labelledLawImage_eq hJinv, sum_two]
  have hunl : ¬ MarkovChain.IsStationary M (depthTwoPosterior kind 1 A₂) :=
    not_isStationary_two hrow (hπ twoParts) hrev (hMpos _ _) hZ'
      (by rw [hpost, card_onePart]; simp) (by rw [hpost, card_twoParts]; norm_num)
  refine ⟨hunl, fun hq R h => hunl ?_⟩
  have himage := (sum_labelledLaw J).trans (depthTwoPosterior_eq kind 1 A₂).symm
  exact himage ▸ isStationary_lump (lump_list_prod
    (fun i => printedLabelledKernel_lump hJinv hq R i) l) h

/-! ## The corrected chain -/

/-- **The corrected chain**, the move of node `i`: the proposal matrix of the chain as printed,
with the joint of a partition into `B` groups multiplied by `B!` in the acceptance of Eq. (77),
that is the ratio of Eq. (78) multiplied by `B'!/B!`, where `B'` is the number of groups after the
move: `B + 1` for a move into the new group that creates a group, `1/B` for a move that empties a
group, `1` otherwise. -/
noncomputable def correctedKernel (J : LevelJoint N) (q : MoveProposal N) (i : Fin N) :
    Matrix (UnlabelledPartition N) (UnlabelledPartition N) ℝ :=
  mhMatrix (fun P => ((#P.parts)! : ℝ) * P.joint J) (moveProposalMatrix q i)

/-- The corrected chain, a node chosen uniformly at random at each step (this formalization's
choice; the paper attempts one move for each node in turn, in sweeps). -/
noncomputable def correctedChain (J : LevelJoint N) (q : MoveProposal N) :
    Matrix (UnlabelledPartition N) (UnlabelledPartition N) ℝ :=
  (N : ℝ)⁻¹ • ∑ i, correctedKernel J q i

/-- The corrected chain is the chain as printed with the joint of a partition into `B` groups
multiplied by `B!`, the number of its labellings. -/
theorem correctedKernel_eq_printedKernel (J : LevelJoint N) (q : MoveProposal N) (i : Fin N) :
    correctedKernel J q i = printedKernel (fun B b => (B ! : ℝ) * J B b) q i ∧
      correctedChain J q = printedChain (fun B b => (B ! : ℝ) * J B b) q :=
  ⟨rfl, rfl⟩

/-- The law proportional to the joint multiplied by `B!` at one labelling is the law that Eq. (74)
gives to the unlabelled partitions. -/
private theorem oneLabellingLaw_factorial {J : LevelJoint N} (hJ : J.RelabelInvariant) :
    oneLabellingLaw (fun B b => (B ! : ℝ) * J B b) = labelledLawImage J := by
  funext P
  rw [labelledLawImage_eq hJ]
  rfl

/-- The move of node `i` in the corrected chain: a target `s` that changes the partition `P` into
`P'` leads to `P'` with the probability of proposing `s` times the acceptance of Eq. (77)
multiplied by `B'!/B!`, where `B` and `B'` are the numbers of groups of `P` and `P'`:
`min{1, (B'!/B!) e^{Δ ln P} P(b_i = s → r) / P(b_i = r → s)}`. -/
theorem correctedKernel_apply_of_ne (J : LevelJoint N) (q : MoveProposal N) (i : Fin N)
    {P P' : UnlabelledPartition N} {s : Fin (#P.parts + 1)}
    (hs : forgetLabels (moveLabel P.labelling i s) = P') (hne : P' ≠ P) :
    ∃ s' : Fin (#P'.parts + 1), forgetLabels (moveLabel P'.labelling i s') = P ∧
      correctedKernel J q i P P' = q #P.parts P.labelling i s *
        min 1 (((#P'.parts)! : ℝ) / (#P.parts)! * (P'.joint J * q #P'.parts P'.labelling i s' /
          (P.joint J * q #P.parts P.labelling i s))) := by
  obtain ⟨h1, s', hs', h2⟩ := moveProposalMatrix_apply_of_ne q i hs hne
  refine ⟨s', hs', ?_⟩
  rw [correctedKernel, mhMatrix_apply_ne (Ne.symm hne)]
  unfold mhStep
  rw [h1, h2, mul_assoc, mul_assoc, mul_div_mul_comm]

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), in corrected form. For a joint that does not depend
on the labels and is positive at the labelled partitions with no empty group, and a proposal that
is a probability distribution over the `B` groups and the new one, the move of each node of the
corrected chain, and the corrected chain, are row-stochastic and in detailed balance with the law
that the law proportional to the joint on the labelled partitions gives to the unlabelled ones
(`labelledLawImage`; Eq. (74) for the joint of the model, `depthTwoPosterior_eq`), which is a
stationary law of the chain. -/
theorem sec6_ergodic_correctedChain (hN : 0 < N) {J : LevelJoint N} (hJinv : J.RelabelInvariant)
    (hJ : ∀ (B : ℕ) (b : Fin N → Fin B), Function.Surjective b → 0 < J B b) {q : MoveProposal N}
    (hq0 : ∀ (B : ℕ) (b : Fin N → Fin B) i s, Function.Surjective b → 0 ≤ q B b i s)
    (hq1 : ∀ (B : ℕ) (b : Fin N → Fin B) i, Function.Surjective b → ∑ s, q B b i s = 1) :
    (∀ i, correctedKernel J q i ∈ Matrix.rowStochastic ℝ (UnlabelledPartition N) ∧
        MarkovChain.IsReversible (correctedKernel J q i) (labelledLawImage J)) ∧
      correctedChain J q ∈ Matrix.rowStochastic ℝ (UnlabelledPartition N) ∧
      MarkovChain.IsReversible (correctedChain J q) (labelledLawImage J) ∧
      MarkovChain.IsStationary (correctedChain J q) (labelledLawImage J) := by
  have h1 : ∀ i, correctedKernel J q i = printedKernel (fun B b => (B ! : ℝ) * J B b) q i :=
    fun i => (correctedKernel_eq_printedKernel J q i).1
  have h2 : correctedChain J q = printedChain (fun B b => (B ! : ℝ) * J B b) q :=
    (correctedKernel_eq_printedKernel J q ⟨0, hN⟩).2
  rw [h2, ← oneLabellingLaw_factorial hJinv]
  simp only [h1]
  exact sec6_ergodic_printedChain hN (fun B b hb => mul_pos (by positivity) (hJ B b hb)) hq0 hq1

/-- **Sec. VI** (`peixoto2017:sec6:ergodic`), in corrected form. For a multigraph `A` with `E`
edges on `N ≥ 1` nodes, at depth two, and a proposal that gives every group and the new one a
positive probability ("any choice with nonzero probability for all values of `s`", such as
Eqs. (79)-(80), `MoveProposal.uniform_pos_sum`, `MoveProposal.smart_pos_sum`), the corrected chain
samples Eq. (74) eventually: from every unlabelled partition `P`, the probability of being at `P'`
after `n` steps tends to the probability that Eq. (74) gives to `P'`.

At every depth, the chain on the labelled hierarchies whose acceptance uses the probabilities of
the labelled moves samples Eq. (74) (`sec6_ergodic`).

Proof: the corrected chain is the chain as printed with the joint multiplied by `B!`
(`correctedKernel_eq_printedKernel`), so it converges to the law proportional to that joint at
one labelling (`sec6_ergodic_printedChain_tendsto`), which is Eq. (74) on the unlabelled
partitions (`labelledLawImage_eq`, with `depthTwoJoint_relabelInvariant`, and
`depthTwoPosterior_eq`). -/
theorem sec6_ergodic_corrected (kind : DegreePriorKind) {E : ℕ} {A : Fin N → Fin N → ℕ}
    (hA : IsAdj A) (hE : numEdges A = E) (hN : 0 < N)
    {q : MoveProposal N}
    (hqpos : ∀ (B : ℕ) (b : Fin N → Fin B) i s, Function.Surjective b → 0 < q B b i s)
    (hq1 : ∀ (B : ℕ) (b : Fin N → Fin B) i, Function.Surjective b → ∑ s, q B b i s = 1)
    (P P' : UnlabelledPartition N) :
    Tendsto (fun n : ℕ ↦ (correctedChain (depthTwoJoint kind E A) q ^ n) P P') atTop
      (𝓝 (depthTwoPosterior kind E A P')) := by
  have hJ := depthTwoJoint_pos kind hA hE hN
  rw [depthTwoPosterior_eq, ← oneLabellingLaw_factorial (depthTwoJoint_relabelInvariant kind E A),
    (correctedKernel_eq_printedKernel (depthTwoJoint kind E A) q ⟨0, hN⟩).2]
  exact sec6_ergodic_printedChain_tendsto hN
    (fun B b hb => mul_pos (by positivity) (hJ B b hb)) hqpos hq1 P P'

end Peixoto2017
