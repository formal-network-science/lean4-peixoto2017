module

public import Peixoto2017.Defs
public import Peixoto2017.Sampling
public import Peixoto2017.Costed
import Peixoto2017.Model
import Peixoto2017.DegreePrior
import Peixoto2017.Hierarchy
import Peixoto2017.Equivalence

/-! # Peixoto 2017: the running times of the algorithms

The paper's claims on the cost of its computations:

* Sec. III C: the table of `q(m, n)` for `m ≤ M` and `n ≤ m`, filled by the recurrence of Eq. (30),
  takes `O(M²)` steps (`sec3c_table_correct`, `sec3c_table_steps`);
* Sec. III E: for the moves that keep the number `B` of groups, the change `Δ ln P` of the joint
  when one node `i` moves to another group is computed from `O(k_i)` terms, independently of `B`,
  for each of the three priors of the degrees (`sec3e_moveDelta_correct`, `sec3e_moveDelta_steps`;
  the entries of the edge counts that such a move changes are `sec3e_locality_edges`,
  `sec3e_locality_card` and `sec3e_locality_groups`). As printed, the claim covers every move,
  and it fails for a move into a new group: in the hierarchical model the new group joins a group
  `R` of level 2, and every factor of Eq. (42) at level 2 between `R` and another group with
  which it shares an edge changes, whatever `k_i` (`sec3e_sbmFactors`, `sec3e_locality_newGroup`),
  and there are moves of a node of degree `1` into a new group that change at least `B_1/2 - 1` of
  these factors (`sec3e_locality_newGroup_unbounded`);
* Sec. IV: a move changes `Θ(B)` of the factors of the marginal likelihood of option 1 (Eq. (51))
  when `k_i` is bounded, and `O(k_i)` of those of option 2 (Eq. (55)), whatever `B`
  (`sec4_cost_option1`, `sec4_cost_option2`, with the factors of `sec4_cost_option1_factors` and
  `sec4_cost_option2_factors`);
* Sec. VI: a sweep of the bottom level, one move attempt per node, takes `O(N + E)` steps, and
  `O(E)` when no node is isolated, independently of `B` (`sec6_sweep_correct`,
  `sec6_sweep_steps`, `sec6_sweep_steps_of_degree_pos`);
* Sec. VI: the proposal of Eq. (80) is drawn in `O(1)` steps from random inputs whose law does not
  depend on the state, with the half-edges of each group kept in arrays, and its law is Eq. (80)
  (`sec6_drawEq80_law`, `sec6_drawEq80_steps`); its forward and reverse probabilities are computed
  in `O(k_i)` steps, independently of `B` (`sec6_moveProposals_correct`,
  `sec6_moveProposals_steps`); and the sweep that includes their ratio in the acceptance, with
  given or drawn proposals, stays `O(N + E)`, and `O(E)` when no node is isolated
  (`sec6_sweepEq80_correct`, `sec6_sweepEq80_steps`, `sec6_sweepEq80_steps_of_degree_pos`,
  `sec6_sweepDrawStep_correct`, `sec6_sweepDraw_steps`, `sec6_sweepDraw_steps_of_degree_pos`).

## The cost model

An algorithm runs in the monad `Costed`, whose state counts steps; `Costed.step a` returns `a` and
counts one step. Each step evaluates an expression made of a bounded number of arithmetic
operations, comparisons, integer parts and logarithms on numbers (natural numbers and reals, each
operation of unit cost, as on a random-access machine whose words hold the numbers) and a bounded
number of reads and writes of arrays. An array is a function (`Fin B → ℕ`, `ℕ → ℝ`, …), read at
one index or written at one index (`Function.update`) per access.

Apart from the table of `q`, which `qTable` creates and fills, the arrays are created once,
before the algorithms run, and are part of their input: the
statistics of the partition (`e_rs`, `e_r`, `n_r` and the degree counts `η_d^r`), the half-edges
of each group with the position of each half-edge, the partition itself, and a scratch array of
counters indexed by the groups (`GroupStats`). A scan of an adjacency list fills the scratch array,
which is zero between uses, and each use clears the entries it wrote, one step per entry
(`clearScratch`): no algorithm creates an array of size `B` during a move. The adjacency list of a
node is an array of its neighbours with multiplicity (`A_ij` copies of `j ≠ i`, and `A_ii` copies
of `i`), read in order or at a given index, one step per entry read. The tables of `ln m!`,
`ln m!!` and `ln q(m, n)` (`LogTables`) are inputs computed once before the inference, the table of
`q` by `qTable`; they hold exact values, as the paper's table of `q` does for `m < 10^4`. The bounds
count steps: the cost of arithmetic on large numbers (the entries of the table of `q` grow like
`e^{c√m}`) is not counted, as in the paper's statements.

## The moves

The moves that the algorithms make keep the number `B` of groups and the partition of the level
above: node `i` moves from its group `r` to a group `s ≠ r`, `i` is not alone in `r`, and `r` and
`s` are in the same group of level 2 (Sec. VI forbids the other moves between groups, and
`KeepsNextLevel` holds). A proposal of the new group (the group `B` of Eqs. (79)-(80)) is rejected:
for a move into a new group the change of the joint is not local (`sec3e_locality_newGroup`). The
random inputs of a sweep, the proposed groups (or the draws that give them) and the thresholds of
acceptance, are inputs of the algorithms. -/

@[expose] public section

namespace Peixoto2017

open Finset
open scoped Nat

variable {N B : ℕ}

/-! ## The table of `q(m, n)`, Sec. III C -/

/-- The entry `q(m, n)` of the table, for `n ≤ m`, from the entries already computed: `q(0, 0) = 1`,
`q(m, 0) = 0` for `m ≥ 1`, and for `n ≥ 1` the recurrence of Eq. (30),
`q(m, n) = q(m, n - 1) + q(m - n, n)`, where `q(m - n, n)` is read at `q(m - n, min(n, m - n))`,
the table holding only the entries `n ≤ m` (`q(m', n) = q(m', m')` for `n ≥ m'`,
`equation30_boundary`). -/
def qEntry (T : ℕ → ℕ → ℕ) (m n : ℕ) : ℕ :=
  if n = 0 then (if m = 0 then 1 else 0) else T m (n - 1) + T (m - n) (min n (m - n))

/-- The table of `q(m, n)` for `m ≤ M` and `n ≤ m` (Peixoto 2017, Sec. III C), filled row by row,
`m = 0, 1, …, M`, and in each row for `n = 0, 1, …, m`: one step per entry, which reads two entries
already computed, adds them and writes the sum. The algorithm creates its table: an array with one
entry for each `n ≤ m ≤ M`, each written once, so that the bound counts its creation. The entries
outside the range are `0` and are never read. -/
def qTable (M : ℕ) : Costed (ℕ → ℕ → ℕ) :=
  (List.range (M + 1)).foldlM (fun T m =>
    (List.range (m + 1)).foldlM (fun T n =>
      Costed.step (Function.update T m (Function.update (T m) n (qEntry T m n)))) T)
    (fun _ _ => 0)

/-- **Sec. III C** (`peixoto2017:sec3c:table`). The table filled by the recurrence of Eq. (30)
holds `q(m, n)` for every `m ≤ M` and `n ≤ m`. -/
theorem sec3c_table_correct (M : ℕ) {m n : ℕ} (hm : m ≤ M) (hn : n ≤ m) :
    (qTable M).value m n = restrictedPartitionCount m n := by
  sorry

/-- **Sec. III C** (`peixoto2017:sec3c:table`). The table of `q(m, n)` for `m ≤ M` and `n ≤ m` is
filled in at most `(M + 1)²` steps, one per entry: `O(M²)`, at most `4M²` for `M ≥ 1`. -/
theorem sec3c_table_steps (M : ℕ) : (qTable M).steps ≤ (M + 1) ^ 2 := by
  sorry

/-! ## The arrays of the algorithms -/

/-- The arrays that the algorithms keep for a partition of the nodes `Fin N` into the groups
`Fin B`. -/
structure GroupStats (N B : ℕ) where
  /-- `e_rs`. -/
  edges : Fin B → Fin B → ℕ
  /-- `e_r = ∑_s e_rs`. -/
  total : Fin B → ℕ
  /-- `n_r`. -/
  size : Fin B → ℕ
  /-- `η_d^r`, the number of nodes of degree `d` in group `r`. -/
  degCount : Fin B → ℕ → ℕ
  /-- The half-edges of group `t`, at the positions `0, …, e_t - 1`: the pair `(x, m)` is the
  half-edge of node `x` of group `t` that leads to the `m`-th entry of the adjacency list of `x`. -/
  stubs : Fin B → ℕ → Fin N × ℕ
  /-- The position of the half-edge `(x, m)` among the half-edges of the group of `x`. -/
  pos : Fin N → ℕ → ℕ
  /-- The scratch array of counters indexed by the groups, zero between uses. -/
  scratch : Fin B → ℕ

/-- The arrays `st` hold the partition `b` of the multigraph `A` with the adjacency lists `adj`:
its statistics, the half-edges of each group with their positions (the half-edges at the positions
below `e_t` are those of the nodes of group `t`, each once), and a scratch array of zeros. -/
def GroupStats.Represents (adj : Fin N → List (Fin N)) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (st : GroupStats N B) : Prop :=
  st.edges = blockEdges A b ∧ st.total = edgeTotal (blockEdges A b) ∧ st.size = blockSize b ∧
    st.degCount = degreeCount (degree A) b ∧ st.scratch = (fun _ => 0) ∧
    (∀ t u, u < st.total t → b (st.stubs t u).1 = t ∧
      (st.stubs t u).2 < (adj (st.stubs t u).1).length ∧
      st.pos (st.stubs t u).1 (st.stubs t u).2 = u) ∧
    ∀ x m, m < (adj x).length → st.pos x m < st.total (b x) ∧ st.stubs (b x) (st.pos x m) = (x, m)

/-- Every partition onto the groups has arrays that hold it, for adjacency lists of `A`. -/
theorem GroupStats.exists_represents (adj : Fin N → List (Fin N)) (A : Fin N → Fin N → ℕ)
    (hadj : ∀ i j, (adj i).count j = A i j) (b : Fin N → Fin B) (hb : Function.Surjective b) :
    ∃ st : GroupStats N B, st.Represents adj A b := by
  sorry

/-- The tables that the algorithms read: `ln m!`, `ln m!!` and `ln q(m, n)`. -/
structure LogTables where
  /-- `ln m!`. -/
  logFact : ℕ → ℝ
  /-- `ln m!!`. -/
  logDoubleFact : ℕ → ℝ
  /-- `ln q(m, n)`. -/
  logQ : ℕ → ℕ → ℝ

/-- The tables hold the values they name. -/
def LogTables.Correct (t : LogTables) : Prop :=
  (∀ m, t.logFact m = Real.log (m ! : ℝ)) ∧ (∀ m, t.logDoubleFact m = Real.log (m ‼ : ℝ)) ∧
    ∀ m n, t.logQ m n = Real.log (restrictedPartitionCount m n : ℝ)

/-! ## The change of the joint under a move, Sec. III E -/

/-- What one pass over the adjacency list of the moved node `i` collects. -/
structure Scan (B : ℕ) where
  /-- The scratch array, holding the number `c_t` of edges from `i` to the other nodes of each
  group `t`. -/
  toGroup : Fin B → ℕ
  /-- The number `A_ii` of entries of `i` itself (twice the number of its self-loops). -/
  loops : ℕ
  /-- The groups that hold a neighbour of `i` other than `i`, each once: the entries of `toGroup`
  that the scan wrote. -/
  groups : List (Fin B)
  /-- The degree `k_i`, the length of the list. -/
  deg : ℕ

/-- One pass over the adjacency list `adj` of node `i` in the partition `b`, one step per entry,
counting in the scratch array `scratch` (zero before the pass): a group enters the list of groups
when its count goes from `0` to `1`. -/
def scanNeighbours (scratch : Fin B → ℕ) (b : Fin N → Fin B) (i : Fin N) (adj : List (Fin N)) :
    Costed (Scan B) :=
  adj.foldlM (fun sc j => Costed.step <|
    if j = i then { sc with loops := sc.loops + 1, deg := sc.deg + 1 }
    else
      { sc with
        toGroup := Function.update sc.toGroup (b j) (sc.toGroup (b j) + 1)
        groups := if sc.toGroup (b j) = 0 then b j :: sc.groups else sc.groups
        deg := sc.deg + 1 })
    ⟨scratch, 0, [], 0⟩

/-- The scratch array after a scan, cleared: the entries that the scan wrote, those of its groups,
are set back to `0`, one step each. -/
def clearScratch (sc : Scan B) : Costed (Fin B → ℕ) :=
  sc.groups.foldlM (fun z u => Costed.step (Function.update z u 0)) sc.toGroup

/-- The change of the terms `∑_{t<u} ln e_tu! + ∑_t ln e_tt!!` of `ln P` (Eq. (3)) when node `i`
moves from group `r` to group `s ≠ r`, from the statistics and the scan of `i`: one step for each of
the entries `(r, r)`, `(s, s)`, `(r, s)` of `e`, and one for the entries `(r, u)` and `(s, u)` of
each other group `u` that holds a neighbour of `i`. The new entries are
`e'_rr = e_rr - 2c_r - A_ii`, `e'_ss = e_ss + 2c_s + A_ii`, `e'_rs = e_rs - c_s + c_r`,
`e'_ru = e_ru - c_u` and `e'_su = e_su + c_u`. -/
noncomputable def pairDelta (tab : LogTables) (st : GroupStats N B) (r s : Fin B) (sc : Scan B) :
    Costed ℝ := do
  let c := sc.toGroup
  let d₁ ← Costed.step (tab.logDoubleFact (st.edges r r - 2 * c r - sc.loops) -
    tab.logDoubleFact (st.edges r r))
  let d₂ ← Costed.step (tab.logDoubleFact (st.edges s s + 2 * c s + sc.loops) -
    tab.logDoubleFact (st.edges s s))
  let d₃ ← Costed.step (tab.logFact (st.edges r s - c s + c r) - tab.logFact (st.edges r s))
  sc.groups.foldlM (fun acc u => Costed.step <|
    if u = r ∨ u = s then acc
    else acc + (tab.logFact (st.edges r u - c u) - tab.logFact (st.edges r u)) +
      (tab.logFact (st.edges s u + c u) - tab.logFact (st.edges s u))) (d₁ + d₂ + d₃)

/-- The term of a group with `e` half-edges and `n ≥ 1` nodes in `ln P(k | e, b)`, apart from the
degree counts: `ln e! - e ln n` for the NDC-SBM (Eq. (24); the factors `1/k_i!`, whose product over
all nodes does not depend on the partition, left out), `-ln ((n e))` for the uniform prior
(Eq. (26)), and `-ln n! - ln q(e, n)` for the prior of Eqs. (27)-(29), whose factors `η_d!` are
counted apart. -/
noncomputable def degreeTerm (kind : DegreePriorKind) (tab : LogTables) (e n : ℕ) : ℝ :=
  match kind with
  | .ndc => tab.logFact e - e * (tab.logFact n - tab.logFact (n - 1))
  | .uniform => -(tab.logFact (n + e - 1) - tab.logFact e - tab.logFact (n - 1))
  | .distributed => -tab.logFact n - tab.logQ e n

/-- The change of the terms of groups `r` and `s ≠ r` in `ln P` when a node of degree `k` moves
from `r` to `s`, in three steps: the terms `-ln e_t!` of Eq. (3) and `ln n_t!` of Eq. (23); the
terms `degreeTerm` of the prior of the degrees; and, for the prior of Eqs. (27)-(29), the terms
`ln η_k^t!`. -/
noncomputable def groupDelta (kind : DegreePriorKind) (tab : LogTables) (st : GroupStats N B)
    (r s : Fin B) (k : ℕ) : Costed ℝ := do
  let d₁ ← Costed.step (-(tab.logFact (st.total r - k) - tab.logFact (st.total r)) -
    (tab.logFact (st.total s + k) - tab.logFact (st.total s)) +
    (tab.logFact (st.size r - 1) - tab.logFact (st.size r)) +
    (tab.logFact (st.size s + 1) - tab.logFact (st.size s)))
  let d₂ ← Costed.step (degreeTerm kind tab (st.total r - k) (st.size r - 1) -
    degreeTerm kind tab (st.total r) (st.size r) +
    (degreeTerm kind tab (st.total s + k) (st.size s + 1) -
      degreeTerm kind tab (st.total s) (st.size s)))
  let d₃ ← Costed.step (match kind with
    | .distributed => tab.logFact (st.degCount r k - 1) - tab.logFact (st.degCount r k) +
        (tab.logFact (st.degCount s k + 1) - tab.logFact (st.degCount s k))
    | _ => 0)
  pure (d₁ + d₂ + d₃)

/-- The change `Δ ln P` of the log-joint when node `i` moves from its group to group `s`, from the
arrays `st` of the partition `b`, the adjacency lists `adj` and the tables: `0` when `s` is the
group of `i`; otherwise one pass over the adjacency list of `i` (`pairDelta` and `groupDelta`),
and the clearing of the scratch array. -/
noncomputable def moveDelta (kind : DegreePriorKind) (tab : LogTables) (st : GroupStats N B)
    (adj : Fin N → List (Fin N)) (b : Fin N → Fin B) (i : Fin N) (s : Fin B) : Costed ℝ := do
  let r ← Costed.step (b i)
  if r = s then pure 0
  else
    let sc ← scanNeighbours st.scratch b i (adj i)
    let dp ← pairDelta tab st r s sc
    let dg ← groupDelta kind tab st r s sc.deg
    let _ ← clearScratch sc
    Costed.step (dp + dg)

/-- **Sec. III E** (`peixoto2017:sec3e:locality`). The change computed from the arrays is the
change of the log-joint of the hierarchical model (Eq. (44)), for each of the three priors of the
degrees: for a move of node `i`, not alone in its group, that keeps the edge counts of the level
above (`KeepsNextLevel`), from a state of positive probability, with arrays that hold the
partition, adjacency lists of the network and correct tables. By Eq. (76)
(`sec6_bottomConditional`) it is also the change `Δ ln P_l` of the conditional distribution of the
bottom level that the Markov chain of Sec. VI uses (Eq. (78)). -/
theorem sec3e_moveDelta_correct (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (h : Hierarchy B) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B) (hst : st.Represents adj A b)
    (tab : LogTables) (htab : tab.Correct) (i : Fin N) (s : Fin B)
    (hi : 2 ≤ blockSize b (b i)) (hkeep : KeepsNextLevel A b (Function.update b i s) h)
    (hpos : 0 < nestedJoint kind E A b h) :
    (moveDelta kind tab st adj b i s).value =
      Real.log (nestedJoint kind E A (Function.update b i s) h) -
        Real.log (nestedJoint kind E A b h) := by
  sorry

/-- **Sec. III E** (`peixoto2017:sec3e:locality`). The change of the log-joint under a move of
node `i` is computed in at most `8 (k_i + 1)` steps, `k_i` being the length of its adjacency list:
`O(k_i)`, whatever the number `B` of groups, for each of the three priors of the degrees (for the
NDC-SBM and the uniform prior, "this does not change the efficiency of the likelihood computation",
Sec. III E). With `sec3e_moveDelta_correct`, this is the claim for the moves that keep `B`. -/
theorem sec3e_moveDelta_steps (kind : DegreePriorKind) (tab : LogTables) (st : GroupStats N B)
    (adj : Fin N → List (Fin N)) (b : Fin N → Fin B) (i : Fin N) (s : Fin B) :
    (moveDelta kind tab st adj b i s).steps ≤ 8 * ((adj i).length + 1) := by
  sorry

/-- The factor of the pair of groups `R ≤ S` of level 2 in Eq. (42), for the matrix `G` of edge
counts between the `n` groups of level 1 and their partition `c` into the groups of level 2:
`((n_R n_S  ê_RS))⁻¹` for `R < S` and `((n_R(n_R + 1)/2  ê_RR/2))⁻¹` for `R = S`, with `n_R` the
number of groups of level 1 in `R` and `ê = ê(G, c)`. -/
noncomputable def sbmFactor {n m : ℕ} (G : Fin n → Fin n → ℕ) (c : Fin n → Fin m) (R S : Fin m) :
    ℝ :=
  if R = S then
    ((Nat.multichoose (blockSize c R * (blockSize c R + 1) / 2) (blockEdges G c R R / 2) : ℕ) : ℝ)⁻¹
  else ((Nat.multichoose (blockSize c R * blockSize c S) (blockEdges G c R S) : ℕ) : ℝ)⁻¹

/-- **Sec. III E** (`peixoto2017:sec3e:locality`). The factor of Eq. (42) at an upper level is the
product of the factors of the pairs of its groups `R ≤ S` (`sbmFactor`). -/
theorem sec3e_sbmFactors {n m : ℕ} (G : Fin n → Fin n → ℕ) (hG : IsAdj G) (c : Fin n → Fin m) :
    multigraphSBM G c = ∏ R, ∏ S ∈ Ici R, sbmFactor G c R S := by
  sorry

open scoped Classical in
/-- **Sec. III E** (`peixoto2017:sec3e:locality`). The paper's claim, as printed, covers every move
of a node, and it fails for a move into a new group. Moving node `i` from its group into a new
group of level 1 (the label `B` of `Fin (B + 1)`), placed in the group `R` of level 2 that holds
its old group (`c'` extends `c` by `R`), changes at least as many factors of Eq. (42) at level 2
(`sbmFactor`, whose product is the factor of the level, `sec3e_sbmFactors`) as there are other
groups `S` of level 2 with `e_RS ≠ 0`, whatever the degree `k_i`: the edge counts of level 2 do not
change, the size `n_R` grows by one, and each factor `((n_R n_S  e_RS))⁻¹` with `e_RS ≠ 0` changes.
When the multigraph of level 2 is dense, as Sec. III D expects of the upper levels, these are all
the `B_2 - 1` other groups of level 2. The partitions are onto and `i` is not alone in its group,
so that the new group is a new nonempty group (`b'` and `c'` are onto). The claim holds for the
moves that keep the number of groups (`sec3e_moveDelta_correct`, `sec3e_moveDelta_steps`). -/
theorem sec3e_locality_newGroup (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) {m : ℕ} (c : Fin B → Fin m) (hc : Function.Surjective c)
    (i : Fin N) (hi : 2 ≤ blockSize b (b i)) :
    let b' : Fin N → Fin (B + 1) := Function.update (fun x => Fin.castSucc (b x)) i (Fin.last B)
    let c' : Fin (B + 1) → Fin m := Fin.lastCases (c (b i)) c
    #{S | S ≠ c (b i) ∧ blockEdges (blockEdges A b) c (c (b i)) S ≠ 0} ≤
      #{x : Fin m × Fin m | x.1 ≤ x.2 ∧
        sbmFactor (blockEdges A b') c' x.1 x.2 ≠ sbmFactor (blockEdges A b) c x.1 x.2} := by
  sorry

open scoped Classical in
/-- **Sec. III E** (`peixoto2017:sec3e:locality`). The printed `O(k_i)` bound fails for the moves
into a new group: for every `M ≥ 1` there are a multigraph, a partition of its nodes onto `2M`
groups, a partition of these onto `M` groups of level 2, and a node `i` of degree `1`, not alone in
its group, whose move into a new group changes at least `M - 1 = B_1/2 - 1` of the factors of
Eq. (42) at level 2. An instance: the group `g` of level 1 is in the group `g / 2` of level 2; the
group `0` holds `i` and a hub `h`, each other group one node joined to `h`, and `i` is joined to `h`
only. -/
theorem sec3e_locality_newGroup_unbounded (M : ℕ) (hM : 1 ≤ M) :
    ∃ (N : ℕ) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin (2 * M)) (c : Fin (2 * M) → Fin M)
      (i : Fin N), IsAdj A ∧ Function.Surjective b ∧ Function.Surjective c ∧
      2 ≤ blockSize b (b i) ∧ degree A i = 1 ∧
      M - 1 ≤ #{x : Fin M × Fin M | x.1 ≤ x.2 ∧
        sbmFactor (blockEdges A (Function.update (fun x => Fin.castSucc (b x)) i
            (Fin.last (2 * M)))) (Fin.lastCases (c (b i)) c) x.1 x.2 ≠
          sbmFactor (blockEdges A b) c x.1 x.2} := by
  sorry

/-! ## The factors that a move changes, Sec. IV -/

/-- The factor of the pair of groups `r ≤ s` in the marginal likelihood of option 1 (Eq. (51)):
`e_rs! / (p n_r n_s + 1)^{e_rs + 1}` for `r < s` and `(e_rr/2)! / (p n_r²/2 + 1)^{e_rr/2 + 1}` for
`r = s`, with `p = 2E/N²`. -/
noncomputable def option1PairFactor (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r s : Fin B) :
    ℝ :=
  let p : ℝ := 2 * numEdges A / (N : ℝ) ^ 2
  let e := blockEdges A b
  let n := blockSize b
  if r = s then ((e r r / 2)! : ℝ) / (p * (n r : ℝ) ^ 2 / 2 + 1) ^ (e r r / 2 + 1)
  else ((e r s)! : ℝ) / (p * n r * n s + 1) ^ (e r s + 1)

/-- The factor of group `r` in the marginal likelihood of option 1 (Eq. (51)):
`n_r^{e_r} (n_r - 1)! / (e_r + n_r - 1)!`. -/
noncomputable def option1GroupFactor (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) :
    ℝ :=
  let e := blockEdges A b
  let n := blockSize b
  (n r : ℝ) ^ edgeTotal e r * ((n r - 1)! : ℝ) / ((edgeTotal e r + n r - 1)! : ℝ)

/-- The factor of the pair of groups `r ≤ s` in the marginal likelihood of option 2 (Eq. (55)):
`e_rs!` for `r < s` and `e_rr!!` for `r = s`. -/
noncomputable def option2PairFactor (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r s : Fin B) :
    ℝ :=
  let e := blockEdges A b
  if r = s then ((e r r)‼ : ℝ) else ((e r s)! : ℝ)

/-- The factor of group `r` in the marginal likelihood of option 2 (Eq. (55)):
`(n_r - 1)! / (e_r + n_r - 1)!`. -/
noncomputable def option2GroupFactor (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) :
    ℝ :=
  let e := blockEdges A b
  let n := blockSize b
  ((n r - 1)! : ℝ) / ((edgeTotal e r + n r - 1)! : ℝ)

open scoped Classical in
/-- The number of factors, of a family indexed by the pairs of groups `r ≤ s` and of a family
indexed by the groups, that differ between the partitions `b` and `b'`. -/
noncomputable def changedFactors (pair : (Fin N → Fin B) → Fin B → Fin B → ℝ)
    (group : (Fin N → Fin B) → Fin B → ℝ) (b b' : Fin N → Fin B) : ℕ :=
  #{x : Fin B × Fin B | x.1 ≤ x.2 ∧ pair b' x.1 x.2 ≠ pair b x.1 x.2} +
    #{r | group b' r ≠ group b r}

/-- **Sec. IV** (`peixoto2017:sec4:cost`). The marginal likelihood of option 1 (Eq. (51)) is
`p^E ξ(A)` times the product of the factors of the pairs of groups `r ≤ s` and of the groups. -/
theorem sec4_cost_option1_factors (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) :
    marginalOption1 A b = (2 * numEdges A / (N : ℝ) ^ 2) ^ numEdges A *
      (∏ r, ∏ s ∈ Ici r, option1PairFactor A b r s) * (∏ r, option1GroupFactor A b r) *
        xi A := by
  sorry

/-- **Sec. IV** (`peixoto2017:sec4:cost`). The marginal likelihood of option 2 (Eq. (55)) is
`λ̄^E / (λ̄ + 1)^{E + B(B+1)/2} ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)` times the product of the
factors of the pairs of groups `r ≤ s` and of the groups. -/
theorem sec4_cost_option2_factors (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) :
    let lb : ℝ := 2 * numEdges A / ((B : ℝ) * (B + 1))
    marginalOption2 A b = lb ^ numEdges A / (lb + 1) ^ (numEdges A + B * (B + 1) / 2) *
      (∏ r, ∏ s ∈ Ici r, option2PairFactor A b r s) * (∏ r, option2GroupFactor A b r) *
        ((∏ i, ((degree A i)! : ℝ)) /
          ((∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ))) := by
  sorry

/-- **Sec. IV** (`peixoto2017:sec4:cost`). Moving node `i` to another group changes at least
`B - k_i - 2` of the factors of the marginal likelihood of option 1 (Eq. (51)) and at most
`2B + 2`: the factors `(p n_r n_u + 1)^{-(e_ru + 1)}` of its old group `r` with every group `u`
that holds no neighbour of `i` change with `n_r`. The number of factors to update grows linearly
with `B` for nodes of bounded degree. -/
theorem sec4_cost_option1 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) (i : Fin N) (s : Fin B) (hs : b i ≠ s) :
    B ≤ changedFactors (option1PairFactor A) (option1GroupFactor A) b (Function.update b i s) +
        degree A i + 2 ∧
      changedFactors (option1PairFactor A) (option1GroupFactor A) b (Function.update b i s) ≤
        2 * B + 2 := by
  sorry

/-- **Sec. IV** (`peixoto2017:sec4:cost`). Moving node `i` to another group changes at most
`4 (k_i + 2) + 2` of the factors of the marginal likelihood of option 2 (Eq. (55)): `O(k_i)`,
whatever the number `B` of groups. -/
theorem sec4_cost_option2 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (i : Fin N) (s : Fin B) :
    changedFactors (option2PairFactor A) (option2GroupFactor A) b (Function.update b i s) ≤
      4 * (degree A i + 2) + 2 := by
  sorry


/-! ## A sweep, Sec. VI -/

/-- The group of level 2 that holds each group of the bottom level, in the hierarchy `h` above it:
its label under the first partition of `h`, or `0` at the top (one group). -/
def Hierarchy.parent : {n : ℕ} → Hierarchy n → Fin n → ℕ
  | _, .top, _ => 0
  | _, .step _ c _, r => c r

/-- The arrays after node `i`, of degree `k`, moves from group `r` to group `s ≠ r`, written entry
by entry, one step per entry written: the entries `(r, r)`, `(s, s)`, `(r, s)` and `(s, r)` of `e`,
and `(r, u)`, `(u, r)`, `(s, u)` and `(u, s)` for each other group `u` that holds a neighbour of
`i`, each new entry computed from the one it replaces (as in `pairDelta`); the half-edges of `i`,
one step each, each leaving the array of `r` (the last half-edge of `r` takes its position) and
joining the end of that of `s`; then `e_t`, `n_t` and `η_k^t` for `t ∈ {r, s}`. The scratch array
is left as it is. -/
def applyMove (st : GroupStats N B) (i : Fin N) (r s : Fin B) (sc : Scan B) :
    Costed (GroupStats N B) := do
  let c := sc.toGroup
  let w (e : Fin B → Fin B → ℕ) (t u : Fin B) (v : ℕ) : Fin B → Fin B → ℕ :=
    Function.update e t (Function.update (e t) u v)
  let e ← Costed.step (w st.edges r r (st.edges r r - 2 * c r - sc.loops))
  let e ← Costed.step (w e s s (e s s + 2 * c s + sc.loops))
  let e ← Costed.step (w e r s (e r s - c s + c r))
  let e ← Costed.step (w e s r (e s r - c s + c r))
  let e ← sc.groups.foldlM (fun e u =>
    if u = r ∨ u = s then Costed.step e
    else do
      let e ← Costed.step (w e r u (e r u - c u))
      let e ← Costed.step (w e u r (e u r - c u))
      let e ← Costed.step (w e s u (e s u + c u))
      Costed.step (w e u s (e u s + c u))) e
  let sp ← (List.range sc.deg).foldlM
    (fun (sp : (Fin B → ℕ → Fin N × ℕ) × (Fin N → ℕ → ℕ)) m => Costed.step <|
      let p := sp.2 i m
      let last := sp.1 r (st.total r - m - 1)
      let L := Function.update sp.1 r (Function.update (sp.1 r) p last)
      let P := Function.update sp.2 last.1 (Function.update (sp.2 last.1) last.2 p)
      (Function.update L s (Function.update (L s) (st.total s + m) (i, m)),
        Function.update P i (Function.update (P i) m (st.total s + m))))
    (st.stubs, st.pos)
  let tot ← Costed.step (Function.update st.total r (st.total r - sc.deg))
  let tot ← Costed.step (Function.update tot s (tot s + sc.deg))
  let sz ← Costed.step (Function.update st.size r (st.size r - 1))
  let sz ← Costed.step (Function.update sz s (sz s + 1))
  let η ← Costed.step (Function.update st.degCount r
    (Function.update (st.degCount r) sc.deg (st.degCount r sc.deg - 1)))
  let η ← Costed.step (Function.update η s (Function.update (η s) sc.deg (η s sc.deg + 1)))
  pure { st with edges := e, total := tot, size := sz, degCount := η, stubs := sp.1, pos := sp.2 }

/-- One move attempt of a sweep at node `i`, from the partition `b` and its arrays `st`, with the
logarithm of the ratio of the proposal probabilities of the reverse and the forward move computed
by `ratio` from the arrays, the two groups and the scan of `i`. The proposed group `s = prop i` is
rejected at once if it is the group `r` of `i`, if `i` is alone in `r`, or if `r` and `s` are in
different groups of level 2 (`up r ≠ up s`). Otherwise the move is accepted when
`θ_i < Δ ln P + ln (P(s → r) / P(r → s))`, the Metropolis-Hastings criterion of Eq. (77) with
`θ_i = ln u_i` for a uniform `u_i ∈ (0, 1)`; the scratch array is cleared, and the partition and its
arrays are updated. -/
noncomputable def sweepStepWith (ratio : GroupStats N B → Fin B → Fin B → Scan B → Costed ℝ)
    (kind : DegreePriorKind) (tab : LogTables) (up : Fin B → ℕ) (adj : Fin N → List (Fin N))
    (prop : Fin N → Fin B) (θ : Fin N → ℝ) (x : (Fin N → Fin B) × GroupStats N B) (i : Fin N) :
    Costed ((Fin N → Fin B) × GroupStats N B) := do
  let r ← Costed.step (x.1 i)
  let s ← Costed.step (prop i)
  let allowed ← Costed.step (decide (r ≠ s ∧ 2 ≤ x.2.size r ∧ up r = up s))
  if allowed then
    let sc ← scanNeighbours x.2.scratch x.1 i (adj i)
    let dp ← pairDelta tab x.2 r s sc
    let dg ← groupDelta kind tab x.2 r s sc.deg
    let lr ← ratio x.2 r s sc
    let accept ← Costed.step (decide (θ i < dp + dg + lr))
    let z ← clearScratch sc
    if accept then
      let st ← applyMove x.2 i r s sc
      let b ← Costed.step (Function.update x.1 i s)
      pure (b, { st with scratch := z })
    else pure (x.1, { x.2 with scratch := z })
  else pure x

/-- A sweep of the bottom level (Peixoto 2017, Sec. VI) with the proposal ratio computed by
`ratio`: one move attempt for each node, in the order `0, 1, …, N - 1`, node `i` proposing the
group `prop i` and accepting with the threshold `θ i`; the proposals and thresholds are the random
inputs. -/
noncomputable def sweepWith (ratio : GroupStats N B → Fin B → Fin B → Scan B → Costed ℝ)
    (kind : DegreePriorKind) (tab : LogTables) (up : Fin B → ℕ) (adj : Fin N → List (Fin N))
    (prop : Fin N → Fin B) (θ : Fin N → ℝ) (x : (Fin N → Fin B) × GroupStats N B) :
    Costed ((Fin N → Fin B) × GroupStats N B) :=
  (List.finRange N).foldlM (sweepStepWith ratio kind tab up adj prop θ) x

/-- A sweep with a symmetric proposal, such as Eq. (79) among the `B` groups: the proposal ratio is
`1`, its logarithm `0`, at no cost. -/
noncomputable def sweep (kind : DegreePriorKind) (tab : LogTables) (up : Fin B → ℕ)
    (adj : Fin N → List (Fin N)) (prop : Fin N → Fin B) (θ : Fin N → ℝ)
    (x : (Fin N → Fin B) × GroupStats N B) : Costed ((Fin N → Fin B) × GroupStats N B) :=
  sweepWith (fun _ _ _ _ => pure 0) kind tab up adj prop θ x

/-- One Metropolis-Hastings decision on the joint of the hierarchical model (Eq. (44)), with the
logarithm `lratio b i s` of the proposal ratio of the move of `i` to `s` from the partition `b`:
node `i` moves to `s` when the move is allowed (another group, `i` not alone in its group, the two
groups in the same group of level 2) and `θ < ln P(A, b') - ln P(A, b) + lratio b i s`, `b'` being
the partition after the move. -/
noncomputable def moveSpec (lratio : (Fin N → Fin B) → Fin N → Fin B → ℝ)
    (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ) (h : Hierarchy B) (θ : ℝ)
    (b : Fin N → Fin B) (i : Fin N) (s : Fin B) : Fin N → Fin B :=
  if b i ≠ s ∧ 2 ≤ blockSize b (b i) ∧ h.parent (b i) = h.parent s ∧
      θ < Real.log (nestedJoint kind E A (Function.update b i s) h) -
        Real.log (nestedJoint kind E A b h) + lratio b i s
  then Function.update b i s else b

/-- The partition that a sweep reaches: the decisions `moveSpec` for the nodes in the order
`0, 1, …, N - 1`, node `i` proposing `prop i` with the threshold `θ i`. -/
noncomputable def sweepSpecWith (lratio : (Fin N → Fin B) → Fin N → Fin B → ℝ)
    (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ) (h : Hierarchy B)
    (prop : Fin N → Fin B) (θ : Fin N → ℝ) (b : Fin N → Fin B) : Fin N → Fin B :=
  (List.finRange N).foldl (fun b i => moveSpec lratio kind E A h (θ i) b i (prop i)) b

/-- The partition that a sweep with a symmetric proposal reaches (`sweepSpecWith` with the
logarithm `0` of the proposal ratio). -/
noncomputable def sweepSpec (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (h : Hierarchy B) (prop : Fin N → Fin B) (θ : Fin N → ℝ) (b : Fin N → Fin B) :
    Fin N → Fin B :=
  sweepSpecWith (fun _ _ _ => 0) kind E A h prop θ b

/-- **Sec. VI** (`peixoto2017:sec6:sweep`). From a state of positive probability, with arrays that
hold its partition, adjacency lists of the network and correct tables, the sweep with a symmetric
proposal reaches the partition that the Metropolis-Hastings decisions on the joint give
(`sweepSpec`), and returns arrays that hold it. -/
theorem sec6_sweep_correct (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (h : Hierarchy B) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B) (hst : st.Represents adj A b)
    (tab : LogTables) (htab : tab.Correct) (prop : Fin N → Fin B) (θ : Fin N → ℝ)
    (hpos : 0 < nestedJoint kind E A b h) :
    let x := (sweep kind tab h.parent adj prop θ (b, st)).value
    x.1 = sweepSpec kind E A h prop θ b ∧ x.2.Represents adj A x.1 := by
  sorry

/-- **Sec. VI** (`peixoto2017:sec6:sweep`). A sweep of a network with `N` nodes and `E` edges takes
at most `21 (N + E)` steps, whatever the number `B` of groups and the state it starts from:
`O(N + E)`, each node costing `O(k_i + 1)`. -/
theorem sec6_sweep_steps (kind : DegreePriorKind) (tab : LogTables) (A : Fin N → Fin N → ℕ)
    (hA : IsAdj A) (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j)
    (up : Fin B → ℕ) (prop : Fin N → Fin B) (θ : Fin N → ℝ)
    (x : (Fin N → Fin B) × GroupStats N B) :
    (sweep kind tab up adj prop θ x).steps ≤ 21 * (N + numEdges A) := by
  sorry

/-- **Sec. VI** (`peixoto2017:sec6:sweep`). A sweep of a network with `E` edges and no isolated
node takes at most `58 E` steps, whatever the number `B` of groups: `O(E)`. Without the hypothesis
the bound is `O(N + E)` (`sec6_sweep_steps`): a sweep visits every node. -/
theorem sec6_sweep_steps_of_degree_pos (kind : DegreePriorKind) (tab : LogTables)
    (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (hdeg : ∀ i, 0 < degree A i)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (up : Fin B → ℕ)
    (prop : Fin N → Fin B) (θ : Fin N → ℝ) (x : (Fin N → Fin B) × GroupStats N B) :
    (sweep kind tab up adj prop θ x).steps ≤ 58 * numEdges A := by
  sorry

/-! ## The proposals of Eq. (80), Sec. VI -/

/-- The probabilities under Eq. (80) of proposing the move of node `i` from group `r` to group
`s ≠ r` (forward) and, from the partition after it, the move back from `s` to `r` (reverse), from
the arrays `st` before the move and the scan of `i`. The weight `P(t | i)` of a group is
`(c_t + [t = b_i] A_ii) / k_i`, so the sums of Eq. (80) run over the groups of the scan and the
group of `i` itself: forward, `∑_t P(t | i) (e_ts + ε) / (e_t + ε(B + 1))`; reverse, the same with
`r` for `s`, the weights of the partition after the move (the self-loops of `i` now weigh on `s`)
and its statistics `e'` (the new entries of `pairDelta`, `e'_r = e_r - k_i`, `e'_s = e_s + k_i`).
One step for each group of the scan, and one for the self-loops of `i`. -/
noncomputable def proposalProbs (ε : ℝ) (st : GroupStats N B) (r s : Fin B) (sc : Scan B) :
    Costed (ℝ × ℝ) := do
  let c := sc.toGroup
  let k : ℝ := sc.deg
  let D (et : ℕ) : ℝ := (et : ℝ) + ε * (B + 1)
  let acc ← sc.groups.foldlM (fun acc t => Costed.step <|
    let eNew : ℕ :=
      if t = r then st.edges r r - 2 * c r - sc.loops
      else if t = s then st.edges s r - c s + c r
      else st.edges t r - c t
    let totNew : ℕ :=
      if t = r then st.total r - sc.deg
      else if t = s then st.total s + sc.deg
      else st.total t
    (acc.1 + (c t : ℝ) / k * ((st.edges t s : ℝ) + ε) / D (st.total t),
      acc.2 + (c t : ℝ) / k * ((eNew : ℝ) + ε) / D totNew)) ((0 : ℝ), (0 : ℝ))
  Costed.step
    (acc.1 + (sc.loops : ℝ) / k * ((st.edges r s : ℝ) + ε) / D (st.total r),
      acc.2 + (sc.loops : ℝ) / k * (((st.edges s r - c s + c r : ℕ) : ℝ) + ε) /
        D (st.total s + sc.deg))

/-- The forward and reverse probabilities under Eq. (80) of the move of node `i` from its group to
group `s`, from the arrays `st` of the partition `b` and the adjacency lists `adj`: one pass over
the adjacency list of `i`, `proposalProbs`, and the clearing of the scratch array. -/
noncomputable def moveProposals (ε : ℝ) (st : GroupStats N B) (adj : Fin N → List (Fin N))
    (b : Fin N → Fin B) (i : Fin N) (s : Fin B) : Costed (ℝ × ℝ) := do
  let r ← Costed.step (b i)
  let sc ← scanNeighbours st.scratch b i (adj i)
  let p ← proposalProbs ε st r s sc
  let _ ← clearScratch sc
  pure p

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). The probabilities computed from the arrays are
those of Eq. (80) (`smartProposal`, with the weights `neighbourFraction`): of proposing the move of
node `i` from its group to group `s ≠ b i`, in the partition `b`, and of proposing the move back in
the partition after it. For a node without neighbours both are `0`, Eq. (80) defining no proposal
for it (`equation80_noNeighbours`). -/
theorem sec6_moveProposals_correct (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B)
    (hst : st.Represents adj A b) (i : Fin N) (s : Fin B) (hs : b i ≠ s) (ε : ℝ) :
    (moveProposals ε st adj b i s).value =
      (smartProposal (neighbourFraction A b i) (blockEdges A b) ε (Fin.castSucc s),
        smartProposal (neighbourFraction A (Function.update b i s) i)
          (blockEdges A (Function.update b i s)) ε (Fin.castSucc (b i))) := by
  sorry

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). The forward and reverse probabilities of the
proposal of Eq. (80) for a move of node `i` are computed in at most `3 (k_i + 1)` steps, `k_i` being
the length of its adjacency list: `O(k_i)`, whatever the number `B` of groups. -/
theorem sec6_moveProposals_steps (ε : ℝ) (st : GroupStats N B) (adj : Fin N → List (Fin N))
    (b : Fin N → Fin B) (i : Fin N) (s : Fin B) :
    (moveProposals ε st adj b i s).steps ≤ 3 * ((adj i).length + 1) := by
  sorry

/-- The logarithm `ln P(s → r) - ln P(r → s)` of the ratio of the reverse and the forward
probabilities of Eq. (80), computed by `proposalProbs` and one more step. -/
noncomputable def logProposalRatio (ε : ℝ) (st : GroupStats N B) (r s : Fin B) (sc : Scan B) :
    Costed ℝ := do
  let p ← proposalProbs ε st r s sc
  Costed.step (Real.log p.2 - Real.log p.1)

/-- The logarithm of the ratio of the reverse and the forward probabilities of Eq. (80) of the
move of node `i` to group `s` from the partition `b` of the network `A`. -/
noncomputable def eq80LogRatio (A : Fin N → Fin N → ℕ) (ε : ℝ) (b : Fin N → Fin B) (i : Fin N)
    (s : Fin B) : ℝ :=
  Real.log (smartProposal (neighbourFraction A (Function.update b i s) i)
      (blockEdges A (Function.update b i s)) ε (Fin.castSucc (b i))) -
    Real.log (smartProposal (neighbourFraction A b i) (blockEdges A b) ε (Fin.castSucc s))

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). From a state of positive probability, with
arrays that hold its partition, adjacency lists of the network and correct tables, the sweep whose
acceptance includes the proposal ratio of Eq. (80) reaches the partition that the
Metropolis-Hastings decisions on the joint and on the probabilities of Eq. (80) give, and returns
arrays that hold it. -/
theorem sec6_sweepEq80_correct (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (h : Hierarchy B) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B) (hst : st.Represents adj A b)
    (tab : LogTables) (htab : tab.Correct) (ε : ℝ) (prop : Fin N → Fin B) (θ : Fin N → ℝ)
    (hpos : 0 < nestedJoint kind E A b h) :
    let x := (sweepWith (logProposalRatio ε) kind tab h.parent adj prop θ (b, st)).value
    x.1 = sweepSpecWith (eq80LogRatio A ε) kind E A h prop θ b ∧ x.2.Represents adj A x.1 := by
  sorry

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). The sweep whose acceptance includes the proposal
ratio of Eq. (80) takes at most `23 (N + E)` steps on a network with `N` nodes and `E` edges,
whatever the number `B` of groups and the state it starts from: computing the proposal
probabilities keeps the sweep `O(N + E)`. -/
theorem sec6_sweepEq80_steps (kind : DegreePriorKind) (tab : LogTables) (ε : ℝ)
    (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (up : Fin B → ℕ) (prop : Fin N → Fin B)
    (θ : Fin N → ℝ) (x : (Fin N → Fin B) × GroupStats N B) :
    (sweepWith (logProposalRatio ε) kind tab up adj prop θ x).steps ≤ 23 * (N + numEdges A) := by
  sorry

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). On a network with `E` edges and no isolated node,
the sweep whose acceptance includes the proposal ratio of Eq. (80) takes at most `64 E` steps,
whatever the number `B` of groups: `O(E)`. -/
theorem sec6_sweepEq80_steps_of_degree_pos (kind : DegreePriorKind) (tab : LogTables) (ε : ℝ)
    (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (hdeg : ∀ i, 0 < degree A i)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (up : Fin B → ℕ)
    (prop : Fin N → Fin B) (θ : Fin N → ℝ) (x : (Fin N → Fin B) × GroupStats N B) :
    (sweepWith (logProposalRatio ε) kind tab up adj prop θ x).steps ≤ 64 * numEdges A := by
  sorry

/-! ## Drawing the proposal of Eq. (80), Sec. VI -/

/-- A draw of the proposal of Eq. (80) for node `i`, by the steps 1-3 of Sec. VI, from random
inputs whose law does not depend on the state: the index `u₁` of an entry of the adjacency list of
`i` (step 1: the neighbour `j`, whose group is `t`); a number `v ∈ [0, 1)`, the first branch of step
2 being taken when `v < ε(B + 1)/(e_t + ε(B + 1))`, with the group `u₂` among the `B` groups and the
new one (the label `B`); otherwise (step 3) a number `w ∈ [0, 1)`, which gives the index `⌊w e_t⌋`
of a half-edge of group `t`, whose group at the other end is the proposal. At most seven steps. -/
noncomputable def drawEq80 (ε : ℝ) (st : GroupStats N B) (adj : Fin N → List (Fin N))
    (b : Fin N → Fin B) (i : Fin N) (u₁ : ℕ) (v : ℝ) (u₂ : Fin (B + 1)) (w : ℝ) :
    Costed (Fin (B + 1)) := do
  let j ← Costed.step ((adj i).getD u₁ i)
  let t ← Costed.step (b j)
  let fresh ← Costed.step (decide (v * ((st.total t : ℝ) + ε * (B + 1)) < ε * (B + 1)))
  if fresh then Costed.step u₂
  else
    let u₃ ← Costed.step ⌊w * (st.total t : ℝ)⌋₊
    let x ← Costed.step (st.stubs t u₃)
    let y ← Costed.step ((adj x.1).getD x.2 x.1)
    Costed.step (Fin.castSucc (b y))

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). A draw of the proposal of Eq. (80) takes at most
seven steps, whatever the number `B` of groups. -/
theorem sec6_drawEq80_steps (ε : ℝ) (st : GroupStats N B) (adj : Fin N → List (Fin N))
    (b : Fin N → Fin B) (i : Fin N) (u₁ : ℕ) (v : ℝ) (u₂ : Fin (B + 1)) (w : ℝ) :
    (drawEq80 ε st adj b i u₁ v u₂ w).steps ≤ 7 := by
  sorry

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). The law of the draw is Eq. (80): with `u₁`
uniform among the `k_i` entries of the adjacency list of `i`, `u₂` uniform among the `B + 1`
groups, and `v` and `w` uniform on `[0, 1)`, all independent and of laws that do not depend on the
state, the probability of drawing the group `s` is
`smartProposal (neighbourFraction A b i) (blockEdges A b) ε s`, for arrays that hold the partition
and a node with a neighbour (Eq. (80) defines no proposal for a node without one,
`equation80_noNeighbours`). -/
theorem sec6_drawEq80_law (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B)
    (hst : st.Represents adj A b) (i : Fin N) (hk : 0 < degree A i) {ε : ℝ} (hε : 0 < ε)
    (s : Fin (B + 1)) :
    ∑ u₁ ∈ range (degree A i), ∑ u₂ : Fin (B + 1),
      (1 / (degree A i : ℝ)) * (1 / ((B : ℝ) + 1)) *
        MeasureTheory.volume.real {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 1 ∧ p.2 ∈ Set.Ico 0 1 ∧
          (drawEq80 ε st adj b i u₁ p.1 u₂ p.2).value = s} =
      smartProposal (neighbourFraction A b i) (blockEdges A b) ε s := by
  sorry

/-- One move attempt of a sweep at node `i` that draws its proposal (`drawEq80`, from the random
inputs `u₁ i`, `v i`, `u₂ i`, `w i` of node `i`) and includes the proposal ratio of Eq. (80) in the
acceptance: a draw of the new group (the label `B`) is rejected; otherwise the attempt is that of
`sweepStepWith` with the drawn group. -/
noncomputable def sweepDrawStep (kind : DegreePriorKind) (tab : LogTables) (ε : ℝ)
    (up : Fin B → ℕ) (adj : Fin N → List (Fin N)) (u₁ : Fin N → ℕ) (v : Fin N → ℝ)
    (u₂ : Fin N → Fin (B + 1)) (w : Fin N → ℝ) (θ : Fin N → ℝ)
    (x : (Fin N → Fin B) × GroupStats N B) (i : Fin N) :
    Costed ((Fin N → Fin B) × GroupStats N B) := do
  let s ← drawEq80 ε x.2 adj x.1 i (u₁ i) (v i) (u₂ i) (w i)
  let old ← Costed.step (if h : (s : ℕ) < B then some (⟨s, h⟩ : Fin B) else none)
  match old with
  | some s' => sweepStepWith (logProposalRatio ε) kind tab up adj (fun _ => s') θ x i
  | none => pure x

/-- A sweep of the bottom level that draws its proposals by Eq. (80): one move attempt for each
node, in the order `0, 1, …, N - 1`, with the random inputs `u₁ i`, `v i`, `u₂ i`, `w i` of the draw
and the threshold `θ i` of node `i`, whose laws do not depend on the state. -/
noncomputable def sweepDraw (kind : DegreePriorKind) (tab : LogTables) (ε : ℝ) (up : Fin B → ℕ)
    (adj : Fin N → List (Fin N)) (u₁ : Fin N → ℕ) (v : Fin N → ℝ) (u₂ : Fin N → Fin (B + 1))
    (w : Fin N → ℝ) (θ : Fin N → ℝ) (x : (Fin N → Fin B) × GroupStats N B) :
    Costed ((Fin N → Fin B) × GroupStats N B) :=
  (List.finRange N).foldlM (sweepDrawStep kind tab ε up adj u₁ v u₂ w θ) x

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). One move attempt of the sweep that draws its
proposals, from a state of positive probability with arrays that hold its partition, adjacency
lists of the network and correct tables: the node moves to the drawn group, if it is not the new
one, by the Metropolis-Hastings decision on the joint and on the probabilities of Eq. (80)
(`moveSpec`); the state reached has positive probability and the arrays returned hold it, so that
the attempts can follow one another. -/
theorem sec6_sweepDrawStep_correct (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (h : Hierarchy B) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B) (hst : st.Represents adj A b)
    (tab : LogTables) (htab : tab.Correct) (ε : ℝ) (hpos : 0 < nestedJoint kind E A b h)
    (u₁ : Fin N → ℕ) (v : Fin N → ℝ) (u₂ : Fin N → Fin (B + 1)) (w : Fin N → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    let s := (drawEq80 ε st adj b i (u₁ i) (v i) (u₂ i) (w i)).value
    let x := (sweepDrawStep kind tab ε h.parent adj u₁ v u₂ w θ (b, st) i).value
    x.1 = (if hs : (s : ℕ) < B then moveSpec (eq80LogRatio A ε) kind E A h (θ i) b i ⟨s, hs⟩
      else b) ∧
      0 < nestedJoint kind E A x.1 h ∧ x.2.Represents adj A x.1 := by
  sorry

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). The sweep that draws its proposals by Eq. (80)
and includes their ratio in the acceptance takes at most `31 (N + E)` steps on a network with `N`
nodes and `E` edges, whatever the number `B` of groups and the state it starts from: the drawing
and the book-keeping of the half-edges of the groups keep the sweep `O(N + E)`. -/
theorem sec6_sweepDraw_steps (kind : DegreePriorKind) (tab : LogTables) (ε : ℝ)
    (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (up : Fin B → ℕ) (u₁ : Fin N → ℕ) (v : Fin N → ℝ)
    (u₂ : Fin N → Fin (B + 1)) (w : Fin N → ℝ) (θ : Fin N → ℝ)
    (x : (Fin N → Fin B) × GroupStats N B) :
    (sweepDraw kind tab ε up adj u₁ v u₂ w θ x).steps ≤ 31 * (N + numEdges A) := by
  sorry

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). On a network with `E` edges and no isolated node,
the sweep that draws its proposals by Eq. (80) takes at most `80 E` steps, whatever the number `B`
of groups: the proposals "do not affect the overall `O(E)` time complexity". -/
theorem sec6_sweepDraw_steps_of_degree_pos (kind : DegreePriorKind) (tab : LogTables) (ε : ℝ)
    (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (hdeg : ∀ i, 0 < degree A i)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (up : Fin B → ℕ)
    (u₁ : Fin N → ℕ) (v : Fin N → ℝ) (u₂ : Fin N → Fin (B + 1)) (w : Fin N → ℝ)
    (θ : Fin N → ℝ) (x : (Fin N → Fin B) × GroupStats N B) :
    (sweepDraw kind tab ε up adj u₁ v u₂ w θ x).steps ≤ 80 * numEdges A := by
  sorry

end Peixoto2017
