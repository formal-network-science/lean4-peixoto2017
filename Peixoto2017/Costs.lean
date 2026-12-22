module

public import Peixoto2017.Defs
public import Peixoto2017.Sampling
public import Peixoto2017.Costed
import Peixoto2017.Model
import Peixoto2017.DegreePrior
import Peixoto2017.Hierarchy
import Peixoto2017.Equivalence
import Peixoto2017.Basic.Algebra.BigOperators
import Peixoto2017.Basic.Data.Nat
import NetSciSbm.ForMathlib.Combinatorics.Multichoose
import NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor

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
* Sec. VI: for the moves that keep `B`, a sweep of the bottom level, one move attempt per node,
  takes `O(N + E)` steps, and `O(E)` when no node is isolated, independently of `B`, for any
  computation of the proposal ratio in `O(k_i)` steps (`sec6_sweepWith_correct`,
  `sec6_sweepWith_steps`), with a symmetric proposal in particular (`sec6_sweep_correct`,
  `sec6_sweep_steps`, `sec6_sweep_steps_of_degree_pos`); as printed, the claim covers the moves
  into a new group too, for which the cost `O(k_i)` of a move fails
  (`sec3e_locality_newGroup_unbounded`);
* Sec. VI: the proposal of Eq. (80) is drawn in `O(1)` steps from random inputs whose law does not
  depend on the state, with the half-edges of each group kept in arrays, and its law is Eq. (80)
  (`sec6_drawEq80_law`, `sec6_drawEq80_steps`); its forward and reverse probabilities are computed
  in `O(k_i)` steps, independently of `B` (`sec6_moveProposals_correct`,
  `sec6_moveProposals_steps`); and for the moves that keep `B` the sweep that includes their ratio
  in the acceptance, with given or drawn proposals, stays `O(N + E)`, and `O(E)` when no node is
  isolated (`sec6_sweepEq80_correct`, `sec6_sweepEq80_steps`, `sec6_sweepEq80_steps_of_degree_pos`,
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
`q` by `qTable`; they hold exact values at every argument (`LogTables.Correct`), each read in one
step. The paper's table of `q` is exact for `m < 10^4` only: for larger arguments the paper
computes `q(m, n)` by the approximations of Eqs. (31)-(35), which these bounds do not cover. The
bounds count steps: the cost of arithmetic on large numbers (the entries of the table of `q` grow
like `e^{c√m}`) is not counted, as in the paper's statements.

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

/-! ## Computations with a known result and a bounded number of steps -/

namespace Costed

/-- `m` returns `v`, after a number of steps that does not depend on the count it starts from. -/
def Gives {α : Type} (m : Costed α) (v : α) : Prop :=
  ∃ d, ∀ n, m.run n = (v, n + d)

/-- `m` takes at most `c` steps, and its result and its number of steps do not depend on the count
it starts from. -/
def Within {α : Type} (m : Costed α) (c : ℕ) : Prop :=
  ∃ v d, d ≤ c ∧ ∀ n, m.run n = (v, n + d)

variable {α β : Type}

theorem Gives.value_eq {m : Costed α} {v : α} (h : m.Gives v) : m.value = v := by
  obtain ⟨d, hd⟩ := h
  simp only [value, hd 0]

theorem Within.steps_le {m : Costed α} {c : ℕ} (h : m.Within c) : m.steps ≤ c := by
  obtain ⟨v, d, hdc, hd⟩ := h
  simp only [steps, hd 0]
  omega

theorem Within.mono {m : Costed α} {c c' : ℕ} (h : m.Within c) (hc : c ≤ c') : m.Within c' := by
  obtain ⟨v, d, hdc, hd⟩ := h
  exact ⟨v, d, Nat.le_trans hdc hc, hd⟩

theorem gives_pure (a : α) : (pure a : Costed α).Gives a :=
  ⟨0, fun _ => rfl⟩

theorem within_pure (a : α) : (pure a : Costed α).Within 0 :=
  ⟨a, 0, Nat.le_refl 0, fun _ => rfl⟩

theorem gives_step (a : α) : (step a).Gives a :=
  ⟨1, fun _ => rfl⟩

theorem within_step (a : α) : (step a).Within 1 :=
  ⟨a, 1, Nat.le_refl 1, fun _ => rfl⟩

theorem Gives.bind {m : Costed α} {f : α → Costed β} {v : α} {w : β} (hm : m.Gives v)
    (hf : (f v).Gives w) : (m >>= f).Gives w := by
  obtain ⟨d, hd⟩ := hm
  obtain ⟨e, he⟩ := hf
  refine ⟨d + e, fun n => ?_⟩
  rw [StateT.run_bind, hd n]
  show (f v).run (n + d) = _
  rw [he, Nat.add_assoc]

theorem Within.bind {m : Costed α} {f : α → Costed β} {c d : ℕ} (hm : m.Within c)
    (hf : ∀ a, (f a).Within d) : (m >>= f).Within (c + d) := by
  obtain ⟨v, d₁, h₁, hd⟩ := hm
  obtain ⟨w, d₂, h₂, he⟩ := hf v
  refine ⟨w, d₁ + d₂, Nat.add_le_add h₁ h₂, fun n => ?_⟩
  rw [StateT.run_bind, hd n]
  show (f v).run (n + d₁) = _
  rw [he, Nat.add_assoc]

theorem gives_foldlM {f : α → β → Costed α} {g : α → β → α} (l : List β)
    (hf : ∀ a x, x ∈ l → (f a x).Gives (g a x)) (a : α) : (l.foldlM f a).Gives (l.foldl g a) := by
  induction l generalizing a with
  | nil => exact gives_pure a
  | cons x l ih =>
    rw [List.foldlM_cons, List.foldl_cons]
    exact (hf a x List.mem_cons_self).bind (ih (fun a y hy => hf a y (List.mem_cons_of_mem _ hy)) _)

theorem within_foldlM {f : α → β → Costed α} (d : β → ℕ) (l : List β)
    (hf : ∀ a x, x ∈ l → (f a x).Within (d x)) (a : α) : (l.foldlM f a).Within (l.map d).sum := by
  induction l generalizing a with
  | nil => exact within_pure a
  | cons x l ih =>
    rw [List.foldlM_cons, List.map_cons, List.sum_cons]
    exact (hf a x List.mem_cons_self).bind
      (fun a' => ih (fun a y hy => hf a y (List.mem_cons_of_mem _ hy)) a')

/-- `m` returns `v` after at most `c` steps, whatever the count it starts from. -/
def Runs (m : Costed α) (v : α) (c : ℕ) : Prop :=
  ∃ d ≤ c, ∀ n, m.run n = (v, n + d)

theorem Runs.gives {m : Costed α} {v : α} {c : ℕ} (h : m.Runs v c) : m.Gives v := by
  obtain ⟨d, -, hd⟩ := h
  exact ⟨d, hd⟩

theorem Runs.within {m : Costed α} {v : α} {c : ℕ} (h : m.Runs v c) : m.Within c := by
  obtain ⟨d, hdc, hd⟩ := h
  exact ⟨v, d, hdc, hd⟩

theorem Runs.mono {m : Costed α} {v : α} {c c' : ℕ} (h : m.Runs v c) (hc : c ≤ c') :
    m.Runs v c' := by
  obtain ⟨d, hdc, hd⟩ := h
  exact ⟨d, hdc.trans hc, hd⟩

theorem runs_pure (a : α) : (pure a : Costed α).Runs a 0 :=
  ⟨0, le_rfl, fun _ => rfl⟩

theorem runs_step (a : α) : (step a).Runs a 1 :=
  ⟨1, le_rfl, fun _ => rfl⟩

theorem Runs.bind {m : Costed α} {f : α → Costed β} {v : α} {w : β} {c d : ℕ} (hm : m.Runs v c)
    (hf : (f v).Runs w d) : (m >>= f).Runs w (c + d) := by
  obtain ⟨d₁, h₁, hd⟩ := hm
  obtain ⟨d₂, h₂, he⟩ := hf
  refine ⟨d₁ + d₂, Nat.add_le_add h₁ h₂, fun n => ?_⟩
  rw [StateT.run_bind, hd n]
  show (f v).run (n + d₁) = _
  rw [he, Nat.add_assoc]

theorem Runs.bind_within {m : Costed α} {f : α → Costed β} {v : α} {c d : ℕ} (hm : m.Runs v c)
    (hf : (f v).Within d) : (m >>= f).Within (c + d) := by
  obtain ⟨w, d₂, h₂, he⟩ := hf
  exact (hm.bind ⟨d₂, h₂, he⟩).within

theorem within_ite {p : Prop} [Decidable p] {m₁ m₂ : Costed α} {c : ℕ} (h₁ : p → m₁.Within c)
    (h₂ : ¬p → m₂.Within c) : (if p then m₁ else m₂).Within c := by
  split_ifs with h
  · exact h₁ h
  · exact h₂ h

theorem runs_foldlM {f : α → β → Costed α} {g : α → β → α} (d : β → ℕ) (l : List β)
    (hf : ∀ a x, x ∈ l → (f a x).Runs (g a x) (d x)) (a : α) :
    (l.foldlM f a).Runs (l.foldl g a) (l.map d).sum := by
  induction l generalizing a with
  | nil => exact runs_pure a
  | cons x l ih =>
    rw [List.foldlM_cons, List.foldl_cons, List.map_cons, List.sum_cons]
    exact (hf a x List.mem_cons_self).bind (ih (fun a y hy => hf a y (List.mem_cons_of_mem _ hy)) _)

end Costed

/-! ## The table of `q(m, n)`, Sec. III C -/

/-- The entry `q(m, n)` of the table, for `n ≤ m`, from the entries already computed: `q(0, 0) = 1`,
`q(m, 0) = 0` for `m ≥ 1`, and for `n ≥ 1` the recurrence of Eq. (30),
`q(m, n) = q(m, n - 1) + q(m - n, n)`, where `q(m - n, n)` is read at `q(m - n, min(n, m - n))`,
the table holding only the entries `n ≤ m` (`q(m', n) = q(m', m')` for `n ≥ m'`,
`equation30_boundary`).

Departure from the paper: the paper starts the recurrence from `q(m, 1) = 1` for `m > 0` and
`q(m, n) = 0` for `m ≤ 0` or `n ≤ 0`. The second condition is wrong at `m = 0`, where
`q(0, n) = 1` (the empty partition), and with it the recurrence gives `q(n, n) = q(n, n - 1)`, so
that `q(2, 2) = 1` in place of `2`. The table starts from `q(0, 0) = 1` and `q(m, 0) = 0` for
`m ≥ 1`, the boundary values of `equation30_boundary`, from which `q(m, 1) = 1` follows. -/
def qEntry (T : ℕ → ℕ → ℕ) (m n : ℕ) : ℕ :=
  if n = 0 then (if m = 0 then 1 else 0) else T m (n - 1) + T (m - n) (min n (m - n))

/-- The table of `q(m, n)` for `m ≤ M` and `n ≤ m` (Peixoto 2017, Sec. III C), filled row by row,
`m = 0, 1, …, M`, and in each row for `n = 0, 1, …, m`: one step per entry, which reads two entries
already computed, adds them and writes the sum. The algorithm creates its table: an array with one
entry for each `n ≤ m ≤ M`, each written once, so that the bound counts its creation. The entries
outside the range are `0` and are never read.

Departure from the paper: the boundary values are those of `qEntry`, from `q(0, 0) = 1`, in place
of the printed `q(m, n) = 0` for `m ≤ 0`, with which the recurrence gives `q(2, 2) = 1`. -/
def qTable (M : ℕ) : Costed (ℕ → ℕ → ℕ) :=
  (List.range (M + 1)).foldlM (fun T m =>
    (List.range (m + 1)).foldlM (fun T n =>
      Costed.step (Function.update T m (Function.update (T m) n (qEntry T m n)))) T)
    (fun _ _ => 0)

/-- The row `m` of the table, filled for `n < k`. -/
private def qRow (m : ℕ) (T : ℕ → ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ :=
  (List.range k).foldl (fun T n => Function.update T m (Function.update (T m) n (qEntry T m n))) T

/-- Filling row `m` leaves the other rows as they are. -/
private theorem qRow_ne (m : ℕ) (T : ℕ → ℕ → ℕ) (k : ℕ) {m' : ℕ} (h : m' ≠ m) :
    qRow m T k m' = T m' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [qRow, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [Function.update_of_ne h, ih]

/-- Filling row `m` by the recurrence of Eq. (30), from rows `m' < m` that hold `q(m', n')` for
`n' ≤ m'`, gives `q(m, n')` for `n' < k ≤ m + 1`. -/
private theorem qRow_eq (m : ℕ) (T : ℕ → ℕ → ℕ)
    (hT : ∀ m' < m, ∀ n' ≤ m', T m' n' = restrictedPartitionCount m' n') :
    ∀ k ≤ m + 1, ∀ n' < k, qRow m T k m n' = restrictedPartitionCount m n' := by
  intro k
  induction k with
  | zero => intro _ n' hn'; omega
  | succ k ih =>
    intro hk n' hn'
    have hrow : qRow m T (k + 1) = Function.update (qRow m T k) m
        (Function.update (qRow m T k m) k (qEntry (qRow m T k) m k)) := by
      simp only [qRow, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hrow, Function.update_self]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hn') with hlt | heq
    · rw [Function.update_of_ne hlt.ne]
      exact ih (by omega) n' hlt
    · subst heq
      rw [Function.update_self, qEntry]
      obtain ⟨h0, -, hm0, hle⟩ := equation30_boundary
      split_ifs with hn hm
      · subst hn; subst hm; exact (h0 0).symm
      · subst hn; exact (hm0 m (by omega)).symm
      · rw [ih (by omega) (n' - 1) (by omega), qRow_ne m T n' (by omega : m - n' ≠ m),
          hT (m - n') (by omega) _ (min_le_right _ _), equation30 m n' (by omega) (by omega)]
        congr 1
        rcases le_total n' (m - n') with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, hle _ _ h]

/-- The table after the rows `0, …, M`. -/
private theorem qTable_rows (M : ℕ) : ∀ m ≤ M, ∀ n ≤ m,
    (List.range (M + 1)).foldl (fun T m => qRow m T (m + 1)) (fun _ _ => 0) m n =
      restrictedPartitionCount m n := by
  induction M with
  | zero =>
    intro m hm n hn
    have : m = 0 := by omega
    subst this
    simp only [zero_add, List.range_one, List.foldl_cons, List.foldl_nil]
    exact qRow_eq 0 _ (fun m' hm' => absurd hm' (Nat.not_lt_zero _)) 1 le_rfl n (by omega)
  | succ M ih =>
    intro m hm n hn
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_or_eq_of_le hm with hlt | heq
    · rw [qRow_ne _ _ _ (by omega : m ≠ M + 1)]
      exact ih m (by omega) n hn
    · subst heq
      exact qRow_eq (M + 1) _ (fun m' hm' n' hn' => ih m' (by omega) n' hn') (M + 2) le_rfl n
        (by omega)

/-- **Sec. III C** (`peixoto2017:sec3c:table`). The table filled by the recurrence of Eq. (30)
holds `q(m, n)` for every `m ≤ M` and `n ≤ m`.

Departure from the paper: the table starts from `q(0, 0) = 1` (`qEntry`); the printed boundary
condition `q(m, n) = 0` for `m ≤ 0` would give `q(2, 2) = 1` in place of `2`. The recurrence is the
paper's.

Proof: row by row, each entry is computed by Eq. (30) (`equation30`) from entries of the same row
or of an earlier one, with the boundary values of `equation30_boundary`. -/
theorem sec3c_table_correct (M : ℕ) {m n : ℕ} (hm : m ≤ M) (hn : n ≤ m) :
    (qTable M).value m n = restrictedPartitionCount m n := by
  have hg : (qTable M).Gives
      ((List.range (M + 1)).foldl (fun T m => qRow m T (m + 1)) (fun _ _ => 0)) :=
    Costed.gives_foldlM _ (fun T m _ => Costed.gives_foldlM _ (fun T n _ => Costed.gives_step _) T)
      _
  rw [hg.value_eq]
  exact qTable_rows M m hm n hn

/-- **Sec. III C** (`peixoto2017:sec3c:table`). The table of `q(m, n)` for `m ≤ M` and `n ≤ m` is
filled in at most `(M + 1)²` steps, one per entry: `O(M²)`, at most `4M²` for `M ≥ 1`.

Proof: each of the `(M + 1)(M + 2)/2` entries takes one step. -/
theorem sec3c_table_steps (M : ℕ) : (qTable M).steps ≤ (M + 1) ^ 2 := by
  have hw : (qTable M).Within ((List.range (M + 1)).map fun m => m + 1).sum :=
    Costed.within_foldlM _ _ (fun T m _ => by
      have := Costed.within_foldlM (fun _ => 1) (List.range (m + 1))
        (fun T n _ => Costed.within_step (Function.update T m
          (Function.update (T m) n (qEntry T m n)))) T
      simpa using this) _
  refine hw.steps_le.trans ?_
  have := List.sum_le_length_nsmul ((List.range (M + 1)).map fun m => m + 1) (M + 1)
    (fun x hx => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      have := List.mem_range.1 hm
      omega)
  simpa [sq] using this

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

/-- Every partition onto the groups has arrays that hold it, for adjacency lists of `A`.

Proof: the half-edges of group `t` listed node by node, `(x, m)` for the nodes `x` of `t` and `m`
below the length of the adjacency list of `x`, a list without repetition of `e_t` entries; the
position of a half-edge is its index in the list of its group. -/
theorem GroupStats.exists_represents (adj : Fin N → List (Fin N)) (A : Fin N → Fin N → ℕ)
    (hadj : ∀ i j, (adj i).count j = A i j) (b : Fin N → Fin B) (hb : Function.Surjective b) :
    ∃ st : GroupStats N B, st.Represents adj A b := by
  classical
  -- the half-edges of group `t`, node by node
  let stubList : Fin B → List (Fin N × ℕ) := fun t =>
    ((List.finRange N).filter fun x => decide (b x = t)).flatMap
      fun x => (List.range (adj x).length).map fun m => (x, m)
  have hmem : ∀ t x m, (x, m) ∈ stubList t ↔ b x = t ∧ m < (adj x).length := by
    intro t x m
    simp only [stubList, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨y, hy, m', hm', rfl, rfl⟩
      exact ⟨hy, hm'⟩
    · rintro ⟨hx, hm⟩
      exact ⟨x, hx, m, hm, rfl, rfl⟩
  have hnd : ∀ t, (stubList t).Nodup := by
    intro t
    refine List.nodup_flatMap.2 ⟨fun x _ => (List.nodup_range).map fun m m' h => by
      simpa using h, ?_⟩
    refine List.Pairwise.filter _ ?_
    refine (List.nodup_finRange N).imp fun {x y} hxy => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
    rintro _ ⟨m, -, rfl⟩ ⟨m', -, h⟩
    exact hxy (Prod.ext_iff.1 h).1.symm
  have hlen : ∀ t, (stubList t).length = edgeTotal (blockEdges A b) t := by
    intro t
    have hdeg : ∀ x, (adj x).length = degree A x := fun x => by
      rw [degree]
      simp_rw [← hadj x]
      have := Multiset.sum_count_eq_card (s := univ)
        (m := ((adj x : List (Fin N)) : Multiset (Fin N))) (by simp)
      simpa using this.symm
    have hfilter : ∀ (l : List (Fin N)) (f : Fin N → ℕ),
        ((l.filter fun x => decide (b x = t)).map f).sum =
          (l.map fun x => if b x = t then f x else 0).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons y l ih =>
        rw [List.filter_cons]
        by_cases hy : b y = t <;> simp [hy, ih]
    rw [List.length_flatMap, edgeTotal_blockEdges_eq_degreeTotal, degreeTotal, sum_filter,
      Fin.sum_univ_def]
    simp only [List.length_map, List.length_range, hdeg]
    exact hfilter (List.finRange N) (degree A)
  refine ⟨⟨blockEdges A b, edgeTotal (blockEdges A b), blockSize b, degreeCount (degree A) b,
    fun t u => (stubList t).getD u ((hb t).choose, 0), fun x m => (stubList (b x)).idxOf (x, m),
    fun _ => 0⟩, rfl, rfl, rfl, rfl, rfl, fun t u hu => ?_, fun x m hm => ?_⟩
  · dsimp only at hu ⊢
    rw [← hlen] at hu
    rw [List.getD_eq_getElem _ _ hu]
    have hin : ((stubList t)[u].1, (stubList t)[u].2) ∈ stubList t := List.getElem_mem hu
    obtain ⟨hx, hm⟩ := (hmem t _ _).1 hin
    refine ⟨hx, hm, ?_⟩
    rw [hx]
    exact (hnd t).idxOf_getElem u hu
  · dsimp only
    have hin : (x, m) ∈ stubList (b x) := (hmem _ _ _).2 ⟨rfl, hm⟩
    have hlt := List.idxOf_lt_length_of_mem hin
    refine ⟨by rw [← hlen]; exact hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_idxOf hlt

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

/-- One entry of the scan. -/
private def scanStep (b : Fin N → Fin B) (i : Fin N) (sc : Scan B) (j : Fin N) : Scan B :=
  if j = i then { sc with loops := sc.loops + 1, deg := sc.deg + 1 }
  else
    { sc with
      toGroup := Function.update sc.toGroup (b j) (sc.toGroup (b j) + 1)
      groups := if sc.toGroup (b j) = 0 then b j :: sc.groups else sc.groups
      deg := sc.deg + 1 }

/-- The scan returns the fold of `scanStep`, in one step per entry. -/
private theorem scanNeighbours_runs (scratch : Fin B → ℕ) (b : Fin N → Fin B) (i : Fin N)
    (adj : List (Fin N)) :
    (scanNeighbours scratch b i adj).Runs (adj.foldl (scanStep b i) ⟨scratch, 0, [], 0⟩)
      adj.length :=
  (Costed.runs_foldlM (fun _ => 1) adj (fun _ _ _ => Costed.runs_step _) _).mono (by simp)

/-- The scan counts the entries, and enters at most one group per entry. -/
private theorem scanStep_fold_length (b : Fin N → Fin B) (i : Fin N) (l : List (Fin N))
    (sc : Scan B) : (l.foldl (scanStep b i) sc).deg = sc.deg + l.length ∧
      (l.foldl (scanStep b i) sc).groups.length ≤ sc.groups.length + l.length := by
  induction l generalizing sc with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (scanStep b i sc j)
    have hdeg : (scanStep b i sc j).deg = sc.deg + 1 := by
      unfold scanStep; split_ifs <;> rfl
    have hgr : (scanStep b i sc j).groups.length ≤ sc.groups.length + 1 := by
      unfold scanStep; split_ifs <;> simp
    simp only [List.length_cons]
    constructor <;> omega

/-- The scan of a list of `k` entries returns the degree `k` and at most `k` groups. -/
private theorem scan_value_length (scratch : Fin B → ℕ) (b : Fin N → Fin B) (i : Fin N)
    (adj : List (Fin N)) :
    (adj.foldl (scanStep b i) ⟨scratch, 0, [], 0⟩).deg = adj.length ∧
      (adj.foldl (scanStep b i) ⟨scratch, 0, [], 0⟩).groups.length ≤ adj.length := by
  have := scanStep_fold_length b i adj ⟨scratch, 0, [], 0⟩
  simpa using this

private theorem clearScratch_within (sc : Scan B) : (clearScratch sc).Within sc.groups.length :=
  (Costed.within_foldlM (fun _ => 1) _ (fun _ _ _ => Costed.within_step _) _).mono (by simp)

/-- What a scan computes, from arrays where the groups listed are those of nonzero count, each
once: the counts grow by the entries of each group other than `i`, the self-loop entries by those
of `i`, and the groups listed stay those of nonzero count, each once. -/
private theorem scanStep_fold_spec (b : Fin N → Fin B) (i : Fin N) (l : List (Fin N))
    (sc : Scan B) (hnd : sc.groups.Nodup) (hmem : ∀ t, t ∈ sc.groups ↔ sc.toGroup t ≠ 0) :
    (∀ t, (l.foldl (scanStep b i) sc).toGroup t =
      sc.toGroup t + (l.filter fun j => j ≠ i ∧ b j = t).length) ∧
    (l.foldl (scanStep b i) sc).loops = sc.loops + l.count i ∧
    (l.foldl (scanStep b i) sc).groups.Nodup ∧
    ∀ t, t ∈ (l.foldl (scanStep b i) sc).groups ↔ (l.foldl (scanStep b i) sc).toGroup t ≠ 0 := by
  induction l generalizing sc with
  | nil => simpa using ⟨hnd, hmem⟩
  | cons j l ih =>
    rw [List.foldl_cons]
    have h1 : (scanStep b i sc j).groups.Nodup ∧
        ∀ t, t ∈ (scanStep b i sc j).groups ↔ (scanStep b i sc j).toGroup t ≠ 0 := by
      unfold scanStep
      split_ifs with hj h0
      · exact ⟨hnd, hmem⟩
      · refine ⟨List.nodup_cons.2 ⟨fun h => (hmem _).1 h h0, hnd⟩, fun t => ?_⟩
        by_cases ht : t = b j
        · subst ht
          simp
        · simp [ht, hmem]
      · refine ⟨hnd, fun t => ?_⟩
        by_cases ht : t = b j
        · subst ht
          simp [(hmem _).2 h0]
        · simp [Function.update_of_ne ht, hmem]
    obtain ⟨ha, hb, hc, hd⟩ := ih (scanStep b i sc j) h1.1 h1.2
    refine ⟨fun t => ?_, ?_, hc, hd⟩
    · rw [ha]
      unfold scanStep
      by_cases hj : j = i
      · simp [hj]
      · by_cases ht : b j = t
        · subst ht
          simp [hj]
          omega
        · simp [hj, ht, Function.update_of_ne (Ne.symm ht)]
    · rw [hb]
      unfold scanStep
      by_cases hj : j = i
      · subst hj
        simp
        omega
      · simp [hj]

/-- The entries of a list with a property number the sum of their counts. -/
private theorem costs_length_filter (l : List (Fin N)) (p : Fin N → Prop) [DecidablePred p] :
    (l.filter fun j => decide (p j)).length = ∑ j with p j, l.count j := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.filter_cons]
    simp only [List.count_cons, sum_add_distrib]
    rw [← ih]
    by_cases hx : p x
    · simp [hx]
    · simp [hx]

/-- The number `c_t = ∑_{j ≠ i, b_j = t} A_ij` of edges from `i` to the other nodes of group `t`. -/
private def costsCount (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N) (t : Fin B) : ℕ :=
  ∑ j with j ≠ i ∧ b j = t, A i j

/-- What the scan of the adjacency list of `i` computes, from a zero scratch array: the counts
`c_t`, the self-loop entries `A_ii`, the degree `k_i`, and the groups of nonzero count, each
once. -/
private theorem scan_spec (A : Fin N → Fin N → ℕ) (adj : List (Fin N)) (b : Fin N → Fin B)
    (i : Fin N) (hadj : ∀ j, adj.count j = A i j) :
    (adj.foldl (scanStep b i) ⟨fun _ => 0, 0, [], 0⟩).toGroup = costsCount A b i ∧
    (adj.foldl (scanStep b i) ⟨fun _ => 0, 0, [], 0⟩).loops = A i i ∧
    (adj.foldl (scanStep b i) ⟨fun _ => 0, 0, [], 0⟩).deg = degree A i ∧
    (adj.foldl (scanStep b i) ⟨fun _ => 0, 0, [], 0⟩).groups.Nodup ∧
    ∀ t, t ∈ (adj.foldl (scanStep b i) ⟨fun _ => 0, 0, [], 0⟩).groups ↔ costsCount A b i t ≠ 0 := by
  obtain ⟨ha, hb, hc, hd⟩ := scanStep_fold_spec b i adj ⟨fun _ => 0, 0, [], 0⟩ List.nodup_nil
    (fun t => by simp)
  have hcount : (adj.foldl (scanStep b i) ⟨fun _ => 0, 0, [], 0⟩).toGroup = costsCount A b i := by
    funext t
    rw [ha, costsCount, zero_add, costs_length_filter]
    exact sum_congr rfl fun j _ => hadj j
  have hdeg : (adj.foldl (scanStep b i) ⟨fun _ => 0, 0, [], 0⟩).deg = degree A i := by
    rw [(scan_value_length (fun _ => 0) b i adj).1, degree]
    simp_rw [← hadj]
    have := Multiset.sum_count_eq_card (s := univ) (m := ((adj : List (Fin N)) : Multiset (Fin N)))
      (by simp)
    simpa using this.symm
  refine ⟨hcount, by rw [hb, hadj]; simp, hdeg, hc, fun t => ?_⟩
  rw [hd, hcount]

/-- The edge counts between groups split by the node `i`: the pairs of other nodes, the edges
from `i` to the other nodes, and the self-loops of `i`. -/
private theorem costs_blockEdges_split (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (i : Fin N) (t u : Fin B) :
    blockEdges A b t u = (∑ x ∈ ({i}ᶜ : Finset (Fin N)), ∑ y ∈ ({i}ᶜ : Finset (Fin N)),
        if b x = t ∧ b y = u then A x y else 0) +
      ((if b i = t then costsCount A b i u else 0) + (if b i = u then costsCount A b i t else 0) +
        (if b i = t ∧ b i = u then A i i else 0)) := by
  have h0 : blockEdges A b t u = ∑ x, ∑ y, if b x = t ∧ b y = u then A x y else 0 := by
    simp only [blockEdges, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · exact sum_congr rfl fun y _ => by simp [hx]
    · simp [hx]
  rw [h0, Fintype.sum_eq_add_sum_compl i (fun x => ∑ y, if b x = t ∧ b y = u then A x y else 0)]
  have h1 : ∀ x, ∑ y, (if b x = t ∧ b y = u then A x y else 0) =
      (if b x = t ∧ b i = u then A x i else 0) +
        ∑ y ∈ ({i}ᶜ : Finset (Fin N)), if b x = t ∧ b y = u then A x y else 0 :=
    fun x => Fintype.sum_eq_add_sum_compl i (fun y => if b x = t ∧ b y = u then A x y else 0)
  simp_rw [h1, sum_add_distrib]
  have h2 : ∑ y ∈ ({i}ᶜ : Finset (Fin N)), (if b i = t ∧ b y = u then A i y else 0) =
      if b i = t then costsCount A b i u else 0 := by
    split_ifs with h
    · rw [costsCount, sum_filter, ← sum_subset (subset_univ ({i}ᶜ : Finset (Fin N)))
        (fun y _ hy => by simp only [mem_compl, mem_singleton, not_not] at hy; simp [hy])]
      refine sum_congr rfl fun y hy => ?_
      simp only [mem_compl, mem_singleton] at hy
      simp [h, hy]
    · exact sum_eq_zero fun y _ => by simp [h]
  have h3 : ∑ x ∈ ({i}ᶜ : Finset (Fin N)), (if b x = t ∧ b i = u then A x i else 0) =
      if b i = u then costsCount A b i t else 0 := by
    split_ifs with h
    · rw [costsCount, sum_filter, ← sum_subset (subset_univ ({i}ᶜ : Finset (Fin N)))
        (fun y _ hy => by simp only [mem_compl, mem_singleton, not_not] at hy; simp [hy])]
      refine sum_congr rfl fun y hy => ?_
      simp only [mem_compl, mem_singleton] at hy
      simp [h, hy, hA.1 y i]
    · exact sum_eq_zero fun y _ => by simp [h]
  rw [h2, h3]
  ring

/-- Moving node `i` to `s` leaves the pairs of other nodes and the counts `c_t` as they are. -/
private theorem costs_split_update (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N)
    (s : Fin B) :
    (∀ t u, (∑ x ∈ ({i}ᶜ : Finset (Fin N)), ∑ y ∈ ({i}ᶜ : Finset (Fin N)),
        if Function.update b i s x = t ∧ Function.update b i s y = u then A x y else 0) =
      ∑ x ∈ ({i}ᶜ : Finset (Fin N)), ∑ y ∈ ({i}ᶜ : Finset (Fin N)),
        if b x = t ∧ b y = u then A x y else 0) ∧
    costsCount A (Function.update b i s) i = costsCount A b i := by
  refine ⟨fun t u => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_, ?_⟩
  · simp only [mem_compl, mem_singleton] at hx hy
    rw [Function.update_of_ne hx, Function.update_of_ne hy]
  · funext t
    unfold costsCount
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hj, h⟩
      exact ⟨hj, by rwa [Function.update_of_ne hj] at h⟩
    · rintro ⟨hj, h⟩
      exact ⟨hj, by rwa [Function.update_of_ne hj]⟩

/-- The edge counts after moving node `i` from `b i` to `s`: the identity of the two splits. -/
private theorem costs_blockEdges_move (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (i : Fin N) (s : Fin B) (t u : Fin B) :
    blockEdges A (Function.update b i s) t u +
        ((if b i = t then costsCount A b i u else 0) + (if b i = u then costsCount A b i t else 0) +
          (if b i = t ∧ b i = u then A i i else 0)) =
      blockEdges A b t u +
        ((if s = t then costsCount A b i u else 0) + (if s = u then costsCount A b i t else 0) +
          (if s = t ∧ s = u then A i i else 0)) := by
  rw [costs_blockEdges_split A hA b i t u, costs_blockEdges_split A hA _ i t u,
    (costs_split_update A b i s).1, (costs_split_update A b i s).2, Function.update_self]
  ring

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

private theorem pairDelta_within (tab : LogTables) (st : GroupStats N B) (r s : Fin B)
    (sc : Scan B) : (pairDelta tab st r s sc).Within (3 + sc.groups.length) := by
  unfold pairDelta
  refine ((Costed.within_step _).bind fun _ => (Costed.within_step _).bind fun _ =>
    (Costed.within_step _).bind fun _ =>
      Costed.within_foldlM (fun _ => 1) _ (fun _ _ _ => Costed.within_step _) _).mono ?_
  simp
  omega

private theorem groupDelta_within (kind : DegreePriorKind) (tab : LogTables) (st : GroupStats N B)
    (r s : Fin B) (k : ℕ) : (groupDelta kind tab st r s k).Within 3 := by
  unfold groupDelta
  exact ((Costed.within_step _).bind fun _ => (Costed.within_step _).bind fun _ =>
    (Costed.within_step _).bind fun _ => Costed.within_pure _).mono (by omega)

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

/-! ### The change of the log-joint, term by term -/

/-- A sum over a group after moving node `i` to `s`: node `i` leaves `b i` and joins `s`. -/
private theorem costs_sum_update (b : Fin N → Fin B) (i : Fin N) (s t : Fin B) (w : Fin N → ℕ) :
    (∑ x with Function.update b i s x = t, w x) + (if b i = t then w i else 0) =
      (∑ x with b x = t, w x) + (if s = t then w i else 0) := by
  simp only [sum_filter]
  rw [Fintype.sum_eq_add_sum_compl i,
      Fintype.sum_eq_add_sum_compl i (fun x => if b x = t then w x else 0),
    Function.update_self]
  have : ∑ x ∈ ({i}ᶜ : Finset (Fin N)), (if Function.update b i s x = t then w x else 0) =
      ∑ x ∈ ({i}ᶜ : Finset (Fin N)), (if b x = t then w x else 0) :=
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (by simpa using hx)]
  rw [this]
  split_ifs <;> omega

/-- The sizes, the numbers of half-edges and the degree counts of the groups after moving node `i`
from `b i` to `s`. -/
private theorem costs_stats_update (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N)
    (s t : Fin B) :
    blockSize (Function.update b i s) t + (if b i = t then 1 else 0) =
        blockSize b t + (if s = t then 1 else 0) ∧
      edgeTotal (blockEdges A (Function.update b i s)) t + (if b i = t then degree A i else 0) =
        edgeTotal (blockEdges A b) t + (if s = t then degree A i else 0) ∧
      ∀ d, degreeCount (degree A) (Function.update b i s) t d +
          (if b i = t ∧ degree A i = d then 1 else 0) =
        degreeCount (degree A) b t d + (if s = t ∧ degree A i = d then 1 else 0) := by
  refine ⟨?_, ?_, fun d => ?_⟩
  · have := costs_sum_update b i s t (fun _ => 1)
    rw [blockSize, blockSize, card_eq_sum_ones, card_eq_sum_ones]
    exact this
  · rw [edgeTotal_blockEdges_eq_degreeTotal, edgeTotal_blockEdges_eq_degreeTotal]
    exact costs_sum_update b i s t (degree A)
  · have := costs_sum_update b i s t (fun x => if degree A x = d then 1 else 0)
    simp only [degreeCount, card_filter] at this ⊢
    simp only [sum_filter] at this
    rw [show (∑ x, if Function.update b i s x = t ∧ degree A x = d then 1 else 0) =
        ∑ x, if Function.update b i s x = t then (if degree A x = d then 1 else 0) else 0 from
          sum_congr rfl fun x _ => by split_ifs <;> simp_all,
      show (∑ x, if b x = t ∧ degree A x = d then 1 else 0) =
        ∑ x, if b x = t then (if degree A x = d then 1 else 0) else 0 from
          sum_congr rfl fun x _ => by split_ifs <;> simp_all]
    convert this using 2 <;> split_ifs <;> simp_all

/-- The terms of the log-joint indexed by the pairs of groups:
`∑_{t<u} ln e_tu! + ∑_t ln e_tt!!`. -/
private noncomputable def costsPairLog (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) : ℝ :=
  ∑ t, ∑ u ∈ Ioi t, Real.log ((blockEdges A b t u)! : ℝ) +
    ∑ t, Real.log ((blockEdges A b t t)‼ : ℝ)

/-- The terms of the prior of the degrees indexed by group `t`. -/
private noncomputable def costsDegLog (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (t : Fin B) : ℝ :=
  match kind with
  | .ndc => Real.log ((edgeTotal (blockEdges A b) t)! : ℝ) -
      edgeTotal (blockEdges A b) t * Real.log (blockSize b t)
  | .uniform => -Real.log (Nat.multichoose (blockSize b t) (edgeTotal (blockEdges A b) t) : ℝ)
  | .distributed => ∑ d ∈ range (∑ x, degree A x + 1),
      Real.log ((degreeCount (degree A) b t d)! : ℝ) - Real.log ((blockSize b t)! : ℝ) -
        Real.log (restrictedPartitionCount (edgeTotal (blockEdges A b) t) (blockSize b t) : ℝ)

/-- The terms of the log-joint indexed by group `t`: `-ln e_t!` of Eq. (3), `ln n_t!` of Eq. (23)
and those of the prior of the degrees. -/
private noncomputable def costsGroupLog (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (t : Fin B) : ℝ :=
  -Real.log ((edgeTotal (blockEdges A b) t)! : ℝ) + Real.log ((blockSize b t)! : ℝ) +
    costsDegLog kind A b t

/-- The terms of the log-joint that do not depend on the partition into `B` groups. -/
private noncomputable def costsConst (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ) (B : ℕ) :
    ℝ :=
  Real.log (xi A) - Real.log (N ! : ℝ) - Real.log ((N - 1).choose (B - 1) : ℝ) - Real.log N -
    match kind with
    | .ndc => ∑ x, Real.log ((degree A x)! : ℝ)
    | _ => 0

/-- `ln Ω(e)` term by term. -/
private theorem costs_log_omega (e : Fin B → Fin B → ℕ) :
    Real.log (omega e) = ∑ t, Real.log ((edgeTotal e t)! : ℝ) -
      (∑ t, ∑ u ∈ Ioi t, Real.log ((e t u)! : ℝ) + ∑ t, Real.log ((e t t)‼ : ℝ)) := by
  have h1 : ∀ m : ℕ, ((m)! : ℝ) ≠ 0 := fun m => by positivity
  have h2 : ∀ m : ℕ, ((m)‼ : ℝ) ≠ 0 := fun m => by exact_mod_cast (Nat.doubleFactorial_pos m).ne'
  rw [omega, Real.log_div (prod_ne_zero_iff.2 fun t _ => h1 _)
      (mul_ne_zero (prod_ne_zero_iff.2 fun t _ => prod_ne_zero_iff.2 fun u _ => h1 _)
        (prod_ne_zero_iff.2 fun t _ => h2 _)),
    Real.log_mul (prod_ne_zero_iff.2 fun t _ => prod_ne_zero_iff.2 fun u _ => h1 _)
      (prod_ne_zero_iff.2 fun t _ => h2 _),
    Real.log_prod fun t _ => h1 _, Real.log_prod fun t _ => h2 _,
    Real.log_prod fun t _ => prod_ne_zero_iff.2 fun u _ => h1 _]
  simp_rw [Real.log_prod fun u _ => h1 _]

/-- The degree counts of a group vanish above its number of half-edges. -/
private theorem costs_degreeCount_eq_zero (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (t : Fin B)
    {d : ℕ} (hd : edgeTotal (blockEdges A b) t < d) : degreeCount (degree A) b t d = 0 := by
  rw [degreeCount, card_eq_zero, filter_eq_empty_iff]
  rintro x - ⟨hx, rfl⟩
  have : degree A x ≤ edgeTotal (blockEdges A b) t := by
    rw [edgeTotal_blockEdges_eq_degreeTotal, degreeTotal]
    exact single_le_sum (f := degree A) (fun _ _ => Nat.zero_le _) (by simp [hx])
  omega

/-- The log-joint of the bottom level, term by term: a constant, the terms of the pairs of
groups and those of the groups. -/
private theorem costs_log_bottomFactor (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (hA : IsAdj A) (b : Fin N → Fin B) (hb : Function.Surjective b) (hN : 1 ≤ N) :
    Real.log (bottomFactor kind A b) =
      costsConst kind A B + costsPairLog A b + ∑ t, costsGroupLog kind A b t := by
  have hn := blockSize_pos_of_surjective hb
  have hL : likelihood (degree A) (blockEdges A b) b A = xi A / omega (blockEdges A b) := by
    rw [equation3, ite_eq_left ⟨hA, rfl, rfl⟩]
  have homega : 0 < omega (blockEdges A b) := by
    unfold omega
    have : ∀ m : ℕ, (0 : ℝ) < ((m)‼ : ℝ) := fun m => by exact_mod_cast Nat.doubleFactorial_pos m
    exact div_pos (prod_pos fun t _ => by positivity)
      (mul_pos (prod_pos fun t _ => prod_pos fun u _ => by positivity) (prod_pos fun t _ => this _))
  have hLpos : 0 < xi A / omega (blockEdges A b) := div_pos (zero_lt_xi A) homega
  have hD := degreePrior_pos_of_surjective kind hb (degreesFit_blockEdges A b)
  have hP := partitionPrior_pos_of_surjective hb hN
  have hfact : ∀ m : ℕ, ((m)! : ℝ) ≠ 0 := fun m => by positivity
  have hBN : B ≤ N := by simpa using Fintype.card_le_of_surjective b hb
  have hB : 0 < B := Fin.pos (b ⟨0, hN⟩)
  rw [bottomFactor, Real.log_mul (mul_pos (hL ▸ hLpos) hD).ne' hP.ne',
    Real.log_mul (hL ▸ hLpos).ne' hD.ne', hL, Real.log_div (zero_lt_xi A).ne' homega.ne',
    costs_log_omega]
  -- the partition prior
  have hPlog : Real.log (partitionPrior b) = ∑ t, Real.log ((blockSize b t)! : ℝ) -
      Real.log (N ! : ℝ) - Real.log ((N - 1).choose (B - 1) : ℝ) - Real.log N := by
    have hC : ((N - 1).choose (B - 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [partitionPrior, ite_eq_left hb, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) hC, Real.log_div (prod_ne_zero_iff.2 fun t _ => hfact _)
        (hfact _), Real.log_prod fun t _ => hfact _]
  -- the prior of the degrees
  have hDlog : Real.log (degreePrior kind (blockEdges A b) b (degree A)) =
      ∑ t, costsDegLog kind A b t -
        match kind with
        | .ndc => ∑ x, Real.log ((degree A x)! : ℝ)
        | _ => 0 := by
    unfold degreePrior
    rw [ite_eq_left (degreesFit_blockEdges A b)]
    cases kind with
    | ndc =>
      dsimp only
      have hnr : ∀ t, (blockSize b t : ℝ) ≠ 0 := fun t => by exact_mod_cast (hn t).ne'
      rw [Real.log_prod fun t _ => div_ne_zero (hfact _) (mul_ne_zero (pow_ne_zero _ (hnr t))
        (prod_ne_zero_iff.2 fun x _ => hfact _))]
      have hsplit : ∀ t, Real.log (((edgeTotal (blockEdges A b) t)! : ℝ) /
          ((blockSize b t : ℝ) ^ edgeTotal (blockEdges A b) t *
            ∏ x with b x = t, ((degree A x)! : ℝ))) =
          costsDegLog .ndc A b t - ∑ x with b x = t, Real.log ((degree A x)! : ℝ) := by
        intro t
        rw [Real.log_div (hfact _) (mul_ne_zero (pow_ne_zero _ (hnr t))
          (prod_ne_zero_iff.2 fun x _ => hfact _)), Real.log_mul (pow_ne_zero _ (hnr t))
          (prod_ne_zero_iff.2 fun x _ => hfact _), Real.log_pow, Real.log_prod fun x _ => hfact _,
          costsDegLog]
        ring
      simp_rw [hsplit, sum_sub_distrib]
      rw [sum_fiberwise univ b (fun x => Real.log ((degree A x)! : ℝ))]
    | uniform =>
      dsimp only
      rw [Real.log_prod fun t _ => inv_ne_zero
        (by exact_mod_cast (Nat.multichoose_pos (hn t) _).ne')]
      simp only [Real.log_inv, costsDegLog, sub_zero]
    | distributed =>
      dsimp only
      have hq : ∀ t, (restrictedPartitionCount (edgeTotal (blockEdges A b) t) (blockSize b t) : ℝ)
          ≠ 0 := fun t => by exact_mod_cast (restrictedPartitionCount_pos_of_pos _ (hn t)).ne'
      rw [Real.log_prod fun t _ => div_ne_zero (div_ne_zero (prod_ne_zero_iff.2 fun d _ => hfact _)
        (hfact _)) (hq t), sub_zero]
      refine sum_congr rfl fun t _ => ?_
      rw [Real.log_div (div_ne_zero (prod_ne_zero_iff.2 fun d _ => hfact _) (hfact _)) (hq t),
        Real.log_div (prod_ne_zero_iff.2 fun d _ => hfact _) (hfact _),
        Real.log_prod fun d _ => hfact _, costsDegLog]
      congr 2
      refine sum_subset (range_subset_range.2 ?_) (fun d hd hd' => ?_)
      · have : edgeTotal (blockEdges A b) t ≤ ∑ x, degree A x := by
          rw [edgeTotal_blockEdges_eq_degreeTotal, degreeTotal]
          exact sum_le_sum_of_subset (filter_subset _ _)
        omega
      · simp only [mem_range, not_lt] at hd'
        rw [costs_degreeCount_eq_zero A b t (by omega)]
        simp
  rw [hPlog, hDlog]
  simp only [costsConst, costsPairLog, costsGroupLog, sum_add_distrib, sum_neg_distrib]
  cases kind <;> ring

/-- For a partition that keeps the edge counts of the level above, the prior of the hierarchy
above does not change. -/
private theorem costs_hierarchyPrior_keeps (E : ℕ) {A : Fin N → Fin N → ℕ} (hA : IsAdj A)
    {b b' : Fin N → Fin B} (h : Hierarchy B) (hk : KeepsNextLevel A b b' h) :
    hierarchyPrior E (blockEdges A b') h = hierarchyPrior E (blockEdges A b) h := by
  cases h with
  | top =>
    have h1 : ∀ d : Fin N → Fin 1, blockEdges A d 0 0 = ∑ i, ∑ j, A i j := fun d => by
      rw [← sum_sum_blockEdges A d]
      simp
    simp only [hierarchyPrior, h1]
  | step hn c rest =>
    simp only [KeepsNextLevel] at hk
    have hS : multigraphSBM (blockEdges A b') c = multigraphSBM (blockEdges A b) c := by
      unfold multigraphSBM
      rw [ite_eq_left (isAdj_blockEdges_of_isAdj hA b'),
          ite_eq_left (isAdj_blockEdges_of_isAdj hA b),
        hk]
    rw [hierarchyPrior, hierarchyPrior, hk, hS]

/-- A sum over the pairs `t < u` of a symmetric function that vanishes off the pairs that meet
`r` or `s`. -/
private theorem costs_sum_pairs_support (D : Fin B → Fin B → ℝ) (hD : ∀ t u, D t u = D u t)
    {r s : Fin B} (hrs : r ≠ s)
    (hsupp : ∀ t u, t ∉ ({r, s} : Finset (Fin B)) → u ∉ ({r, s} : Finset (Fin B)) → D t u = 0) :
    ∑ t, ∑ u ∈ Ioi t, D t u = D r s + ∑ u ∈ ({r, s} : Finset (Fin B))ᶜ, (D r u + D s u) := by
  set R : Finset (Fin B) := {r, s}
  have hhalf := Fin.sum_lt_add_half_diag hD
  simp only [filter_lt_eq_Ioi] at hhalf
  have hdiag : ∑ t, D t t = D r r + D s s := by
    rw [← sum_subset (subset_univ R) (fun t _ ht => hsupp t t ht ht), sum_pair hrs]
  have hrow : ∀ t, ∑ u, D t u = ∑ u ∈ R, D t u + ∑ u ∈ Rᶜ, D t u :=
    fun t => (sum_add_sum_compl R _).symm
  have hall : ∑ t, ∑ u, D t u = D r r + D r s + D s r + D s s +
      ∑ u ∈ Rᶜ, (D r u + D s u) + ∑ t ∈ Rᶜ, (D t r + D t s) := by
    rw [← sum_add_sum_compl R (fun t => ∑ u, D t u)]
    simp_rw [hrow]
    rw [sum_add_distrib, sum_add_distrib, sum_pair hrs, sum_pair hrs, sum_pair hrs]
    have h0 : ∑ t ∈ Rᶜ, ∑ u ∈ Rᶜ, D t u = 0 :=
      sum_eq_zero fun t ht => sum_eq_zero fun u hu => hsupp t u (mem_compl.1 ht) (mem_compl.1 hu)
    have h1 : ∑ t ∈ Rᶜ, ∑ u ∈ R, D t u = ∑ t ∈ Rᶜ, (D t r + D t s) :=
      sum_congr rfl fun t _ => sum_pair hrs
    rw [h0, h1, sum_pair hrs, ← sum_add_distrib]
    ring
  have hsym : ∑ t ∈ Rᶜ, (D t r + D t s) = ∑ u ∈ Rᶜ, (D r u + D s u) :=
    sum_congr rfl fun t _ => by rw [hD t r, hD t s]
  rw [hall, hsym, ← sum_div, hdiag, hD s r] at hhalf
  linarith

/-- A fold that adds the terms of the elements outside `p`, over a list without repetitions, is the
sum over the elements of the list outside `p`. -/
private theorem costs_foldl_add {β : Type*} [DecidableEq β] (p : β → Prop) [DecidablePred p]
    (X : β → ℝ) {l : List β} (hl : l.Nodup) (a : ℝ) :
    l.foldl (fun acc u => if p u then acc else acc + X u) a =
      a + ∑ u ∈ l.toFinset, if p u then 0 else X u := by
  rw [List.sum_toFinset _ hl]
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih (List.nodup_cons.1 hl).2, List.map_cons, List.sum_cons]
    split_ifs <;> ring

/-- `ln n! - ln (n - 1)! = ln n` for `n ≥ 1`. -/
private theorem costs_log_factorial_sub {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n ! : ℝ) - Real.log ((n - 1)! : ℝ) = Real.log n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  simp

/-- `ln ((n e)) = ln (n + e - 1)! - ln e! - ln (n - 1)!` for `n ≥ 1`. -/
private theorem costs_log_multichoose {n e : ℕ} (hn : 1 ≤ n) :
    Real.log (Nat.multichoose n e : ℝ) =
      Real.log ((n + e - 1)! : ℝ) - Real.log (e ! : ℝ) - Real.log ((n - 1)! : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show e ≤ n + e - 1 by omega)
  rw [show n + e - 1 - e = n - 1 by omega, ← Nat.multichoose_eq] at h
  have h' : (Nat.multichoose n e : ℝ) * (e ! : ℝ) * ((n - 1)! : ℝ) = ((n + e - 1)! : ℝ) := by
    exact_mod_cast h
  have hm : (0 : ℝ) < Nat.multichoose n e := by exact_mod_cast Nat.multichoose_pos (by omega) e
  rw [← h', Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity)]
  ring

/-- The edge counts after moving node `i` from `r = b i` to `s ≠ r`, entry by entry: the entries
of the other pairs of groups do not change, `e'_ru = e_ru - c_u`, `e'_su = e_su + c_u` for the other
groups `u`, `e'_rr = e_rr - 2c_r - A_ii`, `e'_ss = e_ss + 2c_s + A_ii` and
`e'_rs = e_rs - c_s + c_r`. -/
private theorem costs_entries_move (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (i : Fin N) (s : Fin B) (hs : b i ≠ s) :
    let e := blockEdges A b
    let e' := blockEdges A (Function.update b i s)
    let c := costsCount A b i
    (∀ t u, t ≠ b i → t ≠ s → u ≠ b i → u ≠ s → e' t u = e t u) ∧
    (∀ u, u ≠ b i → u ≠ s → e' (b i) u = e (b i) u - c u ∧ e' u (b i) = e u (b i) - c u ∧
      e' s u = e s u + c u ∧ e' u s = e u s + c u) ∧
    e' (b i) (b i) = e (b i) (b i) - 2 * c (b i) - A i i ∧
    e' s s = e s s + 2 * c s + A i i ∧
    e' (b i) s = e (b i) s - c s + c (b i) ∧ e' s (b i) = e s (b i) - c s + c (b i) := by
  dsimp only
  have hm := costs_blockEdges_move A hA b i s
  have hsp := costs_blockEdges_split A hA b i
  refine ⟨fun t u h1 h2 h3 h4 => ?_, fun u h1 h2 => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := hm t u
    simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, false_and, ite_false] at this
    simpa using this
  · have := hm (b i) u
    simp only [Ne.symm h1, Ne.symm h2, Ne.symm hs, and_false, ite_false, ite_true] at this
    have := hsp (b i) u
    simp only [Ne.symm h1, and_false, ite_false, ite_true] at this
    omega
  · have := hm u (b i)
    simp only [Ne.symm h1, Ne.symm h2, Ne.symm hs, false_and, and_false, ite_false,
        ite_true] at this
    have := hsp u (b i)
    simp only [Ne.symm h1, ite_false, ite_true, and_true] at this
    omega
  · have := hm s u
    simp only [Ne.symm h1, Ne.symm h2, hs, and_false, ite_false, ite_true] at this
    omega
  · have := hm u s
    simp only [Ne.symm h1, Ne.symm h2, hs, and_false, ite_false, ite_true,
      and_true] at this
    omega
  · have := hm (b i) (b i)
    simp only [Ne.symm hs, ite_false, ite_true, and_self] at this
    omega
  · have := hm s s
    simp only [hs, ite_false, ite_true, and_self] at this
    omega
  · have := hm (b i) s
    simp only [hs, Ne.symm hs, false_and, and_false, ite_false, ite_true] at this
    have := hsp (b i) s
    simp only [hs, and_false, ite_false, ite_true] at this
    omega
  · have := hm s (b i)
    simp only [hs, Ne.symm hs, and_false, ite_false, ite_true, and_true] at this
    have := hsp s (b i)
    simp only [hs, ite_false, ite_true, and_true] at this
    omega

private theorem pairDelta_gives (tab : LogTables) (st : GroupStats N B) (r s : Fin B)
    (sc : Scan B) : (pairDelta tab st r s sc).Gives
      (sc.groups.foldl (fun acc u => if u = r ∨ u = s then acc
        else acc + (tab.logFact (st.edges r u - sc.toGroup u) - tab.logFact (st.edges r u)) +
          (tab.logFact (st.edges s u + sc.toGroup u) - tab.logFact (st.edges s u)))
        ((tab.logDoubleFact (st.edges r r - 2 * sc.toGroup r - sc.loops) -
            tab.logDoubleFact (st.edges r r)) +
          (tab.logDoubleFact (st.edges s s + 2 * sc.toGroup s + sc.loops) -
            tab.logDoubleFact (st.edges s s)) +
          (tab.logFact (st.edges r s - sc.toGroup s + sc.toGroup r) -
            tab.logFact (st.edges r s)))) := by
  unfold pairDelta
  exact (Costed.gives_step _).bind ((Costed.gives_step _).bind ((Costed.gives_step _).bind
    (Costed.gives_foldlM _ (fun _ _ _ => Costed.gives_step _) _)))

/-- The change of the terms of the pairs of groups (`costsPairLog`) under a move of node `i` to
`s ≠ b i` is the value of `pairDelta`, from the arrays and the scan of `i`.

Proof: by the entries of `costs_entries_move`, the terms of the pairs that meet neither `b i` nor
`s` do not change (`costs_sum_pairs_support`), and those of `b i` or `s` with a group `u` that holds
no neighbour of `i` do not change either, `c_u` being `0`. -/
private theorem costs_pairLog_move (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (i : Fin N) (s : Fin B) (hs : b i ≠ s) (tab : LogTables) (htab : tab.Correct)
    (st : GroupStats N B) (hst : st.edges = blockEdges A b) (sc : Scan B)
    (hsc : sc.toGroup = costsCount A b i) (hloops : sc.loops = A i i) (hnd : sc.groups.Nodup)
    (hmem : ∀ t, t ∈ sc.groups ↔ costsCount A b i t ≠ 0) :
    (pairDelta tab st (b i) s sc).value =
      costsPairLog A (Function.update b i s) - costsPairLog A b := by
  obtain ⟨hlf, hldf, -⟩ := htab
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := costs_entries_move A hA b i s hs
  set e := blockEdges A b with he
  set e' := blockEdges A (Function.update b i s) with he'
  set c := costsCount A b i with hc
  set r := b i with hr
  set R : Finset (Fin B) := {r, s} with hR
  have hsymm : ∀ t u, e t u = e u t := (isAdj_blockEdges_of_isAdj hA b).1
  have hsymm' : ∀ t u, e' t u = e' u t := (isAdj_blockEdges_of_isAdj hA _).1
  set D : Fin B → Fin B → ℝ := fun t u => Real.log ((e' t u)! : ℝ) - Real.log ((e t u)! : ℝ)
    with hD
  have hDsymm : ∀ t u, D t u = D u t := fun t u => by simp only [hD, hsymm t u, hsymm' t u]
  have hDsupp : ∀ t u, t ∉ R → u ∉ R → D t u = 0 := fun t u ht hu => by
    simp only [hR, mem_insert, mem_singleton, not_or] at ht hu
    simp only [hD, h1 t u ht.1 ht.2 hu.1 hu.2, sub_self]
  -- the pairs `t < u`
  have hpairs : ∑ t, ∑ u ∈ Ioi t, (Real.log ((e' t u)! : ℝ) - Real.log ((e t u)! : ℝ)) =
      D r s + ∑ u ∈ Rᶜ, (D r u + D s u) := costs_sum_pairs_support D hDsymm hs hDsupp
  -- the diagonal
  have hdiag : ∑ t, (Real.log ((e' t t)‼ : ℝ) - Real.log ((e t t)‼ : ℝ)) =
      (Real.log ((e' r r)‼ : ℝ) - Real.log ((e r r)‼ : ℝ)) +
        (Real.log ((e' s s)‼ : ℝ) - Real.log ((e s s)‼ : ℝ)) := by
    rw [← sum_subset (subset_univ R) (fun t _ ht => by
      simp only [hR, mem_insert, mem_singleton, not_or] at ht
      rw [h1 t t ht.1 ht.2 ht.1 ht.2, sub_self]), sum_pair hs]
  have hlhs : costsPairLog A (Function.update b i s) - costsPairLog A b =
      D r s + ∑ u ∈ Rᶜ, (D r u + D s u) +
        ((Real.log ((e' r r)‼ : ℝ) - Real.log ((e r r)‼ : ℝ)) +
          (Real.log ((e' s s)‼ : ℝ) - Real.log ((e s s)‼ : ℝ))) := by
    rw [← hpairs, ← hdiag]
    simp only [costsPairLog, ← he, ← he', sum_sub_distrib]
    ring
  rw [hlhs, (pairDelta_gives tab st r s sc).value_eq, hst, hsc, hloops]
  rw [show (fun acc u => if u = r ∨ u = s then acc
      else acc + (tab.logFact (e r u - c u) - tab.logFact (e r u)) +
        (tab.logFact (e s u + c u) - tab.logFact (e s u))) =
      (fun acc u => if u = r ∨ u = s then acc else acc + (D r u + D s u)) from by
    funext acc u
    split_ifs with hu
    · rfl
    · simp only [not_or] at hu
      rw [hlf, hlf, hlf, hlf, ← (h2 u hu.1 hu.2).1, ← (h2 u hu.1 hu.2).2.2.1]
      simp only [hD]
      ring]
  rw [costs_foldl_add _ _ hnd]
  -- the groups of the scan are those with `c_u ≠ 0`; the other groups `u` give `0`
  have hG : ∑ u ∈ sc.groups.toFinset, (if u = r ∨ u = s then 0 else D r u + D s u) =
      ∑ u ∈ Rᶜ, (D r u + D s u) := by
    rw [sum_subset (subset_univ _) (fun u _ hu => ?_)]
    · rw [← sum_add_sum_compl R (fun u => if u = r ∨ u = s then 0 else D r u + D s u)]
      have hin : ∑ u ∈ R, (if u = r ∨ u = s then (0 : ℝ) else D r u + D s u) = 0 :=
        sum_eq_zero fun u hu => by
          simp only [hR, mem_insert, mem_singleton] at hu
          rw [ite_eq_left hu]
      rw [hin, zero_add]
      refine sum_congr rfl fun u hu => ?_
      simp only [hR, mem_compl, mem_insert, mem_singleton] at hu
      rw [ite_eq_right hu]
    · split_ifs with hrs
      · rfl
      · simp only [not_or] at hrs
        have hcu : c u = 0 := by
          by_contra h
          exact hu (List.mem_toFinset.2 ((hmem u).2 h))
        simp only [hD]
        rw [(h2 u hrs.1 hrs.2).1, (h2 u hrs.1 hrs.2).2.2.1, hcu]
        simp
  rw [hG, hldf, hldf, hldf, hldf, hlf, hlf, ← h3, ← h4, ← h5]
  simp only [hD]
  ring

private theorem groupDelta_gives (kind : DegreePriorKind) (tab : LogTables) (st : GroupStats N B)
    (r s : Fin B) (k : ℕ) : (groupDelta kind tab st r s k).Gives
      ((-(tab.logFact (st.total r - k) - tab.logFact (st.total r)) -
        (tab.logFact (st.total s + k) - tab.logFact (st.total s)) +
        (tab.logFact (st.size r - 1) - tab.logFact (st.size r)) +
        (tab.logFact (st.size s + 1) - tab.logFact (st.size s))) +
      (degreeTerm kind tab (st.total r - k) (st.size r - 1) -
        degreeTerm kind tab (st.total r) (st.size r) +
        (degreeTerm kind tab (st.total s + k) (st.size s + 1) -
          degreeTerm kind tab (st.total s) (st.size s))) +
      (match kind with
        | .distributed => tab.logFact (st.degCount r k - 1) - tab.logFact (st.degCount r k) +
            (tab.logFact (st.degCount s k + 1) - tab.logFact (st.degCount s k))
        | _ => 0)) := by
  unfold groupDelta
  exact (Costed.gives_step _).bind ((Costed.gives_step _).bind ((Costed.gives_step _).bind
    (Costed.gives_pure _)))

/-- The term of a prior of the degrees, from correct tables, for a group with `n ≥ 1` nodes. -/
private theorem costs_degreeTerm (kind : DegreePriorKind) {tab : LogTables} (htab : tab.Correct)
    (e : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    degreeTerm kind tab e n = match kind with
      | .ndc => Real.log (e ! : ℝ) - e * Real.log n
      | .uniform => -Real.log (Nat.multichoose n e : ℝ)
      | .distributed => -Real.log (n ! : ℝ) - Real.log (restrictedPartitionCount e n : ℝ) := by
  obtain ⟨hlf, -, hlq⟩ := htab
  cases kind with
  | ndc => simp only [degreeTerm, hlf, costs_log_factorial_sub hn]
  | uniform => simp only [degreeTerm, hlf, costs_log_multichoose hn]
  | distributed => simp only [degreeTerm, hlf, hlq]

/-- The change of the terms of the groups (`costsGroupLog`) under a move of node `i`, not alone in
its group, to `s ≠ b i` is the value of `groupDelta`, from the arrays.

Proof: by `costs_stats_update`, only the groups `b i` and `s` change, their sizes by one, their
numbers of half-edges by `k_i` and their degree counts at `k_i` by one. -/
private theorem costs_groupLog_move (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (hb : Function.Surjective b) (i : Fin N) (s : Fin B) (hs : b i ≠ s)
    (hi : 2 ≤ blockSize b (b i)) (tab : LogTables) (htab : tab.Correct) (st : GroupStats N B)
    (htot : st.total = edgeTotal (blockEdges A b)) (hsize : st.size = blockSize b)
    (hdeg : st.degCount = degreeCount (degree A) b) :
    (groupDelta kind tab st (b i) s (degree A i)).value =
      ∑ t, (costsGroupLog kind A (Function.update b i s) t - costsGroupLog kind A b t) := by
  have hup := costs_stats_update A b i s
  have hn := blockSize_pos_of_surjective hb
  -- only the groups `b i` and `s` change
  have hsupp : ∀ t, t ≠ b i → t ≠ s →
      costsGroupLog kind A (Function.update b i s) t = costsGroupLog kind A b t := by
    intro t h1 h2
    obtain ⟨hn', he', hd'⟩ := hup t
    simp only [Ne.symm h1, Ne.symm h2, ite_false, false_and, add_zero] at hn' he' hd'
    have hd'' : degreeCount (degree A) (Function.update b i s) t = degreeCount (degree A) b t :=
      funext fun d => by simpa using hd' d
    simp only [costsGroupLog, costsDegLog, hn', he', hd'']
  rw [← sum_subset (subset_univ {b i, s}) (fun t _ ht => by
    simp only [mem_insert, mem_singleton, not_or] at ht
    rw [hsupp t ht.1 ht.2, sub_self]), sum_pair hs]
  obtain ⟨hnr, her, hdr⟩ := hup (b i)
  obtain ⟨hns, hes, hds⟩ := hup s
  simp only [hs, Ne.symm hs, ite_true, ite_false, true_and, false_and,
    add_zero] at hnr her hdr hns hes hds
  have hnr' : blockSize (Function.update b i s) (b i) = blockSize b (b i) - 1 := by omega
  have her' : edgeTotal (blockEdges A (Function.update b i s)) (b i) =
      edgeTotal (blockEdges A b) (b i) - degree A i := by omega
  rw [(groupDelta_gives kind tab st (b i) s (degree A i)).value_eq, htot, hsize, hdeg]
  have hnr1 : 1 ≤ blockSize b (b i) - 1 := by omega
  have hns1 : 1 ≤ blockSize b s := hn s
  have hlf := htab.1
  cases kind with
  | ndc =>
    rw [costs_degreeTerm .ndc htab _ hnr1, costs_degreeTerm .ndc htab _ (hn (b i)),
      costs_degreeTerm .ndc htab _ (by omega), costs_degreeTerm .ndc htab _ hns1]
    simp only [costsGroupLog, costsDegLog, hnr', her', hns, hes, hlf]
    push_cast
    ring
  | uniform =>
    rw [costs_degreeTerm .uniform htab _ hnr1, costs_degreeTerm .uniform htab _ (hn (b i)),
      costs_degreeTerm .uniform htab _ (by omega), costs_degreeTerm .uniform htab _ hns1]
    simp only [costsGroupLog, costsDegLog, hnr', her', hns, hes, hlf]
    ring
  | distributed =>
    rw [costs_degreeTerm .distributed htab _ hnr1, costs_degreeTerm .distributed htab _ (hn (b i)),
      costs_degreeTerm .distributed htab _ (by omega), costs_degreeTerm .distributed htab _ hns1]
    have hk : degree A i < ∑ x, degree A x + 1 := by
      have := single_le_sum (f := degree A) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    have hsr : ∑ d ∈ range (∑ x, degree A x + 1),
        (Real.log ((degreeCount (degree A) (Function.update b i s) (b i) d)! : ℝ) -
          Real.log ((degreeCount (degree A) b (b i) d)! : ℝ)) =
        Real.log ((degreeCount (degree A) b (b i) (degree A i) - 1)! : ℝ) -
          Real.log ((degreeCount (degree A) b (b i) (degree A i))! : ℝ) := by
      rw [sum_eq_single (degree A i)]
      · have := hdr (degree A i)
        simp only [ite_true] at this
        rw [show degreeCount (degree A) (Function.update b i s) (b i) (degree A i) =
          degreeCount (degree A) b (b i) (degree A i) - 1 by omega]
      · intro d _ hd
        have := hdr d
        simp only [Ne.symm hd, ite_false, add_zero] at this
        rw [this, sub_self]
      · intro h
        exact absurd (mem_range.2 hk) h
    have hss : ∑ d ∈ range (∑ x, degree A x + 1),
        (Real.log ((degreeCount (degree A) (Function.update b i s) s d)! : ℝ) -
          Real.log ((degreeCount (degree A) b s d)! : ℝ)) =
        Real.log ((degreeCount (degree A) b s (degree A i) + 1)! : ℝ) -
          Real.log ((degreeCount (degree A) b s (degree A i))! : ℝ) := by
      rw [sum_eq_single (degree A i)]
      · have := hds (degree A i)
        simp only [ite_true] at this
        rw [this]
      · intro d _ hd
        have := hds d
        simp only [Ne.symm hd, ite_false, add_zero] at this
        rw [this, sub_self]
      · intro h
        exact absurd (mem_range.2 hk) h
    rw [sum_sub_distrib] at hsr hss
    simp only [costsGroupLog, costsDegLog, hnr', her', hns, hes, hlf]
    linarith

/-- The bottom factor is positive at a partition onto its groups of a multigraph. -/
private theorem costs_bottomFactor_pos (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (hA : IsAdj A) (b : Fin N → Fin B) (hb : Function.Surjective b) (hN : 1 ≤ N) :
    0 < bottomFactor kind A b := by
  have homega : 0 < omega (blockEdges A b) := by
    unfold omega
    have : ∀ m : ℕ, (0 : ℝ) < ((m)‼ : ℝ) := fun m => by exact_mod_cast Nat.doubleFactorial_pos m
    exact div_pos (prod_pos fun t _ => by positivity)
      (mul_pos (prod_pos fun t _ => prod_pos fun u _ => by positivity) (prod_pos fun t _ => this _))
  have hL : likelihood (degree A) (blockEdges A b) b A = xi A / omega (blockEdges A b) := by
    rw [equation3, ite_eq_left ⟨hA, rfl, rfl⟩]
  rw [bottomFactor, hL]
  exact mul_pos (mul_pos (div_pos (zero_lt_xi A) homega)
    (degreePrior_pos_of_surjective kind hb (degreesFit_blockEdges A b)))
    (partitionPrior_pos_of_surjective hb hN)

/-- A state of positive probability: the network is a multigraph, the partition is onto its
groups, there is a node, and the bottom factor and the prior of the hierarchy are positive. -/
private theorem costs_state_pos (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (h : Hierarchy B) (hpos : 0 < nestedJoint kind E A b h) :
    IsAdj A ∧ Function.Surjective b ∧ 1 ≤ N ∧ 0 < bottomFactor kind A b ∧
      0 < hierarchyPrior E (blockEdges A b) h := by
  have hJ : nestedJoint kind E A b h =
      bottomFactor kind A b * hierarchyPrior E (blockEdges A b) h :=
    rfl
  have hBF0 : 0 ≤ bottomFactor kind A b :=
    mul_nonneg (mul_nonneg (likelihood_nonneg _ _ _ _) (degreePrior_nonneg _ _ _ _))
      (partitionPrior_nonneg _)
  have hHP0 := hierarchyPrior_nonneg E (blockEdges A b) h
  rw [hJ] at hpos
  have hBF : 0 < bottomFactor kind A b := lt_of_le_of_ne hBF0 fun h0 => by
    rw [← h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hHP : 0 < hierarchyPrior E (blockEdges A b) h := lt_of_le_of_ne hHP0 fun h0 => by
    rw [← h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hA : IsAdj A := by
    by_contra hA
    have : likelihood (degree A) (blockEdges A b) b A = 0 := by
      rw [equation3, ite_eq_right fun h => hA h.1]
    rw [bottomFactor, this, zero_mul, zero_mul] at hBF
    exact lt_irrefl 0 hBF
  have hb : Function.Surjective b := by
    by_contra hb
    have : partitionPrior b = 0 := by
      unfold partitionPrior
      rw [ite_eq_right hb]
    rw [bottomFactor, this, mul_zero] at hBF
    exact lt_irrefl 0 hBF
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      have : partitionPrior b = 0 := by
        unfold partitionPrior
        split_ifs
        simp
      rw [bottomFactor, this, mul_zero] at hBF
      exact absurd hBF (lt_irrefl 0)
    · exact h0
  exact ⟨hA, hb, hN, hBF, hHP⟩

/-- Moving a node that is not alone in its group keeps the partition onto its groups. -/
private theorem costs_surjective_update (b : Fin N → Fin B) (hb : Function.Surjective b)
    (i : Fin N) (s : Fin B) (hi : 2 ≤ blockSize b (b i)) :
    Function.Surjective (Function.update b i s) := by
  intro t
  have hn := blockSize_pos_of_surjective hb t
  have hpos : 0 < blockSize (Function.update b i s) t := by
    obtain ⟨h1, -, -⟩ := costs_stats_update (fun _ _ => 0) b i s t
    by_cases h2 : b i = t
    · subst h2
      by_cases h3 : s = b i
      · rw [h3, Function.update_eq_self]
        exact hn
      · simp only [ite_true, h3, ite_false] at h1
        omega
    · simp only [h2, ite_false] at h1
      split_ifs at h1 <;> omega
  obtain ⟨x, hx⟩ := card_pos.1 hpos
  exact ⟨x, (mem_filter.1 hx).2⟩

/-- The values of `pairDelta` and `groupDelta`, from the scan of node `i`, add up to the change of
the log-joint of a move of `i`, not alone in its group, to `s ≠ b i` that keeps the edge counts of
the level above, from a state of positive probability. -/
private theorem costs_delta_eq (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (h : Hierarchy B) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B) (hst : st.Represents adj A b)
    (tab : LogTables) (htab : tab.Correct) (i : Fin N) (s : Fin B) (hs : b i ≠ s)
    (hi : 2 ≤ blockSize b (b i)) (hkeep : KeepsNextLevel A b (Function.update b i s) h)
    (hpos : 0 < nestedJoint kind E A b h) :
    (pairDelta tab st (b i) s ((adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩)).value +
        (groupDelta kind tab st (b i) s
          ((adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩).deg).value =
      Real.log (nestedJoint kind E A (Function.update b i s) h) -
        Real.log (nestedJoint kind E A b h) := by
  have hJ : ∀ c : Fin N → Fin B, nestedJoint kind E A c h =
      bottomFactor kind A c * hierarchyPrior E (blockEdges A c) h := fun c => rfl
  obtain ⟨hA, hb, hN, hBF, hHP⟩ := costs_state_pos kind E A b h hpos
  obtain ⟨hedges, htotal, hsize, hdegc, hscratch, -, -⟩ := hst
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := scan_spec A (adj i) b i (hadj i)
  rw [← hscratch] at hv1 hv2 hv3 hv4 hv5
  rw [hv3, costs_pairLog_move A hA b i s hs tab htab st hedges _ hv1 hv2 hv4 hv5,
    costs_groupLog_move kind A b hb i s hs hi tab htab st htotal hsize hdegc]
  -- the log-joint, term by term
  have hb' := costs_surjective_update b hb i s hi
  rw [hJ, hJ, costs_hierarchyPrior_keeps E hA h hkeep,
    Real.log_mul (costs_bottomFactor_pos kind A hA _ hb' hN).ne' hHP.ne',
    Real.log_mul hBF.ne' hHP.ne', costs_log_bottomFactor kind A hA _ hb' hN,
    costs_log_bottomFactor kind A hA b hb hN, sum_sub_distrib]
  ring

/-- The value of `moveDelta` for a move to another group: those of `pairDelta` and `groupDelta`
from the scan of `i`. -/
private theorem moveDelta_value (kind : DegreePriorKind) (tab : LogTables) (st : GroupStats N B)
    (adj : Fin N → List (Fin N)) (b : Fin N → Fin B) (i : Fin N) (s : Fin B) (hs : b i ≠ s) :
    (moveDelta kind tab st adj b i s).value =
      (pairDelta tab st (b i) s ((adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩)).value +
        (groupDelta kind tab st (b i) s
          ((adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩).deg).value := by
  set v := (adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩ with hv
  refine Costed.Gives.value_eq ?_
  unfold moveDelta
  refine (Costed.gives_step _).bind ?_
  rw [ite_eq_right hs]
  refine (scanNeighbours_runs st.scratch b i (adj i)).gives.bind ?_
  rw [← hv]
  refine (pairDelta_gives tab st (b i) s v).bind
    ((groupDelta_gives kind tab st (b i) s v.deg).bind ?_)
  obtain ⟨z, d, -, hz⟩ := clearScratch_within v
  refine Costed.Gives.bind ⟨d, hz⟩ ?_
  rw [(pairDelta_gives tab st (b i) s v).value_eq,
    (groupDelta_gives kind tab st (b i) s _).value_eq]
  exact Costed.gives_step _

/-- **Sec. III E** (`peixoto2017:sec3e:locality`). The change computed from the arrays is the
change of the log-joint of the hierarchical model (Eq. (44)), for each of the three priors of the
degrees: for a move of node `i`, not alone in its group, that keeps the edge counts of the level
above (`KeepsNextLevel`), from a state of positive probability, with arrays that hold the
partition, adjacency lists of the network and correct tables. By Eq. (76)
(`sec6_bottomConditional`) it is also the change `Δ ln P_l` of the conditional distribution of the
bottom level that the Markov chain of Sec. VI uses (Eq. (78)).

Proof: the paper's locality argument. The log-joint is a constant plus the terms of the pairs of
groups and the terms of the groups; the move changes the edge counts only in the rows and columns of
`b i` and `s`, at the groups of the neighbours of `i`, by the counts `c_u` of the scan, and the
statistics of the groups `b i` and `s` only; `pairDelta` and `groupDelta` add up exactly the changes
of these terms, and the prior of the hierarchy above does not change. -/
theorem sec3e_moveDelta_correct (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (h : Hierarchy B) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B) (hst : st.Represents adj A b)
    (tab : LogTables) (htab : tab.Correct) (i : Fin N) (s : Fin B)
    (hi : 2 ≤ blockSize b (b i)) (hkeep : KeepsNextLevel A b (Function.update b i s) h)
    (hpos : 0 < nestedJoint kind E A b h) :
    (moveDelta kind tab st adj b i s).value =
      Real.log (nestedJoint kind E A (Function.update b i s) h) -
        Real.log (nestedJoint kind E A b h) := by
  obtain ⟨hedges, htotal, hsize, hdegc, hscratch, hS1, hS2⟩ := hst
  by_cases hs : b i = s
  · subst hs
    have hg : (moveDelta kind tab st adj b i (b i)).Gives 0 := by
      unfold moveDelta
      exact (Costed.gives_step _).bind (by rw [ite_eq_left rfl]; exact Costed.gives_pure _)
    rw [hg.value_eq, Function.update_eq_self, sub_self]
  rw [moveDelta_value kind tab st adj b i s hs]
  exact costs_delta_eq kind E A b h adj hadj st ⟨hedges, htotal, hsize, hdegc, hscratch, hS1, hS2⟩
    tab htab i s hs hi hkeep hpos

/-- **Sec. III E** (`peixoto2017:sec3e:locality`). The change of the log-joint under a move of
node `i` is computed in at most `8 (k_i + 1)` steps, `k_i` being the length of its adjacency list:
`O(k_i)`, whatever the number `B` of groups, for each of the three priors of the degrees (for the
NDC-SBM and the uniform prior, "this does not change the efficiency of the likelihood computation",
Sec. III E). With `sec3e_moveDelta_correct`, this is the claim for the moves that keep `B`.

Proof: one step for the group of `i`, `k_i` for the scan, `3 + g` for `pairDelta`, `3` for
`groupDelta`, `g` for the clearing of the scratch array and one for the sum, with `g ≤ k_i` groups
in the scan. -/
theorem sec3e_moveDelta_steps (kind : DegreePriorKind) (tab : LogTables) (st : GroupStats N B)
    (adj : Fin N → List (Fin N)) (b : Fin N → Fin B) (i : Fin N) (s : Fin B) :
    (moveDelta kind tab st adj b i s).steps ≤ 8 * ((adj i).length + 1) := by
  refine (?_ : (moveDelta kind tab st adj b i s).Within (8 * ((adj i).length + 1))).steps_le
  unfold moveDelta
  have hrest : ∀ r : Fin B, (if r = s then pure 0 else do
      let sc ← scanNeighbours st.scratch b i (adj i)
      let dp ← pairDelta tab st r s sc
      let dg ← groupDelta kind tab st r s sc.deg
      let _ ← clearScratch sc
      Costed.step (dp + dg) : Costed ℝ).Within (7 + 3 * (adj i).length) := by
    intro r
    split_ifs
    · exact (Costed.within_pure _).mono (Nat.zero_le _)
    · obtain ⟨-, hg⟩ := scan_value_length st.scratch b i (adj i)
      set v := (adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩
      have hin : (do
          let dp ← pairDelta tab st r s v
          let dg ← groupDelta kind tab st r s v.deg
          let _ ← clearScratch v
          Costed.step (dp + dg) : Costed ℝ).Within
            (3 + v.groups.length + (3 + (v.groups.length + 1))) :=
        (pairDelta_within tab st r s v).bind fun _ => (groupDelta_within kind tab st r s _).bind
          fun _ => (clearScratch_within v).bind fun _ => Costed.within_step _
      exact ((scanNeighbours_runs st.scratch b i (adj i)).bind_within hin).mono (by omega)
  exact ((Costed.within_step _).bind hrest).mono (by omega)

/-- Merging the groups of `b` by `f` adds up their edge counts: `ê(A, f ∘ b) = ê(ê(A, b), f)`. -/
private theorem costs_blockEdges_comp {n m q : ℕ} (A : Fin n → Fin n → ℕ) (b : Fin n → Fin m)
    (f : Fin m → Fin q) : blockEdges A (f ∘ b) = blockEdges (blockEdges A b) f := by
  funext t u
  simp only [blockEdges, Function.comp_apply]
  rw [← Finset.sum_filter_sum_filter_comp b f t (fun i => ∑ j with f (b j) = u, A i j)]
  refine sum_congr rfl fun r _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => (Finset.sum_filter_sum_filter_comp b f u (A i)).symm

/-- The multiset coefficient `((a  e))` grows strictly with `a` when `e ≥ 1`. -/
private theorem costs_multichoose_lt {a a' e : ℕ} (ha : a < a') (he : 1 ≤ e) :
    Nat.multichoose a e < Nat.multichoose a' e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have h1 : Nat.multichoose a (k + 1) < Nat.multichoose (a + 1) (k + 1) := by
    rw [Nat.multichoose_succ_succ]
    have : 0 < Nat.multichoose (a + 1) k := Nat.multichoose_pos (by omega) k
    omega
  refine lt_of_lt_of_le h1 ?_
  rw [Nat.multichoose_eq, Nat.multichoose_eq]
  exact Nat.choose_le_choose _ (by omega)

/-- Moving node `i` out of its group removes one node from it. -/
private theorem costs_blockSize_update_self (b : Fin N → Fin B) (i : Fin N) (s : Fin B)
    (hs : b i ≠ s) : blockSize (Function.update b i s) (b i) + 1 = blockSize b (b i) := by
  have h : ({x | Function.update b i s x = b i} : Finset (Fin N)) =
      ({x | b x = b i} : Finset (Fin N)).erase i := by
    ext x
    by_cases hx : x = i
    · subst hx
      simp [Function.update_self, Ne.symm hs]
    · simp [hx]
  rw [blockSize, blockSize, h, card_erase_add_one (by simp)]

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
product of the factors of the pairs of its groups `R ≤ S` (`sbmFactor`).

Proof: the factors of the pairs `R < S` and of the diagonal, regrouped over
`Ici R = {R} ∪ Ioi R`. -/
theorem sec3e_sbmFactors {n m : ℕ} (G : Fin n → Fin n → ℕ) (hG : IsAdj G) (c : Fin n → Fin m) :
    multigraphSBM G c = ∏ R, ∏ S ∈ Ici R, sbmFactor G c R S := by
  rw [multigraphSBM, ite_eq_left hG]
  simp only [Ici_eq_cons_Ioi, prod_cons, prod_mul_distrib]
  rw [mul_comm]
  congr 1
  · exact prod_congr rfl fun R _ => by rw [sbmFactor, ite_eq_left rfl]
  · exact prod_congr rfl fun R _ => prod_congr rfl fun S hS => by
      rw [sbmFactor, ite_eq_right (ne_of_lt (mem_Ioi.1 hS))]

open scoped Classical in
/-- **Sec. III E** (`peixoto2017:sec3e:locality`). The paper's claim, as printed, covers every move
of a node, and it fails for a move into a new group. Moving node `i` from its group into a new
group of level 1 (the label `B` of `Fin (B + 1)`), placed in the group `R` of level 2 that holds
its old group (`c'` extends `c` by `R`), changes at least as many factors of Eq. (42) at level 2
(`sbmFactor`, whose product is the factor of the level, `sec3e_sbmFactors`) as there are other
groups `S` of level 2 with `e_RS ≠ 0`, whatever the degree `k_i`: the edge counts of level 2 do not
change, the size `n_R` grows by one, and each factor `((n_R n_S  e_RS))⁻¹` with `e_RS ≠ 0` changes.
When the multigraph of level 2 is dense, as Sec. III D expects of the upper levels, these are all
the `B_2 - 1` other groups of level 2. The count holds for every partition `b`; when `b` is onto
and `i` is not alone in its group, as in `sec3e_locality_newGroup_unbounded`, the new group is a
new nonempty group (`b'` and `c'` are onto). The claim holds for the moves that keep the number of
groups (`sec3e_moveDelta_correct`, `sec3e_moveDelta_steps`).

Proof: the edge counts of level 2 do not change, since `c' ∘ b' = c ∘ b`; the size `n_R` grows by
one and the other sizes do not change; the multiset coefficient `((n_R n_S  e))` grows strictly with
`n_R` when `e ≥ 1` and `n_S ≥ 1`, so the factor of `R` and `S` changes, and distinct groups `S` give
distinct pairs `(min R S, max R S)`. -/
theorem sec3e_locality_newGroup (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    {m : ℕ} (c : Fin B → Fin m) (hc : Function.Surjective c) (i : Fin N) :
    let b' : Fin N → Fin (B + 1) := Function.update (fun x => Fin.castSucc (b x)) i (Fin.last B)
    let c' : Fin (B + 1) → Fin m := Fin.lastCases (c (b i)) c
    #{S | S ≠ c (b i) ∧ blockEdges (blockEdges A b) c (c (b i)) S ≠ 0} ≤
      #{x : Fin m × Fin m | x.1 ≤ x.2 ∧
        sbmFactor (blockEdges A b') c' x.1 x.2 ≠ sbmFactor (blockEdges A b) c x.1 x.2} := by
  intro b' c'
  set R := c (b i) with hR
  -- the edge counts of level 2 do not change: `c' ∘ b' = c ∘ b`
  have hcomp : blockEdges (blockEdges A b') c' = blockEdges (blockEdges A b) c := by
    rw [← costs_blockEdges_comp, ← costs_blockEdges_comp]
    congr 1
    funext x
    by_cases hx : x = i
    · subst hx
      simp [b', c']
    · simp [b', c', hx]
  -- the group `R` of level 2 gains the new group, the others keep their sizes
  have hsize : ∀ S, blockSize c' S = blockSize c S + if S = R then 1 else 0 := by
    intro S
    simp only [blockSize, card_filter]
    rw [Fin.sum_univ_castSucc]
    simp [c', eq_comm]
    rfl
  have hsym : ∀ S T, blockEdges (blockEdges A b) c S T = blockEdges (blockEdges A b) c T S :=
    (isAdj_blockEdges_of_isAdj (isAdj_blockEdges_of_isAdj hA b) c).1
  have hpos : ∀ S, 0 < blockSize c S := blockSize_pos_of_surjective hc
  -- the factor of `R` and `S` changes, through `n_R`
  have hchange : ∀ S, S ≠ R → blockEdges (blockEdges A b) c R S ≠ 0 →
      sbmFactor (blockEdges A b') c' (min R S) (max R S) ≠
        sbmFactor (blockEdges A b) c (min R S) (max R S) := by
    intro S hS he
    have hlt : Nat.multichoose (blockSize c R * blockSize c S) (blockEdges (blockEdges A b) c R S) <
        Nat.multichoose (blockSize c' R * blockSize c' S) (blockEdges (blockEdges A b) c R S) := by
      refine costs_multichoose_lt ?_ (Nat.one_le_iff_ne_zero.2 he)
      rw [hsize R, hsize S, ite_eq_left rfl, ite_eq_right hS, add_zero, add_mul, one_mul]
      have := hpos S
      omega
    have hne : ((Nat.multichoose (blockSize c' R * blockSize c' S)
        (blockEdges (blockEdges A b) c R S) : ℕ) : ℝ)⁻¹ ≠
        ((Nat.multichoose (blockSize c R * blockSize c S)
          (blockEdges (blockEdges A b) c R S) : ℕ) : ℝ)⁻¹ := by
      rw [Ne, inv_inj, Nat.cast_inj]
      exact hlt.ne'
    rcases lt_or_gt_of_ne hS with h | h
    · rw [min_eq_right h.le, max_eq_left h.le, sbmFactor, sbmFactor, ite_eq_right h.ne,
        ite_eq_right h.ne, hcomp, mul_comm (blockSize c' S), mul_comm (blockSize c S), hsym S R]
      exact hne
    · rw [min_eq_left h.le, max_eq_right h.le, sbmFactor, sbmFactor, ite_eq_right h.ne,
        ite_eq_right h.ne, hcomp]
      exact hne
  refine card_le_card_of_injOn (fun S => (min R S, max R S)) (fun S hS => ?_)
    (fun S hS T hT h => ?_)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hS ⊢
    exact ⟨min_le_max, hchange S hS.1 hS.2⟩
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hS hT
    have key : ∀ U, U ≠ R → (if (min R U, max R U).1 = R then (min R U, max R U).2
        else (min R U, max R U).1) = U := by
      intro U hU
      rcases lt_or_gt_of_ne hU with h | h
      · simp [min_eq_right h.le, h.ne]
      · simp [min_eq_left h.le, max_eq_right h.le]
    rw [← key S hS.1, ← key T hT.1]
    simp only at h
    rw [h]

open scoped Classical in
/-- **Sec. III E** (`peixoto2017:sec3e:locality`). The printed `O(k_i)` bound fails for the moves
into a new group: for every `M ≥ 1` there are a multigraph, a partition of its nodes onto `2M`
groups, a partition of these onto `M` groups of level 2, and a node `i` of degree `1`, not alone in
its group, whose move into a new group changes at least `M - 1 = B_1/2 - 1` of the factors of
Eq. (42) at level 2. An instance: the group `g` of level 1 is in the group `g / 2` of level 2; the
group `0` holds `i` and a hub `h`, each other group one node joined to `h`, and `i` is joined to `h`
only.

Proof: the instance above, with `N = 2M + 1` nodes: every group `S ≠ 0` of level 2 shares with the
group `0` the edge from the hub to the node of group `2S`, and `sec3e_locality_newGroup` counts the
factors. -/
theorem sec3e_locality_newGroup_unbounded (M : ℕ) (hM : 1 ≤ M) :
    ∃ (N : ℕ) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin (2 * M)) (c : Fin (2 * M) → Fin M)
      (i : Fin N), IsAdj A ∧ Function.Surjective b ∧ Function.Surjective c ∧
      2 ≤ blockSize b (b i) ∧ degree A i = 1 ∧
      M - 1 ≤ #{x : Fin M × Fin M | x.1 ≤ x.2 ∧
        sbmFactor (blockEdges A (Function.update (fun x => Fin.castSucc (b x)) i
            (Fin.last (2 * M)))) (Fin.lastCases (c (b i)) c) x.1 x.2 ≠
          sbmFactor (blockEdges A b) c x.1 x.2} := by
  -- node `0` is `i`, node `1` the hub, node `x ≥ 2` the node of group `x - 1`
  let b : Fin (2 * M + 1) → Fin (2 * M) :=
    fun x => ⟨if x.val ≤ 1 then 0 else x.val - 1, by split_ifs <;> omega⟩
  let c : Fin (2 * M) → Fin M := fun g => ⟨g.val / 2, by omega⟩
  let A : Fin (2 * M + 1) → Fin (2 * M + 1) → ℕ := fun x y =>
    if (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) ∨ (x.val = 1 ∧ 2 ≤ y.val) ∨
      (2 ≤ x.val ∧ y.val = 1) then 1 else 0
  let i : Fin (2 * M + 1) := ⟨0, by omega⟩
  have hA : IsAdj A := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [A]
      congr 1
      apply propext
      omega
    · simp only [A]
      rw [ite_eq_right (by omega)]
      exact ⟨0, rfl⟩
  have hb : Function.Surjective b := fun g => by
    by_cases hg : g.val = 0
    · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [b, hg])⟩
    · exact ⟨⟨g.val + 1, by omega⟩, Fin.ext (by simp [b]; omega)⟩
  have hc : Function.Surjective c := fun R => ⟨⟨2 * R.val, by omega⟩, Fin.ext (by simp [c])⟩
  have hi : 2 ≤ blockSize b (b i) := by
    have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 * M + 1))) ⊆
        ({x | b x = b i} : Finset (Fin (2 * M + 1))) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [b, i]
    have h2 : #({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 * M + 1))) = 2 :=
      card_pair (by simp [Fin.ext_iff])
    rw [blockSize]
    calc 2 = _ := h2.symm
      _ ≤ _ := card_le_card hsub
  have hdeg : degree A i = 1 := by
    rw [degree, sum_eq_single ⟨1, by omega⟩]
    · simp [A, i]
    · intro y _ hy
      simp only [A, i]
      rw [ite_eq_right]
      intro h
      apply hy
      ext
      simp only
      omega
    · simp
  refine ⟨2 * M + 1, A, b, c, i, hA, hb, hc, hi, hdeg, ?_⟩
  have key := sec3e_locality_newGroup A hA b c hc i
  simp only at key
  refine le_trans ?_ key
  -- every group `S ≠ 0` of level 2 shares an edge with the group `0` of the hub
  have hR : c (b i) = ⟨0, by omega⟩ := Fin.ext (by simp [c, b, i])
  have hsub : (univ.erase (⟨0, by omega⟩ : Fin M)) ⊆
      ({S | S ≠ c (b i) ∧ blockEdges (blockEdges A b) c (c (b i)) S ≠ 0} : Finset (Fin M)) := by
    intro S hS
    simp only [mem_erase, mem_univ, and_true] at hS
    simp only [mem_filter, mem_univ, true_and, hR]
    refine ⟨hS, ?_⟩
    have hS1 : 1 ≤ S.val := by
      rcases Nat.eq_zero_or_pos S.val with h | h
      · exact absurd (Fin.ext h) hS
      · exact h
    rw [← costs_blockEdges_comp]
    have hx : (⟨1, by omega⟩ : Fin (2 * M + 1)) ∈
        ({x | (c ∘ b) x = ⟨0, by omega⟩} : Finset (Fin (2 * M + 1))) := by
      simp [b, c]
    have hy : (⟨2 * S.val + 1, by omega⟩ : Fin (2 * M + 1)) ∈
        ({y | (c ∘ b) y = S} : Finset (Fin (2 * M + 1))) := by
      simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
      ext
      simp only [b, c]
      rw [ite_eq_right (by omega)]
      omega
    have h1 : A ⟨1, by omega⟩ ⟨2 * S.val + 1, by omega⟩ = 1 :=
      ite_eq_left (Or.inr (Or.inr (Or.inl ⟨rfl, show 2 ≤ 2 * S.val + 1 by omega⟩)))
    apply Nat.pos_iff_ne_zero.1
    calc 0 < A ⟨1, by omega⟩ ⟨2 * S.val + 1, by omega⟩ := by rw [h1]; norm_num
      _ ≤ ∑ y with (c ∘ b) y = S, A ⟨1, by omega⟩ y :=
          single_le_sum (fun _ _ => Nat.zero_le _) hy
      _ ≤ ∑ x with (c ∘ b) x = ⟨0, by omega⟩, ∑ y with (c ∘ b) y = S, A x y :=
          single_le_sum (f := fun x => ∑ y with (c ∘ b) y = S, A x y)
            (fun _ _ => Nat.zero_le _) hx
  calc M - 1 = #(univ.erase (⟨0, by omega⟩ : Fin M)) := by simp
    _ ≤ _ := card_le_card hsub

/-! ## The factors that a move changes, Sec. IV -/

/-- `e!/(x + 1)^{e + 1}` takes different values at different `x ≥ 0`. -/
private theorem costs_factor_ne (e : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    (e ! : ℝ) / (x + 1) ^ (e + 1) ≠ (e ! : ℝ) / (y + 1) ^ (e + 1) := by
  intro h
  have hf : (e ! : ℝ) ≠ 0 := by positivity
  rw [div_eq_mul_inv, div_eq_mul_inv] at h
  have h2 := inv_inj.1 (mul_left_cancel₀ hf h)
  have h3 := (pow_left_inj₀ (by linarith) (by linarith) (Nat.succ_ne_zero e)).1 h2
  exact hxy (by linarith)

/-- The nodes `j` with `A_ij ≠ 0` number at most `k_i`. -/
private theorem costs_card_neighbours_le (A : Fin N → Fin N → ℕ) (i : Fin N) :
    #({j | A i j ≠ 0} : Finset (Fin N)) ≤ degree A i := by
  calc #({j | A i j ≠ 0} : Finset (Fin N))
      = ∑ j ∈ ({j | A i j ≠ 0} : Finset (Fin N)), 1 := card_eq_sum_ones _
    _ ≤ ∑ j ∈ ({j | A i j ≠ 0} : Finset (Fin N)), A i j :=
        sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.2 (mem_filter.1 hj).2
    _ ≤ ∑ j, A i j := sum_le_sum_of_subset (filter_subset _ _)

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
`p^E ξ(A)` times the product of the factors of the pairs of groups `r ≤ s` and of the groups.

Proof: Eq. (51) (`equation51`), the product over the pairs `r ≤ s` split into the diagonal and the
pairs `r < s`. -/
theorem sec4_cost_option1_factors (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) :
    marginalOption1 A b = (2 * numEdges A / (N : ℝ) ^ 2) ^ numEdges A *
      (∏ r, ∏ s ∈ Ici r, option1PairFactor A b r s) * (∏ r, option1GroupFactor A b r) *
        xi A := by
  have h := equation51 A hA b hb hE
  dsimp only at h
  rw [h]
  simp only [Ici_eq_cons_Ioi, prod_cons, prod_mul_distrib]
  have hoff : ∀ r, ∀ s ∈ Ioi r, option1PairFactor A b r s =
      ((blockEdges A b r s)! : ℝ) / (2 * numEdges A / (N : ℝ) ^ 2 * blockSize b r * blockSize b s +
        1) ^ (blockEdges A b r s + 1) := fun r s hs => by
    rw [option1PairFactor, ite_eq_right (ne_of_lt (mem_Ioi.1 hs))]
  have hdiag : ∀ r, option1PairFactor A b r r =
      ((blockEdges A b r r / 2)! : ℝ) / (2 * numEdges A / (N : ℝ) ^ 2 * (blockSize b r : ℝ) ^ 2 / 2
        + 1) ^ (blockEdges A b r r / 2 + 1) := fun r => by
    rw [option1PairFactor, ite_eq_left rfl]
  have hgroup : ∀ r, option1GroupFactor A b r = (blockSize b r : ℝ) ^ edgeTotal (blockEdges A b) r *
      ((blockSize b r - 1)! : ℝ) / ((edgeTotal (blockEdges A b) r + blockSize b r - 1)! : ℝ) :=
    fun r => rfl
  rw [prod_congr rfl fun r _ => prod_congr rfl (hoff r), prod_congr rfl fun r _ => hdiag r,
    prod_congr rfl fun r _ => hgroup r]
  ring

/-- **Sec. IV** (`peixoto2017:sec4:cost`). The marginal likelihood of option 2 (Eq. (55)) is
`λ̄^E / (λ̄ + 1)^{E + B(B+1)/2} ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)` times the product of the
factors of the pairs of groups `r ≤ s` and of the groups.

Proof: Eq. (55) (`equation55`), the product over the pairs `r ≤ s` split into the diagonal and the
pairs `r < s`. -/
theorem sec4_cost_option2_factors (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) :
    let lb : ℝ := 2 * numEdges A / ((B : ℝ) * (B + 1))
    marginalOption2 A b = lb ^ numEdges A / (lb + 1) ^ (numEdges A + B * (B + 1) / 2) *
      (∏ r, ∏ s ∈ Ici r, option2PairFactor A b r s) * (∏ r, option2GroupFactor A b r) *
        ((∏ i, ((degree A i)! : ℝ)) /
          ((∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ))) := by
  have h := equation55 A hA b hb hE
  dsimp only at h ⊢
  rw [h]
  simp only [Ici_eq_cons_Ioi, prod_cons, prod_mul_distrib]
  have hoff : ∀ r, ∀ s ∈ Ioi r, option2PairFactor A b r s = ((blockEdges A b r s)! : ℝ) :=
    fun r s hs => by rw [option2PairFactor, ite_eq_right (ne_of_lt (mem_Ioi.1 hs))]
  have hdiag : ∀ r, option2PairFactor A b r r = ((blockEdges A b r r)‼ : ℝ) := fun r => by
    rw [option2PairFactor, ite_eq_left rfl]
  have hgroup : ∀ r, option2GroupFactor A b r = ((blockSize b r - 1)! : ℝ) /
      ((edgeTotal (blockEdges A b) r + blockSize b r - 1)! : ℝ) := fun r => rfl
  rw [prod_congr rfl fun r _ => prod_congr rfl (hoff r), prod_congr rfl fun r _ => hdiag r,
    prod_congr rfl fun r _ => hgroup r]
  ring

/-- **Sec. IV** (`peixoto2017:sec4:cost`). Moving node `i` to another group changes at least
`B - k_i - 2` of the factors of the marginal likelihood of option 1 (Eq. (51)) and at most
`2B + 2`: the factors `(p n_r n_u + 1)^{-(e_ru + 1)}` of its old group `r` with every group `u`
that holds no neighbour of `i` change with `n_r`. The number of factors to update grows linearly
with `B` for nodes of bounded degree.

Proof: for each group `u` other than `b i`, `s` and the groups of the neighbours of `i`, the entry
`e_ru` and the size `n_u` do not change (`sec3e_locality_edges`, `sec3e_locality_groups`) while
`n_r` drops by one, so the factor of `r` and `u` changes, and `u ↦ (min r u, max r u)` is injective.
A factor that changes meets `b i` or `s`, which at most `2B` pairs `r ≤ s` and two groups do. -/
theorem sec4_cost_option1 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) (i : Fin N) (s : Fin B) (hs : b i ≠ s) :
    B ≤ changedFactors (option1PairFactor A) (option1GroupFactor A) b (Function.update b i s) +
        degree A i + 2 ∧
      changedFactors (option1PairFactor A) (option1GroupFactor A) b (Function.update b i s) ≤
        2 * B + 2 := by
  classical
  set r := b i with hr
  set b' := Function.update b i s with hb'
  have hgroup : ∀ t, t ≠ r → t ≠ s → blockSize b' t = blockSize b t ∧
      edgeTotal (blockEdges A b') t = edgeTotal (blockEdges A b) t := fun t h1 h2 =>
    ⟨(sec3e_locality_groups A b i r s rfl t h1 h2).1,
        (sec3e_locality_groups A b i r s rfl t h1 h2).2.1⟩
  have hentry : ∀ t u, (t ≠ r ∧ t ≠ s) → (u ≠ r ∧ u ≠ s) →
      blockEdges A b' t u = blockEdges A b t u := by
    intro t u ht hu
    by_contra h
    rcases sec3e_locality_edges A hA b i r s rfl t u h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1.elim ht.1 ht.2
    · exact h1.elim hu.1 hu.2
  -- only the factors of the groups `r` and `s` can change
  have hgroups : #{t | option1GroupFactor A b' t ≠ option1GroupFactor A b t} ≤ 2 := by
    refine le_trans (card_le_card (t := {r, s}) fun t ht => ?_) card_le_two
    simp only [mem_filter, mem_univ, true_and] at ht
    by_contra hts
    simp only [mem_insert, mem_singleton, not_or] at hts
    obtain ⟨h1, h2⟩ := hgroup t hts.1 hts.2
    exact ht (by simp only [option1GroupFactor]; rw [h1, h2])
  constructor
  · -- the factors of `r` with the groups `u` that hold no neighbour of `i` change
    let G : Finset (Fin B) := ({j | A i j ≠ 0} : Finset (Fin N)).image b
    let U : Finset (Fin B) := univ \ ({r, s} ∪ G)
    have hGk : #G ≤ degree A i := card_image_le.trans (costs_card_neighbours_le A i)
    have hU : B ≤ #U + 2 + degree A i := by
      have h1 : #U = B - #({r, s} ∪ G) := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have h2 : #({r, s} ∪ G) ≤ 2 + #G :=
        (card_union_le _ _).trans (Nat.add_le_add_right card_le_two _)
      omega
    have hp : 0 < 2 * (numEdges A : ℝ) / (N : ℝ) ^ 2 := by
      have : 0 < N := Fin.pos i
      have : (0 : ℝ) < numEdges A := by exact_mod_cast hE
      positivity
    have hnr : blockSize b' r + 1 = blockSize b r := costs_blockSize_update_self b i s hs
    have hinj : #U ≤ #{x : Fin B × Fin B | x.1 ≤ x.2 ∧
        option1PairFactor A b' x.1 x.2 ≠ option1PairFactor A b x.1 x.2} := by
      refine card_le_card_of_injOn (fun u => (min r u, max r u)) (fun u hu => ?_)
        (fun u hu v hv h => ?_)
      · have hu' : u ∈ U := hu
        simp only [U, mem_sdiff, mem_union, mem_insert, mem_singleton, not_or, mem_univ,
          true_and] at hu'
        obtain ⟨⟨hur, hus⟩, huG⟩ := hu'
        have huG' : ∀ j, A i j ≠ 0 → b j ≠ u := fun j hj hbj =>
          huG (mem_image.2 ⟨j, by simp [hj], hbj⟩)
        have he1 : blockEdges A b' r u = blockEdges A b r u := by
          by_contra h
          rcases sec3e_locality_edges A hA b i r s rfl r u h with ⟨-, h2⟩ | ⟨h1, -⟩
          · rcases h2 with h2 | h2 | ⟨j, hj, hbj⟩
            · exact hur h2
            · exact hus h2
            · exact huG' j hj hbj
          · rcases h1 with h1 | h1
            · exact hur h1
            · exact hus h1
        have he2 : blockEdges A b' u r = blockEdges A b u r := by
          by_contra h
          rcases sec3e_locality_edges A hA b i r s rfl u r h with ⟨h1, -⟩ | ⟨-, h2⟩
          · rcases h1 with h1 | h1
            · exact hur h1
            · exact hus h1
          · rcases h2 with h2 | h2 | ⟨j, hj, hbj⟩
            · exact hur h2
            · exact hus h2
            · exact huG' j hj hbj
        have hnu : blockSize b' u = blockSize b u := (hgroup u hur hus).1
        have hnu0 : (0 : ℝ) < blockSize b u := by exact_mod_cast blockSize_pos_of_surjective hb u
        have hnr' : (blockSize b' r : ℝ) ≠ blockSize b r := by
          intro h
          have := Nat.cast_inj.1 h
          omega
        rw [coe_filter, Set.mem_ofPred_eq]
        refine ⟨mem_univ _, min_le_max, ?_⟩
        dsimp only
        rcases lt_or_gt_of_ne hur with h | h
        · rw [min_eq_right h.le, max_eq_left h.le]
          simp only [option1PairFactor]
          rw [ite_eq_right h.ne, ite_eq_right h.ne, he2, hnu]
          refine costs_factor_ne _ (by positivity) (by positivity) fun hxy => hnr' ?_
          have := mul_left_cancel₀ (mul_ne_zero hp.ne' hnu0.ne') (by linarith [hxy] :
            2 * (numEdges A : ℝ) / (N : ℝ) ^ 2 * blockSize b u * blockSize b' r =
              2 * (numEdges A : ℝ) / (N : ℝ) ^ 2 * blockSize b u * blockSize b r)
          exact this
        · rw [min_eq_left h.le, max_eq_right h.le]
          simp only [option1PairFactor]
          rw [ite_eq_right h.ne, ite_eq_right h.ne, he1, hnu]
          refine costs_factor_ne _ (by positivity) (by positivity) fun hxy => hnr' ?_
          have := mul_right_cancel₀ hnu0.ne' (by linarith [hxy] :
            2 * (numEdges A : ℝ) / (N : ℝ) ^ 2 * blockSize b' r * blockSize b u =
              2 * (numEdges A : ℝ) / (N : ℝ) ^ 2 * blockSize b r * blockSize b u)
          exact mul_left_cancel₀ hp.ne' this
      · have hu' : u ∈ U := hu
        have hv' : v ∈ U := hv
        simp only [U, mem_sdiff, mem_union, mem_insert, mem_singleton, not_or, mem_univ,
          true_and] at hu' hv'
        have key : ∀ w, w ≠ r → (if (min r w, max r w).1 = r then (min r w, max r w).2
            else (min r w, max r w).1) = w := by
          intro w hw
          rcases lt_or_gt_of_ne hw with h | h
          · simp [min_eq_right h.le, h.ne]
          · simp [min_eq_left h.le, max_eq_right h.le]
        rw [← key u hu'.1.1, ← key v hv'.1.1]
        simp only at h
        rw [h]
    unfold changedFactors
    omega
  · -- the factors that change are those of the pairs that meet `r` or `s`
    have hpairs : #{x : Fin B × Fin B | x.1 ≤ x.2 ∧
        option1PairFactor A b' x.1 x.2 ≠ option1PairFactor A b x.1 x.2} ≤ 2 * B := by
      have hsub : ({x : Fin B × Fin B | x.1 ≤ x.2 ∧
          option1PairFactor A b' x.1 x.2 ≠ option1PairFactor A b x.1 x.2} : Finset _) ⊆
          (({r, s} : Finset (Fin B)) ×ˢ (univ : Finset (Fin B))).image
            (fun p => (min p.1 p.2, max p.1 p.2)) := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        obtain ⟨hle, hne⟩ := hx
        rw [mem_image]
        by_cases ht : x.1 = r ∨ x.1 = s
        · exact ⟨(x.1, x.2), mem_product.2 ⟨by simpa using ht, mem_univ _⟩,
            by simp [min_eq_left hle, max_eq_right hle]⟩
        · by_cases hu : x.2 = r ∨ x.2 = s
          · exact ⟨(x.2, x.1), mem_product.2 ⟨by simpa using hu, mem_univ _⟩,
              by simp [min_eq_right hle, max_eq_left hle]⟩
          · exfalso
            apply hne
            push Not at ht hu
            have hn1 := (hgroup x.1 ht.1 ht.2).1
            have hn2 := (hgroup x.2 hu.1 hu.2).1
            simp only [option1PairFactor]
            rw [hn1, hn2, hentry x.1 x.2 ht hu, hentry x.1 x.1 ht ht]
      calc _ ≤ _ := card_le_card hsub
        _ ≤ #(({r, s} : Finset (Fin B)) ×ˢ (univ : Finset (Fin B))) := card_image_le
        _ ≤ 2 * B := by
          rw [card_product, card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_right _ card_le_two
    unfold changedFactors
    omega

/-- **Sec. IV** (`peixoto2017:sec4:cost`). Moving node `i` to another group changes at most
`4 (k_i + 2) + 2` of the factors of the marginal likelihood of option 2 (Eq. (55)): `O(k_i)`,
whatever the number `B` of groups.

Proof: the factor of a pair changes only with its entry `e_rs`, at most `4 (k_i + 2)` of which
change (`sec3e_locality_card`), and the factor of a group only for `b i` and `s`
(`sec3e_locality_groups`). -/
theorem sec4_cost_option2 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (i : Fin N) (s : Fin B) :
    changedFactors (option2PairFactor A) (option2GroupFactor A) b (Function.update b i s) ≤
      4 * (degree A i + 2) + 2 := by
  classical
  unfold changedFactors
  refine Nat.add_le_add (le_trans (card_le_card fun x hx => ?_) (sec3e_locality_card A hA b i s))
    (le_trans (card_le_card (t := {b i, s}) fun t ht => ?_) card_le_two)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    intro heq
    apply hx.2
    simp only [option2PairFactor]
    split_ifs with h
    · rw [← h] at heq
      rw [heq]
    · rw [heq]
  · simp only [mem_filter, mem_univ, true_and] at ht
    by_contra hts
    simp only [mem_insert, mem_singleton, not_or] at hts
    obtain ⟨h1, h2, -⟩ := sec3e_locality_groups A b i (b i) s rfl t hts.1 hts.2
    exact ht (by simp only [option2GroupFactor]; rw [h1, h2])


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

/-- The length of the adjacency list of `i` is its degree `k_i`. -/
private theorem costs_length_adj (A : Fin N → Fin N → ℕ) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (i : Fin N) : (adj i).length = degree A i := by
  rw [degree]
  simp_rw [← hadj i]
  have := Multiset.sum_count_eq_card (s := univ) (m := ((adj i : List (Fin N)) : Multiset (Fin N)))
    (by simp)
  simpa using this.symm

/-- The adjacency lists hold `2E` entries. -/
private theorem costs_sum_length_adj (A : Fin N → Fin N → ℕ) (hA : IsAdj A)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) :
    ∑ i, (adj i).length = 2 * numEdges A := by
  simp_rw [costs_length_adj A adj hadj]
  exact sum_sum_eq_two_mul_numEdges hA

/-! ### The arrays after a move -/

/-- One write of an entry of a matrix. -/
private def costsW (e : Fin B → Fin B → ℕ) (t u : Fin B) (v : ℕ) : Fin B → Fin B → ℕ :=
  Function.update e t (Function.update (e t) u v)

/-- The four writes of `applyMove` for a group `u` of the scan. -/
private def costsEdgeStep (r s : Fin B) (c : Fin B → ℕ) (e : Fin B → Fin B → ℕ) (u : Fin B) :
    Fin B → Fin B → ℕ :=
  if u = r ∨ u = s then e
  else
    costsW (costsW (costsW (costsW e r u (e r u - c u)) u r
      (costsW e r u (e r u - c u) u r - c u)) s u
      (costsW (costsW e r u (e r u - c u)) u r
        (costsW e r u (e r u - c u) u r - c u) s u + c u)) u s
      (costsW (costsW (costsW e r u (e r u - c u)) u r
        (costsW e r u (e r u - c u) u r - c u)) s u
        (costsW (costsW e r u (e r u - c u)) u r (costsW e r u (e r u - c u) u r - c u) s u + c u)
        u s + c u)

/-- The move of one half-edge of `i` in `applyMove`. -/
private def costsStubStep (st : GroupStats N B) (i : Fin N) (r s : Fin B)
    (sp : (Fin B → ℕ → Fin N × ℕ) × (Fin N → ℕ → ℕ)) (m : ℕ) :
    (Fin B → ℕ → Fin N × ℕ) × (Fin N → ℕ → ℕ) :=
  let p := sp.2 i m
  let last := sp.1 r (st.total r - m - 1)
  let L := Function.update sp.1 r (Function.update (sp.1 r) p last)
  let P := Function.update sp.2 last.1 (Function.update (sp.2 last.1) last.2 p)
  (Function.update L s (Function.update (L s) (st.total s + m) (i, m)),
    Function.update P i (Function.update (P i) m (st.total s + m)))

private theorem applyMove_gives (st : GroupStats N B) (i : Fin N) (r s : Fin B) (sc : Scan B) :
    let c := sc.toGroup
    let e₁ := costsW st.edges r r (st.edges r r - 2 * c r - sc.loops)
    let e₂ := costsW e₁ s s (e₁ s s + 2 * c s + sc.loops)
    let e₃ := costsW e₂ r s (e₂ r s - c s + c r)
    let e₄ := costsW e₃ s r (e₃ s r - c s + c r)
    let tot := Function.update st.total r (st.total r - sc.deg)
    let sz := Function.update st.size r (st.size r - 1)
    let η := Function.update st.degCount r
      (Function.update (st.degCount r) sc.deg (st.degCount r sc.deg - 1))
    let sp := (List.range sc.deg).foldl (costsStubStep st i r s) (st.stubs, st.pos)
    (applyMove st i r s sc).Gives
      ⟨sc.groups.foldl (costsEdgeStep r s c) e₄, Function.update tot s (tot s + sc.deg),
        Function.update sz s (sz s + 1),
        Function.update η s (Function.update (η s) sc.deg (η s sc.deg + 1)), sp.1, sp.2,
        st.scratch⟩ := by
  intro c e₁ e₂ e₃ e₄ tot sz η sp
  unfold applyMove
  refine (Costed.gives_step _).bind ((Costed.gives_step _).bind ((Costed.gives_step _).bind
    ((Costed.gives_step _).bind ((Costed.gives_foldlM _ (fun e u _ => ?_) _).bind
    ((Costed.gives_foldlM _ (fun _ _ _ => Costed.gives_step _) _).bind
    ((Costed.gives_step _).bind ((Costed.gives_step _).bind ((Costed.gives_step _).bind
    ((Costed.gives_step _).bind ((Costed.gives_step _).bind ((Costed.gives_step _).bind
    (Costed.gives_pure _))))))))))))
  unfold costsEdgeStep
  split_ifs
  · exact Costed.gives_step _
  · exact (Costed.gives_step _).bind ((Costed.gives_step _).bind ((Costed.gives_step _).bind
      (Costed.gives_step _)))

/-- The four writes for a group `u` other than `r` and `s`, entry by entry. -/
private theorem costsEdgeStep_apply {r s : Fin B} (hrs : r ≠ s) (c : Fin B → ℕ)
    (e : Fin B → Fin B → ℕ) {u : Fin B} (hur : u ≠ r) (hus : u ≠ s) (t v : Fin B) :
    costsEdgeStep r s c e u t v =
      if t = r ∧ v = u then e r u - c u else if t = u ∧ v = r then e u r - c u
      else if t = s ∧ v = u then e s u + c u else if t = u ∧ v = s then e u s + c u
      else e t v := by
  unfold costsEdgeStep costsW
  rw [ite_eq_right (by tauto)]
  simp only [Function.update_apply]
  by_cases h1 : t = r <;> by_cases h2 : v = u <;> by_cases h3 : t = u <;> by_cases h4 : v = r <;>
    by_cases h5 : t = s <;> by_cases h6 : v = s <;> simp_all

/-- The writes for the groups of a list without repetitions, from a matrix that holds the new
entries `e'` on the pairs of groups covered so far and the old ones `e` elsewhere. -/
private theorem costs_edgeFold {r s : Fin B} (hrs : r ≠ s) (c : Fin B → ℕ)
    (e e' : Fin B → Fin B → ℕ)
    (hmove : ∀ u, u ≠ r → u ≠ s → e' r u = e r u - c u ∧ e' u r = e u r - c u ∧
      e' s u = e s u + c u ∧ e' u s = e u s + c u) :
    ∀ (l : List (Fin B)) (P : Finset (Fin B)) (E : Fin B → Fin B → ℕ), l.Nodup →
      (∀ u ∈ l, u ∉ P) →
      (∀ t v, E t v = if ((t = r ∨ t = s) ∧ (v = r ∨ v = s)) ∨ ((t = r ∨ t = s) ∧ v ∈ P) ∨
        ((v = r ∨ v = s) ∧ t ∈ P) then e' t v else e t v) →
      ∀ t v, l.foldl (costsEdgeStep r s c) E t v =
        if ((t = r ∨ t = s) ∧ (v = r ∨ v = s)) ∨ ((t = r ∨ t = s) ∧ (v ∈ P ∨ v ∈ l)) ∨
          ((v = r ∨ v = s) ∧ (t ∈ P ∨ t ∈ l)) then e' t v else e t v := by
  intro l
  induction l with
  | nil =>
    intro P E _ _ hE t v
    simpa using hE t v
  | cons u l ih =>
    intro P E hnd hP hE t v
    rw [List.foldl_cons]
    have hul : u ∉ l := (List.nodup_cons.1 hnd).1
    have hE' : ∀ t v, costsEdgeStep r s c E u t v =
        if ((t = r ∨ t = s) ∧ (v = r ∨ v = s)) ∨ ((t = r ∨ t = s) ∧ v ∈ insert u P) ∨
          ((v = r ∨ v = s) ∧ t ∈ insert u P) then e' t v else e t v := by
      intro t v
      have huP : u ∉ P := hP u List.mem_cons_self
      by_cases hu : u = r ∨ u = s
      · rw [show costsEdgeStep r s c E u = E by unfold costsEdgeStep; rw [ite_eq_left hu], hE]
        simp only [mem_insert]
        congr 1
        apply propext
        rcases hu with rfl | rfl <;> constructor <;> intro h <;> aesop
      · simp only [not_or] at hu
        obtain ⟨hur, hus⟩ := hu
        obtain ⟨m1, m2, m3, m4⟩ := hmove u hur hus
        have hEu : ∀ x, x = r ∨ x = s → E x u = e x u ∧ E u x = e u x := fun x hx => by
          rw [hE, hE, ite_eq_right (by simp only [not_or]; tauto),
            ite_eq_right (by simp only [not_or]; tauto)]
          exact ⟨rfl, rfl⟩
        rw [costsEdgeStep_apply hrs c E hur hus]
        by_cases hA : t = r ∧ v = u
        · obtain ⟨rfl, rfl⟩ := hA
          rw [ite_eq_left ⟨rfl, rfl⟩, (hEu t (Or.inl rfl)).1, ← m1,
            ite_eq_left (Or.inr (Or.inl ⟨Or.inl rfl, mem_insert_self _ _⟩))]
        · rw [ite_eq_right hA]
          by_cases hB : t = u ∧ v = r
          · obtain ⟨rfl, rfl⟩ := hB
            rw [ite_eq_left ⟨rfl, rfl⟩, (hEu v (Or.inl rfl)).2, ← m2,
              ite_eq_left (Or.inr (Or.inr ⟨Or.inl rfl, mem_insert_self _ _⟩))]
          · rw [ite_eq_right hB]
            by_cases hC : t = s ∧ v = u
            · obtain ⟨rfl, rfl⟩ := hC
              rw [ite_eq_left ⟨rfl, rfl⟩, (hEu t (Or.inr rfl)).1, ← m3,
                ite_eq_left (Or.inr (Or.inl ⟨Or.inr rfl, mem_insert_self _ _⟩))]
            · rw [ite_eq_right hC]
              by_cases hD : t = u ∧ v = s
              · obtain ⟨rfl, rfl⟩ := hD
                rw [ite_eq_left ⟨rfl, rfl⟩, (hEu v (Or.inr rfl)).2, ← m4,
                  ite_eq_left (Or.inr (Or.inr ⟨Or.inr rfl, mem_insert_self _ _⟩))]
              · rw [ite_eq_right hD, hE]
                simp only [mem_insert]
                congr 1
                apply propext
                grind
    rw [ih (insert u P) _ (List.nodup_cons.1 hnd).2
      (fun w hw => by
        simp only [mem_insert, not_or]
        exact ⟨fun h => hul (h ▸ hw), hP w (List.mem_cons_of_mem _ hw)⟩) hE' t v]
    simp only [mem_insert, List.mem_cons]
    congr 1
    apply propext
    grind

/-- A write of one entry of a function of two arguments. -/
private theorem costs_update₂_apply {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β → γ) (a : α) (b : β) (v : γ) (a' : α) (b' : β) :
    Function.update f a (Function.update (f a) b v) a' b' =
      if a' = a ∧ b' = b then v else f a' b' := by
  by_cases ha : a' = a
  · subst ha
    by_cases hb : b' = b
    · subst hb
      simp
    · simp [hb]
  · simp [ha]

/-- The half-edge arrays hold the assignment `g` of the half-edges to the groups, group `t` holding
`len t` of them: each position below `len t` holds a half-edge of `t` that records the position,
and each half-edge is at its recorded position in the array of its group. -/
private def costsStubInv (adj : Fin N → List (Fin N)) (g : Fin N → ℕ → Fin B) (len : Fin B → ℕ)
    (L : Fin B → ℕ → Fin N × ℕ) (P : Fin N → ℕ → ℕ) : Prop :=
  (∀ t u, u < len t → g (L t u).1 (L t u).2 = t ∧ (L t u).2 < (adj (L t u).1).length ∧
      P (L t u).1 (L t u).2 = u) ∧
    ∀ x m, m < (adj x).length → P x m < len (g x m) ∧ L (g x m) (P x m) = (x, m)

/-- One move of a half-edge `(i, m)` from the array of `r` (where the last half-edge of `r` takes
its position) to the end of the array of `s` keeps the arrays holding the assignment. -/
private theorem costs_stubInv_step (adj : Fin N → List (Fin N)) {r s : Fin B} (hrs : r ≠ s)
    (g : Fin N → ℕ → Fin B) (len : Fin B → ℕ) (L : Fin B → ℕ → Fin N × ℕ) (P : Fin N → ℕ → ℕ)
    (hinv : costsStubInv adj g len L P) (i : Fin N) (m : ℕ) (hm : m < (adj i).length)
    (hg : g i m = r) (ql qa : ℕ) (hql : ql = len r - 1) (hqa : qa = len s)
    (len' : Fin B → ℕ)
    (hlen' : ∀ t, len' t = if t = r then len r - 1 else if t = s then len s + 1 else len t) :
    let p := P i m
    let last := L r ql
    let L₁ := Function.update L r (Function.update (L r) p last)
    let P₁ := Function.update P last.1 (Function.update (P last.1) last.2 p)
    costsStubInv adj (fun x m' => if x = i ∧ m' = m then s else g x m') len'
      (Function.update L₁ s (Function.update (L₁ s) qa (i, m)))
      (Function.update P₁ i (Function.update (P₁ i) m qa)) := by
  intro p last L₁ P₁
  subst hql hqa
  have hlen'' : len' = fun t => if t = r then len r - 1 else if t = s then len s + 1 else len t :=
    funext hlen'
  subst hlen''
  obtain ⟨h1, h2⟩ := hinv
  obtain ⟨hp, hLp⟩ := h2 i m hm
  rw [hg] at hp hLp
  obtain ⟨hlg, hll, hlP⟩ := h1 r (len r - 1) (by omega)
  -- `last` is `(i, m)` exactly when `p` is the last position of `r`
  have hlast : last = (i, m) ↔ p = len r - 1 := by
    constructor
    · intro h
      have := hlP
      rw [show L r (len r - 1) = (i, m) from h] at this
      exact this
    · intro h
      show L r (len r - 1) = (i, m)
      rw [← h]
      exact hLp
  have hL₂ : ∀ t u, Function.update L₁ s (Function.update (L₁ s) (len s) (i, m)) t u =
      if t = s ∧ u = len s then (i, m) else if t = r ∧ u = p then last else L t u := by
    intro t u
    rw [costs_update₂_apply]
    by_cases h : t = s ∧ u = len s
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      exact costs_update₂_apply L r p last t u
  have hP₂ : ∀ x n, Function.update P₁ i (Function.update (P₁ i) m (len s)) x n =
      if x = i ∧ n = m then len s else if x = last.1 ∧ n = last.2 then p else P x n := by
    intro x n
    rw [costs_update₂_apply]
    by_cases h : x = i ∧ n = m
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      exact costs_update₂_apply P last.1 last.2 p x n
  refine ⟨fun t u hu => ?_, fun x n hn => ?_⟩
  · rw [hL₂]
    by_cases hA : t = s ∧ u = len s
    · obtain ⟨rfl, rfl⟩ := hA
      rw [ite_eq_left ⟨rfl, rfl⟩, hP₂]
      simp [hm]
    · rw [ite_eq_right hA]
      by_cases hB : t = r ∧ u = p
      · obtain ⟨rfl, rfl⟩ := hB
        have hu' : p < len t - 1 := by simpa using hu
        have hne : last ≠ (i, m) := fun h => by have := hlast.1 h; omega
        rw [ite_eq_left ⟨rfl, rfl⟩, hP₂]
        have hne' : ¬ (last.1 = i ∧ last.2 = m) := fun h => hne (Prod.ext h.1 h.2)
        simp only [hne', ite_false, and_self, ite_true]
        exact ⟨hlg, hll, trivial⟩
      · rw [ite_eq_right hB]
        -- a half-edge that stays at its position
        have hlen : u < len t := by
          by_cases ht : t = r
          · subst ht; simp only [ite_true] at hu; omega
          · by_cases hts : t = s
            · subst hts
              simp only [ht, ite_false, ite_true] at hu
              have : u ≠ len t := fun h => hA ⟨rfl, h⟩
              omega
            · simpa [ht, hts] using hu
        obtain ⟨hy1, hy2, hy3⟩ := h1 t u hlen
        have hyim : ¬ ((L t u).1 = i ∧ (L t u).2 = m) := by
          rintro ⟨hx, hn⟩
          have : g (L t u).1 (L t u).2 = r := by rw [hx, hn, hg]
          rw [hy1] at this
          subst this
          have hpu : p = u := by
            have := hy3
            rw [hx, hn] at this
            exact this
          exact hB ⟨rfl, hpu.symm⟩
        have hylast : ¬ ((L t u).1 = last.1 ∧ (L t u).2 = last.2) := by
          rintro ⟨hx, hn⟩
          have hgt : t = r := by rw [← hy1, hx, hn, hlg]
          subst hgt
          have : u = len t - 1 := by
            rw [← hy3, hx, hn, hlP]
          have : p ≠ len t - 1 := fun h => hB ⟨rfl, by omega⟩
          simp only [ite_true] at hu
          omega
        refine ⟨?_, hy2, ?_⟩
        · simp only [hyim, ite_false]
          exact hy1
        · rw [hP₂]
          simp only [hyim, hylast, ite_false]
          exact hy3
  · by_cases hA : x = i ∧ n = m
    · obtain ⟨rfl, rfl⟩ := hA
      dsimp only
      rw [ite_eq_left (⟨rfl, rfl⟩ : x = x ∧ n = n), hP₂, ite_eq_left (⟨rfl, rfl⟩ : x = x ∧ n = n),
        ite_eq_right (Ne.symm hrs), ite_eq_left (rfl : s = s), hL₂,
        ite_eq_left (⟨rfl, rfl⟩ : s = s ∧ len s = len s)]
      exact ⟨Nat.lt_succ_self _, rfl⟩
    · simp only [hA, ite_false]
      rw [hP₂, ite_eq_right hA]
      by_cases hB : x = last.1 ∧ n = last.2
      · rw [ite_eq_left hB]
        have hne : last ≠ (i, m) := fun h => hA ⟨by rw [hB.1, h], by rw [hB.2, h]⟩
        have hp' : p ≠ len r - 1 := fun h => hne (hlast.2 h)
        have hgx : g x n = r := by rw [hB.1, hB.2, hlg]
        rw [hgx, hL₂]
        simp only [hrs, false_and, ite_false, and_self, ite_true]
        refine ⟨by omega, ?_⟩
        exact Prod.ext hB.1.symm hB.2.symm
      · rw [ite_eq_right hB]
        obtain ⟨hq, hLq⟩ := h2 x n hn
        rw [hL₂]
        by_cases ht : g x n = r
        · rw [ht] at hq hLq ⊢
          have hqp : P x n ≠ p := fun h => hA (by
            rw [h] at hLq
            rw [hLp] at hLq
            exact ⟨(Prod.ext_iff.1 hLq).1.symm, (Prod.ext_iff.1 hLq).2.symm⟩)
          have hql : P x n ≠ len r - 1 := fun h => hB (by
            rw [h] at hLq
            exact ⟨(Prod.ext_iff.1 hLq).1.symm, (Prod.ext_iff.1 hLq).2.symm⟩)
          simp only [hrs, false_and, ite_false, hqp, and_false, ite_true]
          exact ⟨by omega, hLq⟩
        · by_cases hts : g x n = s
          · rw [hts] at hq hLq ⊢
            simp only [Ne.symm hrs, ite_false, ite_true, false_and, (Nat.ne_of_lt hq), and_false]
            exact ⟨by omega, hLq⟩
          · simp only [ht, hts, ite_false, false_and]
            exact ⟨hq, hLq⟩

/-- The invariant of the half-edge arrays depends on the assignment only at the half-edges. -/
private theorem costs_stubInv_congr (adj : Fin N → List (Fin N)) {g g' : Fin N → ℕ → Fin B}
    (hg : ∀ x m, m < (adj x).length → g x m = g' x m) (len : Fin B → ℕ)
    (L : Fin B → ℕ → Fin N × ℕ) (P : Fin N → ℕ → ℕ) (h : costsStubInv adj g len L P) :
    costsStubInv adj g' len L P := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun t u hu => ?_, fun x m hm => ?_⟩
  · obtain ⟨a, b, c⟩ := h1 t u hu
    exact ⟨(hg _ _ b) ▸ a, b, c⟩
  · rw [← hg x m hm]
    exact h2 x m hm

/-- The moves of the half-edges `(i, 0), …, (i, m - 1)` from `r` to `s`. -/
private theorem costs_stubFold (adj : Fin N → List (Fin N)) (st : GroupStats N B)
    (b : Fin N → Fin B) (i : Fin N) {s : Fin B} (hs : b i ≠ s)
    (hinv : costsStubInv adj (fun x _ => b x) st.total st.stubs st.pos)
    (hk : (adj i).length ≤ st.total (b i)) :
    ∀ m ≤ (adj i).length, costsStubInv adj (fun x m' => if x = i ∧ m' < m then s else b x)
      (fun t => if t = b i then st.total (b i) - m else if t = s then st.total s + m
        else st.total t)
      ((List.range m).foldl (costsStubStep st i (b i) s) (st.stubs, st.pos)).1
      ((List.range m).foldl (costsStubStep st i (b i) s) (st.stubs, st.pos)).2 := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldl_nil]
    refine costs_stubInv_congr adj (g := fun x _ => b x) (fun x m _ => by simp) _ _ _ ?_
    convert hinv using 2 with t
    by_cases h1 : t = b i
    · subst h1; simp
    · by_cases h2 : t = s
      · subst h2; simp [h1]
      · simp [h1, h2]
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have key := costs_stubInv_step adj hs _ _ _ _ (ih (by omega)) i m (by omega)
      (by simp) (st.total (b i) - m - 1) (st.total s + m) (by simp)
      (by simp [Ne.symm hs])
      (fun t => if t = b i then st.total (b i) - (m + 1) else if t = s then st.total s + (m + 1)
        else st.total t)
      (fun t => by
        by_cases h1 : t = b i
        · subst h1; simp; omega
        · by_cases h2 : t = s
          · subst h2; simp [h1]; omega
          · simp [h1, h2])
    refine costs_stubInv_congr adj (fun x m' _ => ?_) _ _ _ key
    by_cases hx : x = i
    · subst hx
      by_cases hm' : m' = m
      · simp [hm']
      · simp only [true_and, hm', ite_false]
        congr 1
        apply propext
        omega
    · simp [hx]

/-- Clearing the scratch array sets the entries of the groups of the scan to `0`. -/
private theorem clearScratch_gives (sc : Scan B) :
    (clearScratch sc).Gives (fun t => if t ∈ sc.groups then 0 else sc.toGroup t) := by
  unfold clearScratch
  have h : ∀ (l : List (Fin B)) (z : Fin B → ℕ),
      l.foldl (fun z u => Function.update z u 0) z = fun t => if t ∈ l then 0 else z t := by
    intro l
    induction l with
    | nil => intro z; simp
    | cons u l ih =>
      intro z
      rw [List.foldl_cons, ih]
      funext t
      by_cases ht : t = u
      · subst ht; simp
      · simp [ht]
  rw [← h]
  exact Costed.gives_foldlM _ (fun _ _ _ => Costed.gives_step _) _

/-- The arrays that `applyMove` returns, with the scratch array cleared, hold the partition after
the move. -/
private theorem applyMove_represents (A : Fin N → Fin N → ℕ) (hA : IsAdj A)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (b : Fin N → Fin B)
    (st : GroupStats N B) (hst : st.Represents adj A b) (i : Fin N) (s : Fin B) (hs : b i ≠ s) :
    ({ (applyMove st i (b i) s ((adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩)).value with
        scratch := (clearScratch ((adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩)).value } :
        GroupStats N B).Represents adj A (Function.update b i s) := by
  obtain ⟨hedges, htotal, hsize, hdegc, hscratch, hS1, hS2⟩ := hst
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := scan_spec A (adj i) b i (hadj i)
  rw [← hscratch] at hv1 hv2 hv3 hv4 hv5
  set sc := (adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩ with hsc
  rw [(applyMove_gives st i (b i) s sc).value_eq, (clearScratch_gives sc).value_eq]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := costs_entries_move A hA b i s hs
  have hup := costs_stats_update A b i s
  -- the half-edges
  have hstubs : costsStubInv adj (fun x _ => Function.update b i s x)
      (Function.update (Function.update st.total (b i) (st.total (b i) - sc.deg)) s
        (Function.update st.total (b i) (st.total (b i) - sc.deg) s + sc.deg))
      ((List.range sc.deg).foldl (costsStubStep st i (b i) s) (st.stubs, st.pos)).1
      ((List.range sc.deg).foldl (costsStubStep st i (b i) s) (st.stubs, st.pos)).2 := by
    have hk : (adj i).length ≤ st.total (b i) := by
      rw [costs_length_adj A adj hadj, htotal, edgeTotal_blockEdges_eq_degreeTotal, degreeTotal]
      exact single_le_sum (f := degree A) (fun _ _ => Nat.zero_le _) (by simp)
    have key := costs_stubFold adj st b i hs ⟨hS1, hS2⟩ hk (adj i).length le_rfl
    have key' := costs_stubInv_congr adj (g' := fun x _ => Function.update b i s x)
      (fun x m hm => by
        by_cases hx : x = i
        · subst hx; simp [hm]
        · simp [hx]) _ _ _ key
    have hlen : (fun t => if t = b i then st.total (b i) - (adj i).length
        else if t = s then st.total s + (adj i).length else st.total t) =
        Function.update (Function.update st.total (b i) (st.total (b i) - (adj i).length)) s
          (Function.update st.total (b i) (st.total (b i) - (adj i).length) s +
            (adj i).length) := by
      funext t
      by_cases hts : t = s
      · subst hts; simp [Ne.symm hs]
      · rw [Function.update_of_ne hts]
        by_cases htr : t = b i
        · subst htr; simp
        · simp [htr, hts]
    rw [hlen] at key'
    rw [hv3, ← costs_length_adj A adj hadj]
    exact key'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the edge counts
    funext t v
    dsimp only
    have hE4 : ∀ t v, costsW (costsW (costsW (costsW st.edges (b i) (b i)
        (st.edges (b i) (b i) - 2 * sc.toGroup (b i) - sc.loops)) s s
        (costsW st.edges (b i) (b i) (st.edges (b i) (b i) - 2 * sc.toGroup (b i) - sc.loops) s s +
          2 * sc.toGroup s + sc.loops)) (b i) s
        (costsW (costsW st.edges (b i) (b i)
          (st.edges (b i) (b i) - 2 * sc.toGroup (b i) - sc.loops)) s s
          (costsW st.edges (b i) (b i) (st.edges (b i) (b i) - 2 * sc.toGroup (b i) - sc.loops)
            s s + 2 * sc.toGroup s + sc.loops) (b i) s - sc.toGroup s + sc.toGroup (b i))) s (b i)
        (costsW (costsW (costsW st.edges (b i) (b i)
          (st.edges (b i) (b i) - 2 * sc.toGroup (b i) - sc.loops)) s s
          (costsW st.edges (b i) (b i) (st.edges (b i) (b i) - 2 * sc.toGroup (b i) - sc.loops)
            s s + 2 * sc.toGroup s + sc.loops)) (b i) s
          (costsW (costsW st.edges (b i) (b i)
            (st.edges (b i) (b i) - 2 * sc.toGroup (b i) - sc.loops)) s s
            (costsW st.edges (b i) (b i) (st.edges (b i) (b i) - 2 * sc.toGroup (b i) - sc.loops)
              s s + 2 * sc.toGroup s + sc.loops) (b i) s - sc.toGroup s + sc.toGroup (b i))
          s (b i) - sc.toGroup s + sc.toGroup (b i)) t v =
        if ((t = b i ∨ t = s) ∧ (v = b i ∨ v = s)) ∨
          ((t = b i ∨ t = s) ∧ v ∈ (∅ : Finset (Fin B))) ∨
          ((v = b i ∨ v = s) ∧ t ∈ (∅ : Finset (Fin B)))
        then blockEdges A (Function.update b i s) t v else blockEdges A b t v := by
      intro t v
      simp only [costsW, costs_update₂_apply, notMem_empty, and_false, or_false, hedges, hv1, hv2]
      by_cases ht1 : t = b i <;> by_cases ht2 : t = s <;> by_cases hv1' : v = b i <;>
        by_cases hv2' : v = s <;> simp_all
    rw [costs_edgeFold hs sc.toGroup (blockEdges A b) (blockEdges A (Function.update b i s))
      (fun u hur hus => by rw [hv1]; exact h2 u hur hus) sc.groups ∅ _ hv4 (fun _ _ =>
          notMem_empty _)
      hE4 t v]
    simp only [notMem_empty, false_or]
    split_ifs with hcov
    · rfl
    · -- an entry that no write covers does not change
      simp only [not_or, not_and] at hcov
      have hc0 : ∀ u, u ∉ sc.groups → costsCount A b i u = 0 := fun u hu => by
        by_contra h; exact hu ((hv5 u).2 h)
      by_cases ht : t = b i ∨ t = s
      · have hv : v ≠ b i ∧ v ≠ s := hcov.1 ht
        have hvg := hc0 v (hcov.2.1 ht)
        rcases ht with rfl | rfl
        · rw [(h2 v hv.1 hv.2).1, hvg, Nat.sub_zero]
        · rw [(h2 v hv.1 hv.2).2.2.1, hvg, Nat.add_zero]
      · simp only [not_or] at ht
        by_cases hv : v = b i ∨ v = s
        · have htg := hc0 t (hcov.2.2 hv)
          rcases hv with rfl | rfl
          · rw [(h2 t ht.1 ht.2).2.1, htg, Nat.sub_zero]
          · rw [(h2 t ht.1 ht.2).2.2.2, htg, Nat.add_zero]
        · simp only [not_or] at hv
          exact (h1 t v ht.1 ht.2 hv.1 hv.2).symm
  · -- the numbers of half-edges
    funext t
    dsimp only
    obtain ⟨-, he, -⟩ := hup t
    rw [hv3, htotal]
    by_cases hts : t = s
    · subst hts
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hs), hs, ite_true,
        ite_false, add_zero] at he ⊢
      omega
    · rw [Function.update_of_ne hts]
      by_cases htr : t = b i
      · subst htr
        simp only [Function.update_self, ite_true, Ne.symm hs, ite_false, add_zero] at he ⊢
        omega
      · rw [Function.update_of_ne htr]
        simp only [Ne.symm htr, Ne.symm hts, ite_false, add_zero] at he
        exact he.symm
  · -- the sizes
    funext t
    dsimp only
    obtain ⟨hn, -, -⟩ := hup t
    rw [hsize]
    by_cases hts : t = s
    · subst hts
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hs), hs, ite_true,
        ite_false, add_zero] at hn ⊢
      omega
    · rw [Function.update_of_ne hts]
      by_cases htr : t = b i
      · subst htr
        simp only [Function.update_self, ite_true, Ne.symm hs, ite_false, add_zero] at hn ⊢
        omega
      · rw [Function.update_of_ne htr]
        simp only [Ne.symm htr, Ne.symm hts, ite_false, add_zero] at hn
        exact hn.symm
  · -- the degree counts
    funext t d
    dsimp only
    obtain ⟨-, -, hd⟩ := hup t
    have hd := hd d
    rw [hv3, hdegc]
    by_cases hts : t = s
    · subst hts
      rw [costs_update₂_apply, Function.update_of_ne (Ne.symm hs)]
      simp only [hs, true_and, false_and, ite_false, add_zero] at hd ⊢
      by_cases hkd : d = degree A i
      · subst hkd; simp at hd ⊢; omega
      · simp only [hkd, ite_false]
        simp only [Ne.symm hkd, ite_false, add_zero] at hd
        exact hd.symm
    · rw [costs_update₂_apply, ite_eq_right (fun h => hts h.1)]
      by_cases htr : t = b i
      · subst htr
        rw [costs_update₂_apply]
        simp only [Ne.symm hs, true_and, false_and, ite_false, add_zero] at hd ⊢
        by_cases hkd : d = degree A i
        · subst hkd; simp at hd ⊢; omega
        · simp only [hkd, ite_false]
          simp only [Ne.symm hkd, ite_false, add_zero] at hd
          exact hd.symm
      · rw [costs_update₂_apply, ite_eq_right (fun h => htr h.1)]
        simp only [Ne.symm htr, Ne.symm hts, false_and, ite_false, add_zero] at hd
        exact hd.symm
  · -- the scratch array is cleared
    funext t
    dsimp only
    split_ifs with ht
    · rfl
    · rw [hv1]
      by_contra h
      exact ht ((hv5 t).2 h)
  · exact hstubs.1
  · exact hstubs.2

/-- **Sec. VI** (`peixoto2017:sec6:sweep`). The threshold of the sweeps accepts a move with the
probability of Eq. (77): for `u` uniform on `(0, 1)`, the event `ln u < Δ + ln ρ`, where `Δ` is the
change of the log-probability (Eq. (78)) and `ρ = P(s → r)/P(r → s)` the ratio of the proposal
probabilities, has probability `min{1, e^Δ ρ}`, the acceptance `temperedAcceptance 1 Δ ρ` of
Eq. (77). So a sweep whose thresholds are `θ_i = ln u_i`, with independent uniform `u_i`, makes
each move it attempts with the probability of the Metropolis-Hastings step.

Proof: for `u > 0`, `ln u < c` if and only if `u < e^c`, so the event is the interval
`(0, min{1, e^{Δ + ln ρ}})`, whose length is `min{1, e^Δ ρ}`. -/
theorem sec6_threshold_accept (Δ ρ : ℝ) (hρ : 0 < ρ) :
    MeasureTheory.volume.real {u : ℝ | u ∈ Set.Ioo 0 1 ∧ Real.log u < Δ + Real.log ρ} =
      temperedAcceptance 1 Δ ρ := by
  have hset : {u : ℝ | u ∈ Set.Ioo 0 1 ∧ Real.log u < Δ + Real.log ρ} =
      Set.Ioo 0 (min 1 (Real.exp Δ * ρ)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, lt_min_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩
      refine ⟨h0, h1, ?_⟩
      rw [Real.log_lt_iff_lt_exp h0, Real.exp_add, Real.exp_log hρ] at h
      exact h
    · rintro ⟨h0, h1, h⟩
      refine ⟨⟨h0, h1⟩, ?_⟩
      rw [Real.log_lt_iff_lt_exp h0, Real.exp_add, Real.exp_log hρ]
      exact h
  rw [hset, Real.volume_real_Ioo_of_le (le_min zero_le_one (by positivity)), sub_zero,
    temperedAcceptance, one_mul]

/-- One move attempt of a sweep at node `i`, from the partition `b` and its arrays `st`, with the
logarithm of the ratio of the proposal probabilities of the reverse and the forward move computed
by `ratio` from the arrays, the two groups and the scan of `i`. The proposed group `s = prop i` is
rejected at once if it is the group `r` of `i`, if `i` is alone in `r`, or if `r` and `s` are in
different groups of level 2 (`up r ≠ up s`). Otherwise the move is accepted when
`θ_i < Δ ln P + ln (P(s → r) / P(r → s))`, the Metropolis-Hastings criterion of Eq. (77) with
`θ_i = ln u_i` for a uniform `u_i ∈ (0, 1)`. An accepted move updates the partition and its arrays,
reading the counts of the scan, and then clears the scratch array; a rejected one clears it after
the decision. -/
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
    if accept then
      let st ← applyMove x.2 i r s sc
      let b ← Costed.step (Function.update x.1 i s)
      let z ← clearScratch sc
      pure (b, { st with scratch := z })
    else
      let z ← clearScratch sc
      pure (x.1, { x.2 with scratch := z })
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

private theorem applyMove_within (st : GroupStats N B) (i : Fin N) (r s : Fin B) (sc : Scan B) :
    (applyMove st i r s sc).Within (10 + 4 * sc.groups.length + sc.deg) := by
  unfold applyMove
  refine ((Costed.within_step _).bind fun _ => (Costed.within_step _).bind fun _ =>
    (Costed.within_step _).bind fun _ => (Costed.within_step _).bind fun _ =>
    (Costed.within_foldlM (fun _ => 4) _ (fun e u _ => ?_) _).bind fun _ =>
    (Costed.within_foldlM (fun _ => 1) _ (fun _ _ _ => Costed.within_step _) _).bind fun _ =>
    (Costed.within_step _).bind fun _ => (Costed.within_step _).bind fun _ =>
    (Costed.within_step _).bind fun _ => (Costed.within_step _).bind fun _ =>
    (Costed.within_step _).bind fun _ => (Costed.within_step _).bind fun _ =>
    Costed.within_pure _).mono ?_
  · exact Costed.within_ite (fun _ => (Costed.within_step _).mono (by norm_num))
      (fun _ => ((Costed.within_step _).bind fun _ => (Costed.within_step _).bind fun _ =>
        (Costed.within_step _).bind fun _ => Costed.within_step _).mono le_rfl)
  · simp
    omega

/-- A move attempt of a sweep takes at most `21 + c₀ + (8 + c₁) k_i` steps when the proposal ratio
takes at most `c₀ + c₁ g` steps, `g` the number of groups of the scan. -/
private theorem sweepStepWith_within (ratio : GroupStats N B → Fin B → Fin B → Scan B → Costed ℝ)
    (c₀ c₁ : ℕ) (hratio : ∀ st r s (sc : Scan B),
        (ratio st r s sc).Within (c₀ + c₁ * sc.groups.length))
    (kind : DegreePriorKind) (tab : LogTables) (up : Fin B → ℕ) (adj : Fin N → List (Fin N))
    (prop : Fin N → Fin B) (θ : Fin N → ℝ) (x : (Fin N → Fin B) × GroupStats N B) (i : Fin N) :
    (sweepStepWith ratio kind tab up adj prop θ x i).Within
      (21 + c₀ + (8 + c₁) * (adj i).length) := by
  obtain ⟨hk, hg⟩ := scan_value_length x.2.scratch x.1 i (adj i)
  set v := (adj i).foldl (scanStep x.1 i) ⟨x.2.scratch, 0, [], 0⟩ with hv
  unfold sweepStepWith
  refine ((Costed.within_step _).bind (d := 1 + (1 + (18 + c₀ + (8 + c₁) * (adj i).length)))
    fun r => (Costed.within_step _).bind fun s => (Costed.within_step _).bind fun allowed =>
      Costed.within_ite (fun _ => ?_) (fun _ => (Costed.within_pure _).mono (Nat.zero_le _))).mono
    (by omega)
  have hin : ∀ r s : Fin B, (do
      let dp ← pairDelta tab x.2 r s v
      let dg ← groupDelta kind tab x.2 r s v.deg
      let lr ← ratio x.2 r s v
      let accept ← Costed.step (decide (θ i < dp + dg + lr))
      if accept then
        let st ← applyMove x.2 i r s v
        let b ← Costed.step (Function.update x.1 i s)
        let z ← clearScratch v
        pure (b, { st with scratch := z })
      else
        let z ← clearScratch v
        pure (x.1, { x.2 with scratch := z }) : Costed ((Fin N → Fin B) × GroupStats N B)).Within
        (3 + v.groups.length + (3 + (c₀ + c₁ * v.groups.length + (1 +
          (10 + 4 * v.groups.length + v.deg + (1 + (v.groups.length + 0))))))) := fun r s =>
    (pairDelta_within tab x.2 r s v).bind fun _ => (groupDelta_within kind tab x.2 r s _).bind
      fun _ => (hratio x.2 r s v).bind fun _ => (Costed.within_step _).bind fun _ =>
        Costed.within_ite
          (fun _ => (applyMove_within x.2 i r s v).bind fun _ => (Costed.within_step _).bind
            fun _ => (clearScratch_within v).bind fun _ => Costed.within_pure _)
          (fun _ => ((clearScratch_within v).bind fun _ => Costed.within_pure _).mono (by omega))
  refine ((scanNeighbours_runs x.2.scratch x.1 i (adj i)).bind_within (hin _ _)).mono ?_
  rw [hk] at *
  have : c₁ * v.groups.length ≤ c₁ * (adj i).length := Nat.mul_le_mul_left _ hg
  nlinarith

/-- **Sec. VI** (`peixoto2017:sec6:sweep`). A sweep whose proposal ratio is computed by `ratio`
in at most `c₀ + c₁ g` steps, `g` the number of groups of the scan of the node, takes at most
`(21 + c₀) N + 2 (8 + c₁) E` steps on a network with `N` nodes and `E` edges, whatever the number
`B` of groups and the state it starts from: `O(N + E)`, each node costing `O(k_i + 1)`.

The moves are those that keep the number `B` of groups: the proposals are among the existing
groups, and the move of a node alone in its group is rejected at once. The paper's sweep also
proposes a new group (Eqs. (79)-(80)) and moves a node alone in its group; these moves change the
size of a group of level 2, and a move into a new group can change a number of factors of the joint
that grows with `B` whatever `k_i` (`sec3e_locality_newGroup_unbounded`). The claim that a sweep
takes `O(E)` is proved for the moves that keep `B`, as `sec3e_moveDelta_steps` is for one move.

Proof: each attempt takes at most `21 + c₀ + 2k_i + (6 + c₁) g` steps, `g ≤ k_i`, and the degrees
add up to `2E`. -/
theorem sec6_sweepWith_steps (ratio : GroupStats N B → Fin B → Fin B → Scan B → Costed ℝ)
    (c₀ c₁ : ℕ) (hratio : ∀ st r s (sc : Scan B),
        (ratio st r s sc).Within (c₀ + c₁ * sc.groups.length))
    (kind : DegreePriorKind) (tab : LogTables) (A : Fin N → Fin N → ℕ) (hA : IsAdj A)
    (up : Fin B → ℕ) (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j)
    (prop : Fin N → Fin B) (θ : Fin N → ℝ) (x : (Fin N → Fin B) × GroupStats N B) :
    (sweepWith ratio kind tab up adj prop θ x).steps ≤
      (21 + c₀) * N + (8 + c₁) * (2 * numEdges A) := by
  refine ((Costed.within_foldlM (fun i => 21 + c₀ + (8 + c₁) * (adj i).length) _
    (fun x i _ => sweepStepWith_within ratio c₀ c₁ hratio kind tab up adj prop θ x i) x).mono
    (le_of_eq ?_)).steps_le
  rw [← costs_sum_length_adj A hA adj hadj, ← Fin.sum_univ_def, sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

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

/-- Two groups in the same group of level 2: the move keeps the edge counts of the level above. -/
private theorem costs_keeps_of_parent (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (h : Hierarchy B)
    (i : Fin N) (s : Fin B) (hp : h.parent (b i) = h.parent s) :
    KeepsNextLevel A b (Function.update b i s) h := by
  cases h with
  | top => trivial
  | step hn c rest =>
    simp only [Hierarchy.parent] at hp
    have hc : c (b i) = c s := Fin.ext hp
    show blockEdges (blockEdges A (Function.update b i s)) c = blockEdges (blockEdges A b) c
    rw [← costs_blockEdges_comp, ← costs_blockEdges_comp]
    congr 1
    funext x
    by_cases hx : x = i
    · subst hx
      simp [hc]
    · simp [Function.update_of_ne hx]

/-- The arrays with a zero scratch array hold the same partition. -/
private theorem costs_represents_scratch (adj : Fin N → List (Fin N)) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (st : GroupStats N B) (hst : st.Represents adj A b) (z : Fin B → ℕ)
    (hz : z = fun _ => 0) : ({ st with scratch := z } : GroupStats N B).Represents adj A b := by
  obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := hst
  exact ⟨h1, h2, h3, h4, hz, h6, h7⟩

/-- One move attempt of a sweep, from a state of positive probability with arrays that hold its
partition: the Metropolis-Hastings decision `moveSpec`, a state of positive probability, and
arrays that hold it, when the proposal ratio is computed by `ratio` as `lratio`. -/
private theorem sweepStepWith_spec (ratio : GroupStats N B → Fin B → Fin B → Scan B → Costed ℝ)
    (lratio : (Fin N → Fin B) → Fin N → Fin B → ℝ) (kind : DegreePriorKind) (E : ℕ)
    (A : Fin N → Fin N → ℕ) (h : Hierarchy B) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (tab : LogTables) (htab : tab.Correct)
    (prop : Fin N → Fin B) (θ : Fin N → ℝ) (b : Fin N → Fin B) (st : GroupStats N B)
    (hst : st.Represents adj A b) (hpos : 0 < nestedJoint kind E A b h) (i : Fin N)
    (hratio : b i ≠ prop i → (ratio st (b i) (prop i)
      ((adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩)).Gives (lratio b i (prop i))) :
    (sweepStepWith ratio kind tab h.parent adj prop θ (b, st) i).value.1 =
        moveSpec lratio kind E A h (θ i) b i (prop i) ∧
      (sweepStepWith ratio kind tab h.parent adj prop θ (b, st) i).value.2.Represents adj A
        (sweepStepWith ratio kind tab h.parent adj prop θ (b, st) i).value.1 ∧
      0 < nestedJoint kind E A
        (sweepStepWith ratio kind tab h.parent adj prop θ (b, st) i).value.1 h
      := by
  obtain ⟨hA, hb, hN, hBF, hHP⟩ := costs_state_pos kind E A b h hpos
  have hsize := hst.2.2.1
  have hscratch := hst.2.2.2.2.1
  set v := (adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩ with hv
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := scan_spec A (adj i) b i (hadj i)
  rw [← hscratch, ← hv] at hv1 hv2 hv3 hv4 hv5
  -- the cleared scratch array is zero
  have hz : (clearScratch v).value = fun _ => 0 := by
    rw [(clearScratch_gives v).value_eq]
    funext t
    split_ifs with ht
    · rfl
    · rw [hv1]
      by_contra h0
      exact ht ((hv5 t).2 h0)
  by_cases hallowed : b i ≠ prop i ∧ 2 ≤ blockSize b (b i) ∧ h.parent (b i) = h.parent (prop i)
  · obtain ⟨hs, hi, hp⟩ := hallowed
    have hkeep := costs_keeps_of_parent A b h i (prop i) hp
    have hΔ := (moveDelta_value kind tab st adj b i (prop i) hs).symm.trans
      (sec3e_moveDelta_correct kind E A b h adj hadj st hst tab htab i (prop i) hi hkeep hpos)
    rw [← hv] at hΔ
    have hpos' : 0 < nestedJoint kind E A (Function.update b i (prop i)) h := by
      have hJ : nestedJoint kind E A (Function.update b i (prop i)) h =
          bottomFactor kind A (Function.update b i (prop i)) *
            hierarchyPrior E (blockEdges A (Function.update b i (prop i))) h := rfl
      rw [hJ, costs_hierarchyPrior_keeps E hA h hkeep]
      exact mul_pos (costs_bottomFactor_pos kind A hA _ (costs_surjective_update b hb i _ hi)
          hN) hHP
    have hdec : decide (b i ≠ prop i ∧ 2 ≤ st.size (b i) ∧ h.parent (b i) = h.parent (prop i)) =
        true := by
      rw [hsize]
      exact decide_eq_true ⟨hs, hi, hp⟩
    by_cases hacc : θ i < Real.log (nestedJoint kind E A (Function.update b i (prop i)) h) -
        Real.log (nestedJoint kind E A b h) + lratio b i (prop i)
    · have hg : (sweepStepWith ratio kind tab h.parent adj prop θ (b, st) i).Gives
          (Function.update b i (prop i),
            { (applyMove st i (b i) (prop i) v).value with
              scratch := (clearScratch v).value }) := by
        unfold sweepStepWith
        refine (Costed.gives_step _).bind ((Costed.gives_step _).bind ((Costed.gives_step _).bind
          ?_))
        rw [hdec, ite_eq_left rfl]
        refine (scanNeighbours_runs st.scratch b i (adj i)).gives.bind ?_
        rw [← hv]
        refine (pairDelta_gives tab st (b i) (prop i) v).bind
          ((groupDelta_gives kind tab st (b i) (prop i) v.deg).bind ((hratio hs).bind
            ((Costed.gives_step _).bind ?_)))
        rw [← (pairDelta_gives tab st (b i) (prop i) v).value_eq,
          ← (groupDelta_gives kind tab st (b i) (prop i) v.deg).value_eq, hΔ,
          decide_eq_true hacc, ite_eq_left rfl]
        obtain ⟨d, hd⟩ := applyMove_gives st i (b i) (prop i) v
        refine Costed.Gives.bind ⟨d, hd⟩ ((Costed.gives_step _).bind
          ((clearScratch_gives v).bind ?_))
        rw [← (applyMove_gives st i (b i) (prop i) v).value_eq,
          ← (clearScratch_gives v).value_eq]
        exact Costed.gives_pure _
      rw [hg.value_eq]
      refine ⟨?_, applyMove_represents A hA adj hadj b st hst i (prop i) hs, hpos'⟩
      unfold moveSpec
      rw [ite_eq_left ⟨hs, hi, hp, hacc⟩]
    · have hg : (sweepStepWith ratio kind tab h.parent adj prop θ (b, st) i).Gives
          (b, { st with scratch := (clearScratch v).value }) := by
        unfold sweepStepWith
        refine (Costed.gives_step _).bind ((Costed.gives_step _).bind ((Costed.gives_step _).bind
          ?_))
        rw [hdec, ite_eq_left rfl]
        refine (scanNeighbours_runs st.scratch b i (adj i)).gives.bind ?_
        rw [← hv]
        refine (pairDelta_gives tab st (b i) (prop i) v).bind
          ((groupDelta_gives kind tab st (b i) (prop i) v.deg).bind ((hratio hs).bind
            ((Costed.gives_step _).bind ?_)))
        rw [← (pairDelta_gives tab st (b i) (prop i) v).value_eq,
          ← (groupDelta_gives kind tab st (b i) (prop i) v.deg).value_eq, hΔ,
          decide_eq_false hacc, ite_eq_right Bool.false_ne_true]
        refine (clearScratch_gives v).bind ?_
        rw [← (clearScratch_gives v).value_eq]
        exact Costed.gives_pure _
      rw [hg.value_eq]
      refine ⟨?_, costs_represents_scratch adj A b st hst _ hz, hpos⟩
      unfold moveSpec
      rw [ite_eq_right fun h' => hacc h'.2.2.2]
  · have hdec : decide (b i ≠ prop i ∧ 2 ≤ st.size (b i) ∧ h.parent (b i) = h.parent (prop i)) =
        false := by
      rw [hsize]
      exact decide_eq_false hallowed
    have hg : (sweepStepWith ratio kind tab h.parent adj prop θ (b, st) i).Gives (b, st) := by
      unfold sweepStepWith
      refine (Costed.gives_step _).bind ((Costed.gives_step _).bind ((Costed.gives_step _).bind
        ?_))
      rw [hdec, ite_eq_right Bool.false_ne_true]
      exact Costed.gives_pure _
    rw [hg.value_eq]
    refine ⟨?_, hst, hpos⟩
    unfold moveSpec
    rw [ite_eq_right fun h' => hallowed ⟨h'.1, h'.2.1, h'.2.2.1⟩]

/-- A computation that takes a bounded number of steps returns its value. -/
private theorem costs_gives_value {α : Type} {m : Costed α} {c : ℕ} (h : m.Within c) :
    m.Gives m.value := by
  obtain ⟨v, d, -, hd⟩ := h
  rw [Costed.Gives.value_eq (show m.Gives v from ⟨d, hd⟩)]
  exact ⟨d, hd⟩

/-- **Sec. VI** (`peixoto2017:sec6:sweep`). From a state of positive probability, with arrays that
hold its partition, adjacency lists of the network and correct tables, the sweep whose proposal
ratio is computed by `ratio`, in a bounded number of steps, reaches the partition that the
Metropolis-Hastings decisions on the joint with the logarithm `lratio` of the proposal ratio give
(`sweepSpecWith`), and returns arrays that hold it, when `ratio` computes `lratio b i (prop i)`
from arrays that hold `b` and the scan of `i`.

The moves are those that keep the number `B` of groups: the proposals are among the existing
groups, and the move of a node alone in its group is rejected at once. The paper's sweep also
proposes a new group (Eqs. (79)-(80)) and moves a node alone in its group; for these moves the
change of the joint is not computed from `O(k_i)` terms (`sec3e_locality_newGroup_unbounded`), and
the claims of Sec. VI on the sweep are proved for the moves that keep `B`, as
`sec3e_moveDelta_steps` is for one move.

Proof: by induction over the nodes. At each attempt the change computed is that of the joint, as in
`sec3e_moveDelta_correct`, the two groups being in the same group of level 2 so that the edge counts
of level 2 do not change; `applyMove` writes the new statistics and moves each half-edge of `i`, the
last half-edge of the old group taking its position. -/
theorem sec6_sweepWith_correct (ratio : GroupStats N B → Fin B → Fin B → Scan B → Costed ℝ)
    (lratio : (Fin N → Fin B) → Fin N → Fin B → ℝ) (c₀ c₁ : ℕ)
    (hwithin : ∀ st r s (sc : Scan B), (ratio st r s sc).Within (c₀ + c₁ * sc.groups.length))
    (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ) (h : Hierarchy B)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (tab : LogTables)
    (htab : tab.Correct) (prop : Fin N → Fin B) (θ : Fin N → ℝ)
    (hratio : ∀ (b : Fin N → Fin B) (st : GroupStats N B), st.Represents adj A b → ∀ i,
      b i ≠ prop i → (ratio st (b i) (prop i)
        (scanNeighbours st.scratch b i (adj i)).value).Gives (lratio b i (prop i)))
    (b : Fin N → Fin B) (st : GroupStats N B) (hst : st.Represents adj A b)
    (hpos : 0 < nestedJoint kind E A b h) :
    (sweepWith ratio kind tab h.parent adj prop θ (b, st)).value.1 =
        sweepSpecWith lratio kind E A h prop θ b ∧
      (sweepWith ratio kind tab h.parent adj prop θ (b, st)).value.2.Represents adj A
        (sweepWith ratio kind tab h.parent adj prop θ (b, st)).value.1 := by
  have hstep : ∀ x i, (sweepStepWith ratio kind tab h.parent adj prop θ x i).Gives
      (sweepStepWith ratio kind tab h.parent adj prop θ x i).value := fun x i =>
    costs_gives_value (sweepStepWith_within ratio c₀ c₁ hwithin kind tab h.parent adj prop θ x i)
  have hg := Costed.gives_foldlM (List.finRange N) (fun x i _ => hstep x i) (b, st)
  unfold sweepWith
  rw [hg.value_eq]
  unfold sweepSpecWith
  suffices H : ∀ (l : List (Fin N)) (x : (Fin N → Fin B) × GroupStats N B),
      x.2.Represents adj A x.1 → 0 < nestedJoint kind E A x.1 h →
      (l.foldl (fun x i => (sweepStepWith ratio kind tab h.parent adj prop θ x i).value) x).1 =
          l.foldl (fun b i => moveSpec lratio kind E A h (θ i) b i (prop i)) x.1 ∧
        (l.foldl (fun x i => (sweepStepWith ratio kind tab h.parent adj prop θ x i).value)
          x).2.Represents adj A
          (l.foldl (fun x i => (sweepStepWith ratio kind tab h.parent adj prop θ x i).value) x).1 ∧
        0 < nestedJoint kind E A
          (l.foldl (fun x i => (sweepStepWith ratio kind tab h.parent adj prop θ x i).value)
              x).1 h by
    obtain ⟨h1, h2, -⟩ := H _ (b, st) hst hpos
    exact ⟨h1, h2⟩
  intro l
  induction l with
  | nil => intro x hx hp; exact ⟨rfl, hx, hp⟩
  | cons i l ih =>
    intro x hx hp
    simp only [List.foldl_cons]
    obtain ⟨e1, e2, e3⟩ := sweepStepWith_spec ratio lratio kind E A h adj hadj tab htab prop θ x.1
      x.2 hx hp i (fun hs => by
        rw [← (scanNeighbours_runs x.2.scratch x.1 i (adj i)).gives.value_eq]
        exact hratio x.1 x.2 hx i hs)
    have := ih _ e2 e3
    rw [e1] at this
    exact this

/-- **Sec. VI** (`peixoto2017:sec6:sweep`). From a state of positive probability, with arrays that
hold its partition, adjacency lists of the network and correct tables, the sweep with a symmetric
proposal reaches the partition that the Metropolis-Hastings decisions on the joint give
(`sweepSpec`), and returns arrays that hold it.

The moves are those that keep the number `B` of groups: the proposals are among the existing
groups, and the move of a node alone in its group is rejected at once. The paper's sweep also
proposes a new group (Eqs. (79)-(80)) and moves a node alone in its group; for these moves the
change of the joint is not computed from `O(k_i)` terms (`sec3e_locality_newGroup_unbounded`), and
the claims of Sec. VI on the sweep are proved for the moves that keep `B`, as
`sec3e_moveDelta_steps` is for one move.

Proof: `sec6_sweepWith_correct` with the logarithm `0` of the ratio, computed at no cost. -/
theorem sec6_sweep_correct (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (h : Hierarchy B) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B) (hst : st.Represents adj A b)
    (tab : LogTables) (htab : tab.Correct) (prop : Fin N → Fin B) (θ : Fin N → ℝ)
    (hpos : 0 < nestedJoint kind E A b h) :
    let x := (sweep kind tab h.parent adj prop θ (b, st)).value
    x.1 = sweepSpec kind E A h prop θ b ∧ x.2.Represents adj A x.1 :=
  sec6_sweepWith_correct (fun _ _ _ _ => pure 0) (fun _ _ _ => 0) 0 0
    (fun _ _ _ _ => (Costed.within_pure _).mono (Nat.zero_le _)) kind E A h adj hadj tab htab prop θ
    (fun _ _ _ _ _ => Costed.gives_pure 0) b st hst hpos

/-- **Sec. VI** (`peixoto2017:sec6:sweep`). A sweep of a network with `N` nodes and `E` edges takes
at most `21 (N + E)` steps, whatever the number `B` of groups and the state it starts from:
`O(N + E)`, each node costing `O(k_i + 1)`.

The moves are those that keep the number `B` of groups: the proposals are among the existing
groups, and the move of a node alone in its group is rejected at once. The paper's sweep also
proposes a new group (Eqs. (79)-(80)) and moves a node alone in its group; these moves change the
size of a group of level 2, and a move into a new group can change a number of factors of the joint
that grows with `B` whatever `k_i` (`sec3e_locality_newGroup_unbounded`). The claim that a sweep
takes `O(E)` is proved for the moves that keep `B`, as `sec3e_moveDelta_steps` is for one move.

Proof: `sec6_sweepWith_steps` with a ratio computed at no cost: each attempt takes at most
`21 + 2k_i + 6g` steps, `g ≤ k_i`, and the degrees add up to `2E`. -/
theorem sec6_sweep_steps (kind : DegreePriorKind) (tab : LogTables) (A : Fin N → Fin N → ℕ)
    (hA : IsAdj A) (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j)
    (up : Fin B → ℕ) (prop : Fin N → Fin B) (θ : Fin N → ℝ)
    (x : (Fin N → Fin B) × GroupStats N B) :
    (sweep kind tab up adj prop θ x).steps ≤ 21 * (N + numEdges A) := by
  have := sec6_sweepWith_steps (fun _ _ _ _ => pure 0) 0 0
    (fun _ _ _ _ => (Costed.within_pure _).mono (Nat.zero_le _)) kind tab A hA up adj hadj prop θ
    x
  unfold sweep
  omega

/-- **Sec. VI** (`peixoto2017:sec6:sweep`). A sweep of a network with `E` edges and no isolated
node takes at most `58 E` steps, whatever the number `B` of groups: `O(E)`. Without the hypothesis
the bound is `O(N + E)` (`sec6_sweep_steps`): a sweep visits every node.

The moves are those that keep the number `B` of groups: the proposals are among the existing
groups, and the move of a node alone in its group is rejected at once. The paper's sweep also
proposes a new group (Eqs. (79)-(80)) and moves a node alone in its group; these moves change the
size of a group of level 2, and a move into a new group can change a number of factors of the joint
that grows with `B` whatever `k_i` (`sec3e_locality_newGroup_unbounded`). The claim that a sweep
takes `O(E)` is proved for the moves that keep `B`, as `sec3e_moveDelta_steps` is for one move.

Proof: as for `sec6_sweep_steps`, with `N ≤ ∑_i k_i = 2E`. -/
theorem sec6_sweep_steps_of_degree_pos (kind : DegreePriorKind) (tab : LogTables)
    (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (hdeg : ∀ i, 0 < degree A i)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (up : Fin B → ℕ)
    (prop : Fin N → Fin B) (θ : Fin N → ℝ) (x : (Fin N → Fin B) × GroupStats N B) :
    (sweep kind tab up adj prop θ x).steps ≤ 58 * numEdges A := by
  have := sec6_sweepWith_steps (fun _ _ _ _ => pure 0) 0 0
    (fun _ _ _ _ => (Costed.within_pure _).mono (Nat.zero_le _)) kind tab A hA up adj hadj prop θ
    x
  have hN : N ≤ 2 * numEdges A := by
    rw [← sum_sum_eq_two_mul_numEdges hA]
    calc N = ∑ _i : Fin N, 1 := by simp
      _ ≤ ∑ i, ∑ j, A i j := sum_le_sum fun i _ => hdeg i
  unfold sweep
  omega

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

private theorem proposalProbs_within (ε : ℝ) (st : GroupStats N B) (r s : Fin B) (sc : Scan B) :
    (proposalProbs ε st r s sc).Within (sc.groups.length + 1) := by
  unfold proposalProbs
  exact ((Costed.within_foldlM (fun _ => 1) _ (fun _ _ _ => Costed.within_step _) _).bind
    fun _ => Costed.within_step _).mono (by simp)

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

/-- A fold that adds two families of terms. -/
private theorem costs_foldl_pair {β : Type*} (l : List β) (f g : β → ℝ) (a c : ℝ) :
    l.foldl (fun acc t => (acc.1 + f t, acc.2 + g t)) (a, c) =
      (a + (l.map f).sum, c + (l.map g).sum) := by
  induction l generalizing a c with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, List.sum_cons, Prod.mk.injEq]
    constructor <;> ring

private theorem proposalProbs_gives (ε : ℝ) (st : GroupStats N B) (r s : Fin B) (sc : Scan B) :
    (proposalProbs ε st r s sc).Gives
      (0 + (sc.groups.map fun t => (sc.toGroup t : ℝ) / (sc.deg : ℝ) *
          ((st.edges t s : ℝ) + ε) / ((st.total t : ℝ) + ε * (B + 1))).sum +
        (sc.loops : ℝ) / (sc.deg : ℝ) * ((st.edges r s : ℝ) + ε) /
          ((st.total r : ℝ) + ε * (B + 1)),
       0 + (sc.groups.map fun t => (sc.toGroup t : ℝ) / (sc.deg : ℝ) *
          (((if t = r then st.edges r r - 2 * sc.toGroup r - sc.loops
            else if t = s then st.edges s r - sc.toGroup s + sc.toGroup r
            else st.edges t r - sc.toGroup t : ℕ) : ℝ) + ε) /
          (((if t = r then st.total r - sc.deg else if t = s then st.total s + sc.deg
            else st.total t : ℕ) : ℝ) + ε * (B + 1))).sum +
        (sc.loops : ℝ) / (sc.deg : ℝ) *
          (((st.edges s r - sc.toGroup s + sc.toGroup r : ℕ) : ℝ) + ε) /
          (((st.total s + sc.deg : ℕ) : ℝ) + ε * (B + 1))) := by
  unfold proposalProbs
  refine (Costed.gives_foldlM _ (fun _ _ _ => Costed.gives_step _) _).bind ?_
  rw [costs_foldl_pair]
  exact Costed.gives_step _

/-- The weights of Eq. (80): `P(t | i) = (c_t + [t = b_i] A_ii) / k_i`. -/
private theorem costs_neighbourFraction (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N)
    (t : Fin B) : neighbourFraction A b i t =
      ((costsCount A b i t : ℝ) + if b i = t then (A i i : ℝ) else 0) / degree A i := by
  rw [neighbourFraction]
  congr 1
  rw [sum_filter, Fintype.sum_eq_add_sum_compl i, costsCount, Nat.cast_sum, sum_filter,
    add_comm]
  congr 1
  rw [← sum_subset (subset_univ ({i}ᶜ : Finset (Fin N)))
    (fun y _ hy => by simp only [mem_compl, mem_singleton, not_not] at hy; simp [hy])]
  refine sum_congr rfl fun y hy => ?_
  simp only [mem_compl, mem_singleton] at hy
  simp [hy]

/-- Eq. (80) at an old group `s`, split into the weights of the other nodes and the self-loops. -/
private theorem costs_smartProposal (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N)
    (e : Fin B → Fin B → ℕ) (ε : ℝ) (s : Fin B) :
    smartProposal (neighbourFraction A b i) e ε (Fin.castSucc s) =
      ∑ t, (costsCount A b i t : ℝ) / degree A i * ((e t s : ℝ) + ε) /
          ((edgeTotal e t : ℝ) + ε * (B + 1)) +
        (A i i : ℝ) / degree A i * ((e (b i) s : ℝ) + ε) / ((edgeTotal e (b i) : ℝ) + ε * (B + 1))
      := by
  unfold smartProposal
  have hs : ((Fin.castSucc s : Fin (B + 1)) : ℕ) < B := by simp
  have hcs : (⟨(Fin.castSucc s : ℕ), hs⟩ : Fin B) = s := Fin.ext (by simp)
  simp only [hs, ↓reduceDIte, hcs, costs_neighbourFraction]
  rw [← (sum_ite_eq univ (b i) (fun t => (A i i : ℝ) / degree A i * ((e t s : ℝ) + ε) /
    ((edgeTotal e t : ℝ) + ε * (B + 1)))).trans (ite_eq_left (mem_univ _)), ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

/-- The values of `proposalProbs` from the scan of node `i` are the probabilities of Eq. (80) of
the move of `i` to `s ≠ b i` and of the move back. -/
private theorem costs_proposalProbs_value (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B)
    (hst : st.Represents adj A b) (i : Fin N) (s : Fin B) (hs : b i ≠ s) (ε : ℝ) :
    (proposalProbs ε st (b i) s ((adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩)).value =
      (smartProposal (neighbourFraction A b i) (blockEdges A b) ε (Fin.castSucc s),
        smartProposal (neighbourFraction A (Function.update b i s) i)
          (blockEdges A (Function.update b i s)) ε (Fin.castSucc (b i))) := by
  obtain ⟨hedges, htotal, -, -, hscratch, -, -⟩ := hst
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := scan_spec A (adj i) b i (hadj i)
  rw [← hscratch] at hv1 hv2 hv3 hv4 hv5
  set v := (adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩ with hv
  rw [(proposalProbs_gives ε st (b i) s v).value_eq, hedges, htotal, hv1, hv2, hv3,
    List.sum_toFinset _ hv4 |>.symm, List.sum_toFinset _ hv4 |>.symm]
  -- the groups of the scan are those with `c_t ≠ 0`
  have hext : ∀ F : Fin B → ℝ, (∀ t, costsCount A b i t = 0 → F t = 0) →
      ∑ t ∈ v.groups.toFinset, F t = ∑ t, F t := fun F hF =>
    sum_subset (subset_univ _) fun t _ ht => hF t (by
      by_contra h
      exact ht (List.mem_toFinset.2 ((hv5 t).2 h)))
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := costs_entries_move A hA b i s hs
  have hup := costs_stats_update A b i s
  rw [costs_smartProposal, costs_smartProposal, (costs_split_update A b i s).2,
      Function.update_self]
  simp only [Prod.mk.injEq, zero_add]
  constructor
  · rw [hext _ fun t ht => by simp [ht]]
  · rw [hext _ fun t ht => by simp [ht]]
    congr 1
    · refine sum_congr rfl fun t _ => ?_
      by_cases htr : t = b i
      · subst htr
        obtain ⟨-, he, -⟩ := hup (b i)
        simp only [Ne.symm hs, ite_true, ite_false, add_zero] at he
        rw [ite_eq_left rfl, ite_eq_left rfl, ← h3,
            show edgeTotal (blockEdges A b) (b i) - degree A i =
          edgeTotal (blockEdges A (Function.update b i s)) (b i) by omega]
      · by_cases hts : t = s
        · subst hts
          obtain ⟨-, he, -⟩ := hup t
          simp only [hs, ite_true, ite_false, add_zero] at he
          rw [ite_eq_right htr, ite_eq_left rfl, ite_eq_right htr, ite_eq_left rfl, ← h6, ← he]
        · obtain ⟨-, he, -⟩ := hup t
          simp only [Ne.symm htr, Ne.symm hts, ite_false, add_zero] at he
          rw [ite_eq_right htr, ite_eq_right hts, ite_eq_right htr, ite_eq_right hts,
            ← (h2 t htr hts).2.1, he]
    · obtain ⟨-, he, -⟩ := hup s
      simp only [hs, ite_true, ite_false, add_zero] at he
      rw [← h6, ← he]


/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). The probabilities computed from the arrays are
those of Eq. (80) (`smartProposal`, with the weights `neighbourFraction`): of proposing the move of
node `i` from its group to group `s ≠ b i`, in the partition `b`, and of proposing the move back in
the partition after it. For a node without neighbours both are `0`, Eq. (80) defining no proposal
for it (`equation80_noNeighbours`).

Proof: the weight of group `t` is `(c_t + [t = b i] A_ii) / k_i`; the groups of the scan are those
with `c_t ≠ 0`, and the entries and the numbers of half-edges after the move are those of the
argument of `sec3e_moveDelta_correct`. -/
theorem sec6_moveProposals_correct (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B)
    (hst : st.Represents adj A b) (i : Fin N) (s : Fin B) (hs : b i ≠ s) (ε : ℝ) :
    (moveProposals ε st adj b i s).value =
      (smartProposal (neighbourFraction A b i) (blockEdges A b) ε (Fin.castSucc s),
        smartProposal (neighbourFraction A (Function.update b i s) i)
          (blockEdges A (Function.update b i s)) ε (Fin.castSucc (b i))) := by
  set v := (adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩ with hv
  have hg : (moveProposals ε st adj b i s).Gives (proposalProbs ε st (b i) s v).value := by
    unfold moveProposals
    refine (Costed.gives_step _).bind ((scanNeighbours_runs st.scratch b i (adj i)).gives.bind ?_)
    rw [← hv]
    obtain ⟨p, hp⟩ := proposalProbs_gives ε st (b i) s v
    refine Costed.Gives.bind ⟨p, hp⟩ ?_
    obtain ⟨z, d, -, hz⟩ := clearScratch_within v
    refine Costed.Gives.bind ⟨d, hz⟩ ?_
    rw [(proposalProbs_gives ε st (b i) s v).value_eq]
    exact Costed.gives_pure _
  rw [hg.value_eq]
  exact costs_proposalProbs_value A hA b adj hadj st hst i s hs ε

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). The forward and reverse probabilities of the
proposal of Eq. (80) for a move of node `i` are computed in at most `3 (k_i + 1)` steps, `k_i` being
the length of its adjacency list: `O(k_i)`, whatever the number `B` of groups.

Proof: one step for the group of `i`, `k_i` for the scan, `g + 1` for `proposalProbs` and `g` for
the clearing, with `g ≤ k_i`. -/
theorem sec6_moveProposals_steps (ε : ℝ) (st : GroupStats N B) (adj : Fin N → List (Fin N))
    (b : Fin N → Fin B) (i : Fin N) (s : Fin B) :
    (moveProposals ε st adj b i s).steps ≤ 3 * ((adj i).length + 1) := by
  obtain ⟨-, hg⟩ := scan_value_length st.scratch b i (adj i)
  set v := (adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩
  refine (?_ : (moveProposals ε st adj b i s).Within (3 * ((adj i).length + 1))).steps_le
  unfold moveProposals
  refine ((Costed.within_step _).bind (d := (adj i).length + (v.groups.length + 1 +
    (v.groups.length + 0))) fun r => (scanNeighbours_runs st.scratch b i (adj i)).bind_within
      ((proposalProbs_within ε st r s v).bind fun _ => (clearScratch_within v).bind fun _ =>
        Costed.within_pure _)).mono (by omega)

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

private theorem logProposalRatio_within (ε : ℝ) (st : GroupStats N B) (r s : Fin B) (sc : Scan B) :
    (logProposalRatio ε st r s sc).Within (2 + 1 * sc.groups.length) := by
  unfold logProposalRatio
  exact ((proposalProbs_within ε st r s sc).bind fun _ => Costed.within_step _).mono (by omega)

/-- The logarithm of the proposal ratio computed from the scan of node `i` is that of Eq. (80). -/
private theorem costs_logProposalRatio_gives (A : Fin N → Fin N → ℕ) (hA : IsAdj A)
    (b : Fin N → Fin B) (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j)
    (st : GroupStats N B) (hst : st.Represents adj A b) (i : Fin N) (s : Fin B) (hs : b i ≠ s)
    (ε : ℝ) : (logProposalRatio ε st (b i) s
      ((adj i).foldl (scanStep b i) ⟨st.scratch, 0, [], 0⟩)).Gives (eq80LogRatio A ε b i s) := by
  unfold logProposalRatio
  refine (proposalProbs_gives ε st (b i) s _).bind ?_
  rw [← (proposalProbs_gives ε st (b i) s _).value_eq,
    costs_proposalProbs_value A hA b adj hadj st hst i s hs ε]
  exact Costed.gives_step _

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). From a state of positive probability, with
arrays that hold its partition, adjacency lists of the network and correct tables, the sweep whose
acceptance includes the proposal ratio of Eq. (80) reaches the partition that the
Metropolis-Hastings decisions on the joint and on the probabilities of Eq. (80) give, and returns
arrays that hold it.

The moves are those that keep the number `B` of groups: the proposals are among the existing
groups, and the move of a node alone in its group is rejected at once. The paper's sweep also
proposes a new group (Eqs. (79)-(80)) and moves a node alone in its group; for these moves the
change of the joint is not computed from `O(k_i)` terms (`sec3e_locality_newGroup_unbounded`), and
the claims of Sec. VI on the sweep with the proposals of Eq. (80) are proved for the moves that
keep `B`, as `sec3e_moveDelta_steps` is for one move.

Proof: `sec6_sweepWith_correct`, the logarithm of the ratio computed at each attempt being that of
the probabilities of `sec6_moveProposals_correct`. -/
theorem sec6_sweepEq80_correct (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (h : Hierarchy B) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B) (hst : st.Represents adj A b)
    (tab : LogTables) (htab : tab.Correct) (ε : ℝ) (prop : Fin N → Fin B) (θ : Fin N → ℝ)
    (hpos : 0 < nestedJoint kind E A b h) :
    let x := (sweepWith (logProposalRatio ε) kind tab h.parent adj prop θ (b, st)).value
    x.1 = sweepSpecWith (eq80LogRatio A ε) kind E A h prop θ b ∧ x.2.Represents adj A x.1 := by
  have hA := (costs_state_pos kind E A b h hpos).1
  refine sec6_sweepWith_correct (logProposalRatio ε) (eq80LogRatio A ε) 2 1
    (logProposalRatio_within ε) kind E A h adj hadj tab htab prop θ (fun b st hst i hs => ?_) b st
    hst hpos
  rw [(scanNeighbours_runs st.scratch b i (adj i)).gives.value_eq]
  exact costs_logProposalRatio_gives A hA b adj hadj st hst i (prop i) hs ε

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). The sweep whose acceptance includes the proposal
ratio of Eq. (80) takes at most `23 (N + E)` steps on a network with `N` nodes and `E` edges,
whatever the number `B` of groups and the state it starts from: computing the proposal
probabilities keeps the sweep `O(N + E)`.

The moves are those that keep the number `B` of groups: the proposals are among the existing
groups, and the move of a node alone in its group is rejected at once. The paper's sweep also
proposes a new group (Eqs. (79)-(80)) and moves a node alone in its group; these moves change the
size of a group of level 2, and a move into a new group can change a number of factors of the joint
that grows with `B` whatever `k_i` (`sec3e_locality_newGroup_unbounded`). The claim that the
proposals of Eq. (80) do not affect the `O(E)` cost of a sweep is proved for the moves that keep
`B`, as `sec3e_moveDelta_steps` is for one move.

Proof: `sec6_sweepWith_steps` with the ratio of Eq. (80), computed in `2 + g` steps: each attempt
takes at most `23 + 2k_i + 7g` steps, `g ≤ k_i`, and the degrees add up to `2E`. -/
theorem sec6_sweepEq80_steps (kind : DegreePriorKind) (tab : LogTables) (ε : ℝ)
    (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (up : Fin B → ℕ) (prop : Fin N → Fin B)
    (θ : Fin N → ℝ) (x : (Fin N → Fin B) × GroupStats N B) :
    (sweepWith (logProposalRatio ε) kind tab up adj prop θ x).steps ≤ 23 * (N + numEdges A) := by
  have := sec6_sweepWith_steps (logProposalRatio ε) 2 1 (logProposalRatio_within ε) kind tab A hA
    up adj hadj prop θ x
  omega

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). On a network with `E` edges and no isolated node,
the sweep whose acceptance includes the proposal ratio of Eq. (80) takes at most `64 E` steps,
whatever the number `B` of groups: `O(E)`.

The moves are those that keep the number `B` of groups: the proposals are among the existing
groups, and the move of a node alone in its group is rejected at once. The paper's sweep also
proposes a new group (Eqs. (79)-(80)) and moves a node alone in its group; these moves change the
size of a group of level 2, and a move into a new group can change a number of factors of the joint
that grows with `B` whatever `k_i` (`sec3e_locality_newGroup_unbounded`). The claim that the
proposals of Eq. (80) do not affect the `O(E)` cost of a sweep is proved for the moves that keep
`B`, as `sec3e_moveDelta_steps` is for one move.

Proof: as for `sec6_sweepEq80_steps`, with `N ≤ 2E`. -/
theorem sec6_sweepEq80_steps_of_degree_pos (kind : DegreePriorKind) (tab : LogTables) (ε : ℝ)
    (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (hdeg : ∀ i, 0 < degree A i)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (up : Fin B → ℕ)
    (prop : Fin N → Fin B) (θ : Fin N → ℝ) (x : (Fin N → Fin B) × GroupStats N B) :
    (sweepWith (logProposalRatio ε) kind tab up adj prop θ x).steps ≤ 64 * numEdges A := by
  have := sec6_sweepWith_steps (logProposalRatio ε) 2 1 (logProposalRatio_within ε) kind tab A hA
    up adj hadj prop θ x
  have hN : N ≤ 2 * numEdges A := by
    rw [← sum_sum_eq_two_mul_numEdges hA]
    calc N = ∑ _i : Fin N, 1 := by simp
      _ ≤ ∑ i, ∑ j, A i j := sum_le_sum fun i _ => hdeg i
  omega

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

private theorem drawEq80_within (ε : ℝ) (st : GroupStats N B) (adj : Fin N → List (Fin N))
    (b : Fin N → Fin B) (i : Fin N) (u₁ : ℕ) (v : ℝ) (u₂ : Fin (B + 1)) (w : ℝ) :
    (drawEq80 ε st adj b i u₁ v u₂ w).Within 7 := by
  unfold drawEq80
  exact ((Costed.within_step _).bind fun _ => (Costed.within_step _).bind fun _ =>
    (Costed.within_step _).bind fun _ => Costed.within_ite
      (fun _ => (Costed.within_step _).mono (by norm_num))
      (fun _ => (Costed.within_step _).bind fun _ => (Costed.within_step _).bind fun _ =>
        (Costed.within_step _).bind fun _ => Costed.within_step _)).mono (by norm_num)

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). A draw of the proposal of Eq. (80) takes at most
seven steps, whatever the number `B` of groups.

Proof: three steps, then one for the first branch or four for the second. -/
theorem sec6_drawEq80_steps (ε : ℝ) (st : GroupStats N B) (adj : Fin N → List (Fin N))
    (b : Fin N → Fin B) (i : Fin N) (u₁ : ℕ) (v : ℝ) (u₂ : Fin (B + 1)) (w : ℝ) :
    (drawEq80 ε st adj b i u₁ v u₂ w).steps ≤ 7 :=
  (drawEq80_within ε st adj b i u₁ v u₂ w).steps_le

/-- The area of the points `(v, w)` of the unit square with `v < p` where a condition `P` holds,
and with `v ≥ p` where `w ∈ W`. -/
private theorem costs_volume_branch {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Prop) [Decidable P]
    {W : Set ℝ} (hW : W ⊆ Set.Ico 0 1) (hWm : MeasurableSet W) :
    MeasureTheory.volume.real {x : ℝ × ℝ | x.1 ∈ Set.Ico 0 1 ∧ x.2 ∈ Set.Ico 0 1 ∧
      (if x.1 < p then P else x.2 ∈ W)} =
      (if P then p else 0) + (1 - p) * MeasureTheory.volume.real W := by
  have hset : {x : ℝ × ℝ | x.1 ∈ Set.Ico 0 1 ∧ x.2 ∈ Set.Ico 0 1 ∧
      (if x.1 < p then P else x.2 ∈ W)} =
      (if P then Set.Ico 0 p ×ˢ Set.Ico (0 : ℝ) 1 else ∅) ∪ Set.Ico p 1 ×ˢ W := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Ico]
    by_cases hx : x.1 < p
    · rw [ite_eq_left hx]
      by_cases hP : P
      · simp only [hP, ite_true, Set.mem_prod, Set.mem_Ico]
        constructor
        · rintro ⟨h1, h2, -⟩
          exact Or.inl ⟨⟨h1.1, hx⟩, h2⟩
        · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, -⟩, -⟩)
          · exact ⟨⟨h1, by linarith⟩, h3, trivial⟩
          · exact absurd h1 (not_le.2 hx)
      · simp only [hP, ite_false, Set.mem_empty_iff_false, false_or, and_false]
        exact ⟨False.elim, fun h => absurd h.1.1 (not_le.2 hx)⟩
    · rw [ite_eq_right hx]
      have hpx : p ≤ x.1 := not_lt.1 hx
      by_cases hP : P
      · simp only [hP, ite_true, Set.mem_prod, Set.mem_Ico]
        constructor
        · rintro ⟨h1, -, h3⟩
          exact Or.inr ⟨⟨hpx, h1.2⟩, h3⟩
        · rintro (⟨⟨-, h2⟩, -⟩ | ⟨⟨-, h2⟩, h3⟩)
          · exact absurd h2 hx
          · exact ⟨⟨by linarith, h2⟩, hW h3, h3⟩
      · simp only [hP, ite_false, Set.mem_empty_iff_false, false_or]
        constructor
        · rintro ⟨h1, -, h3⟩
          exact ⟨⟨hpx, h1.2⟩, h3⟩
        · rintro ⟨⟨-, h2⟩, h3⟩
          exact ⟨⟨by linarith, h2⟩, hW h3, h3⟩
  have hdisj : Disjoint (if P then Set.Ico 0 p ×ˢ Set.Ico (0 : ℝ) 1 else ∅) (Set.Ico p 1 ×ˢ W) := by
    split_ifs
    · rw [Set.disjoint_left]
      rintro x ⟨h1, -⟩ ⟨h2, -⟩
      exact absurd h2.1 (not_le.2 h1.2)
    · exact Set.empty_disjoint _
  have hfin : ∀ S T : Set ℝ, S ⊆ Set.Ico 0 1 → T ⊆ Set.Ico 0 1 →
      MeasureTheory.volume (S ×ˢ T) ≠ ⊤ := fun S T hS hT => by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    exact ENNReal.mul_ne_top (lt_of_le_of_lt (MeasureTheory.measure_mono hS) (by simp)).ne
      (lt_of_le_of_lt (MeasureTheory.measure_mono hT) (by simp)).ne
  rw [hset, MeasureTheory.measureReal_union hdisj (measurableSet_Ico.prod hWm)
    (by split_ifs
        · exact hfin _ _ (Set.Ico_subset_Ico_right hp1) le_rfl
        · simp)
    (hfin _ _ (Set.Ico_subset_Ico hp0 le_rfl) hW)]
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.measureReal_prod_prod]
  congr 1
  · split_ifs
    · rw [MeasureTheory.measureReal_prod_prod, Real.volume_real_Ico_of_le hp0,
        Real.volume_real_Ico_of_le zero_le_one]
      ring
    · simp
  · rw [Real.volume_real_Ico_of_le hp1]

/-- The length of the points `w ∈ [0, 1)` whose integer part of `w e` satisfies `Q`, for `e ≥ 1`. -/
private theorem costs_volume_floor {e : ℕ} (he : 1 ≤ e) (Q : ℕ → Prop) [DecidablePred Q] :
    MeasureTheory.volume.real {w : ℝ | w ∈ Set.Ico 0 1 ∧ Q ⌊w * e⌋₊} =
      (#{u ∈ range e | Q u} : ℝ) / e := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hset : {w : ℝ | w ∈ Set.Ico 0 1 ∧ Q ⌊w * e⌋₊} =
      ⋃ u ∈ ({u ∈ range e | Q u} : Finset ℕ), Set.Ico ((u : ℝ) / e) ((u + 1) / e) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_iUnion, mem_filter, mem_range, exists_prop]
    constructor
    · rintro ⟨⟨h0, h1⟩, hQ⟩
      have hwe : 0 ≤ w * e := by positivity
      have hfl := Nat.floor_le hwe
      have hfl' := Nat.lt_floor_add_one (w * e)
      refine ⟨⌊w * e⌋₊, ⟨?_, hQ⟩, ?_, ?_⟩
      · have : (⌊w * e⌋₊ : ℝ) < e := lt_of_le_of_lt hfl (by nlinarith)
        exact_mod_cast this
      · rw [div_le_iff₀ he']; exact hfl
      · rw [lt_div_iff₀ he']; exact hfl'
    · rintro ⟨u, ⟨hu, hQ⟩, h1, h2⟩
      rw [div_le_iff₀ he'] at h1
      rw [lt_div_iff₀ he'] at h2
      have hu' : (u : ℝ) + 1 ≤ e := by exact_mod_cast hu
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have : (0 : ℝ) ≤ u := Nat.cast_nonneg u
        nlinarith
      · nlinarith
      · have : ⌊w * e⌋₊ = u := by
          rw [Nat.floor_eq_iff (by nlinarith [Nat.cast_nonneg (α := ℝ) u])]
          exact ⟨h1, h2⟩
        rw [this]
        exact hQ
  rw [hset, MeasureTheory.measureReal_biUnion_finset _ _
    (fun _ _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)]
  · rw [sum_congr rfl fun u _ => by rw [Real.volume_real_Ico_of_le (by
      rw [div_le_div_iff_of_pos_right he']; linarith)]]
    simp only [show ∀ u : ℕ, ((u : ℝ) + 1) / e - u / e = 1 / e from fun u => by ring, sum_const,
      nsmul_eq_mul]
    ring
  · intro u _ u' _ huu'
    rw [Function.onFun, Set.disjoint_left]
    rintro w ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [div_le_iff₀ he'] at h1 h3
    rw [lt_div_iff₀ he'] at h2 h4
    rcases lt_or_gt_of_ne huu' with h | h
    · have : (u : ℝ) + 1 ≤ u' := by exact_mod_cast h
      linarith
    · have : (u' : ℝ) + 1 ≤ u := by exact_mod_cast h
      linarith
  · exact fun _ _ => measurableSet_Ico

/-- The points `w ∈ [0, 1)` whose integer part of `w e` satisfies `Q` form a measurable set. -/
private theorem costs_measurable_floor (e : ℕ) (Q : ℕ → Prop) :
    MeasurableSet {w : ℝ | w ∈ Set.Ico 0 1 ∧ Q ⌊w * e⌋₊} :=
  measurableSet_Ico.inter (show MeasurableSet ((fun w : ℝ => ⌊w * e⌋₊) ⁻¹' {u | Q u}) from
    (Measurable.nat_floor (measurable_id.mul_const (e : ℝ))) MeasurableSet.of_discrete)

/-- The positions of a list whose entry satisfies `P` number the sum of the counts of the
elements that satisfy `P`. -/
private theorem costs_card_range_getD (l : List (Fin N)) (d : Fin N) (P : Fin N → Prop)
    [DecidablePred P] : #{m ∈ range l.length | P (l.getD m d)} = ∑ y with P y, l.count y := by
  rw [← costs_length_filter, card_filter]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ', List.filter_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]
    by_cases h : P a <;> simp [h]

/-- The half-edges of group `t` whose other end is in group `s'` number `e_ts'`. -/
private theorem costs_count_stubs (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B)
    (hst : st.Represents adj A b) (t s' : Fin B) :
    #{u ∈ range (st.total t) | b ((adj (st.stubs t u).1).getD (st.stubs t u).2 (st.stubs t u).1)
      = s'} = blockEdges A b t s' := by
  obtain ⟨-, -, -, -, -, hS1, hS2⟩ := hst
  set T : Finset (Fin N × ℕ) := (univ.filter fun x => b x = t).biUnion fun x =>
    ((range (adj x).length).filter fun m => b ((adj x).getD m x) = s').image fun m => (x, m)
  have hT : #T = blockEdges A b t s' := by
    rw [card_biUnion]
    · rw [blockEdges]
      refine sum_congr rfl fun x _ => ?_
      rw [card_image_of_injective _ (fun m m' h => (Prod.ext_iff.1 h).2)]
      exact (costs_card_range_getD (adj x) x (fun y => b y = s')).trans
        (sum_congr rfl fun y _ => hadj x y)
    · intro x _ y _ hxy
      simp only [Function.onFun, disjoint_left, mem_image]
      rintro _ ⟨m, -, rfl⟩ ⟨m', -, h⟩
      exact hxy (Prod.ext_iff.1 h).1.symm
  rw [← hT]
  refine card_bij (fun u _ => st.stubs t u) (fun u hu => ?_) (fun u hu u' hu' h => ?_)
    (fun x hx => ?_)
  · simp only [mem_filter, mem_range] at hu
    obtain ⟨h1, h2, -⟩ := hS1 t u hu.1
    simp only [T, mem_biUnion, mem_filter, mem_univ, true_and, mem_image, mem_range]
    exact ⟨(st.stubs t u).1, h1, (st.stubs t u).2, ⟨h2, hu.2⟩, rfl⟩
  · simp only [mem_filter, mem_range] at hu hu'
    have h1 := (hS1 t u hu.1).2.2
    have h2 := (hS1 t u' hu'.1).2.2
    rw [h] at h1
    exact h1.symm.trans h2
  · simp only [T, mem_biUnion, mem_filter, mem_univ, true_and, mem_image, mem_range] at hx
    obtain ⟨x, hx, m, ⟨hm, hs⟩, rfl⟩ := hx
    obtain ⟨hp, hL⟩ := hS2 x m hm
    rw [hx] at hp hL
    refine ⟨st.pos x m, ?_, hL⟩
    simp only [mem_filter, mem_range, hL]
    exact ⟨hp, hs⟩

private theorem drawEq80_gives (ε : ℝ) (st : GroupStats N B) (adj : Fin N → List (Fin N))
    (b : Fin N → Fin B) (i : Fin N) (u₁ : ℕ) (v : ℝ) (u₂ : Fin (B + 1)) (w : ℝ) :
    (drawEq80 ε st adj b i u₁ v u₂ w).Gives
      (if v * ((st.total (b ((adj i).getD u₁ i)) : ℝ) + ε * (B + 1)) < ε * (B + 1) then u₂
      else Fin.castSucc (b ((adj (st.stubs (b ((adj i).getD u₁ i))
        ⌊w * (st.total (b ((adj i).getD u₁ i)) : ℝ)⌋₊).1).getD
          (st.stubs (b ((adj i).getD u₁ i)) ⌊w * (st.total (b ((adj i).getD u₁ i)) : ℝ)⌋₊).2
          (st.stubs (b ((adj i).getD u₁ i)) ⌊w * (st.total (b ((adj i).getD u₁ i)) : ℝ)⌋₊).1)))
      := by
  unfold drawEq80
  refine (Costed.gives_step _).bind ((Costed.gives_step _).bind ((Costed.gives_step _).bind ?_))
  by_cases hc : v * ((st.total (b ((adj i).getD u₁ i)) : ℝ) + ε * (B + 1)) < ε * (B + 1)
  · rw [decide_eq_true hc, ite_eq_left rfl, ite_eq_left hc]
    exact Costed.gives_step _
  · rw [decide_eq_false hc, ite_eq_right Bool.false_ne_true, ite_eq_right hc]
    exact (Costed.gives_step _).bind ((Costed.gives_step _).bind ((Costed.gives_step _).bind
      (Costed.gives_step _)))

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). The law of the draw is Eq. (80): with `u₁`
uniform among the `k_i` entries of the adjacency list of `i`, `u₂` uniform among the `B + 1`
groups, and `v` and `w` uniform on `[0, 1)`, all independent and of laws that do not depend on the
state, the probability of drawing the group `s` is
`smartProposal (neighbourFraction A b i) (blockEdges A b) ε s`, for arrays that hold the partition
and a node with a neighbour (Eq. (80) defines no proposal for a node without one,
`equation80_noNeighbours`).

Proof: for an entry of the adjacency list of `i` in group `t`, which has `e_t ≥ 1` half-edges, the
points `(v, w)` that draw `s` form `[0, p) × [0, 1)` when `u₂ = s`, `p = ε(B + 1)/(e_t + ε(B + 1))`,
together with `[p, 1) × W`, where `W` is the union of the intervals `[u/e_t, (u + 1)/e_t)` of the
half-edges of `t` whose other end is in group `s`, `e_ts` of them; averaging over `u₂` gives the
probability of steps 2-3 from group `t`, and averaging over the entries of the adjacency list of `i`
gives the weights `P(t | i)`, whose mixture of steps 2-3 is Eq. (80) (`sec6_steps`). -/
theorem sec6_drawEq80_law (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (st : GroupStats N B)
    (hst : st.Represents adj A b) (i : Fin N) (hk : 0 < degree A i) {ε : ℝ} (hε : 0 < ε)
    (s : Fin (B + 1)) :
    ∑ u₁ ∈ range (degree A i), ∑ u₂ : Fin (B + 1),
      (1 / (degree A i : ℝ)) * (1 / ((B : ℝ) + 1)) *
        MeasureTheory.volume.real {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 1 ∧ p.2 ∈ Set.Ico 0 1 ∧
          (drawEq80 ε st adj b i u₁ p.1 u₂ p.2).value = s} =
      smartProposal (neighbourFraction A b i) (blockEdges A b) ε s := by
  have htotal := hst.2.1
  have hlen : (adj i).length = degree A i := costs_length_adj A adj hadj i
  -- the term of a group `t` in Eq. (80)
  set cnt : Fin B → ℕ := fun t => if h : (s : ℕ) < B then blockEdges A b t ⟨s, h⟩ else 0
    with hcnt_def
  set F : Fin B → ℝ := fun t => ((cnt t : ℝ) + ε) /
    ((edgeTotal (blockEdges A b) t : ℝ) + ε * (B + 1)) with hF
  -- the draws from one neighbour, the `u₁`-th entry of the adjacency list of `i`
  have hstep : ∀ u₁ ∈ range (degree A i), ∑ u₂ : Fin (B + 1),
      (1 / (degree A i : ℝ)) * (1 / ((B : ℝ) + 1)) *
        MeasureTheory.volume.real {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 1 ∧ p.2 ∈ Set.Ico 0 1 ∧
          (drawEq80 ε st adj b i u₁ p.1 u₂ p.2).value = s} =
      (1 / (degree A i : ℝ)) * F (b ((adj i).getD u₁ i)) := by
    intro u₁ hu₁
    rw [mem_range, ← hlen] at hu₁
    set j := (adj i).getD u₁ i with hj
    set t := b j with ht
    -- the group `t` of the neighbour has a half-edge
    have hjmem : j ∈ adj i := by rw [hj, List.getD_eq_getElem _ _ hu₁]; exact List.getElem_mem hu₁
    have het : 1 ≤ st.total t := by
      have hAij : 1 ≤ A i j := by
        rw [← hadj]; exact List.count_pos_iff.2 hjmem
      have hdeg : 1 ≤ degree A j := by
        rw [degree]
        calc 1 ≤ A j i := by rw [hA.1 j i]; exact hAij
          _ ≤ ∑ y, A j y := single_le_sum (f := A j) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [htotal, edgeTotal_blockEdges_eq_degreeTotal, degreeTotal]
      calc 1 ≤ degree A j := hdeg
        _ ≤ ∑ x with b x = t, degree A x :=
          single_le_sum (f := degree A) (fun _ _ => Nat.zero_le _) (by simp [ht])
    set e := st.total t with he
    have hD : (0 : ℝ) < (e : ℝ) + ε * (B + 1) := by positivity
    set p := ε * (B + 1) / ((e : ℝ) + ε * (B + 1)) with hp
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      rw [hp, div_le_one hD]
      have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
      linarith
    set Q : ℕ → Prop := fun u =>
      Fin.castSucc (b ((adj (st.stubs t u).1).getD (st.stubs t u).2 (st.stubs t u).1)) = s with hQ
    -- the set of draws of `s` is a branch set
    have hset : ∀ u₂ : Fin (B + 1), {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 1 ∧ p.2 ∈ Set.Ico 0 1 ∧
        (drawEq80 ε st adj b i u₁ p.1 u₂ p.2).value = s} =
        {x : ℝ × ℝ | x.1 ∈ Set.Ico 0 1 ∧ x.2 ∈ Set.Ico 0 1 ∧
          (if x.1 < p then u₂ = s else x.2 ∈ {w : ℝ | w ∈ Set.Ico 0 1 ∧ Q ⌊w * e⌋₊})} := by
      intro u₂
      ext x
      simp only [Set.mem_ofPred_eq]
      rw [(drawEq80_gives ε st adj b i u₁ x.1 u₂ x.2).value_eq]
      have hiff : x.1 * ((e : ℝ) + ε * (B + 1)) < ε * (B + 1) ↔ x.1 < p := by
        rw [hp, lt_div_iff₀ hD]
      by_cases hc : x.1 < p
      · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
      · rw [ite_eq_right (mt hiff.1 hc), ite_eq_right hc]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2, h2, h3⟩
        · rintro ⟨h1, h2, -, h3⟩
          exact ⟨h1, h2, h3⟩
    -- the number of half-edges of `t` whose other end is in group `s`
    have hcount : #{u ∈ range e | Q u} = cnt t := by
      by_cases hs : (s : ℕ) < B
      · have hQ' : ∀ u, Q u ↔ b ((adj (st.stubs t u).1).getD (st.stubs t u).2 (st.stubs t u).1) =
            ⟨s, hs⟩ := fun u => by
          simp only [hQ, Fin.ext_iff, Fin.val_castSucc]
        rw [show ({u ∈ range e | Q u} : Finset ℕ) = {u ∈ range e | b ((adj (st.stubs t u).1).getD
            (st.stubs t u).2 (st.stubs t u).1) = ⟨s, hs⟩} from filter_congr fun u _ => hQ' u,
          costs_count_stubs A b adj hadj st hst t ⟨s, hs⟩, hcnt_def]
        simp only [hs, dite_true]
      · have hQ' : ∀ u, ¬ Q u := fun u h => by
          have := congrArg Fin.val h
          simp only [Fin.val_castSucc] at this
          exact hs (this ▸ Fin.is_lt _)
        rw [filter_false_of_mem fun u _ => hQ' u, card_empty, hcnt_def]
        simp only [hs, dite_false]
    have hWsub : {w : ℝ | w ∈ Set.Ico 0 1 ∧ Q ⌊w * e⌋₊} ⊆ Set.Ico 0 1 := fun w hw => hw.1
    simp_rw [hset]
    simp_rw [costs_volume_branch hp0 hp1 _ hWsub (costs_measurable_floor e Q),
      costs_volume_floor het, hcount]
    rw [← mul_sum, sum_add_distrib, sum_ite_eq' univ s (fun _ => p), ite_eq_left (mem_univ s),
        sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hF' : F t = ((cnt t : ℝ) + ε) / ((e : ℝ) + ε * (B + 1)) := by rw [hF, he, htotal]
    rw [hF', hp]
    have he' : (0 : ℝ) < e := by exact_mod_cast het
    field_simp
    push_cast
    ring
  rw [sum_congr rfl hstep, ← mul_sum]
  -- the neighbours, grouped by their group
  rw [← sum_fiberwise (range (degree A i)) (fun u₁ => b ((adj i).getD u₁ i))
    (fun u₁ => F (b ((adj i).getD u₁ i)))]
  -- the mixture of steps 2-3 for each group (`sec6_steps`)
  rw [← sec6_steps (neighbourFraction A b i) (blockEdges A b) hε s, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl (fun u hu => by rw [(mem_filter.1 hu).2]), sum_const, nsmul_eq_mul]
  have hc := costs_card_range_getD (adj i) i (fun y => b y = t)
  rw [hlen] at hc
  have hstepF : F t = proposalStep (blockEdges A b) ε t s := by
    have hD : (0 : ℝ) < (edgeTotal (blockEdges A b) t : ℝ) + ε * (B + 1) := by positivity
    rw [hF, proposalStep]
    dsimp only
    rcases Nat.eq_zero_or_pos (edgeTotal (blockEdges A b) t) with h0 | h0
    · have hc0 : cnt t = 0 := by
        rw [hcnt_def]
        dsimp only
        split_ifs with hs
        · have : blockEdges A b t ⟨s, hs⟩ ≤ edgeTotal (blockEdges A b) t :=
            single_le_sum (f := blockEdges A b t) (fun _ _ => Nat.zero_le _) (mem_univ _)
          omega
        · rfl
      rw [hc0, h0]
      simp only [hcnt_def] at hc0
      rw [hc0]
      push_cast
      field_simp
      ring
    · have h0' : (0 : ℝ) < edgeTotal (blockEdges A b) t := by exact_mod_cast h0
      simp only [hcnt_def]
      field_simp
      ring
  rw [hc, neighbourFraction, hstepF]
  push_cast
  simp only [hadj i]
  ring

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

private theorem sweepDraw_within (kind : DegreePriorKind) (tab : LogTables) (ε : ℝ)
    (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (up : Fin B → ℕ) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (u₁ : Fin N → ℕ) (v : Fin N → ℝ)
    (u₂ : Fin N → Fin (B + 1)) (w : Fin N → ℝ) (θ : Fin N → ℝ)
    (x : (Fin N → Fin B) × GroupStats N B) :
    (sweepDraw kind tab ε up adj u₁ v u₂ w θ x).Within (31 * N + 9 * (2 * numEdges A)) := by
  refine (Costed.within_foldlM (fun i => 31 + 9 * (adj i).length) _ (fun x i _ => ?_) x).mono
    (le_of_eq ?_)
  · unfold sweepDrawStep
    refine ((drawEq80_within ε x.2 adj x.1 i (u₁ i) (v i) (u₂ i) (w i)).bind
      (d := 1 + (21 + 2 + (8 + 1) * (adj i).length)) fun s =>
      (Costed.within_step _).bind fun old => ?_).mono (by omega)
    rcases old with _ | s'
    · exact (Costed.within_pure _).mono (Nat.zero_le _)
    · exact (sweepStepWith_within (logProposalRatio ε) 2 1 (logProposalRatio_within ε) kind tab up
        adj (fun _ => s') θ x i).mono (by omega)
  · rw [← costs_sum_length_adj A hA adj hadj, ← Fin.sum_univ_def, sum_add_distrib, ← mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). One move attempt of the sweep that draws its
proposals, from a state of positive probability with arrays that hold its partition, adjacency
lists of the network and correct tables: the node moves to the drawn group, if it is not the new
one, by the Metropolis-Hastings decision on the joint and on the probabilities of Eq. (80)
(`moveSpec`); the state reached has positive probability and the arrays returned hold it, so that
the attempts can follow one another.

The moves are those that keep the number `B` of groups: a draw of the new group, and the move of a
node alone in its group, are rejected at once. The paper's sweep makes these moves too; for them the
change of the joint is not computed from `O(k_i)` terms (`sec3e_locality_newGroup_unbounded`), and
the claims of Sec. VI on the sweep that draws its proposals are proved for the moves that keep `B`,
as `sec3e_moveDelta_steps` is for one move.

Proof: the draw returns its group in a bounded number of steps; when it is an old group, the attempt
is that of `sweepStepWith` with that proposal, as in `sec6_sweepEq80_correct`. -/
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
  intro s x
  have hA := (costs_state_pos kind E A b h hpos).1
  have hgd : (drawEq80 ε st adj b i (u₁ i) (v i) (u₂ i) (w i)).Gives s :=
    costs_gives_value (drawEq80_within ε st adj b i (u₁ i) (v i) (u₂ i) (w i))
  by_cases hs : (s : ℕ) < B
  · obtain ⟨e1, e2, e3⟩ := sweepStepWith_spec (logProposalRatio ε) (eq80LogRatio A ε) kind E A h adj
      hadj tab htab (fun _ => (⟨s, hs⟩ : Fin B)) θ b st hst hpos i
      (fun hne => costs_logProposalRatio_gives A hA b adj hadj st hst i _ hne ε)
    have hg : (sweepDrawStep kind tab ε h.parent adj u₁ v u₂ w θ (b, st) i).Gives
        (sweepStepWith (logProposalRatio ε) kind tab h.parent adj (fun _ => (⟨s, hs⟩ : Fin B)) θ
          (b, st) i).value := by
      unfold sweepDrawStep
      refine hgd.bind ((Costed.gives_step _).bind ?_)
      rw [dite_eq_left hs]
      exact costs_gives_value (sweepStepWith_within (logProposalRatio ε) 2 1
        (logProposalRatio_within ε) kind tab h.parent adj _ θ (b, st) i)
    have hx : x = (sweepStepWith (logProposalRatio ε) kind tab h.parent adj
        (fun _ => (⟨s, hs⟩ : Fin B)) θ (b, st) i).value := hg.value_eq
    rw [hx, dite_eq_left hs]
    exact ⟨e1, e3, e2⟩
  · have hg : (sweepDrawStep kind tab ε h.parent adj u₁ v u₂ w θ (b, st) i).Gives (b, st) := by
      unfold sweepDrawStep
      refine hgd.bind ((Costed.gives_step _).bind ?_)
      rw [dite_eq_right hs]
      exact Costed.gives_pure _
    have hx : x = (b, st) := hg.value_eq
    rw [hx, dite_eq_right hs]
    exact ⟨rfl, hpos, hst⟩

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). The sweep that draws its proposals by Eq. (80)
and includes their ratio in the acceptance takes at most `31 (N + E)` steps on a network with `N`
nodes and `E` edges, whatever the number `B` of groups and the state it starts from: the drawing
and the book-keeping of the half-edges of the groups keep the sweep `O(N + E)`.

The moves are those that keep the number `B` of groups: a draw of the new group, and the move of a
node alone in its group, are rejected at once. The paper's sweep makes these moves too; they change
the size of a group of level 2, and a move into a new group can change a number of factors of the
joint that grows with `B` whatever `k_i` (`sec3e_locality_newGroup_unbounded`). The claim that the
drawing does not affect the `O(E)` cost of a sweep is proved for the moves that keep `B`, as
`sec3e_moveDelta_steps` is for one move.

Proof: each attempt takes at most `31 + 2k_i + 7g` steps, `g ≤ k_i`, and the degrees add up to
`2E`. -/
theorem sec6_sweepDraw_steps (kind : DegreePriorKind) (tab : LogTables) (ε : ℝ)
    (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (adj : Fin N → List (Fin N))
    (hadj : ∀ i j, (adj i).count j = A i j) (up : Fin B → ℕ) (u₁ : Fin N → ℕ) (v : Fin N → ℝ)
    (u₂ : Fin N → Fin (B + 1)) (w : Fin N → ℝ) (θ : Fin N → ℝ)
    (x : (Fin N → Fin B) × GroupStats N B) :
    (sweepDraw kind tab ε up adj u₁ v u₂ w θ x).steps ≤ 31 * (N + numEdges A) := by
  have := (sweepDraw_within kind tab ε A hA up adj hadj u₁ v u₂ w θ x).steps_le
  omega

/-- **Sec. VI** (`peixoto2017:sec6:proposalcost`). On a network with `E` edges and no isolated node,
the sweep that draws its proposals by Eq. (80) takes at most `80 E` steps, whatever the number `B`
of groups: for the moves that keep `B`, drawing the proposals keeps the sweep `O(E)`.

The moves are those that keep the number `B` of groups: a draw of the new group, and the move of a
node alone in its group, are rejected at once. The paper's sweep makes these moves too; they change
the size of a group of level 2, and a move into a new group can change a number of factors of the
joint that grows with `B` whatever `k_i` (`sec3e_locality_newGroup_unbounded`). The claim that the
drawing does not affect the `O(E)` cost of a sweep is proved for the moves that keep `B`, as
`sec3e_moveDelta_steps` is for one move.

Proof: as for `sec6_sweepDraw_steps`, with `N ≤ 2E`. -/
theorem sec6_sweepDraw_steps_of_degree_pos (kind : DegreePriorKind) (tab : LogTables) (ε : ℝ)
    (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (hdeg : ∀ i, 0 < degree A i)
    (adj : Fin N → List (Fin N)) (hadj : ∀ i j, (adj i).count j = A i j) (up : Fin B → ℕ)
    (u₁ : Fin N → ℕ) (v : Fin N → ℝ) (u₂ : Fin N → Fin (B + 1)) (w : Fin N → ℝ)
    (θ : Fin N → ℝ) (x : (Fin N → Fin B) × GroupStats N B) :
    (sweepDraw kind tab ε up adj u₁ v u₂ w θ x).steps ≤ 80 * numEdges A := by
  have := (sweepDraw_within kind tab ε A hA up adj hadj u₁ v u₂ w θ x).steps_le
  have hN : N ≤ 2 * numEdges A := by
    rw [← sum_sum_eq_two_mul_numEdges hA]
    calc N = ∑ _i : Fin N, 1 := by simp
      _ ≤ ∑ i, ∑ j, A i j := sum_le_sum fun i _ => hdeg i
  omega

end Peixoto2017
