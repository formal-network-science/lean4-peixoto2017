module

public import Peixoto2017.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import NetworkScience.Partition.Basic
import NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import NetworkScience.ForMathlib.Probability.PoissonSplitting

/-! # Peixoto 2017, Sec. III B: the prior of the node partition

The uniform prior `B^{-N}` (Eq. (15)); the prior `P(b | n) = ∏_r n_r!/N!` given the group sizes,
the uniform and maximum-entropy distribution on the partitions with these sizes (Eq. (16)); the
counts of the histograms of group sizes, `((B N))` (Eq. (17)) and `C(N - 1, B - 1)` without an
empty group (Eq. (22)); the canonical prior `P(b | p) = ∏_i p_{b_i}` (Eqs. (19)-(21)), under which
a group is empty with positive probability; and the prior of the partitions into nonempty groups
(Eq. (23)).

The prior that allows empty groups (Eqs. (16)-(17) with `P(B) = 1/N`) gives them positive
probability, but the partition that maximizes the joint probability of the flat model with this
prior has no empty group (the footnote of Sec. III B): relabelling away an empty group strictly
increases the joint. -/

@[expose] public section

namespace Peixoto2017

open Finset
open scoped Nat

variable {N B : ℕ}

/-- The group sizes of a partition of the `N` nodes add up to `N`. -/
private theorem sum_blockSize_eq (b : Fin N → Fin B) : ∑ r, blockSize b r = N := by
  have h := NetworkScience.sum_blockSize b
  rw [Fintype.card_fin] at h
  exact h

/-- The group sizes of a partition of the `N` nodes form a histogram with `B` bins whose counts
sum to `N`. -/
private theorem blockSize_mem_histograms (b : Fin N → Fin B) :
    blockSize b ∈ {n ∈ Fintype.piFinset (fun _ : Fin B => range (N + 1)) | ∑ r, n r = N} := by
  refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun r => mem_range.2 (Nat.lt_succ_of_le ?_),
    sum_blockSize_eq b⟩
  calc blockSize b r ≤ #(univ : Finset (Fin N)) := card_filter_le _ _
    _ = N := by rw [card_univ, Fintype.card_fin]

/-- **Eq. (15)** (`peixoto2017:eq15`). The uniform prior `P(b | B) = B^{-N}` is a probability
distribution of the partitions of the `N` nodes into `B` labelled groups. The hypothesis that
there is such a partition (`B ≥ 1` or `N = 0`) is needed: otherwise the sum is empty. -/
theorem equation15 (h : Nonempty (Fin N → Fin B)) :
    ∑ _b : Fin N → Fin B, ((B : ℝ) ^ N)⁻¹ = 1 := by
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  refine mul_inv_cancel₀ ?_
  rcases Nat.eq_zero_or_pos N with hN | hN
  · simp [hN]
  · obtain ⟨b⟩ := h
    have hB : 0 < B := (b ⟨0, hN⟩).pos
    positivity

open scoped Classical in
/-- The prior `P(b | n) = ∏_r n_r!/N!` of the partitions of `N` nodes given the group sizes `n`
(Peixoto 2017, Eq. (16)), zero for a partition whose group sizes are not `n`. -/
noncomputable def partitionGivenSizes (n : Fin B → ℕ) (b : Fin N → Fin B) : ℝ :=
  if blockSize b = n then (∏ r, ((n r)! : ℝ)) / (N ! : ℝ) else 0

/-- **Eq. (16)** (`peixoto2017:eq:micro_b`). The number of partitions of `N` nodes into `B`
labelled groups of sizes `n` is the multinomial coefficient `N!/∏_r n_r!`, when `∑_r n_r = N`.

A partition is a word of length `N` over the groups, and these are the words with `n_r` letters
`r`, which number the multinomial coefficient `N!/∏_r n_r!` (`ProbabilityTheory.card_countVec_eq`,
with `Nat.multinomial_spec`). -/
theorem card_blockSize_eq (n : Fin B → ℕ) (hn : ∑ r, n r = N) :
    (#{b : Fin N → Fin B | blockSize b = n} : ℝ) = (N ! : ℝ) / ∏ r, ((n r)! : ℝ) := by
  have h : #{b : Fin N → Fin B | blockSize b = n} = Nat.multinomial univ n := by
    have h := ProbabilityTheory.card_countVec_eq (T := Fin B) N n
    rw [ite_eq_left hn] at h
    exact h
  have hspec := Nat.multinomial_spec univ n
  rw [hn] at hspec
  rw [h, eq_div_iff (by positivity)]
  exact_mod_cast (mul_comm _ _).trans hspec

/-- **Eq. (16)** (`peixoto2017:eq:micro_b`). `P(b | n)` is the uniform distribution on the
partitions with group sizes `n`: each of them has probability one over their number. -/
theorem partitionGivenSizes_eq_inv_card (n : Fin B → ℕ) (b : Fin N → Fin B)
    (hb : blockSize b = n) :
    partitionGivenSizes n b = (#{b' : Fin N → Fin B | blockSize b' = n} : ℝ)⁻¹ := by
  have hn : ∑ r, n r = N := hb ▸ sum_blockSize_eq b
  rw [partitionGivenSizes, ite_eq_left hb, card_blockSize_eq n hn, inv_div]

/-- **Eq. (16)** (`peixoto2017:eq:micro_b`). `P(b | n)` is a probability distribution of the
partitions, when `∑_r n_r = N`. -/
theorem sum_partitionGivenSizes (n : Fin B → ℕ) (hn : ∑ r, n r = N) :
    ∑ b : Fin N → Fin B, partitionGivenSizes n b = 1 := by
  have h0 : ∀ b ∈ (univ : Finset (Fin N → Fin B)), b ∉ ({b | blockSize b = n} : Finset _) →
      partitionGivenSizes n b = 0 := fun b _ hb => by
    rw [partitionGivenSizes, ite_eq_right (by simpa using hb)]
  rw [← sum_subset (subset_univ _) h0,
    sum_congr rfl fun b hb => partitionGivenSizes_eq_inv_card n b (mem_filter.1 hb).2, sum_const,
    nsmul_eq_mul, mul_inv_cancel₀]
  rw [card_blockSize_eq n hn]
  positivity

/-- **Eq. (16)** (`peixoto2017:eq:micro_b`). `P(b | n)` is a maximum entropy distribution
constrained on the group sizes: no probability distribution `p` of the partitions with group sizes
`n` has a larger Shannon entropy `-∑_b p_b ln p_b`.

The uniform distribution maximizes the entropy on a finite set: Jensen's inequality for the
concave `x ↦ -x ln x`, with equal weights on the partitions with group sizes `n`, bounds the entropy
of `p` by the logarithm of their number, which is the entropy of `P(b | n)`. -/
theorem entropy_le_partitionGivenSizes (n : Fin B → ℕ) (p : (Fin N → Fin B) → ℝ)
    (hp0 : ∀ b, 0 ≤ p b) (hpn : ∀ b, blockSize b ≠ n → p b = 0) (hp1 : ∑ b, p b = 1) :
    ∑ b, Real.negMulLog (p b) ≤
      ∑ b : Fin N → Fin B, Real.negMulLog (partitionGivenSizes n b) := by
  set S : Finset (Fin N → Fin B) := {b | blockSize b = n} with hS
  have hout : ∀ b ∈ (univ : Finset (Fin N → Fin B)), b ∉ S → blockSize b ≠ n := fun b _ hb => by
    simpa [hS] using hb
  have hp1' : ∑ b ∈ S, p b = 1 := by
    rw [sum_subset (subset_univ S) fun b hb hbS => hpn b (hout b hb hbS), hp1]
  have hM : (0 : ℝ) < #S := by
    have hne : S.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at hp1'
      exact zero_ne_one hp1'
    exact_mod_cast hne.card_pos
  -- both entropies are sums over the partitions with group sizes `n`
  have hL : ∑ b, Real.negMulLog (p b) = ∑ b ∈ S, Real.negMulLog (p b) :=
    (sum_subset (subset_univ S) fun b hb hbS => by
      rw [hpn b (hout b hb hbS), Real.negMulLog_zero]).symm
  have hR0 : ∀ b ∈ (univ : Finset (Fin N → Fin B)), b ∉ S →
      Real.negMulLog (partitionGivenSizes n b) = 0 := fun b hb hbS => by
    rw [partitionGivenSizes, ite_eq_right (hout b hb hbS), Real.negMulLog_zero]
  have hR : ∑ b : Fin N → Fin B, Real.negMulLog (partitionGivenSizes n b) =
      #S * Real.negMulLog ((#S : ℝ)⁻¹) := by
    rw [← sum_subset (subset_univ S) hR0]
    rw [sum_congr rfl fun b hb => by
      rw [partitionGivenSizes_eq_inv_card n b (mem_filter.1 hb).2], sum_const, nsmul_eq_mul]
  -- Jensen's inequality for the concave `negMulLog`, with the uniform weights `1/#S`
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := S) (w := fun _ => (#S : ℝ)⁻¹) (p := p)
    (fun _ _ => by positivity) (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hM.ne'])
    (fun b _ => Set.mem_Ici.2 (hp0 b))
  simp only [smul_eq_mul] at hJ
  rw [← mul_sum, ← mul_sum, hp1', mul_one] at hJ
  rw [hL, hR]
  have h := mul_le_mul_of_nonneg_left hJ hM.le
  rwa [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at h

/-- **Eq. (17)** (`peixoto2017:eq:hyper_n`). `((B N))` counts the histograms with `B` bins whose
counts sum to `N`.

A histogram is a multiset of `N` elements of the `B` bins (stars and bars), and `((B N))` counts
these multisets. -/
theorem equation17 (B N : ℕ) :
    #{n ∈ Fintype.piFinset (fun _ : Fin B => range (N + 1)) | ∑ r, n r = N} =
      Nat.multichoose B N := by
  -- a histogram is a multiset of `N` bins, counted by `Sym`
  have e : {n // n ∈ ({n ∈ Fintype.piFinset (fun _ : Fin B => range (N + 1)) |
      ∑ r, n r = N} : Finset (Fin B → ℕ))} ≃ Sym (Fin B) N := by
    refine (Equiv.subtypeEquivRight fun n => ?_).trans (Sym.equivNatSumOfFintype (Fin B) N).symm
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun h => h.2, fun h => ⟨fun r => Nat.lt_succ_of_le ?_, h⟩⟩
    exact h ▸ single_le_sum (fun i _ => Nat.zero_le (n i)) (mem_univ r)
  rw [card_eq_of_equiv_fintype e, Sym.card_sym_fin_eq_multichoose]

/-- **Eq. (22)** (`peixoto2017:eq:hyper_nonempty`). `C(N - 1, B - 1)` counts the histograms with
`B` bins whose counts sum to `N`, no bin being empty (for `B > N` both sides are zero). The
hypotheses `N ≥ 1` and `B ≥ 1` are needed because `N - 1` and `B - 1` are truncated subtractions
in Lean: at `N = 0, B = 1` and at `N ≥ 1, B = 0` the count is zero and the binomial coefficient is
one.

Removing one count from each bin maps these histograms one to one onto the histograms with `B`
bins whose counts sum to `N - B`, which Eq. (17) counts: `((B, N - B)) = C(N - 1, N - B) =
C(N - 1, B - 1)`. -/
theorem equation22 (B N : ℕ) (hN : 1 ≤ N) (hB : 1 ≤ B) :
    #{n ∈ Fintype.piFinset (fun _ : Fin B => range (N + 1)) | (∀ r, n r ≠ 0) ∧ ∑ r, n r = N} =
      (N - 1).choose (B - 1) := by
  -- a histogram without an empty bin has at least one count in each bin
  have hsub : ∀ n : Fin B → ℕ, (∀ r, n r ≠ 0) → ∑ r, (n r - 1) + B = ∑ r, n r := by
    intro n hn
    have h1 : ∑ r, (n r - 1 + 1) = ∑ r, n r :=
      sum_congr rfl fun r _ => Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (hn r))
    rwa [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  by_cases hBN : B ≤ N
  · -- removing one from each bin: the histograms with `B` bins whose counts sum to `N - B`
    have hcard : #{n ∈ Fintype.piFinset (fun _ : Fin B => range (N + 1)) |
          (∀ r, n r ≠ 0) ∧ ∑ r, n r = N} =
        #{m ∈ Fintype.piFinset (fun _ : Fin B => range (N - B + 1)) | ∑ r, m r = N - B} := by
      refine card_nbij' (fun n r => n r - 1) (fun m r => m r + 1) ?_ ?_ ?_ ?_
      · intro n hn
        rw [mem_coe, mem_filter] at hn
        rw [mem_coe, mem_filter, Fintype.mem_piFinset]
        have hs := hsub n hn.2.1
        rw [hn.2.2] at hs
        have hsum : ∑ r, (n r - 1) = N - B := by omega
        refine ⟨fun r => mem_range.2 (Nat.lt_succ_of_le ?_), hsum⟩
        exact hsum ▸ single_le_sum (fun i _ => Nat.zero_le (n i - 1)) (mem_univ r)
      · intro m hm
        rw [mem_coe, mem_filter] at hm
        rw [mem_coe, mem_filter, Fintype.mem_piFinset]
        have hsum : ∑ r, (m r + 1) = N := by
          rw [sum_add_distrib, hm.2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one]
          omega
        refine ⟨fun r => mem_range.2 ?_, fun r => Nat.succ_ne_zero _, hsum⟩
        have := single_le_sum (fun i _ => Nat.zero_le (m i)) (mem_univ r)
        rw [hm.2] at this
        show m r + 1 < N + 1
        omega
      · intro n hn
        rw [mem_coe, mem_filter] at hn
        funext r
        exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (hn.2.1 r))
      · intro m _
        funext r
        exact Nat.add_sub_cancel (m r) 1
    rw [hcard, equation17, Nat.multichoose_eq, show B + (N - B) - 1 = N - 1 by omega,
      ← Nat.choose_symm (by omega : B - 1 ≤ N - 1), show N - 1 - (B - 1) = N - B by omega]
  · -- more bins than nodes: there is no such histogram, and `C(N - 1, B - 1) = 0`
    rw [Nat.choose_eq_zero_of_lt (by omega), card_eq_zero, filter_eq_empty_iff]
    rintro n - ⟨hn, hsum⟩
    have := hsub n hn
    omega

/-- **Eq. (19)** (`peixoto2017:eq:canonical_b`). The canonical prior `∏_r p_r^{n_r}` integrated
against the uniform density `(B - 1)!` on the simplex `∑_r p_r = 1` (in the coordinates of all
groups but the last) is `∏_r n_r!/N! ⋅ ((B N))⁻¹`, the product of Eqs. (16) and (17). Here the
number of groups is `B + 1`.

The integral is the Dirichlet integral with the exponents `n_r`, `∏_r n_r!/(N + B)!`, and
`((B + 1, N)) = (N + B)!/(N! B!)`. -/
theorem equation19 (b : Fin N → Fin (B + 1)) :
    (B ! : ℝ) * ∫ x in {x : Fin B → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1},
        (∏ i, x i ^ blockSize b i.castSucc) * (1 - ∑ i, x i) ^ blockSize b (Fin.last B) =
      (∏ r, ((blockSize b r)! : ℝ)) / (N ! : ℝ) / (Nat.multichoose (B + 1) N : ℝ) := by
  -- the Dirichlet integral with the exponents `n_r`
  have hint := MeasureTheory.integral_lowerSimplex_pow B (blockSize b) (c := 1) one_pos
  rw [sum_blockSize_eq b, one_pow, one_mul] at hint
  rw [show {x : Fin B → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} =
    MeasureTheory.lowerSimplex (Fin B) 1 from rfl, hint]
  -- `((B + 1 N)) = C(N + B, N) = (N + B)!/(N! B!)`
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right N B)
  rw [Nat.add_sub_cancel_left] at hc
  have hc' : ((N + B).choose N : ℝ) * N ! * B ! = ((N + B)! : ℝ) := by exact_mod_cast hc
  rw [Nat.multichoose_eq, show B + 1 + N - 1 = N + B by omega, ← hc']
  have : ((N + B).choose N : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  field_simp

/-- The canonical prior `P(b | p) = ∏_i p_{b_i}` of a partition, each node falling in group `r`
with probability `p_r` (Peixoto 2017, Eq. (20)). -/
noncomputable def partitionGivenProbs (p : Fin B → ℝ) (b : Fin N → Fin B) : ℝ :=
  ∏ i, p (b i)

/-- **Eq. (20)** (`peixoto2017:eq20`). `∏_i p_{b_i} = ∏_r p_r^{n_r}`. -/
theorem equation20 (p : Fin B → ℝ) (b : Fin N → Fin B) :
    partitionGivenProbs p b = ∏ r, p r ^ blockSize b r := by
  exact ProbabilityTheory.prod_comp_eq_prod_pow_countVec b p

/-- **Sec. III B** (`peixoto2017:sec3b:canon_empty`). In the canonical model, the probability that
group `r` ends up empty is `(1 - p_r)^N`, which is positive for every `p_r < 1`.

The nodes fall in the groups independently, each outside `r` with probability
`∑_{s ≠ r} p_s = 1 - p_r`. -/
theorem sec3b_canon_empty (p : Fin B → ℝ) (hp : ∑ r, p r = 1) (r : Fin B) (hr : p r < 1) :
    ∑ b : Fin N → Fin B with ∀ i, b i ≠ r, partitionGivenProbs p b = (1 - p r) ^ N ∧
      0 < (1 - p r) ^ N := by
  refine ⟨?_, pow_pos (sub_pos.2 hr) N⟩
  -- the nodes fall independently, each outside `r` with probability `∑_{s ≠ r} p_s = 1 - p_r`
  have hfilter : ({b | ∀ i, b i ≠ r} : Finset (Fin N → Fin B)) =
      Fintype.piFinset fun _ => univ.erase r := by
    ext b
    simp [Fintype.mem_piFinset]
  rw [hfilter]
  simp only [partitionGivenProbs]
  rw [← prod_univ_sum, prod_const, card_univ, Fintype.card_fin, ← hp,
    ← add_sum_erase univ p (mem_univ r), add_sub_cancel_left]

/-- The prior `P(b | B) = P(b | n) P(n | B) = ∏_r n_r!/N! ⋅ ((B N))⁻¹` of the partitions into `B`
labelled groups, empty groups allowed (Peixoto 2017, Eqs. (16)-(17)), at the group sizes `n` of
`b` (the joint `P(b, n | B)` is zero at the other sizes). -/
noncomputable def partitionPriorGivenB (b : Fin N → Fin B) : ℝ :=
  (∏ r, ((blockSize b r)! : ℝ)) / (N ! : ℝ) / (Nat.multichoose B N : ℝ)

/-- **Sec. III B** (`peixoto2017:sec3b:empty`). The prior of Eqs. (16)-(17) gives positive
probability to the partitions with an empty group, when there are at least two groups (with one
group and `N ≥ 1` nodes, no group is empty). -/
theorem sec3b_empty (hB : 2 ≤ B) :
    0 < ∑ b : Fin N → Fin B with ¬ Function.Surjective b, partitionPriorGivenB b := by
  -- every node in the first group: the second group is empty
  let b₀ : Fin N → Fin B := fun _ => ⟨0, by omega⟩
  have hb₀ : ¬ Function.Surjective b₀ := fun h => by
    obtain ⟨i, hi⟩ := h ⟨1, by omega⟩
    simp [b₀, Fin.ext_iff] at hi
  -- `P(n | B) = ((B N))⁻¹` is uniform on the histograms (Eq. (17)), among which the group sizes
  -- of `b₀`, with an empty group
  have hP : 0 < (Nat.multichoose B N : ℝ) := by
    rw [← equation17]
    exact_mod_cast card_pos.2 ⟨_, blockSize_mem_histograms b₀⟩
  refine sum_pos' (fun b _ => ?_) ⟨b₀, mem_filter.2 ⟨mem_univ _, hb₀⟩, ?_⟩
  · unfold partitionPriorGivenB
    positivity
  · exact div_pos (by positivity) hP

/-- The prior of the partitions that allows empty groups (Peixoto 2017, Sec. III B, before
Eq. (22)): `P(b) = P(b | n) P(n | B) P(B)` with Eqs. (16)-(17) and `P(B) = 1/N` for
`B ∈ [1, N]`, `B` counting the labelled groups, empty ones included. -/
noncomputable def partitionPriorEmpty (b : Fin N → Fin B) : ℝ :=
  if 1 ≤ B ∧ B ≤ N then partitionPriorGivenB b / N else 0

/-- The joint `P(A, k̂(A), ê(A, b), b)` of the flat model of Sec. III with the prior of the
partitions that allows empty groups (Eqs. (16)-(17), `P(B) = 1/N`), the uniform prior of the edge
counts (Eq. (40)) and the degree prior of the given kind, for a network with `E` edges. -/
noncomputable def flatJointEmpty (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) : ℝ :=
  likelihood (degree A) (blockEdges A b) b A * degreePrior kind (blockEdges A b) b (degree A) *
    edgePriorUniform E (blockEdges A b) * partitionPriorEmpty b

/-! ### Removing an empty group

The partition `r.succAbove ∘ b` into `B + 1` groups is the partition `b` into `B` groups with an
empty group `r` inserted. Its group sizes, edge counts, degree sums and degree counts are those of
`b` on the other groups, and zero on `r`. -/

section Relabel

variable (r : Fin (B + 1))

private theorem blockSize_succAbove (b : Fin N → Fin B) (s : Fin B) :
    blockSize (r.succAbove ∘ b) (r.succAbove s) = blockSize b s := by
  simp only [blockSize, Function.comp_apply, Fin.succAbove_right_inj]

private theorem blockSize_succAbove_self (b : Fin N → Fin B) :
    blockSize (r.succAbove ∘ b) r = 0 := by
  simp [blockSize, Fin.succAbove_ne]

private theorem blockEdges_succAbove (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (s t : Fin B) :
    blockEdges A (r.succAbove ∘ b) (r.succAbove s) (r.succAbove t) = blockEdges A b s t := by
  simp only [blockEdges, Function.comp_apply, Fin.succAbove_right_inj]

private theorem blockEdges_succAbove_left (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (t : Fin (B + 1)) : blockEdges A (r.succAbove ∘ b) r t = 0 := by
  simp [blockEdges, Fin.succAbove_ne]

private theorem blockEdges_succAbove_right (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (t : Fin (B + 1)) : blockEdges A (r.succAbove ∘ b) t r = 0 := by
  simp [blockEdges, Fin.succAbove_ne]

/-- Two networks have the same edge counts between the groups of `r.succAbove ∘ b` if and only if
they have the same edge counts between the groups of `b`. -/
private theorem blockEdges_succAbove_eq_iff (G H : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    blockEdges G (r.succAbove ∘ b) = blockEdges H (r.succAbove ∘ b) ↔
      blockEdges G b = blockEdges H b := by
  constructor
  · intro h
    funext s t
    rw [← blockEdges_succAbove r G b s t, ← blockEdges_succAbove r H b s t, h]
  · intro h
    funext s' t'
    rcases Fin.eq_self_or_eq_succAbove r s' with rfl | ⟨s, rfl⟩
    · rw [blockEdges_succAbove_left, blockEdges_succAbove_left]
    rcases Fin.eq_self_or_eq_succAbove r t' with rfl | ⟨t, rfl⟩
    · rw [blockEdges_succAbove_right, blockEdges_succAbove_right]
    rw [blockEdges_succAbove, blockEdges_succAbove, h]

private theorem edgeTotal_succAbove (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (s : Fin B) :
    edgeTotal (blockEdges A (r.succAbove ∘ b)) (r.succAbove s) = edgeTotal (blockEdges A b) s := by
  rw [edgeTotal, Fin.sum_univ_succAbove _ r, blockEdges_succAbove_right, zero_add]
  simp only [blockEdges_succAbove]
  rfl

private theorem edgeTotal_succAbove_self (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    edgeTotal (blockEdges A (r.succAbove ∘ b)) r = 0 := by
  simp [edgeTotal, blockEdges_succAbove_left]

private theorem degreeTotal_succAbove (k : Fin N → ℕ) (b : Fin N → Fin B) (s : Fin B) :
    degreeTotal k (r.succAbove ∘ b) (r.succAbove s) = degreeTotal k b s := by
  simp only [degreeTotal, Function.comp_apply, Fin.succAbove_right_inj]

private theorem degreeTotal_succAbove_self (k : Fin N → ℕ) (b : Fin N → Fin B) :
    degreeTotal k (r.succAbove ∘ b) r = 0 := by
  simp [degreeTotal, Fin.succAbove_ne]

private theorem degreeCount_succAbove (k : Fin N → ℕ) (b : Fin N → Fin B) (s : Fin B) (d : ℕ) :
    degreeCount k (r.succAbove ∘ b) (r.succAbove s) d = degreeCount k b s d := by
  simp only [degreeCount, Function.comp_apply, Fin.succAbove_right_inj]

private theorem degreeCount_succAbove_self (k : Fin N → ℕ) (b : Fin N → Fin B) (d : ℕ) :
    degreeCount k (r.succAbove ∘ b) r d = 0 := by
  simp [degreeCount, Fin.succAbove_ne]

private theorem degreesFit_succAbove (k : Fin N → ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) :
    DegreesFit k (r.succAbove ∘ b) (blockEdges A (r.succAbove ∘ b)) ↔
      DegreesFit k b (blockEdges A b) := by
  rw [DegreesFit, Fin.forall_iff_succAbove r, degreeTotal_succAbove_self,
    edgeTotal_succAbove_self]
  simp only [degreeTotal_succAbove, edgeTotal_succAbove, true_and]
  rfl

/-- The microcanonical likelihood does not see an empty group: the pairings with the edge counts
of `A` between the groups of `r.succAbove ∘ b` are those with the edge counts of `A` between the
groups of `b`. -/
private theorem likelihood_succAbove (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    likelihood (degree A) (blockEdges A (r.succAbove ∘ b)) (r.succAbove ∘ b) A =
      likelihood (degree A) (blockEdges A b) b A := by
  classical
  simp only [likelihood, numPairings, blockEdges_succAbove_eq_iff]

private theorem restrictedPartitionCount_zero_zero : restrictedPartitionCount 0 0 = 1 := by
  simp [restrictedPartitionCount]

/-- The degree priors do not see an empty group: its factor is one. -/
private theorem degreePrior_succAbove (kind : DegreePriorKind) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (k : Fin N → ℕ) :
    degreePrior kind (blockEdges A (r.succAbove ∘ b)) (r.succAbove ∘ b) k =
      degreePrior kind (blockEdges A b) b k := by
  by_cases hfit : DegreesFit k b (blockEdges A b)
  · unfold degreePrior
    rw [ite_eq_left ((degreesFit_succAbove r k A b).2 hfit), ite_eq_left hfit]
    cases kind with
    | ndc =>
      dsimp only
      rw [Fin.prod_univ_succAbove _ r]
      simp [edgeTotal_succAbove, edgeTotal_succAbove_self, blockSize_succAbove,
        blockSize_succAbove_self, Fin.succAbove_ne]
    | uniform =>
      dsimp only
      rw [Fin.prod_univ_succAbove _ r]
      simp [edgeTotal_succAbove, edgeTotal_succAbove_self, blockSize_succAbove,
        blockSize_succAbove_self]
    | distributed =>
      dsimp only
      rw [Fin.prod_univ_succAbove _ r]
      simp [edgeTotal_succAbove, edgeTotal_succAbove_self, blockSize_succAbove,
        blockSize_succAbove_self, degreeCount_succAbove, degreeCount_succAbove_self,
        restrictedPartitionCount_zero_zero]
  · unfold degreePrior
    rw [ite_eq_right (mt (degreesFit_succAbove r k A b).1 hfit), ite_eq_right hfit]

private theorem isAdj_succAbove (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    IsAdj (blockEdges A (r.succAbove ∘ b)) ↔ IsAdj (blockEdges A b) := by
  constructor
  · rintro ⟨hs, he⟩
    refine ⟨fun s t => ?_, fun s => ?_⟩
    · have h := hs (r.succAbove s) (r.succAbove t)
      rwa [blockEdges_succAbove, blockEdges_succAbove] at h
    · have h := he (r.succAbove s)
      rwa [blockEdges_succAbove] at h
  · rintro ⟨hs, he⟩
    refine ⟨fun s' t' => ?_, fun s' => ?_⟩
    · rcases Fin.eq_self_or_eq_succAbove r s' with rfl | ⟨s, rfl⟩
      · rw [blockEdges_succAbove_left, blockEdges_succAbove_right]
      rcases Fin.eq_self_or_eq_succAbove r t' with rfl | ⟨t, rfl⟩
      · rw [blockEdges_succAbove_left, blockEdges_succAbove_right]
      rw [blockEdges_succAbove, blockEdges_succAbove, hs]
    · rcases Fin.eq_self_or_eq_succAbove r s' with rfl | ⟨s, rfl⟩
      · rw [blockEdges_succAbove_left]
        exact ⟨0, rfl⟩
      · rw [blockEdges_succAbove]
        exact he s

private theorem sum_blockEdges_succAbove (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    ∑ s', ∑ t', blockEdges A (r.succAbove ∘ b) s' t' = ∑ s, ∑ t, blockEdges A b s t := by
  rw [Fin.sum_univ_succAbove _ r]
  simp only [blockEdges_succAbove_left, sum_const_zero, zero_add]
  refine sum_congr rfl fun s _ => ?_
  rw [Fin.sum_univ_succAbove _ r, blockEdges_succAbove_right, zero_add]
  simp only [blockEdges_succAbove]

private theorem multichoose_pos_of_one_le {n k : ℕ} (hn : 1 ≤ n) : 0 < Nat.multichoose n k := by
  rw [Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

/-- The uniform edge prior (40) does not decrease when an empty group is removed: the number
`((B(B + 1)/2 E))` of the edge count matrices grows with the number of groups. -/
private theorem edgePriorUniform_succAbove_le (E : ℕ) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (hB : 1 ≤ B) :
    edgePriorUniform E (blockEdges A (r.succAbove ∘ b)) ≤ edgePriorUniform E (blockEdges A b) := by
  by_cases h : IsAdj (blockEdges A b) ∧ ∑ s, ∑ t, blockEdges A b s t = 2 * E
  · have h' : IsAdj (blockEdges A (r.succAbove ∘ b)) ∧
        ∑ s, ∑ t, blockEdges A (r.succAbove ∘ b) s t = 2 * E := by
      rwa [isAdj_succAbove, sum_blockEdges_succAbove]
    rw [edgePriorUniform, edgePriorUniform, ite_eq_left h, ite_eq_left h']
    have hm : 1 ≤ B * (B + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le two_pos]
      nlinarith
    have hmono : B * (B + 1) / 2 ≤ (B + 1) * (B + 1 + 1) / 2 :=
      Nat.div_le_div_right (by nlinarith)
    refine inv_anti₀ (by exact_mod_cast multichoose_pos_of_one_le hm) ?_
    rw [Nat.multichoose_eq, Nat.multichoose_eq]
    exact_mod_cast Nat.choose_le_choose E (by omega)
  · have h' : ¬ (IsAdj (blockEdges A (r.succAbove ∘ b)) ∧
        ∑ s, ∑ t, blockEdges A (r.succAbove ∘ b) s t = 2 * E) := by
      rwa [isAdj_succAbove, sum_blockEdges_succAbove]
    rw [edgePriorUniform, edgePriorUniform, ite_eq_right h, ite_eq_right h']

private theorem partitionPriorGivenB_succAbove (b : Fin N → Fin B) :
    partitionPriorGivenB (r.succAbove ∘ b) =
      (∏ s, ((blockSize b s)! : ℝ)) / (N ! : ℝ) / (Nat.multichoose (B + 1) N : ℝ) := by
  rw [partitionPriorGivenB, Fin.prod_univ_succAbove _ r, blockSize_succAbove_self]
  simp only [blockSize_succAbove, Nat.factorial_zero, Nat.cast_one, one_mul]

end Relabel

/-- **Sec. III B, footnote** (`peixoto2017:sec3b:footnote`). With the prior that allows empty
groups, relabelling away an empty group strictly increases the joint, whenever the joint is
positive: the partition `r.succAbove ∘ b` into `B + 1` groups, whose group `r` is empty, has a
smaller joint than the partition `b` into the `B` other groups. The likelihood and the degree prior
do not change, the edge prior (40) does not decrease, and `P(n | B) = ((B N))⁻¹` increases:
the numbers of histograms `((B N))` and of edge count matrices `((B(B + 1)/2, E))` grow with the
number of groups, the first one strictly by Pascal's rule
`((B + 1, N)) = ((B N)) + ((B + 1, N - 1))`. -/
theorem sec3b_footnote (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (r : Fin (B + 1))
    (hpos : 0 < flatJointEmpty kind E A (r.succAbove ∘ b)) :
    flatJointEmpty kind E A (r.succAbove ∘ b) < flatJointEmpty kind E A b := by
  unfold flatJointEmpty at hpos ⊢
  rw [likelihood_succAbove r A b, degreePrior_succAbove r kind A b] at hpos ⊢
  -- the factors that change: the edge prior and the partition prior
  have hE0 : 0 ≤ edgePriorUniform E (blockEdges A (r.succAbove ∘ b)) := by
    unfold edgePriorUniform
    split_ifs <;> positivity
  have hP0 : 0 ≤ partitionPriorEmpty (r.succAbove ∘ b) := by
    unfold partitionPriorEmpty partitionPriorGivenB
    split_ifs <;> positivity
  have hP : 0 < partitionPriorEmpty (r.succAbove ∘ b) :=
    lt_of_le_of_ne hP0 fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hE : 0 < edgePriorUniform E (blockEdges A (r.succAbove ∘ b)) :=
    lt_of_le_of_ne hE0 fun h => by rw [← h, mul_zero, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hX : 0 < likelihood (degree A) (blockEdges A b) b A *
      degreePrior kind (blockEdges A b) b (degree A) := by
    rw [mul_assoc] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).2 (mul_pos hE hP)
  -- the partition with the empty group has `B + 1 ≤ N` groups, and `b` at least one
  have hcond : 1 ≤ B + 1 ∧ B + 1 ≤ N := by
    by_contra h
    rw [partitionPriorEmpty, ite_eq_right h] at hP
    exact lt_irrefl _ hP
  have hB : 1 ≤ B := (b ⟨0, by omega⟩).pos
  -- `P(n | B) = ((B N))⁻¹` increases when the empty group is removed
  have hPP : partitionPriorEmpty (r.succAbove ∘ b) < partitionPriorEmpty b := by
    rw [partitionPriorEmpty, ite_eq_left hcond, partitionPriorEmpty, ite_eq_left ⟨hB, by omega⟩,
      partitionPriorGivenB_succAbove, partitionPriorGivenB]
    have hlt : Nat.multichoose B N < Nat.multichoose (B + 1) N := by
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      rw [Nat.multichoose_succ_succ]
      have := multichoose_pos_of_one_le (n := B + 1) (k := m) (by omega)
      omega
    have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine div_lt_div_of_pos_right (div_lt_div_of_pos_left (by positivity) ?_ ?_) hN
    · exact_mod_cast multichoose_pos_of_one_le hB
    · exact_mod_cast hlt
  calc _ < likelihood (degree A) (blockEdges A b) b A *
          degreePrior kind (blockEdges A b) b (degree A) *
          edgePriorUniform E (blockEdges A (r.succAbove ∘ b)) * partitionPriorEmpty b :=
        mul_lt_mul_of_pos_left hPP (mul_pos hX hE)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (edgePriorUniform_succAbove_le r E A b hB) hX.le) (hP.trans hPP).le

/-- **Sec. III B, footnote** (`peixoto2017:sec3b:footnote`). When strictly maximizing the
posterior with the prior that allows empty groups, the most likely partition never contains empty
groups: a partition whose joint is maximal over all numbers of groups and all partitions is
surjective, when some partition has a positive joint (the evidence is positive, so that the
posterior is defined).

A partition that misses a group `r` inserts the empty group `r` into a partition into the other
groups, whose joint is strictly larger (`sec3b_footnote`). -/
theorem sec3b_footnote_surjective (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (hA : ∃ (B' : ℕ) (b' : Fin N → Fin B'), 0 < flatJointEmpty kind E A b')
    (hb : ∀ (B' : ℕ) (b' : Fin N → Fin B'),
      flatJointEmpty kind E A b' ≤ flatJointEmpty kind E A b) :
    Function.Surjective b := by
  by_contra hns
  obtain ⟨r, hr⟩ : ∃ r, ∀ i, b i ≠ r := by
    simp only [Function.Surjective, not_forall, not_exists] at hns
    exact hns
  cases B with
  | zero => exact r.elim0
  | succ B =>
    -- `b` is a partition `c` into the `B` other groups, with the empty group `r` inserted
    choose c hc using fun i => Fin.exists_succAbove_eq (hr i)
    have hbc : b = r.succAbove ∘ c := funext fun i => (hc i).symm
    obtain ⟨B', b', hpos'⟩ := hA
    have hpos : 0 < flatJointEmpty kind E A (r.succAbove ∘ c) :=
      hbc ▸ hpos'.trans_le (hb B' b')
    have hlt := sec3b_footnote kind E A c r hpos
    rw [← hbc] at hlt
    exact absurd (hb B c) (not_le.2 hlt)

/-- **Eq. (23)** (`peixoto2017:eq:partition_prior`). The prior of the partitions into nonempty
groups is a probability distribution over all numbers of groups `B ∈ [1, N]`.

Grouping the partitions into `B` nonempty groups by their group sizes, `P(b | n)` sums to one over
each histogram (Eq. (16)), and there are `C(N - 1, B - 1)` histograms without an empty bin
(Eq. (22)), so that each `B` has the probability `P(B) = 1/N`. -/
theorem equation23_sum (hN : 1 ≤ N) :
    ∑ B ∈ Icc 1 N, ∑ b : Fin N → Fin B, partitionPrior b = 1 := by
  -- each number of groups `B ∈ [1, N]` has the total probability `P(B) = 1/N`
  have key : ∀ B ∈ Icc 1 N, ∑ b : Fin N → Fin B, partitionPrior b = 1 / N := by
    intro B hB
    rw [mem_Icc] at hB
    set H : Finset (Fin B → ℕ) :=
      {n ∈ Fintype.piFinset (fun _ : Fin B => range (N + 1)) | (∀ r, n r ≠ 0) ∧ ∑ r, n r = N}
      with hH
    -- a partition has no empty group if and only if its group sizes are in `H`
    have hsurj : ∀ b : Fin N → Fin B, Function.Surjective b ↔ blockSize b ∈ H := by
      intro b
      have hmem := mem_filter.1 (blockSize_mem_histograms b)
      rw [hH, mem_filter]
      simp only [hmem.1, hmem.2, true_and, and_true]
      refine ⟨fun h r => ?_, fun h r => ?_⟩
      · obtain ⟨i, hi⟩ := h r
        exact card_ne_zero.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
      · obtain ⟨i, hi⟩ := card_ne_zero.1 (h r)
        exact ⟨i, (mem_filter.1 hi).2⟩
    -- `P(b) = P(b | n) P(n | B) P(B)`, grouping the partitions by their group sizes `n`
    have hterm : ∀ b : Fin N → Fin B, partitionPrior b =
        ∑ n ∈ H, partitionGivenSizes n b / ((N - 1).choose (B - 1) : ℝ) / N := by
      intro b
      by_cases hb : Function.Surjective b
      · rw [sum_eq_single_of_mem (blockSize b) ((hsurj b).1 hb) fun n _ hne => by
          rw [partitionGivenSizes, ite_eq_right (Ne.symm hne), zero_div, zero_div]]
        rw [partitionPrior, ite_eq_left hb, partitionGivenSizes, ite_eq_left rfl]
      · rw [partitionPrior, ite_eq_right hb]
        refine (sum_eq_zero fun n hn => ?_).symm
        have hne : blockSize b ≠ n := fun h => hb ((hsurj b).2 (h ▸ hn))
        rw [partitionGivenSizes, ite_eq_right hne, zero_div, zero_div]
    rw [sum_congr rfl fun b _ => hterm b, sum_comm]
    -- Eq. (16): `P(b | n)` sums to one; Eq. (22): there are `C(N - 1, B - 1)` histograms in `H`
    have hn : ∀ n ∈ H, ∑ b : Fin N → Fin B,
        partitionGivenSizes n b / ((N - 1).choose (B - 1) : ℝ) / N =
          1 / ((N - 1).choose (B - 1) : ℝ) / N := fun n hn => by
      rw [← sum_div, ← sum_div, sum_partitionGivenSizes n (mem_filter.1 hn).2.2]
    rw [sum_congr rfl hn, sum_const, nsmul_eq_mul, hH, equation22 B N hN hB.1]
    have hC : (((N - 1).choose (B - 1) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    field_simp
  rw [sum_congr rfl key, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp

end Peixoto2017
