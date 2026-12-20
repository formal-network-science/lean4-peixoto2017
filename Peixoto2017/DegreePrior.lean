module

public import Peixoto2017.Defs
public import Peixoto2017.Model
public import Peixoto2017.Bridges
public import NetworkScience.ForMathlib.Probability.PoissonSplitting
public import NetworkScience.ForMathlib.Combinatorics.ClassCount
public import IntegerPartitions.Recurrence.Basic
public import IntegerPartitions.EulerRecurrence.Basic
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-! # Peixoto 2017, Sec. III C: the prior of the degrees

The counts behind the priors of the degree sequence: the placements of the distinguishable
half-edges of a group on its nodes, for the non-degree-corrected model (Eq. (24)), with its
likelihood `P(A | e, b)` (Eq. (25)); the degree sequences of a group with a given sum, for the
uniform prior (Eq. (26)); the degree sequences with given degree counts (Eq. (28)), and the
restricted partitions `q(m, n)` that count the degree counts (Eqs. (29)-(30)), with Euler's
recurrence for the number `p(m)` of partitions (Eq. (37)). Each prior is a probability
distribution of the degree sequences.

The printed boundary rules of the recurrence of Eq. (30) and the printed form of Euler's recurrence
are false; each is stated with its counterexample: the rules give `q(2, 2) = 1` instead of `2`,
and the sum over `k > 0` only gives `1` instead of `p(2) = 2`. -/

@[expose] public section

namespace Peixoto2017

open Finset
open scoped Nat

variable {N B : ℕ}

/-! ## The non-degree-corrected prior -/

/-- **Eq. (24)** (`peixoto2017:eq24`). The `m = e_r` distinguishable half-edges of group `r` can
be placed on its `n_r` nodes in `Ω_r = n_r^{e_r}` ways. -/
theorem card_placements (b : Fin N → Fin B) (r : Fin B) (m : ℕ) :
    Fintype.card (Fin m → {i // b i = r}) = blockSize b r ^ m := by
  rw [Fintype.card_fun, Fintype.card_subtype, Fintype.card_fin, blockSize]

/-- **Eq. (24)** (`peixoto2017:eq24`). A degree sequence `k` of group `r` with sum `m = e_r` comes
from `Ξ_r(k) = e_r!/∏_{i ∈ r} k_i!` of the placements of the distinguishable half-edges on the
nodes of the group. The placements are the words of length `e_r` on the nodes of the group, and
those with `k_i` letters `i` for each node are counted by the multinomial coefficient. -/
theorem card_placements_degree (k : Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) (m : ℕ)
    (hk : degreeTotal k b r = m) :
    (#{f : Fin m → {i // b i = r} | ∀ i, #{h | f h = i} = k i} : ℝ) =
      (m ! : ℝ) / ∏ i with b i = r, ((k i)! : ℝ) := by
  have hc := ProbabilityTheory.card_countVec_eq (T := {i // b i = r}) m (fun i => k i)
  have hsum : ∑ i : {i // b i = r}, k i = m := by
    rw [← hk, degreeTotal]
    exact (Finset.sum_subtype _ (by simp) _).symm
  have hprod : ∏ i with b i = r, ((k i)! : ℝ) = ∏ i : {i // b i = r}, ((k i)! : ℝ) :=
    Finset.prod_subtype _ (by simp) _
  rw [ite_eq_left hsum] at hc
  have hset : ({f : Fin m → {i // b i = r} | ∀ i, #{h | f h = i} = k i} : Finset _) =
      univ.filter fun f : Fin m → {i // b i = r} =>
        ProbabilityTheory.countVec f = fun i : {i // b i = r} => k i := by
    ext f
    simp only [mem_filter, mem_univ, true_and, funext_iff, ProbabilityTheory.countVec]
  rw [hset, hc, hprod]
  have hspec := Nat.multinomial_spec (s := (univ : Finset {i // b i = r})) (f := fun i => k i)
  rw [hsum] at hspec
  have hne : (∏ i : {i // b i = r}, ((k i)! : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => by positivity
  rw [eq_div_iff hne, mul_comm]
  exact_mod_cast hspec

/-- **Eq. (24)** (`peixoto2017:eq24`). The non-degree-corrected prior of the degrees is the
probability of the degree sequence when each half-edge of each group is placed on a node of its
group uniformly at random: the product over the groups of the ratios `Ξ_r(k)/Ω_r`. -/
theorem equation24 (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B) (k : Fin N → ℕ)
    (hk : DegreesFit k b e) :
    degreePrior .ndc e b k =
      ∏ r, (#{f : Fin (edgeTotal e r) → {i // b i = r} | ∀ i, #{h | f h = i} = k i} : ℝ) /
        (blockSize b r : ℝ) ^ edgeTotal e r := by
  simp only [degreePrior, ite_eq_left hk]
  refine prod_congr rfl fun r _ => ?_
  rw [card_placements_degree k b r _ (hk r), div_div, mul_comm (∏ i with b i = r, _)]

/-- The sum over the degree sequences of a product over the groups, each factor depending only
on the degrees of its group, is the product over the groups of the sums over their degrees: the
degree sequences of the nodes are the families of the degree sequences of the groups. -/
private theorem sum_prod_groups (b : Fin N → Fin B) (t : Fin B → Finset ℕ)
    (g : (r : Fin B) → ({i // b i = r} → ℕ) → ℝ) :
    ∑ k ∈ Fintype.piFinset (fun i => t (b i)), ∏ r, g r (fun i => k i.1) =
      ∏ r, ∑ κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => t r), g r κ := by
  rw [prod_univ_sum]
  refine sum_nbij' (fun k r i => k i.1) (fun x i => x (b i) ⟨i, rfl⟩) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Fintype.mem_piFinset] at hk ⊢
    intro r i
    have := hk i.1
    rwa [i.2] at this
  · intro x hx
    simp only [Fintype.mem_piFinset] at hx ⊢
    exact fun i => hx (b i) ⟨i, rfl⟩
  · intro k _
    rfl
  · intro x _
    funext r i
    obtain ⟨i, rfl⟩ := i
    rfl
  · intro k _
    rfl

/-- A product over the groups whose factor for group `r` vanishes unless the degrees of `r` are
at most `M r`, and sums to `1` over those degrees, is a probability distribution of the degree
sequences. -/
private theorem hasSum_prod_groups (b : Fin N → Fin B) (M : Fin B → ℕ)
    (g : (r : Fin B) → ({i // b i = r} → ℕ) → ℝ)
    (hg : ∀ r κ, g r κ ≠ 0 → ∀ i, κ i ≤ M r)
    (h1 : ∀ r, ∑ κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => range (M r + 1)), g r κ = 1) :
    HasSum (fun k : Fin N → ℕ => ∏ r, g r (fun i => k i.1)) 1 := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
    (f := fun k : Fin N → ℕ => ∏ r, g r (fun i => k i.1))
    (s := Fintype.piFinset (fun i => range (M (b i) + 1))) ?_
  · rwa [sum_prod_groups b (fun r => range (M r + 1)) g, prod_eq_one fun r _ => h1 r] at h
  · intro k hk
    simp only [Fintype.mem_piFinset, mem_range, not_forall, not_lt] at hk
    obtain ⟨i, hi⟩ := hk
    refine prod_eq_zero (mem_univ (b i)) ?_
    by_contra hne
    have := hg (b i) _ hne ⟨i, rfl⟩
    simp only at this
    omega

/-- The factor of group `r` in the prior of the degrees of each kind, as a function of the
degrees `κ` of the nodes of the group. -/
private noncomputable def groupFactor (kind : DegreePriorKind) (e : Fin B → Fin B → ℕ)
    (b : Fin N → Fin B) (r : Fin B) (κ : {i // b i = r} → ℕ) : ℝ :=
  if ∑ i, κ i = edgeTotal e r then
    match kind with
    | .ndc => ((edgeTotal e r)! : ℝ) / ((blockSize b r : ℝ) ^ edgeTotal e r * ∏ i, ((κ i)! : ℝ))
    | .uniform => ((Nat.multichoose (blockSize b r) (edgeTotal e r) : ℕ) : ℝ)⁻¹
    | .distributed =>
        (∏ d ∈ range (edgeTotal e r + 1), ((#{i | κ i = d})! : ℝ)) /
          ((blockSize b r)! : ℝ) / (restrictedPartitionCount (edgeTotal e r) (blockSize b r) : ℝ)
  else 0

/-- The degrees of a group with a nonzero factor are at most its number of half-edges. -/
private theorem le_of_groupFactor_ne_zero {kind : DegreePriorKind} {e : Fin B → Fin B → ℕ}
    {b : Fin N → Fin B} {r : Fin B} {κ : {i // b i = r} → ℕ}
    (h : groupFactor kind e b r κ ≠ 0) (i : {i // b i = r}) : κ i ≤ edgeTotal e r := by
  unfold groupFactor at h
  by_cases hs : ∑ i, κ i = edgeTotal e r
  · rw [← hs]
    exact single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
  · exact absurd (ite_eq_right hs) h

/-- `η_d^r` counts the nodes of degree `d` among the nodes of group `r`. -/
private theorem degreeCount_eq_card (k : Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) (d : ℕ) :
    degreeCount k b r d = #{i : {i // b i = r} | k i = d} := by
  refine (card_bij (fun i _ => i.1) ?_ ?_ ?_).symm
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨i.2, hi⟩
  · intro i _ j _ hij
    exact Subtype.ext hij
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    exact ⟨⟨i, hi.1⟩, by simpa using hi.2, rfl⟩

/-- The prior of the degrees is the product over the groups of the factors `groupFactor`. -/
private theorem degreePrior_eq_prod (kind : DegreePriorKind) (e : Fin B → Fin B → ℕ)
    (b : Fin N → Fin B) (k : Fin N → ℕ) :
    degreePrior kind e b k = ∏ r, groupFactor kind e b r (fun i => k i.1) := by
  have hsub : ∀ r, degreeTotal k b r = ∑ i : {i // b i = r}, k i.1 := fun r =>
    sum_subtype _ (by simp) _
  by_cases h : DegreesFit k b e
  · have hr : ∀ r, ∑ i : {i // b i = r}, k i.1 = edgeTotal e r := fun r =>
      (hsub r).symm.trans (h r)
    rw [degreePrior.eq_def, ite_eq_left h]
    simp only [groupFactor, hr, ↓reduceIte]
    cases kind
    · refine prod_congr rfl fun r _ => ?_
      rw [prod_subtype (p := fun i => b i = r) (univ.filter fun i => b i = r) (by simp)
        fun i => ((k i)! : ℝ)]
    · rfl
    · simp only [degreeCount_eq_card]
  · rw [degreePrior.eq_def, ite_eq_right h]
    obtain ⟨r, hr⟩ := not_forall.1 h
    refine (prod_eq_zero (mem_univ r) ?_).symm
    unfold groupFactor
    rw [ite_eq_right]
    rwa [← hsub]

/-- The functions `κ : ι → ℕ` with `∑ κ = m` have their values in `{0, …, m}`: they are the
antidiagonal `piAntidiag univ m`. -/
private theorem filter_sum_eq_piAntidiag {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) :
    {κ ∈ Fintype.piFinset (fun _ : ι => range (m + 1)) | ∑ i, κ i = m} =
      piAntidiag univ m := by
  ext κ
  simp only [mem_filter, Fintype.mem_piFinset, mem_range, mem_piAntidiag, mem_univ,
    implies_true, and_true]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  exact Nat.lt_succ_of_le
    (le_of_le_of_eq (single_le_sum (f := κ) (fun j _ => Nat.zero_le _) (mem_univ i)) h)

/-- The group sums of the non-degree-corrected prior. By the multinomial theorem,
`∑_κ e_r!/∏_i κ_i! = n_r^{e_r}`, the sum over the degree sequences `κ` of the group with sum
`e_r`. -/
private theorem sum_groupFactor_ndc (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B) (r : Fin B)
    (h : blockSize b r = 0 → edgeTotal e r = 0) :
    ∑ κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => range (edgeTotal e r + 1)),
      groupFactor .ndc e b r κ = 1 := by
  have hn : (blockSize b r : ℝ) ^ edgeTotal e r ≠ 0 := by
    by_cases h0 : blockSize b r = 0
    · rw [h h0, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (Nat.cast_ne_zero.2 h0)
  have hmt := sum_pow_eq_sum_piAntidiag (univ : Finset {i // b i = r}) (fun _ => (1 : ℝ))
    (edgeTotal e r)
  simp only [sum_const, card_univ, one_pow, prod_const_one, mul_one, nsmul_eq_mul] at hmt
  rw [Fintype.card_subtype] at hmt
  unfold groupFactor
  dsimp only
  rw [← sum_filter, filter_sum_eq_piAntidiag]
  have hterm : ∀ κ ∈ piAntidiag (univ : Finset {i // b i = r}) (edgeTotal e r),
      ((edgeTotal e r)! : ℝ) / ((blockSize b r : ℝ) ^ edgeTotal e r * ∏ i, ((κ i)! : ℝ)) =
        (Nat.multinomial univ κ : ℝ) / (blockSize b r : ℝ) ^ edgeTotal e r := by
    intro κ hκ
    have hspec := Nat.multinomial_spec (s := univ) (f := κ)
    rw [(mem_piAntidiag.1 hκ).1] at hspec
    have hP : (∏ i, ((κ i)! : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
    rw [div_eq_div_iff (mul_ne_zero hn hP) hn, ← hspec]
    push_cast
    ring
  rw [sum_congr rfl hterm, ← sum_div, ← hmt]
  exact div_self hn

/-- **Eq. (24)** (`peixoto2017:eq24`). The non-degree-corrected prior is a probability
distribution of the degree sequences, when every empty group has no half-edges. It is a product
over the groups, and in each group, by the multinomial theorem, the counts `e_r!/∏_{i ∈ r} k_i!`
of the degree sequences with sum `e_r` add up to `n_r^{e_r}`. -/
theorem equation24_hasSum (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (h : ∀ r, blockSize b r = 0 → edgeTotal e r = 0) :
    HasSum (fun k : Fin N → ℕ => degreePrior .ndc e b k) 1 := by
  simp only [degreePrior_eq_prod]
  exact hasSum_prod_groups b (fun r => edgeTotal e r) (groupFactor .ndc e b)
    (fun _ _ hκ => le_of_groupFactor_ne_zero hκ) fun r => sum_groupFactor_ndc e b r (h r)

/-- The degrees of a multigraph fit its edge counts between groups: `∑_{i ∈ r} k̂_i(A) = ê_r(A, b)`,
both counting the half-edges at the nodes of `r`. -/
private theorem degreesFit_degree (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    DegreesFit (degree A) b (blockEdges A b) := by
  intro r
  simp only [degreeTotal, edgeTotal, blockEdges, degree]
  calc ∑ i with b i = r, ∑ j, A i j = ∑ i with b i = r, ∑ s, ∑ j with b j = s, A i j :=
        sum_congr rfl fun i _ => (sum_fiberwise univ b (A i)).symm
    _ = ∑ s, ∑ i with b i = r, ∑ j with b j = s, A i j := sum_comm

/-- A group with no nodes has no half-edges. -/
private theorem degreeTotal_eq_zero (k : Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B)
    (h : blockSize b r = 0) : degreeTotal k b r = 0 := by
  rw [blockSize, card_eq_zero] at h
  rw [degreeTotal, h, sum_empty]

/-- **Eq. (25)** (`peixoto2017:eq25`). The likelihood of the non-degree-corrected model,
`P(A | e, b) = P(A | k, e, b) P(k | e, b)` at `k = k̂(A)` and `e = ê(A, b)` (Eqs. (3) and (24)),
is `∏_{r<s} e_rs! ∏_r e_rr!! / ∏_r n_r^{e_r} ⋅ 1/(∏_{i<j} A_ij! ∏_i A_ii!!)`, which does not
depend on the degrees. -/
theorem equation25 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B) :
    let e := blockEdges A b
    likelihood (degree A) e b A * degreePrior .ndc e b (degree A) =
      (∏ r, ∏ s ∈ Ioi r, ((e r s)! : ℝ)) * (∏ r, ((e r r)‼ : ℝ)) /
          (∏ r, (blockSize b r : ℝ) ^ edgeTotal e r) *
        (1 / ((∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ))) := by
  intro e
  have hfit : DegreesFit (degree A) b e := degreesFit_degree A b
  rw [equation3, ite_eq_left ⟨hA, rfl, rfl⟩, equation24 e b (degree A) hfit,
    prod_congr rfl fun r _ => by rw [card_placements_degree (degree A) b r _ (hfit r)]]
  simp only [xi, omega]
  rw [prod_div_distrib, prod_div_distrib,
    Finset.prod_fiberwise univ b fun i => ((degree A i)! : ℝ)]
  have hX : (∏ i, ((degree A i)! : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
  have hZ : (∏ r, ((edgeTotal e r)! : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
  have hA1 : (∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => by positivity
  have hA2 : (∏ i, ((A i i)‼ : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have he1 : (∏ r, ∏ s ∈ Ioi r, ((e r s)! : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => by positivity
  have he2 : (∏ r, ((e r r)‼ : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have hn : (∏ r, (blockSize b r : ℝ) ^ edgeTotal e r) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun r _ => ?_
    by_cases h : blockSize b r = 0
    · rw [← hfit r, degreeTotal_eq_zero _ b r h, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (Nat.cast_ne_zero.2 h)
  field_simp

/-! ## The degree sequences with a given sum, and with given degree counts -/

/-- **Stars and bars.** The functions `κ : ι → ℕ` with `∑ κ = m` number `((|ι| m))`: they are the
multisets of size `m` on `ι`. -/
private theorem card_piAntidiag_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) :
    #(piAntidiag (univ : Finset ι) m) = (Fintype.card ι).multichoose m := by
  rw [← card_univ, ← card_finsuppAntidiag_nat_eq_multichoose, finsuppAntidiag, card_map,
    card_attach]

/-- **Eq. (26)** (`peixoto2017:eq:k_uniform_prior`). `((n_r e_r))` counts the degree sequences of
the `n_r` nodes of group `r` whose sum is `m = e_r`. By stars and bars: such a degree sequence is a
multiset of size `m` on the nodes of the group. -/
theorem equation26 (b : Fin N → Fin B) (r : Fin B) (m : ℕ) :
    #{κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => range (m + 1)) | ∑ i, κ i = m} =
      Nat.multichoose (blockSize b r) m := by
  rw [filter_sum_eq_piAntidiag, card_piAntidiag_univ, Fintype.card_subtype, blockSize]

/-- The maps from a finite type `T` to `C` that send `k_s` elements to each `s`, when
`∑_s k_s = |T|`, number `|T|!/∏_s k_s!`: through an enumeration of `T`, they are the words of
length `|T|` with `k_s` letters `s` (`ProbabilityTheory.card_countVec_eq`). -/
private theorem card_fiber_eq_multinomial {T C : Type*} [Fintype T] [DecidableEq T] [Fintype C]
    [DecidableEq C] (k : C → ℕ) (hk : ∑ s, k s = Fintype.card T) :
    Nat.card {f : T → C // ∀ s, #{t | f t = s} = k s} = Nat.multinomial univ k := by
  have h := ProbabilityTheory.card_countVec_eq (Fintype.card T) k
  rw [ite_eq_left hk] at h
  rw [← h, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquiv ((Fintype.equivFin T).arrowCongr (Equiv.refl C))
    fun f => ?_)
  simp only [mem_filter, mem_univ, true_and, funext_iff, ProbabilityTheory.countVec,
    Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  refine forall_congr' fun s => ?_
  rw [card_equiv (Fintype.equivFin T) (t := {m | f ((Fintype.equivFin T).symm m) = s})
    fun t => by simp]

/-- **Eq. (28)** (`peixoto2017:eq28`). The number of degree sequences of the `n_r` nodes of group
`r`, with degrees at most `m`, in which `η_d` nodes have degree `d`, is `n_r!/∏_d η_d!`, when
`∑_d η_d = n_r`: `P(k | η)` is the uniform distribution on them. These degree sequences are the
maps from the nodes of the group to the degrees `0, …, m` with `η_d` nodes sent to each `d`,
counted by the multinomial coefficient. -/
theorem equation28 (b : Fin N → Fin B) (r : Fin B) (m : ℕ) (η : ℕ → ℕ)
    (hη : ∑ d ∈ range (m + 1), η d = blockSize b r) :
    (#{κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => range (m + 1)) |
        ∀ d ∈ range (m + 1), #{i | κ i = d} = η d} : ℝ) =
      ((blockSize b r)! : ℝ) / ∏ d ∈ range (m + 1), ((η d)! : ℝ) := by
  have hsum : ∑ d : Fin (m + 1), η d = Fintype.card {i // b i = r} := by
    rw [Fin.sum_univ_eq_sum_range η, hη, Fintype.card_subtype, blockSize]
  have hc := card_fiber_eq_multinomial (T := {i // b i = r}) (fun d : Fin (m + 1) => η d) hsum
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  have hset : #{κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => range (m + 1)) |
      ∀ d ∈ range (m + 1), #{i | κ i = d} = η d} =
      #{f : {i // b i = r} → Fin (m + 1) | ∀ s, #{t | f t = s} = η s} := by
    refine card_nbij' (fun (κ : {i // b i = r} → ℕ) t => Fin.ofNat (m + 1) (κ t))
      (fun (f : {i // b i = r} → Fin (m + 1)) t => (f t : ℕ)) ?_ ?_ ?_ ?_
    · intro κ hκ
      simp only [mem_coe, mem_filter, Fintype.mem_piFinset, mem_range, mem_univ,
        true_and] at hκ ⊢
      intro s
      rw [← hκ.2 s s.2]
      congr 1
      ext t
      simp only [mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.val_ofNat,
        Nat.mod_eq_of_lt (hκ.1 t)]
    · intro f hf
      simp only [mem_coe, mem_filter, Fintype.mem_piFinset, mem_range, mem_univ,
        true_and] at hf ⊢
      refine ⟨fun t => (f t).2, fun d hd => ?_⟩
      rw [← hf ⟨d, hd⟩]
      congr 1
    · intro κ hκ
      simp only [mem_coe, mem_filter, Fintype.mem_piFinset, mem_range] at hκ
      funext t
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (hκ.1 t)]
    · intro f _
      funext t
      simp
  rw [hset, hc]
  have hspec := Nat.multinomial_spec (s := (univ : Finset (Fin (m + 1)))) (f := fun d => η d)
  rw [hsum, Fintype.card_subtype, ← blockSize] at hspec
  have hprod : ∏ d ∈ range (m + 1), ((η d)! : ℝ) = ∏ d : Fin (m + 1), ((η d)! : ℝ) :=
    (Fin.prod_univ_eq_prod_range (fun d => ((η d)! : ℝ)) _).symm
  have hne : (∏ d : Fin (m + 1), ((η d)! : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => by positivity
  rw [hprod, eq_div_iff hne, mul_comm]
  exact_mod_cast hspec

/-! ## Restricted partitions -/

/-- A sum over the degrees `1, …, m` of a function that vanishes at `0` is its sum over
`0, …, m`. -/
private theorem sum_fin_succ_eq_sum_range {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M)
    (h0 : f 0 = 0) : ∑ d : Fin m, f ((d : ℕ) + 1) = ∑ x ∈ range (m + 1), f x := by
  rw [sum_range_succ', h0, add_zero, Fin.sum_univ_eq_sum_range (fun d => f (d + 1))]

/-- The nonzero degrees of the degree counts `η_0, …, η_m`: `η_d` parts equal to `d`, for each
`d ≥ 1`. -/
private def partsOfCounts {m : ℕ} (η : Fin (m + 1) → ℕ) : Multiset ℕ :=
  ∑ d : Fin m, Multiset.replicate (η d.succ) ((d : ℕ) + 1)

private theorem count_partsOfCounts {m : ℕ} (η : Fin (m + 1) → ℕ) (d : Fin m) :
    (partsOfCounts η).count ((d : ℕ) + 1) = η d.succ := by
  rw [partsOfCounts, Multiset.count_sum']
  simp only [Multiset.count_replicate, add_left_inj, Fin.val_inj]
  rw [sum_ite_eq' univ d, ite_eq_left (mem_univ d)]

private theorem pos_of_mem_partsOfCounts {m : ℕ} (η : Fin (m + 1) → ℕ) {x : ℕ}
    (hx : x ∈ partsOfCounts η) : 0 < x := by
  rw [partsOfCounts, Multiset.mem_sum] at hx
  obtain ⟨d, -, hd⟩ := hx
  rw [Multiset.eq_of_mem_replicate hd]
  exact Nat.succ_pos _

private theorem card_partsOfCounts {m : ℕ} (η : Fin (m + 1) → ℕ) :
    Multiset.card (partsOfCounts η) = ∑ d : Fin m, η d.succ := by
  simp [partsOfCounts, Multiset.card_sum]

private theorem sum_partsOfCounts {m : ℕ} (η : Fin (m + 1) → ℕ) :
    (partsOfCounts η).sum = ∑ d : Fin (m + 1), (d : ℕ) * η d := by
  rw [partsOfCounts, Multiset.sum_sum, Fin.sum_univ_succ]
  simp [Multiset.sum_replicate, mul_comm]

/-- **Eq. (29)** (`peixoto2017:eq:k_dist_prior`). `q(m, n)` is the number of degree counts
`η_0, …, η_m` of `n` nodes with degree sum `m`: `∑_d η_d = n`, `∑_d d η_d = m`. The paper describes
`q(m, n)` as the number of degree counts with degree sum `m` "that have at most `n` non-zero
counts", which read literally counts too much: for `m = 3`, `n = 1` it admits both `η_3 = 1` and
`η_1 = 3` (all other counts zero), while `q(3, 1) = 1`. The statement takes the degree counts of
`n` nodes, which are the restricted partitions that the paper names. The bijection: the parts of
the partition are the nonzero degrees, `η_d` parts equal to `d` for each `d ≥ 1`, and `η_0` is `n`
minus the number of parts. -/
theorem equation29 (m n : ℕ) :
    #{η ∈ Fintype.piFinset (fun _ : Fin (m + 1) => range (n + 1)) |
        ∑ d, η d = n ∧ ∑ d : Fin (m + 1), (d : ℕ) * η d = m} = restrictedPartitionCount m n := by
  rw [restrictedPartitionCount]
  refine card_bij'
    (fun η hη => ⟨partsOfCounts η, pos_of_mem_partsOfCounts η,
      (sum_partsOfCounts η).trans (mem_filter.1 hη).2.2⟩)
    (fun p _ => Fin.cons (n - Multiset.card p.parts) fun d : Fin m => p.parts.count ((d : ℕ) + 1))
    ?_ ?_ ?_ ?_
  · intro η hη
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_range] at hη ⊢
    rw [card_partsOfCounts]
    have := hη.2.1
    rw [Fin.sum_univ_succ] at this
    omega
  · -- the parts of `p` are in `{1, …, m}`
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    have hmem : ∀ x ∈ p.parts, x ∈ range (m + 1) := fun x hx =>
      mem_range.2 (Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts hx))
    have h0 : p.parts.count 0 = 0 := Multiset.count_eq_zero.2 fun h => (p.parts_pos h).ne' rfl
    have hcard : ∑ d : Fin m, p.parts.count ((d : ℕ) + 1) = Multiset.card p.parts := by
      rw [sum_fin_succ_eq_sum_range m (fun x => p.parts.count x) h0,
        Multiset.sum_count_eq_card hmem]
    have hsum : ∑ d : Fin m, ((d : ℕ) + 1) * p.parts.count ((d : ℕ) + 1) = m := by
      rw [sum_fin_succ_eq_sum_range m (fun x => x * p.parts.count x) (zero_mul _)]
      refine Eq.trans ?_ p.parts_sum
      rw [Finset.sum_multiset_count_of_subset p.parts (range (m + 1))
          fun x hx => hmem x (Multiset.mem_toFinset.1 hx)]
      exact sum_congr rfl fun x _ => by rw [smul_eq_mul, mul_comm]
    simp only [mem_filter, Fintype.mem_piFinset, mem_range, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.val_zero, zero_mul, zero_add, Fin.val_succ]
    refine ⟨fun d => ?_, by omega, hsum⟩
    refine Fin.cases ?_ (fun d => ?_) d
    · rw [Fin.cons_zero]
      omega
    · rw [Fin.cons_succ]
      exact Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans hp)
  · intro η hη
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hη
    funext d
    refine Fin.cases ?_ (fun d => ?_) d
    · rw [Fin.cons_zero, card_partsOfCounts]
      have := hη.2.1
      rw [Fin.sum_univ_succ] at this
      omega
    · rw [Fin.cons_succ, count_partsOfCounts]
  · intro p hp
    have hmem : ∀ x ∈ p.parts, x ≤ m := fun x hx => Nat.Partition.le_of_mem_parts hx
    ext1
    show partsOfCounts _ = p.parts
    ext x
    rw [partsOfCounts, Multiset.count_sum']
    simp only [Multiset.count_replicate, Fin.cons_succ]
    by_cases hx : 1 ≤ x ∧ x ≤ m
    · rw [sum_eq_single (⟨x - 1, by omega⟩ : Fin m)]
      · rw [ite_eq_left (show x - 1 + 1 = x by omega), Nat.sub_add_cancel hx.1]
      · intro d _ hd
        rw [ite_eq_right]
        intro h
        exact hd (Fin.ext (show (d : ℕ) = x - 1 by omega))
      · simp
    · rw [sum_eq_zero fun d _ => ite_eq_right fun h => hx (by omega)]
      symm
      exact Multiset.count_eq_zero.2 fun h => hx ⟨p.parts_pos h, hmem x h⟩

/-- **Eq. (30)** (`peixoto2017:eq:q-exact`). The recurrence `q(m, n) = q(m, n - 1) + q(m - n, n)`
for `1 ≤ n ≤ m`: a partition of `m` into at most `n` parts has at most `n - 1` parts, or exactly
`n` parts, and subtracting one from each of `n` parts gives the partitions of `m - n` into at most
`n` parts. The hypothesis `n ≤ m` is needed in `ℕ`: for `n > m` the paper's recurrence holds with
`q(m - n, n) = 0` at a negative argument, while `m - n` truncates to `0` and `q(0, n) = 1` (for
instance `q(1, 2) = 1` and `q(1, 1) + q(0, 2) = 2`); that case is `q(m, n) = q(m, m)` of
`equation30_boundary`. -/
theorem equation30 (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    restrictedPartitionCount m n =
      restrictedPartitionCount m (n - 1) + restrictedPartitionCount (m - n) n := by
  simp only [restrictedPartitionCount_eq]
  exact Nat.partitionNumberAtMost_eq_add hn hnm

/-- **Eq. (30)** (`peixoto2017:eq:q-exact`), the boundary values: `q(0, n) = 1`, `q(m, 1) = 1` and
`q(m, 0) = 0` for `m > 0`, and `q(m, n) = q(m, m)` for `n ≥ m`. Correction of a misprint: the paper
prints `q(m, n) = 0` for `m ≤ 0` or `n ≤ 0`, which is wrong whenever `m = 0`, at `(0, 0)` too:
`q(0, n) = 1` for every `n`, the empty partition having no parts. -/
theorem equation30_boundary :
    (∀ n, restrictedPartitionCount 0 n = 1) ∧
      (∀ m, 1 ≤ m → restrictedPartitionCount m 1 = 1) ∧
      (∀ m, 1 ≤ m → restrictedPartitionCount m 0 = 0) ∧
      ∀ m n, m ≤ n → restrictedPartitionCount m n = restrictedPartitionCount m m := by
  simp only [restrictedPartitionCount_eq]
  refine ⟨Nat.partitionNumberAtMost_zero_left, fun m _ => Nat.partitionNumberAtMost_one_right m,
    fun m hm => Nat.partitionNumberAtMost_zero_right hm, fun m n h => ?_⟩
  rw [Nat.partitionNumberAtMost_of_le h, Nat.partitionNumberAtMost_self]

/-- The function that the printed rules of Eq. (30) define (Peixoto 2017, Sec. III C), on the
integers: `q(m, n) = 0` for `m ≤ 0` or `n ≤ 0`, `q(m, 1) = 1` for `m > 0`, and otherwise the
recurrence `q(m, n) = q(m, n - 1) + q(m - n, n)`. -/
def qPrinted (m n : ℤ) : ℕ :=
  if m ≤ 0 ∨ n ≤ 0 then 0
  else if n = 1 then 1
  else qPrinted m (n - 1) + qPrinted (m - n) n
termination_by (m + n).toNat
decreasing_by all_goals omega

/-- **Eq. (30)** (`peixoto2017:eq:q-exact`). The paper prints the boundary rule `q(m, n) = 0` for
`m ≤ 0`, which is false at `m = 0`: with it the recurrence gives
`q(2, 2) = q(2, 1) + q(0, 2) = 1`, while `2` has two partitions into at most two parts (`2` and
`1 + 1`). -/
theorem equation30_printed : qPrinted 2 2 = 1 ∧ restrictedPartitionCount 2 2 = 2 :=
  ⟨by simp [qPrinted], by
    rw [restrictedPartitionCount_eq, Nat.partitionNumberAtMost_self, Nat.partitionNumber_two]⟩

/-- **Eq. (37)** (`peixoto2017:eq37`). Euler's recurrence `p(m) = ∑_{k ≠ 0} (-1)^{k-1} p(m -
k(3k-1)/2)` for `m ≥ 1`, the sum running over all nonzero integers `k` (the generalized pentagonal
numbers). Correction of a misprint: the paper prints the sum over `k > 0`. It is the coefficient
of `X^m` in `(∑_n p(n) X^n) ∏_{i ≥ 1} (1 - X^i) = 1`, where the product is
`∑_k (-1)^k X^{k(3k-1)/2}` by the pentagonal number theorem. -/
theorem equation37 (m : ℕ) (hm : 1 ≤ m) :
    (Fintype.card (Nat.Partition m) : ℤ) =
      ∑ k ∈ (Icc (-(m : ℤ)) m).erase 0,
        if k * (3 * k - 1) / 2 ≤ m then
          (-1) ^ (k - 1).natAbs *
            (Fintype.card (Nat.Partition (m - (k * (3 * k - 1) / 2).toNat)) : ℤ)
        else 0 := by
  have h := Nat.partitionNumber_eq_sum_pentagonal hm
  rw [Nat.partitionNumber] at h
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  have hp : (pentagonal k ≤ m) ↔ k * (3 * k - 1) / 2 ≤ m := by
    rw [← natCast_pentagonal]
    exact_mod_cast Iff.rfl
  have hneg : ((k - 1).negOnePow : ℤ) = (-1) ^ (k - 1).natAbs := by
    rw [← Int.negOnePow_abs, ← Int.natCast_natAbs, Int.coe_negOnePow_natCast]
  by_cases hk : pentagonal k ≤ m
  · rw [ite_eq_left hk, ite_eq_left (hp.1 hk), hneg, Nat.partitionNumber, pentagonal_def]
  · rw [ite_eq_right hk, ite_eq_right (fun h => hk (hp.2 h)), mul_zero]

/-- The right-hand side of Euler's recurrence as Eq. (37) prints it (Peixoto 2017, Sec. III C),
`∑_{k > 0} (-1)^{k-1} p(m - k(3k-1)/2)`, with `p` zero at negative arguments; the terms with
`k > m` vanish, since then `k(3k-1)/2 > m`. -/
def eulerPrinted (m : ℕ) : ℤ :=
  ∑ k ∈ Icc (1 : ℤ) m,
    if k * (3 * k - 1) / 2 ≤ m then
      (-1) ^ (k - 1).natAbs * (Fintype.card (Nat.Partition (m - (k * (3 * k - 1) / 2).toNat)) : ℤ)
    else 0

/-- **Eq. (37)** (`peixoto2017:eq37`). The paper prints Euler's recurrence with the sum over
`k > 0` only, which is false: at `m = 2` this sum is `p(1) = 1`, while `p(2) = 2`. -/
theorem equation37_printed : eulerPrinted 2 = 1 ∧ Fintype.card (Nat.Partition 2) = 2 :=
  ⟨by decide, Nat.partitionNumber_two⟩

/-! ## The priors as distributions -/

/-- The group sums of the uniform prior: `((n_r e_r))` degree sequences of the group have the
sum `e_r` (Eq. (26)). -/
private theorem sum_groupFactor_uniform (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B) (r : Fin B)
    (h : blockSize b r = 0 → edgeTotal e r = 0) :
    ∑ κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => range (edgeTotal e r + 1)),
      groupFactor .uniform e b r κ = 1 := by
  unfold groupFactor
  dsimp only
  rw [← sum_filter, sum_const, equation26, nsmul_eq_mul, mul_inv_cancel₀]
  rw [Nat.cast_ne_zero, Nat.multichoose_eq]
  by_cases h0 : blockSize b r = 0
  · rw [h h0, Nat.choose_zero_right]
    exact one_ne_zero
  · exact (Nat.choose_pos (by omega)).ne'

/-- **Eq. (26)** (`peixoto2017:eq:k_uniform_prior`). The uniform prior of the degrees is a
probability distribution of the degree sequences, when every empty group has no half-edges. It is
a product over the groups, and in each group the `((n_r e_r))` degree sequences with sum `e_r`
(`equation26`) each have the probability `((n_r e_r))⁻¹`. -/
theorem equation26_hasSum (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (h : ∀ r, blockSize b r = 0 → edgeTotal e r = 0) :
    HasSum (fun k : Fin N → ℕ => degreePrior .uniform e b k) 1 := by
  simp only [degreePrior_eq_prod]
  exact hasSum_prod_groups b (fun r => edgeTotal e r) (groupFactor .uniform e b)
    (fun _ _ hκ => le_of_groupFactor_ne_zero hκ) fun r => sum_groupFactor_uniform e b r (h r)

/-- The number of nodes of the group, and the sum of their degrees, from the numbers of nodes of
each degree `d ≤ m`. -/
private theorem sum_card_degree {ι : Type*} [Fintype ι] (κ : ι → ℕ) (m : ℕ)
    (hκ : ∀ i, κ i < m + 1) :
    ∑ d ∈ range (m + 1), #{i | κ i = d} = Fintype.card ι ∧
      ∑ d ∈ range (m + 1), d * #{i | κ i = d} = ∑ i, κ i := by
  refine ⟨?_, ?_⟩
  · rw [← card_univ, card_eq_sum_card_fiberwise (f := κ) (t := range (m + 1))
      fun i _ => mem_range.2 (hκ i)]
  · rw [← sum_fiberwise_of_maps_to (g := κ) (t := range (m + 1)) fun i _ => mem_range.2 (hκ i)]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_congr rfl fun i hi => (mem_filter.1 hi).2, sum_const, smul_eq_mul, mul_comm]

/-- The group sums of the prior conditioned on the degree counts. Grouped by their degree counts
`η`, the degree sequences of the group with sum `m = e_r` number `n_r!/∏_d η_d!` for each `η`
(Eq. (28)), each with the weight `∏_d η_d!/n_r! ⋅ q(m, n_r)⁻¹`, and the degree counts number
`q(m, n_r)` (Eq. (29)). -/
private theorem sum_distributed (b : Fin N → Fin B) (r : Fin B) (m : ℕ)
    (hq : restrictedPartitionCount m (blockSize b r) ≠ 0) :
    ∑ κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => range (m + 1)) with ∑ i, κ i = m,
      (∏ d ∈ range (m + 1), ((#{i | κ i = d})! : ℝ)) / ((blockSize b r)! : ℝ) /
        (restrictedPartitionCount m (blockSize b r) : ℝ) = 1 := by
  set n := blockSize b r with hn
  have hnT : Fintype.card {i // b i = r} = n := by
    rw [Fintype.card_subtype]
    rfl
  set S := ({κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => range (m + 1)) |
    ∑ i, κ i = m} : Finset _) with hS
  set T := ({η ∈ Fintype.piFinset (fun _ : Fin (m + 1) => range (n + 1)) |
    ∑ d, η d = n ∧ ∑ d : Fin (m + 1), (d : ℕ) * η d = m} : Finset _) with hT
  -- the degree counts of a degree sequence
  let cnt : ({i // b i = r} → ℕ) → Fin (m + 1) → ℕ := fun κ d => #{i | κ i = d}
  have hmaps : ∀ κ ∈ S, cnt κ ∈ T := by
    intro κ hκ
    simp only [hS, hT, mem_filter, Fintype.mem_piFinset, mem_range] at hκ ⊢
    have h2 := sum_card_degree κ m hκ.1
    refine ⟨fun d => Nat.lt_succ_of_le ?_, ?_, ?_⟩
    · rw [← hnT]
      exact card_le_univ _
    · rw [Fin.sum_univ_eq_sum_range (fun d => #{i | κ i = d}), h2.1, hnT]
    · rw [Fin.sum_univ_eq_sum_range (fun d => d * #{i | κ i = d}), h2.2, hκ.2]
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hq' : (restrictedPartitionCount m n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hfib : ∀ η ∈ T, ∑ κ ∈ S with cnt κ = η,
        (∏ d ∈ range (m + 1), ((#{i | κ i = d})! : ℝ)) / (n ! : ℝ) /
          (restrictedPartitionCount m n : ℝ) = 1 / (restrictedPartitionCount m n : ℝ) := by
    intro η hη
    simp only [hT, mem_filter, Fintype.mem_piFinset, mem_range] at hη
    let η' : ℕ → ℕ := fun d => if h : d < m + 1 then η ⟨d, h⟩ else 0
    have hη' : ∀ d : Fin (m + 1), η' d = η d := fun d => dite_eq_left d.2
    have hη'sum : ∑ d ∈ range (m + 1), η' d = n := by
      rw [← Fin.sum_univ_eq_sum_range η']
      simp only [hη']
      exact hη.2.1
    have hfilter : ({κ ∈ S | cnt κ = η} : Finset _) =
        {κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => range (m + 1)) |
          ∀ d ∈ range (m + 1), #{i | κ i = d} = η' d} := by
      ext κ
      simp only [hS, mem_filter, Fintype.mem_piFinset, mem_range]
      constructor
      · rintro ⟨⟨hbox, -⟩, hc⟩
        refine ⟨hbox, fun d hd => ?_⟩
        have := congr_fun hc ⟨d, hd⟩
        simp only [cnt] at this
        rw [this]
        exact (hη' ⟨d, hd⟩).symm
      · rintro ⟨hbox, hd⟩
        refine ⟨⟨hbox, ?_⟩, funext fun d => ?_⟩
        · rw [← (sum_card_degree κ m hbox).2,
            sum_congr rfl fun d hd' => by rw [hd d (mem_range.1 hd')],
            ← Fin.sum_univ_eq_sum_range (fun d => d * η' d)]
          simp only [hη']
          exact hη.2.2
        · simp only [cnt]
          rw [hd d d.2, hη']
    have hval : ∀ κ ∈ ({κ ∈ S | cnt κ = η} : Finset _),
        (∏ d ∈ range (m + 1), ((#{i | κ i = d})! : ℝ)) / (n ! : ℝ) /
            (restrictedPartitionCount m n : ℝ) =
          (∏ d ∈ range (m + 1), ((η' d)! : ℝ)) / (n ! : ℝ) /
            (restrictedPartitionCount m n : ℝ) := by
      intro κ hκ
      rw [hfilter] at hκ
      simp only [mem_filter] at hκ
      rw [prod_congr rfl fun d hd => by rw [hκ.2 d hd]]
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, hfilter, equation28 b r m η' hη'sum, ← hn]
    have hP : (∏ d ∈ range (m + 1), ((η' d)! : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => by positivity
    have hN : (n ! : ℝ) ≠ 0 := by positivity
    field_simp
  rw [sum_congr rfl hfib, sum_const, nsmul_eq_mul, hT, equation29 m n]
  field_simp

/-- `q(m, n) ≠ 0` when `n ≥ 1` or `m = 0`: `q(m, n) ≥ q(m, 1) = 1` for `n ≥ 1`, and
`q(0, 0) = 1`. -/
private theorem restrictedPartitionCount_ne_zero {m n : ℕ} (h : n = 0 → m = 0) :
    restrictedPartitionCount m n ≠ 0 := by
  rw [restrictedPartitionCount_eq]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [h hn, Nat.partitionNumberAtMost_zero_left]
    exact one_ne_zero
  · refine (lt_of_lt_of_le ?_ (Nat.partitionNumberAtMost_mono_right m hn)).ne'
    rw [Nat.partitionNumberAtMost_one_right]
    exact one_pos

/-- The group sums of the prior conditioned on the degree counts. -/
private theorem sum_groupFactor_distributed (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (r : Fin B) (h : blockSize b r = 0 → edgeTotal e r = 0) :
    ∑ κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => range (edgeTotal e r + 1)),
      groupFactor .distributed e b r κ = 1 := by
  unfold groupFactor
  dsimp only
  rw [← sum_filter]
  exact sum_distributed b r _ (restrictedPartitionCount_ne_zero h)

/-- **Eqs. (24), (26), (27)-(29)** (`peixoto2017:eq:k_dist_prior`). Each prior of the degrees is
a probability distribution of the degree sequences, when every empty group has no half-edges. Each
prior is a product over the groups of factors that depend on the degrees of the group, and in each
group the factors sum to `1`: by the multinomial theorem for the non-degree-corrected prior
(Eq. (24), `equation24_hasSum`), by the count of Eq. (26) for the uniform prior
(`equation26_hasSum`), and for the prior conditioned on the degree counts by grouping the degree
sequences by their degree counts `η`, `n_r!/∏_d η_d!` of them for each `η` (Eq. (28)), the degree
counts numbering `q(e_r, n_r)` (Eq. (29)). -/
theorem degreePrior_hasSum (kind : DegreePriorKind) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (h : ∀ r, blockSize b r = 0 → edgeTotal e r = 0) :
    HasSum (fun k : Fin N → ℕ => degreePrior kind e b k) 1 := by
  cases kind
  · exact equation24_hasSum e b h
  · exact equation26_hasSum e b h
  · simp only [degreePrior_eq_prod]
    exact hasSum_prod_groups b (fun r => edgeTotal e r) (groupFactor .distributed e b)
      (fun _ _ hκ => le_of_groupFactor_ne_zero hκ)
      fun r => sum_groupFactor_distributed e b r (h r)

end Peixoto2017
