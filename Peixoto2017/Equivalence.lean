module

public import Peixoto2017.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Filter.AtTopBot.Basic
import Peixoto2017.Model
import Peixoto2017.Bridges
import NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Cast

/-! # Peixoto 2017, Sec. IV: ensemble equivalence (exact parts)

The canonical (Poisson) DC-SBM of Eq. (46) and its rewriting in terms of the edge counts `e_rs`
and the degrees `k_i`; Stirling's approximation, applied to the factorials of `e_rs`, `e_r` and
`k_i` in the microcanonical likelihood, turns its logarithm into that of the canonical one;
the invariance of the canonical parameters under rescaling; the priors of options 1 and 2 of
Sec. IV and the marginal likelihoods they give (Eqs. (51), (55), (56)); the geometric prior of the
edge counts of Eqs. (57)-(58), and that conditioned on the number of edges it is the uniform prior
of Eq. (40); the ratio `Λ` of the marginal likelihoods of the options (Eq. (59)) and the exact
identity for `ln Λ` that the approximation of Eq. (60) comes from; that approximation as a
definition, evaluated exactly on the planted partition (Eqs. (61)-(62)), with the threshold of the
assortativity above which it is positive and its bound `B²` for `c ≤ 1`, and on the fully
random edge counts.

Conventions are those of `Peixoto2017.Defs`: `A` is the adjacency matrix of an undirected
multigraph (`A i i` twice the number of self-loops), `e = ê(A, b)` the edge counts between groups
(`e_rr` twice the edges inside `r`), `k = k̂(A)` the degrees, and `Real.log 0 = 0`, so that
`0 ln 0 = 0`. -/

@[expose] public section

namespace Peixoto2017

open Finset Filter
open scoped Nat

variable {N B : ℕ}

/-! ## Eqs. (46)-(47): the canonical DC-SBM -/

/-- The sum of the parameters `θ_i` of the nodes of group `r`,
`θ̂_r = ∑_i θ_i δ_{b_i, r}` (Peixoto 2017, Eq. (47)). -/
noncomputable def thetaHat (b : Fin N → Fin B) (θ : Fin N → ℝ) (r : Fin B) : ℝ :=
  ∑ i with b i = r, θ i

/-- The edge counts between groups of a multigraph are symmetric with an even diagonal. -/
private theorem isAdj_blockEdges {A : Fin N → Fin N → ℕ} (hA : IsAdj A) (b : Fin N → Fin B) :
    IsAdj (blockEdges A b) := by
  refine ⟨fun r s => ?_, fun r => ?_⟩
  · rw [blockEdges_eq_ofAdj hA, blockEdges_eq_ofAdj hA]
    exact NetworkScience.Multigraph.blockEdges_comm _ _ _ _
  · rw [blockEdges_eq_ofAdj hA]
    exact NetworkScience.Multigraph.even_blockEdges_self _ _ _

/-- Regrouping a double sum over the nodes by the groups of the two nodes. -/
private theorem sum_regroup {R : Type*} [CommSemiring R] (b : Fin N → Fin B)
    (f : Fin B → Fin B → R) (g : Fin N → Fin N → R) :
    ∑ r, ∑ s, f r s * ∑ i with b i = r, ∑ j with b j = s, g i j =
      ∑ i, ∑ j, f (b i) (b j) * g i j := by
  simp only [Finset.mul_sum]
  rw [← Finset.sum_fiberwise univ b (fun i => ∑ j, f (b i) (b j) * g i j)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : b i = r := (Finset.mem_filter.mp hi).2
  rw [← Finset.sum_fiberwise univ b (fun j => f (b i) (b j) * g i j)]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j hj => ?_
  rw [hi, (Finset.mem_filter.mp hj).2]

/-- `∑_{rs} f_rs e_rs = ∑_{ij} f_{b_i b_j} A_ij`. -/
private theorem sum_mul_blockEdges {R : Type*} [CommSemiring R] (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (f : Fin B → Fin B → R) :
    ∑ r, ∑ s, f r s * (blockEdges A b r s : R) = ∑ i, ∑ j, f (b i) (b j) * (A i j : R) := by
  rw [← sum_regroup b f (fun i j => (A i j : R))]
  simp only [blockEdges, Nat.cast_sum]

/-- For a multigraph and symmetric weights `v`, twice the weighted sum over the pairs `i < j` and
the self-loops `A_ii/2` is the weighted sum over all pairs. -/
private theorem two_mul_sum_pairs {n : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    (v : Fin n → Fin n → ℕ) (hv : ∀ i j, v i j = v j i) :
    2 * (∑ i, ∑ j ∈ Ioi i, v i j * A i j + ∑ i, v i i * (A i i / 2)) =
      ∑ i, ∑ j, v i j * A i j := by
  rw [Fin.sum_pairs_split (fun i j => v i j * A i j)]
  simp only [filter_lt_eq_Ioi]
  have h1 : ∑ i, ∑ j ∈ Ioi i, v j i * A j i = ∑ i, ∑ j ∈ Ioi i, v i j * A i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hv, hA.1]
  have h2 : ∑ i, v i i * A i i = 2 * ∑ i, v i i * (A i i / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Nat.two_mul_div_two_of_even (hA.2 i)]
    ring
  rw [h1, h2]
  ring

/-- The weight `1` of the pair of groups `q` for the pair `{r, s}`, `0` for the others. -/
private def pairWeight (q : {p : Fin B × Fin B // p.1 ≤ p.2}) (r s : Fin B) : ℕ :=
  if q.1 = (min r s, max r s) then 1 else 0

/-- The weight of a pair of groups is symmetric in the two groups. -/
private theorem pairWeight_comm (q : {p : Fin B × Fin B // p.1 ≤ p.2}) (r s : Fin B) :
    pairWeight q r s = pairWeight q s r := by
  simp only [pairWeight, min_comm, max_comm]

/-- For a symmetric `F`, `F r s ^ n` is the product over the pairs of groups `q` of
`F q ^ (n [q = {r, s}])`. -/
private theorem pow_eq_prod_pairWeight {M : Type*} [CommMonoid M] (F : Fin B → Fin B → M)
    (hF : ∀ r s, F r s = F s r) (r s : Fin B) (n : ℕ) :
    F r s ^ n = ∏ q : {p : Fin B × Fin B // p.1 ≤ p.2}, F q.1.1 q.1.2 ^ (pairWeight q r s * n) := by
  rw [Finset.prod_eq_single (⟨(min r s, max r s), min_le_max⟩ : {p : Fin B × Fin B // p.1 ≤ p.2})]
  · simp only [pairWeight, ite_true, one_mul]
    rcases le_total r s with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, hF r s]
  · intro q _ hq
    have : q.1 ≠ (min r s, max r s) := fun h => hq (Subtype.ext h)
    simp [pairWeight, this]
  · simp

/-- A product of powers `F_{b_i b_j}^{A_ij}` over the pairs `i < j` and `F_{b_i b_i}^{A_ii/2}`,
grouped by the pair of groups. -/
private theorem prod_pow_pairs_eq {M : Type*} [CommMonoid M] (F : Fin B → Fin B → M)
    (hF : ∀ r s, F r s = F s r) {n : ℕ} (A : Fin n → Fin n → ℕ) (b : Fin n → Fin B) :
    (∏ i, ∏ j ∈ Ioi i, F (b i) (b j) ^ A i j) * ∏ i, F (b i) (b i) ^ (A i i / 2) =
      ∏ q : {p : Fin B × Fin B // p.1 ≤ p.2}, F q.1.1 q.1.2 ^
        (∑ i, ∑ j ∈ Ioi i, pairWeight q (b i) (b j) * A i j +
          ∑ i, pairWeight q (b i) (b i) * (A i i / 2)) := by
  have e1 : ∏ i, ∏ j ∈ Ioi i, F (b i) (b j) ^ A i j =
      ∏ q : {p : Fin B × Fin B // p.1 ≤ p.2},
        F q.1.1 q.1.2 ^ (∑ i, ∑ j ∈ Ioi i, pairWeight q (b i) (b j) * A i j) := by
    calc _ = ∏ i, ∏ j ∈ Ioi i, ∏ q : {p : Fin B × Fin B // p.1 ≤ p.2},
          F q.1.1 q.1.2 ^ (pairWeight q (b i) (b j) * A i j) :=
          prod_congr rfl fun i _ => prod_congr rfl fun j _ => pow_eq_prod_pairWeight F hF _ _ _
      _ = ∏ q : {p : Fin B × Fin B // p.1 ≤ p.2}, ∏ i, ∏ j ∈ Ioi i,
          F q.1.1 q.1.2 ^ (pairWeight q (b i) (b j) * A i j) := by
          rw [prod_congr rfl fun i _ => Finset.prod_comm]; exact Finset.prod_comm
      _ = _ := prod_congr rfl fun q _ => by
          rw [← prod_pow_eq_pow_sum]
          exact prod_congr rfl fun i _ => prod_pow_eq_pow_sum _ _ _
  have e2 : ∏ i, F (b i) (b i) ^ (A i i / 2) =
      ∏ q : {p : Fin B × Fin B // p.1 ≤ p.2},
        F q.1.1 q.1.2 ^ (∑ i, pairWeight q (b i) (b i) * (A i i / 2)) := by
    calc _ = ∏ i, ∏ q : {p : Fin B × Fin B // p.1 ≤ p.2},
          F q.1.1 q.1.2 ^ (pairWeight q (b i) (b i) * (A i i / 2)) :=
          prod_congr rfl fun i _ => pow_eq_prod_pairWeight F hF _ _ _
      _ = _ := by rw [Finset.prod_comm]; exact prod_congr rfl fun q _ => prod_pow_eq_pow_sum _ _ _
  rw [e1, e2, ← prod_mul_distrib]
  exact prod_congr rfl fun q _ => (pow_add _ _ _).symm

/-- For a multigraph and a symmetric `F`, the powers `F_{b_i b_j}^{A_ij}` over the pairs of nodes
regroup into the powers `F_rs^{e_rs}`, `F_rr^{e_rr/2}` over the pairs of groups. -/
private theorem prod_pow_blockEdges {M : Type*} [CommMonoid M] {A : Fin N → Fin N → ℕ}
    (hA : IsAdj A) (b : Fin N → Fin B) (F : Fin B → Fin B → M) (hF : ∀ r s, F r s = F s r) :
    (∏ i, ∏ j ∈ Ioi i, F (b i) (b j) ^ A i j) * ∏ i, F (b i) (b i) ^ (A i i / 2) =
      (∏ r, ∏ s ∈ Ioi r, F r s ^ blockEdges A b r s) * ∏ r, F r r ^ (blockEdges A b r r / 2) := by
  have h2 := prod_pow_pairs_eq F hF (blockEdges A b) id
  simp only [id] at h2
  rw [prod_pow_pairs_eq F hF A b, h2]
  refine prod_congr rfl fun q _ => congrArg _ ?_
  apply Nat.eq_of_mul_eq_mul_left two_pos
  rw [two_mul_sum_pairs hA (fun i j => pairWeight q (b i) (b j)) (fun i j => pairWeight_comm _ _ _),
    two_mul_sum_pairs (isAdj_blockEdges hA b) (fun r s => pairWeight q r s)
      (fun r s => pairWeight_comm _ _ _)]
  have := sum_mul_blockEdges (R := ℕ) A b (pairWeight q)
  simpa using this.symm

/-- `∏_{i<j} θ_i^{A_ij} θ_j^{A_ij} ∏_i θ_i^{A_ii} = ∏_i θ_i^{k_i}`. -/
private theorem prod_pow_degree {A : Fin N → Fin N → ℕ} (hA : IsAdj A) (θ : Fin N → ℝ) :
    (∏ i, ∏ j ∈ Ioi i, θ i ^ A i j) * (∏ i, ∏ j ∈ Ioi i, θ j ^ A i j) * ∏ i, θ i ^ A i i =
      ∏ i, θ i ^ degree A i := by
  have h := Fin.prod_pairs_split (fun i j => θ i ^ A i j)
  simp only [filter_lt_eq_Ioi] at h
  simp only [degree, ← prod_pow_eq_pow_sum, h]
  congr 2
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by rw [hA.1]

/-- The exponential factors of Eq. (46): `∑_{i<j} θ_i θ_j λ_{b_i b_j} + ∑_i θ_i² λ_{b_i b_i}/2 =
∑_{r<s} λ_rs θ̂_r θ̂_s + ∑_r λ_rr θ̂_r²/2`. -/
private theorem prod_exp_pairs (b : Fin N → Fin B) (θ : Fin N → ℝ) (lam : Fin B → Fin B → ℝ)
    (hlam : ∀ r s, lam r s = lam s r) :
    (∏ i, ∏ j ∈ Ioi i, Real.exp (-(θ i * θ j * lam (b i) (b j)))) *
        ∏ i, Real.exp (-(θ i ^ 2 * lam (b i) (b i) / 2)) =
      (∏ r, ∏ s ∈ Ioi r, Real.exp (-(lam r s * thetaHat b θ r * thetaHat b θ s))) *
        ∏ r, Real.exp (-(lam r r * thetaHat b θ r ^ 2 / 2)) := by
  simp only [← Real.exp_sum, ← Real.exp_add, Finset.sum_neg_distrib, ← neg_add]
  congr 2
  have h1 : ∑ i, ∑ j ∈ Ioi i, θ i * θ j * lam (b i) (b j) + ∑ i, θ i ^ 2 * lam (b i) (b i) / 2 =
      1 / 2 * ∑ i, ∑ j, θ i * θ j * lam (b i) (b j) := by
    rw [← Fin.sum_lt_add_half_diag (F := fun i j => θ i * θ j * lam (b i) (b j))
      (fun i j => by rw [hlam]; ring)]
    simp only [filter_lt_eq_Ioi]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ r, ∑ s ∈ Ioi r, lam r s * thetaHat b θ r * thetaHat b θ s +
      ∑ r, lam r r * thetaHat b θ r ^ 2 / 2 =
      1 / 2 * ∑ r, ∑ s, lam r s * thetaHat b θ r * thetaHat b θ s := by
    rw [← Fin.sum_lt_add_half_diag (F := fun r s => lam r s * thetaHat b θ r * thetaHat b θ s)
      (fun r s => by rw [hlam]; ring)]
    simp only [filter_lt_eq_Ioi]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have h3 : ∑ r, ∑ s, lam r s * thetaHat b θ r * thetaHat b θ s =
      ∑ i, ∑ j, θ i * θ j * lam (b i) (b j) := by
    have := sum_regroup b lam (fun i j => θ i * θ j)
    simp only [← Finset.sum_mul_sum] at this
    simp only [thetaHat, mul_assoc, this]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3]

/-- **Eq. (46)** (`peixoto2017:eq:canonical_dcsbm`). The canonical DC-SBM (first line of
Eq. (46), `canonicalLikelihood`) equals its second line,
`∏_{r<s} λ_rs^{e_rs} e^{-λ_rs θ̂_r θ̂_s} ∏_r λ_rr^{e_rr/2} e^{-λ_rr θ̂_r²/2} ⋅
∏_i θ_i^{k_i} / (∏_{i<j} A_ij! ∏_i A_ii!!)`, with `e = ê(A, b)` and `k = k̂(A)`. The matrix `λ`
is symmetric, as in the paper (`λ_{b_i b_j}` for `i < j` is `λ_rs` or `λ_sr`). Correction of a
misprint: the paper prints the exponent `A_ij/2` in the self-loop factor of the first line;
`canonicalLikelihood` has `A_ii/2`. -/
theorem equation46 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (θ : Fin N → ℝ) (lam : Fin B → Fin B → ℝ) (hlam : ∀ r s, lam r s = lam s r) :
    canonicalLikelihood A b θ lam =
      (∏ r, ∏ s ∈ Ioi r, lam r s ^ blockEdges A b r s *
          Real.exp (-(lam r s * thetaHat b θ r * thetaHat b θ s))) *
        (∏ r, lam r r ^ (blockEdges A b r r / 2) *
          Real.exp (-(lam r r * thetaHat b θ r ^ 2 / 2))) *
        ((∏ i, θ i ^ degree A i) /
          ((∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ))) := by
  have hoff : ∀ i j, (θ i * θ j * lam (b i) (b j)) ^ A i j *
      Real.exp (-(θ i * θ j * lam (b i) (b j))) / ((A i j)! : ℝ) =
      θ i ^ A i j * θ j ^ A i j * lam (b i) (b j) ^ A i j *
        Real.exp (-(θ i * θ j * lam (b i) (b j))) / ((A i j)! : ℝ) := by
    intro i j; rw [mul_pow, mul_pow]
  have hdiag : ∀ i, (θ i ^ 2 * lam (b i) (b i) / 2) ^ (A i i / 2) *
      Real.exp (-(θ i ^ 2 * lam (b i) (b i) / 2)) / ((A i i / 2)! : ℝ) =
      θ i ^ A i i * lam (b i) (b i) ^ (A i i / 2) *
        Real.exp (-(θ i ^ 2 * lam (b i) (b i) / 2)) / ((A i i)‼ : ℝ) := by
    intro i
    obtain ⟨m, hm⟩ := (hA.2 i).two_dvd
    rw [hm, Nat.mul_div_cancel_left m two_pos, Nat.doubleFactorial_two_mul, pow_mul]
    push_cast
    rw [div_pow, mul_pow]
    field_simp
  have hT := prod_pow_degree hA θ
  have hL := prod_pow_blockEdges hA b lam hlam
  have hX := prod_exp_pairs b θ lam hlam
  calc canonicalLikelihood A b θ lam
      = ((∏ i, ∏ j ∈ Ioi i, θ i ^ A i j) * (∏ i, ∏ j ∈ Ioi i, θ j ^ A i j) *
          ∏ i, θ i ^ A i i) *
        ((∏ i, ∏ j ∈ Ioi i, lam (b i) (b j) ^ A i j) * ∏ i, lam (b i) (b i) ^ (A i i / 2)) *
        ((∏ i, ∏ j ∈ Ioi i, Real.exp (-(θ i * θ j * lam (b i) (b j)))) *
          ∏ i, Real.exp (-(θ i ^ 2 * lam (b i) (b i) / 2))) /
        ((∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ)) := by
        unfold canonicalLikelihood
        simp only [hoff, hdiag, prod_mul_distrib, prod_div_distrib]
        ring
    _ = _ := by
        rw [hT, hL, hX]
        simp only [prod_mul_distrib]
        ring

/-! ## Sec. IV: Stirling's approximation -/

/-- `ln Ξ(A) - ln Ω(ê(A, b))`, the logarithm of the microcanonical likelihood of Eq. (3) at
`k = k̂(A)`, `e = ê(A, b)`, written with a function `f` in place of `m ↦ ln m!` in the factorials
of the degrees `k_i`, of the `e_r`, of the `e_rs` (`r < s`) and of `e_rr/2` (through
`e_rr!! = 2^{e_rr/2} (e_rr/2)!`); the factorials of the entries of `A` are kept. With
`f m = ln m!` it is the logarithm of Eq. (3) (`logLikelihoodWith_logFactorial`); with Stirling's
`f m = m ln m - m` it is the "Stirling-replaced" logarithm of Sec. IV. -/
noncomputable def logLikelihoodWith (f : ℕ → ℝ) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    ℝ :=
  let e := blockEdges A b
  (∑ i, f (degree A i)) - ∑ r, f (edgeTotal e r) + ∑ r, ∑ s ∈ Ioi r, f (e r s) +
    ∑ r, (((e r r / 2 : ℕ) : ℝ) * Real.log 2 + f (e r r / 2)) -
    ((∑ i, ∑ j ∈ Ioi i, Real.log ((A i j)! : ℝ)) + ∑ i, Real.log ((A i i)‼ : ℝ))

/-- Stirling's approximation `ln m! ≈ m ln m - m` (Peixoto 2017, Sec. IV), with `0 ln 0 = 0`. -/
noncomputable def stirlingLog (m : ℕ) : ℝ :=
  m * Real.log m - m

/-- The degrees of a multigraph add up, over a group, to the number of half-edges of the group:
`∑_{i ∈ r} k_i = e_r`. -/
private theorem sum_degree_eq_edgeTotal (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) :
    ∑ i with b i = r, degree A i = edgeTotal (blockEdges A b) r := by
  simp only [edgeTotal, blockEdges, degree]
  exact (sum_comm.trans (sum_congr rfl fun i _ => sum_fiberwise univ b (A i))).symm

/-- `ln n‼ = (n/2) ln 2 + ln (n/2)!` for even `n`. -/
private theorem log_doubleFactorial_of_even {n : ℕ} (hn : Even n) :
    Real.log ((n‼ : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) * Real.log 2 + Real.log ((n / 2)! : ℝ) := by
  obtain ⟨m, rfl⟩ := hn.two_dvd
  rw [Nat.mul_div_cancel_left m two_pos, Nat.doubleFactorial_two_mul]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

/-- `n‼ > 0` in `ℝ`. -/
private theorem doubleFactorial_cast_pos (n : ℕ) : (0 : ℝ) < ((n‼ : ℕ) : ℝ) := by
  exact_mod_cast Nat.doubleFactorial_pos n

/-- `ln (∏_{i<j} A_ij! ∏_i A_ii!!) = ∑_{i<j} ln A_ij! + ∑_i ln A_ii!!`. -/
private theorem log_denominator (A : Fin N → Fin N → ℕ) :
    Real.log ((∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ)) =
      (∑ i, ∑ j ∈ Ioi i, Real.log ((A i j)! : ℝ)) + ∑ i, Real.log ((A i i)‼ : ℝ) := by
  rw [Real.log_mul (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => by positivity)
      (prod_ne_zero_iff.mpr fun i _ => (doubleFactorial_cast_pos _).ne'),
    Real.log_prod fun i _ => prod_ne_zero_iff.mpr fun j _ => by positivity,
    Real.log_prod fun i _ => (doubleFactorial_cast_pos _).ne']
  congr 1
  exact sum_congr rfl fun i _ => Real.log_prod fun j _ => by positivity

/-- **Eq. (3)** (`peixoto2017:eq:model_dc`). With `f m = ln m!`, `logLikelihoodWith` is the
logarithm of the microcanonical likelihood of Eq. (3) at `k = k̂(A)`, `e = ê(A, b)`. -/
theorem logLikelihoodWith_logFactorial (A : Fin N → Fin N → ℕ) (hA : IsAdj A)
    (b : Fin N → Fin B) :
    logLikelihoodWith (fun m => Real.log (m ! : ℝ)) A b =
      Real.log (likelihood (degree A) (blockEdges A b) b A) := by
  have heA := isAdj_blockEdges hA b
  have hD : ∀ {n : ℕ} (A' : Fin n → Fin n → ℕ),
      (∏ i, ∏ j ∈ Ioi i, ((A' i j)! : ℝ)) * ∏ i, ((A' i i)‼ : ℝ) ≠ 0 := fun A' =>
    mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => by positivity)
      (prod_ne_zero_iff.mpr fun i _ => (doubleFactorial_cast_pos _).ne')
  have hF : ∀ {n : ℕ} (f : Fin n → ℕ), ∏ i, ((f i)! : ℝ) ≠ 0 := fun f =>
    prod_ne_zero_iff.mpr fun i _ => by positivity
  rw [equation3, ite_eq_left ⟨hA, rfl, rfl⟩, xi, omega,
    Real.log_div (div_ne_zero (hF _) (hD A)) (div_ne_zero (hF _) (hD (blockEdges A b))),
    Real.log_div (hF _) (hD A), Real.log_div (hF _) (hD (blockEdges A b)),
    log_denominator, log_denominator, Real.log_prod fun i _ => by positivity,
    Real.log_prod fun i _ => by positivity]
  simp only [log_doubleFactorial_of_even (heA.2 _), sum_add_distrib]
  unfold logLikelihoodWith
  simp only [sum_add_distrib]
  ring

/-- `n^n > 0` in `ℝ` for every natural `n` (`0^0 = 1`). -/
private theorem natCast_pow_self_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · positivity

/-- **Sec. IV** (`peixoto2017:sec4:stirling`). Replacing `ln m!` by `m ln m - m` in the factorials
of `e_rs`, `e_rr`, `e_r` and `k_i` (not in those of the entries of `A`), the logarithm of the
microcanonical likelihood of Eq. (3) equals, exactly, the logarithm of the canonical likelihood of
Eq. (46) at `θ_i = k_i/e_{b_i}` and `λ_rs = e_rs`. The paper says that the first "approaches" the
second; the difference of the true logarithms is the sum of the remainders of Stirling's
formula. -/
theorem sec4_stirling (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B) :
    logLikelihoodWith stirlingLog A b =
      Real.log (canonicalLikelihood A b
        (fun i => (degree A i : ℝ) / (edgeTotal (blockEdges A b) (b i) : ℝ))
        (fun r s => (blockEdges A b r s : ℝ))) := by
  have heA := isAdj_blockEdges hA b
  set e := blockEdges A b with he
  set θ : Fin N → ℝ := fun i => (degree A i : ℝ) / (edgeTotal e (b i) : ℝ) with hθ
  have hfit := sum_degree_eq_edgeTotal A b
  have hle : ∀ r s, e r s ≤ edgeTotal e r := fun r s =>
    single_le_sum (f := e r) (fun _ _ => Nat.zero_le _) (mem_univ s)
  have hkle : ∀ i, degree A i ≤ edgeTotal e (b i) := fun i => by
    rw [← hfit]
    exact single_le_sum (f := degree A) (fun _ _ => Nat.zero_le _) (by simp)
  have hhat : ∀ r, edgeTotal e r ≠ 0 → thetaHat b θ r = 1 := by
    intro r hr
    have : thetaHat b θ r = (∑ i with b i = r, degree A i : ℕ) / (edgeTotal e r : ℝ) := by
      rw [thetaHat, Nat.cast_sum, sum_div]
      exact sum_congr rfl fun i hi => by simp only [hθ, (mem_filter.mp hi).2]
    rw [this, hfit, div_self (by exact_mod_cast hr)]
  have hc : ∀ r s, (e r s : ℝ) * thetaHat b θ r * thetaHat b θ s = e r s := by
    intro r s
    by_cases h : e r s = 0
    · simp [h]
    · rw [hhat r (by have := hle r s; omega),
        hhat s (by have := hle s r; rw [heA.1] at this; omega)]
      ring
  have hd : ∀ r, (e r r : ℝ) * thetaHat b θ r ^ 2 / 2 = ((e r r / 2 : ℕ) : ℝ) := by
    intro r
    rw [Nat.cast_div (even_iff_two_dvd.mp (heA.2 r)) two_ne_zero]
    by_cases h : e r r = 0
    · simp [h]
    · rw [hhat r (by have := hle r r; omega)]
      push_cast; ring
  rw [equation46 A hA b θ (fun r s => (e r s : ℝ)) (fun r s => by rw [heA.1])]
  simp only [hc, hd]
  have hP1 : Real.log (∏ r, ∏ s ∈ Ioi r, (e r s : ℝ) ^ e r s * Real.exp (-(e r s : ℝ))) =
      ∑ r, ∑ s ∈ Ioi r, stirlingLog (e r s) := by
    rw [Real.log_prod fun r _ => (prod_pos fun s _ =>
      mul_pos (natCast_pow_self_pos _) (Real.exp_pos _)).ne']
    refine sum_congr rfl fun r _ => ?_
    rw [Real.log_prod fun s _ => (mul_pos (natCast_pow_self_pos _) (Real.exp_pos _)).ne']
    refine sum_congr rfl fun s _ => ?_
    rw [Real.log_mul (natCast_pow_self_pos _).ne' (Real.exp_pos _).ne', Real.log_pow,
      Real.log_exp, stirlingLog]
    ring
  have hpos2 : ∀ r, (0 : ℝ) < (e r r : ℝ) ^ (e r r / 2) := by
    intro r
    by_cases h : e r r = 0
    · simp [h]
    · exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero h) _
  have hP2 : Real.log (∏ r, (e r r : ℝ) ^ (e r r / 2) * Real.exp (-((e r r / 2 : ℕ) : ℝ))) =
      ∑ r, (((e r r / 2 : ℕ) : ℝ) * Real.log 2 + stirlingLog (e r r / 2)) := by
    rw [Real.log_prod fun r _ => (mul_pos (hpos2 r) (Real.exp_pos _)).ne']
    refine sum_congr rfl fun r _ => ?_
    rw [Real.log_mul (hpos2 r).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp, stirlingLog]
    obtain ⟨m, hm⟩ := (heA.2 r).two_dvd
    rw [hm, Nat.mul_div_cancel_left m two_pos]
    rcases m.eq_zero_or_pos with rfl | hm0
    · simp
    · push_cast
      rw [Real.log_mul two_ne_zero (by positivity)]
      ring
  have hposθ : ∀ i, (0 : ℝ) < θ i ^ degree A i := by
    intro i
    by_cases h : degree A i = 0
    · simp [h]
    · have := hkle i
      exact pow_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero h)
        (by exact_mod_cast (by omega : 0 < edgeTotal e (b i)))) _
  have hT : Real.log (∏ i, θ i ^ degree A i) =
      ∑ i, stirlingLog (degree A i) - ∑ r, stirlingLog (edgeTotal e r) := by
    rw [Real.log_prod fun i _ => (hposθ i).ne']
    have h1 : ∀ i, Real.log (θ i ^ degree A i) =
        degree A i * Real.log (degree A i) - degree A i * Real.log (edgeTotal e (b i)) := by
      intro i
      rw [Real.log_pow]
      by_cases h : degree A i = 0
      · simp [h]
      · have := hkle i
        rw [hθ, Real.log_div (by exact_mod_cast h)
          (by exact_mod_cast (by omega : edgeTotal e (b i) ≠ 0))]
        ring
    have h2 : ∑ i, (degree A i : ℝ) * Real.log (edgeTotal e (b i)) =
        ∑ r, (edgeTotal e r : ℝ) * Real.log (edgeTotal e r) := by
      rw [← sum_fiberwise univ b (fun i => (degree A i : ℝ) * Real.log (edgeTotal e (b i)))]
      refine sum_congr rfl fun r _ => ?_
      have : (edgeTotal e r : ℝ) = ∑ i with b i = r, (degree A i : ℝ) := by
        rw [← hfit, Nat.cast_sum]
      calc ∑ i with b i = r, (degree A i : ℝ) * Real.log (edgeTotal e (b i))
          = ∑ i with b i = r, (degree A i : ℝ) * Real.log (edgeTotal e r) :=
            sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
        _ = (edgeTotal e r : ℝ) * Real.log (edgeTotal e r) := by rw [← sum_mul, ← this]
    have h3 : ∑ i, (degree A i : ℝ) = ∑ r, (edgeTotal e r : ℝ) := by
      rw [← sum_fiberwise univ b (fun i => (degree A i : ℝ))]
      exact sum_congr rfl fun r _ => by rw [← hfit, Nat.cast_sum]
    simp only [h1, sum_sub_distrib, stirlingLog, h2, h3]
    ring
  rw [Real.log_mul (mul_pos (prod_pos fun r _ => prod_pos fun s _ =>
      mul_pos (natCast_pow_self_pos _) (Real.exp_pos _))
      (prod_pos fun r _ => mul_pos (hpos2 r) (Real.exp_pos _))).ne'
      (div_pos (prod_pos fun i _ => hposθ i) (mul_pos (prod_pos fun i _ => prod_pos fun j _ =>
        by positivity) (prod_pos fun i _ => doubleFactorial_cast_pos _))).ne',
    Real.log_mul (prod_pos fun r _ => prod_pos fun s _ =>
      mul_pos (natCast_pow_self_pos _) (Real.exp_pos _)).ne'
      (prod_pos fun r _ => mul_pos (hpos2 r) (Real.exp_pos _)).ne',
    Real.log_div (prod_pos fun i _ => hposθ i).ne' (mul_pos (prod_pos fun i _ => prod_pos fun j _ =>
        by positivity) (prod_pos fun i _ => doubleFactorial_cast_pos _)).ne',
    hP1, hP2, hT, log_denominator]
  unfold logLikelihoodWith
  ring

/-- **Sec. IV** (`peixoto2017:sec4:scale`). The canonical parameters are determined only up to a
multiplicative constant per group: `θ_i → c_{b_i} θ_i`, `λ_rs → λ_rs/(c_r c_s)` leaves the
likelihood unchanged, for any nonzero `c` (positive `c` keeps the parameters nonnegative). -/
theorem sec4_scale (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (θ : Fin N → ℝ)
    (lam : Fin B → Fin B → ℝ) (c : Fin B → ℝ) (hc : ∀ r, c r ≠ 0) :
    canonicalLikelihood A b (fun i => c (b i) * θ i) (fun r s => lam r s / (c r * c s)) =
      canonicalLikelihood A b θ lam := by
  have h1 : ∀ i j, c (b i) * θ i * (c (b j) * θ j) * (lam (b i) (b j) / (c (b i) * c (b j))) =
      θ i * θ j * lam (b i) (b j) := by
    intro i j; have := hc (b i); have := hc (b j); field_simp
  have h2 : ∀ i, (c (b i) * θ i) ^ 2 * (lam (b i) (b i) / (c (b i) * c (b i))) / 2 =
      θ i ^ 2 * lam (b i) (b i) / 2 := by
    intro i; have := hc (b i); field_simp
  unfold canonicalLikelihood
  simp only [h1, h2]

/-! ## Eqs. (48)-(54): the priors of options 1 and 2 -/

/-- **Eq. (49)** (`peixoto2017:eq:lambda_prior_1`). The prior `P(λ_rs) = e^{-λ_rs/p}/p` of
option 1 is a probability density on `(0, ∞)`, for `p > 0`. -/
theorem equation49_density {p : ℝ} (hp : 0 < p) :
    (∀ t, 0 < Real.exp (-t / p) / p) ∧ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / p) / p = 1 := by
  refine ⟨fun t => by positivity, ?_⟩
  have h := integral_exp_mul_Ioi (a := -p⁻¹) (by simpa using hp) 0
  have e : (fun t : ℝ => Real.exp (-t / p) / p) = fun t => Real.exp (-p⁻¹ * t) / p := by
    funext t; congr 2; ring
  rw [e, MeasureTheory.integral_div, h]
  field_simp
  simp

open MeasureTheory in
/-- The Dirichlet integral with natural exponents over the scaled simplex in the coordinates of a
finite type `ι`, the last coordinate being `c - ∑ x`:
`∫ ∏_j x_j^{k_j} (c - ∑ x)^L = c^{∑k + L + |ι|} ∏ k_j! L! / (∑k + L + |ι|)!`. -/
private theorem integral_lowerSimplex_pow_fintype {ι : Type*} [Fintype ι] (k : ι → ℕ) (L : ℕ)
    {c : ℝ} (hc : 0 < c) :
    ∫ x in lowerSimplex ι c, (∏ j, x j ^ k j) * (c - ∑ j, x j) ^ L =
      c ^ (∑ j, k j + L + Fintype.card ι) * ((∏ j, ((k j)! : ℝ)) * (L ! : ℝ)) /
        ((∑ j, k j + L + Fintype.card ι)! : ℝ) := by
  set n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let k' : Fin (n + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) (fun j => k (e.symm j)) L
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have hf : MeasurePreserving f := volume_measurePreserving_piCongrLeft (fun _ => ℝ) e
  have hfx : ∀ x j, f x j = x (e.symm j) := by
    intro x j
    simp [f, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hsumf : ∀ x : ι → ℝ, ∑ j, x (e.symm j) = ∑ i, x i := fun x => e.symm.sum_comp x
  have hpre : f ⁻¹' lowerSimplex (Fin n) c = lowerSimplex ι c := by
    ext x
    simp only [lowerSimplex, Set.mem_preimage, Set.mem_ofPred_eq, hfx, hsumf]
    rw [e.symm.surjective.forall]
  have hG : ∀ x : ι → ℝ, (∏ j : Fin n, f x j ^ k' j.castSucc) *
      (c - ∑ j, f x j) ^ k' (Fin.last n) = (∏ j, x j ^ k j) * (c - ∑ j, x j) ^ L := by
    intro x
    simp only [k', Fin.snoc_castSucc, Fin.snoc_last, hfx, hsumf]
    rw [e.symm.prod_comp (fun i => x i ^ k i)]
  have hsum : ∑ j, k' j + n = ∑ j, k j + L + n := by
    simp only [k', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [e.symm.sum_comp k]
  have hprod : ∏ j, ((k' j)! : ℝ) = (∏ j, ((k j)! : ℝ)) * (L ! : ℝ) := by
    simp only [k', Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [e.symm.prod_comp (fun i => ((k i)! : ℝ))]
  simp_rw [← hG, ← hpre]
  rw [hf.setIntegral_preimage_emb f.measurableEmbedding (fun y : Fin n → ℝ =>
    (∏ j : Fin n, y j ^ k' j.castSucc) * (c - ∑ j, y j) ^ k' (Fin.last n)),
    integral_lowerSimplex_pow n k' hc, hsum, hprod]

/-- The free coordinates of the nodes of group `r`. -/
private abbrev FreeIn (b : Fin N → Fin B) (r : Fin B) : Type :=
  {j : FreeNode b // b j.1 = r}

/-- The free coordinates of all the nodes, from those of each group. -/
private noncomputable def freeEquiv (b : Fin N → Fin B) :
    ((r : Fin B) → FreeIn b r → ℝ) ≃ᵐ (FreeNode b → ℝ) where
  toFun u j := u (b j.1) ⟨j, rfl⟩
  invFun x _ j := x j.1
  left_inv u := by
    funext r j
    obtain ⟨j, rfl⟩ := j
    rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable fun (u : (r : Fin B) → FreeIn b r → ℝ) (j : FreeNode b) =>
      u (b j.1) ⟨j, rfl⟩
    fun_prop
  measurable_invFun := by
    change Measurable fun (x : FreeNode b → ℝ) (r : Fin B) (j : FreeIn b r) => x j.1
    fun_prop

/-- The coordinate of a free node of group `r` is read from the coordinates of group `r`. -/
private theorem freeEquiv_coe (b : Fin N → Fin B) (u : (r : Fin B) → FreeIn b r → ℝ) (r : Fin B)
    (j : FreeIn b r) : freeEquiv b u j.1 = u r j := by
  obtain ⟨j, rfl⟩ := j
  rfl

open MeasureTheory in
/-- Splitting the free coordinates by group preserves the Lebesgue measure. -/
private theorem measurePreserving_freeEquiv (b : Fin N → Fin B) :
    MeasurePreserving (freeEquiv b) volume volume := by
  refine ⟨(freeEquiv b).measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (freeEquiv b).measurable (MeasurableSet.univ_pi hs)]
  have : (freeEquiv b) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun r => Set.univ.pi fun j : FreeIn b r => s j.1 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h r j
      rw [← freeEquiv_coe b u r j]
      exact h j.1
    · intro h j
      exact h (b j.1) ⟨j, rfl⟩
  rw [this, volume_pi, Measure.pi_pi]
  simp only [volume_pi, Measure.pi_pi]
  exact Fintype.prod_fiberwise (fun j : FreeNode b => b j.1) (fun j => volume (s j))

/-- A product over the free nodes of group `r` (the nodes of `r` other than its last), as a
product over their coordinates `FreeIn b r`. -/
private theorem prod_freeIn {M : Type*} [CommMonoid M] (b : Fin N → Fin B) (r : Fin B)
    (h : Fin N → M) :
    ∏ i with b i = r ∧ ∃ j, b j = b i ∧ i < j, h i = ∏ j : FreeIn b r, h j.1.1 := by
  rw [Finset.prod_subtype (p := fun i => b i = r ∧ ∃ j, b j = b i ∧ i < j) _ (fun i => by simp) h]
  exact Fintype.prod_equiv ⟨fun a => ⟨⟨a.1, a.2.2⟩, a.2.1⟩, fun j => ⟨j.1.1, j.2, j.1.2⟩,
    fun a => rfl, fun j => rfl⟩ _ _ (fun a => rfl)

/-- A sum over the free nodes of group `r`, as a sum over their coordinates `FreeIn b r`. -/
private theorem sum_freeIn {M : Type*} [AddCommMonoid M] (b : Fin N → Fin B) (r : Fin B)
    (h : Fin N → M) :
    ∑ i with b i = r ∧ ∃ j, b j = b i ∧ i < j, h i = ∑ j : FreeIn b r, h j.1.1 := by
  rw [Finset.sum_subtype (p := fun i => b i = r ∧ ∃ j, b j = b i ∧ i < j) _ (fun i => by simp) h]
  exact Fintype.sum_equiv ⟨fun a => ⟨⟨a.1, a.2.2⟩, a.2.1⟩, fun j => ⟨j.1.1, j.2, j.1.2⟩,
    fun a => rfl, fun j => rfl⟩ _ _ (fun a => rfl)

/-- A group has at most one last node. -/
private theorem card_lastIn_le (b : Fin N → Fin B) (r : Fin B) :
    #{i | b i = r ∧ ¬∃ j, b j = b i ∧ i < j} ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  simp only [mem_filter, mem_univ, true_and] at hx hy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd ⟨y, by rw [hy.1, hx.1], h⟩ hx.2
  · exact h
  · exact absurd ⟨x, by rw [hx.1, hy.1], h⟩ hy.2

/-- A nonempty group has exactly one last node, its largest. -/
private theorem card_lastIn_eq_one (b : Fin N → Fin B) {r : Fin B} (hr : blockSize b r ≠ 0) :
    #{i | b i = r ∧ ¬∃ j, b j = b i ∧ i < j} = 1 := by
  have hne : (univ.filter fun i => b i = r).Nonempty := by
    rw [← card_pos]; exact Nat.pos_of_ne_zero hr
  have hm := max'_mem _ hne
  have hmr : b ((univ.filter fun i => b i = r).max' hne) = r := (mem_filter.mp hm).2
  refine le_antisymm (card_lastIn_le b r)
    (card_pos.mpr ⟨(univ.filter fun i => b i = r).max' hne, ?_⟩)
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨hmr, ?_⟩
  rintro ⟨j, hj, hlt⟩
  exact absurd hlt (not_lt.mpr (le_max' _ j (by simp [hj, hmr])))

/-- The number of free coordinates of group `r` is `n_r - 1`. -/
private theorem card_freeIn (b : Fin N → Fin B) (r : Fin B) :
    Fintype.card (FreeIn b r) = blockSize b r - 1 := by
  have h1 : Fintype.card (FreeIn b r) = #{i | b i = r ∧ ∃ j, b j = b i ∧ i < j} := by
    rw [Fintype.card_eq_sum_ones, card_eq_sum_ones, sum_freeIn b r (fun _ => 1)]
  have h2 : blockSize b r = #{i | b i = r ∧ ∃ j, b j = b i ∧ i < j} +
      #{i | b i = r ∧ ¬∃ j, b j = b i ∧ i < j} := by
    rw [blockSize, ← card_filter_add_card_filter_not (p := fun i => ∃ j, b j = b i ∧ i < j),
      filter_filter, filter_filter]
  rw [h1]
  by_cases hr : blockSize b r = 0
  · omega
  · have := card_lastIn_eq_one b hr
    omega

/-- On a set of at most one element, `(∑ k)! = ∏ k!`. -/
private theorem factorial_sum_of_card_le_one (k : Fin N → ℕ) {s : Finset (Fin N)} (hs : #s ≤ 1) :
    (((∑ i ∈ s, k i)! : ℕ) : ℝ) = ∏ i ∈ s, ((k i)! : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx => card_le_one.mp hs x hx a ha⟩]
    simp

/-- The parameters `θ` from the free coordinates of each group: their powers `∏_i θ_i^{k_i}` are,
group by group, `∏_{j free} x_j^{k_j} (c_r - ∑_{j free} x_j)^{k_last}`. -/
private theorem prod_thetaOfFree_pow (b : Fin N → Fin B) (c : Fin B → ℝ) (k : Fin N → ℕ)
    (u : (r : Fin B) → FreeIn b r → ℝ) :
    ∏ i, thetaOfFree b c (freeEquiv b u) i ^ k i =
      ∏ r, (∏ j : FreeIn b r, u r j ^ k j.1.1) *
        (c r - ∑ j, u r j) ^ (∑ i with b i = r ∧ ¬∃ j, b j = b i ∧ i < j, k i) := by
  rw [← Finset.prod_fiberwise univ b (fun i => thetaOfFree b c (freeEquiv b u) i ^ k i)]
  refine prod_congr rfl fun r _ => ?_
  rw [← prod_filter_mul_prod_filter_not (univ.filter (b · = r))
    (fun i => ∃ j, b j = b i ∧ i < j), filter_filter, filter_filter]
  congr 1
  · rw [prod_freeIn b r (fun i => thetaOfFree b c (freeEquiv b u) i ^ k i)]
    refine Fintype.prod_congr _ _ fun j => ?_
    rw [thetaOfFree, dite_eq_left j.1.2]
    exact congrArg (· ^ _) (freeEquiv_coe b u r j)
  · rw [← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨hir, hfree⟩ := (mem_filter.mp hi).2
    rw [thetaOfFree, dite_eq_right hfree, hir]
    congr 2
    rw [Finset.sum_subtype (p := fun j : FreeNode b => b j.1 = r)
      (univ.filter fun j : FreeNode b => b j.1 = r) (fun j => by simp)
      (freeEquiv b u)]
    exact Fintype.sum_congr _ _ fun j => freeEquiv_coe b u r j

open MeasureTheory in
/-- **The Dirichlet integral on the product of the simplices of the groups**:
`∫ ∏_i θ_i^{k_i} = ∏_r c_r^{K_r + n_r - 1} ∏_{i ∈ r} k_i! / (K_r + n_r - 1)!`, with
`K_r = ∑_{i ∈ r} k_i`, over the free coordinates of the simplices `∑_{i ∈ r} θ_i = c_r`. -/
private theorem integral_freeSimplex (b : Fin N → Fin B) {c : Fin B → ℝ} (hc : ∀ r, 0 < c r)
    (k : Fin N → ℕ) :
    ∫ x in freeSimplex b c, ∏ i, thetaOfFree b c x i ^ k i =
      ∏ r, c r ^ ((∑ i with b i = r, k i) + (blockSize b r - 1)) *
        (∏ i with b i = r, ((k i)! : ℝ)) /
          (((∑ i with b i = r, k i) + (blockSize b r - 1))! : ℝ) := by
  rw [← (measurePreserving_freeEquiv b).setIntegral_preimage_emb (freeEquiv b).measurableEmbedding]
  have hpre : freeEquiv b ⁻¹' freeSimplex b c =
      Set.univ.pi fun r => lowerSimplex (FreeIn b r) (c r) := by
    ext u
    simp only [freeSimplex, lowerSimplex, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
    have hs : ∀ r, ∑ j : FreeNode b with b j.1 = r, freeEquiv b u j = ∑ j, u r j := by
      intro r
      rw [Finset.sum_subtype (p := fun j : FreeNode b => b j.1 = r)
      (univ.filter fun j : FreeNode b => b j.1 = r) (fun j => by simp)
        (freeEquiv b u)]
      exact Fintype.sum_congr _ _ fun j => freeEquiv_coe b u r j
    simp only [hs]
    constructor
    · rintro ⟨h0, hsum⟩ r
      exact ⟨fun j => by rw [← freeEquiv_coe b u r j]; exact h0 _, hsum r⟩
    · intro h
      exact ⟨fun j => h (b j.1) |>.1 ⟨j, rfl⟩, fun r => (h r).2⟩
  rw [hpre]
  simp_rw [prod_thetaOfFree_pow]
  rw [volume_pi, Measure.restrict_pi_pi]
  refine (integral_fintype_prod_eq_prod (fun r (ψ : FreeIn b r → ℝ) =>
    (∏ j, ψ j ^ k j.1.1) * (c r - ∑ j, ψ j) ^
      (∑ i with b i = r ∧ ¬∃ j, b j = b i ∧ i < j, k i))).trans ?_
  refine prod_congr rfl fun r _ => ?_
  rw [integral_lowerSimplex_pow_fintype _ _ (hc r), card_freeIn]
  have hK : ∑ j : FreeIn b r, k j.1.1 + ∑ i with b i = r ∧ ¬∃ j, b j = b i ∧ i < j, k i =
      ∑ i with b i = r, k i := by
    rw [← sum_freeIn b r k, ← sum_filter_add_sum_filter_not (univ.filter (b · = r))
      (fun i => ∃ j, b j = b i ∧ i < j), filter_filter, filter_filter]
  have hF : (∏ j : FreeIn b r, ((k j.1.1)! : ℝ)) *
      (((∑ i with b i = r ∧ ¬∃ j, b j = b i ∧ i < j, k i)! : ℕ) : ℝ) =
      ∏ i with b i = r, ((k i)! : ℝ) := by
    rw [factorial_sum_of_card_le_one k (card_lastIn_le b r),
      ← prod_filter_mul_prod_filter_not (univ.filter (b · = r))
      (fun i => ∃ j, b j = b i ∧ i < j), filter_filter, filter_filter]
    exact congrArg (· * _) (prod_freeIn b r (fun i => ((k i)! : ℝ))).symm
  rw [hK, hF]

/-- The volume of the product of the simplices of the groups, `∏_r c_r^{n_r - 1} / (n_r - 1)!`:
the Dirichlet integral with all exponents zero. -/
private theorem volume_freeSimplex (b : Fin N → Fin B) {c : Fin B → ℝ} (hc : ∀ r, 0 < c r) :
    ∫ _ in freeSimplex b c, (1 : ℝ) =
      ∏ r, c r ^ (blockSize b r - 1) / ((blockSize b r - 1)! : ℝ) := by
  have h := integral_freeSimplex b hc (fun _ => 0)
  simp only [pow_zero, prod_const_one, sum_const_zero, zero_add, Nat.factorial_zero,
    Nat.cast_one, mul_one] at h
  exact h

/-- **Eq. (50)** (`peixoto2017:eq50`). The prior `P(θ | b) = ∏_r (n_r - 1)!/n_r^{n_r - 1}
δ(θ̂_r - n_r)` of option 1 is a probability density on the product of the simplices
`θ̂_r = n_r`, in the free coordinates (`freeSimplex`). -/
theorem equation50_integral (b : Fin N → Fin B) :
    (∏ r, ((blockSize b r - 1)! : ℝ) / (blockSize b r : ℝ) ^ (blockSize b r - 1)) *
      ∫ _ in freeSimplex b (fun r => (blockSize b r : ℝ)), (1 : ℝ) = 1 := by
  set c' : Fin B → ℝ := fun r => if blockSize b r = 0 then 1 else blockSize b r with hc'
  have hpos : ∀ r, 0 < c' r := by
    intro r
    by_cases h : blockSize b r = 0
    · simp [c', h]
    · simp only [c', h, ite_false]
      exact_mod_cast Nat.pos_of_ne_zero h
  have hS : freeSimplex b (fun r => (blockSize b r : ℝ)) = freeSimplex b c' := by
    ext x
    simp only [freeSimplex, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => forall_congr' fun r => ?_
    by_cases h : blockSize b r = 0
    · have hempty : (univ.filter fun j : FreeNode b => b j.1 = r) = ∅ := by
        rw [filter_eq_empty_iff]
        intro j _ hj
        have : j.1 ∈ univ.filter (fun i => b i = r) := by simp [hj]
        rw [blockSize, card_eq_zero] at h
        rw [h] at this
        simp at this
      simp [hempty, c', h]
    · simp [c', h]
  rw [hS, volume_freeSimplex b hpos, ← prod_mul_distrib]
  refine prod_eq_one fun r _ => ?_
  by_cases h : blockSize b r = 0
  · simp [c', h]
  · simp only [c', h, ite_false]
    have : ((blockSize b r - 1)! : ℝ) ≠ 0 := by positivity
    have : (blockSize b r : ℝ) ^ (blockSize b r - 1) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast h)
    field_simp

/-- **Eq. (53)** (`peixoto2017:eq:lambda_prior_2`). The prior of option 2,
`P(λ_rs) = e^{-λ_rs/λ̄}/λ̄` for `r ≠ s` and `e^{-λ_rr/2λ̄}/2λ̄` on the diagonal, is a probability
density on `(0, ∞)` for each pair of groups, for `λ̄ > 0`. -/
theorem equation53_density {lb : ℝ} (hlb : 0 < lb) (q : GroupPair B) :
    let ρ : ℝ → ℝ := fun t => if q.1.1 = q.1.2 then Real.exp (-t / (2 * lb)) / (2 * lb)
      else Real.exp (-t / lb) / lb
    (∀ t, 0 < ρ t) ∧ ∫ t in Set.Ioi (0 : ℝ), ρ t = 1 := by
  intro ρ
  by_cases h : q.1.1 = q.1.2
  · simp only [ρ, h, ite_true]
    exact equation49_density (by positivity)
  · simp only [ρ, h, ite_false]
    exact equation49_density hlb

/-- **Eq. (54)** (`peixoto2017:eq54`). The prior `P(θ | b) = ∏_r (n_r - 1)! δ(θ̂_r - 1)` of
option 2 is a probability density on the product of the simplices `θ̂_r = 1`, in the free
coordinates (`freeSimplex`). -/
theorem equation54_integral (b : Fin N → Fin B) :
    (∏ r, ((blockSize b r - 1)! : ℝ)) * ∫ _ in freeSimplex b (fun _ => (1 : ℝ)), (1 : ℝ) = 1 := by
  rw [volume_freeSimplex b (fun _ => one_pos), ← prod_mul_distrib]
  refine prod_eq_one fun r _ => ?_
  have : ((blockSize b r - 1)! : ℝ) ≠ 0 := by positivity
  rw [one_pow]
  field_simp

/-! ## Eqs. (51), (55), (56): the marginal likelihoods -/

/-- `θ̂_r = c_r` for the parameters built from free coordinates, in a nonempty group. -/
private theorem thetaHat_thetaOfFree (b : Fin N → Fin B) (c : Fin B → ℝ) (x : FreeNode b → ℝ)
    {r : Fin B} (hr : blockSize b r ≠ 0) : thetaHat b (thetaOfFree b c x) r = c r := by
  rw [thetaHat, ← sum_filter_add_sum_filter_not (univ.filter (b · = r))
    (fun i => ∃ j, b j = b i ∧ i < j), filter_filter, filter_filter]
  have hS : ∀ i, b i = r → ∑ j : FreeNode b with b j.1 = b i, x j = ∑ j : FreeIn b r, x j.1 := by
    intro i hi
    rw [hi, Finset.sum_subtype (p := fun j : FreeNode b => b j.1 = r)
      (univ.filter fun j : FreeNode b => b j.1 = r) (fun j => by simp) x]
  have h1 : ∑ i with b i = r ∧ ∃ j, b j = b i ∧ i < j, thetaOfFree b c x i =
      ∑ j : FreeIn b r, x j.1 := by
    rw [sum_freeIn b r]
    exact Fintype.sum_congr _ _ fun j => by rw [thetaOfFree, dite_eq_left j.1.2]; rfl
  have h2 : ∑ i with b i = r ∧ ¬∃ j, b j = b i ∧ i < j, thetaOfFree b c x i =
      c r - ∑ j : FreeIn b r, x j.1 := by
    rw [sum_congr rfl fun i hi => (show thetaOfFree b c x i = c r - ∑ j : FreeIn b r, x j.1 by
      obtain ⟨hir, hfree⟩ := (mem_filter.mp hi).2
      rw [thetaOfFree, dite_eq_right hfree, hS i hir, hir]), sum_const,
      card_lastIn_eq_one b hr, one_smul]
  rw [h1, h2]
  ring

open MeasureTheory in
/-- The Gamma integral against an exponential density:
`∫_0^∞ t^m e^{-a t} e^{-t/β}/β dt = m! β^m / (a β + 1)^{m+1}`. -/
private theorem integral_pow_mul_exp_density (m : ℕ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(t * a)) * (Real.exp (-t / β) / β) =
      (m ! : ℝ) * β ^ m / (a * β + 1) ^ (m + 1) := by
  have hr : 0 < a + 1 / β := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := a + 1 / β)
    (by positivity) hr
  have e : ∀ t : ℝ, t ^ m * Real.exp (-(t * a)) * (Real.exp (-t / β) / β) =
      1 / β * (t ^ ((m : ℝ) + 1 - 1) * Real.exp (-((a + 1 / β) * t))) := by
    intro t
    rw [add_sub_cancel_right, Real.rpow_natCast,
      show -((a + 1 / β) * t) = -(t * a) + -t / β by ring, Real.exp_add]
    ring
  simp_rw [e]
  rw [integral_const_mul, h, Real.Gamma_nat_eq_factorial,
    show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_pow]
  have : a + 1 / β = (a * β + 1) / β := by field_simp
  rw [this, div_pow, one_pow]
  field_simp
  ring

/-- A product over the pairs of groups `r ≤ s`, split into the pairs `r < s` and the diagonal. -/
private theorem prod_groupPair {M : Type*} [CommMonoid M] (f : Fin B → Fin B → M) :
    ∏ q : GroupPair B, f q.1.1 q.1.2 = (∏ r, ∏ s ∈ Ioi r, f r s) * ∏ r, f r r := by
  have := Fin.prod_pairs_le f
  simp only [filter_lt_eq_Ioi] at this
  exact this

/-- `λ_{rs}` for a pair `r ≤ s` is the parameter of that pair. -/
private theorem lamOfPairs_coe (y : GroupPair B → ℝ) (q : GroupPair B) :
    lamOfPairs y q.1.1 q.1.2 = y q := by
  obtain ⟨⟨r, s⟩, h⟩ := q
  simp [lamOfPairs, min_eq_left h, max_eq_right h]

/-- The matrix `λ` built from the pairs of groups is symmetric. -/
private theorem lamOfPairs_symm (y : GroupPair B → ℝ) (r s : Fin B) :
    lamOfPairs y r s = lamOfPairs y s r := by
  simp [lamOfPairs, min_comm, max_comm]

/-- For a partition onto the groups, every group is nonempty. -/
private theorem blockSize_ne_zero {b : Fin N → Fin B} (hb : Function.Surjective b) (r : Fin B) :
    blockSize b r ≠ 0 := by
  obtain ⟨i, rfl⟩ := hb r
  exact card_ne_zero.mpr ⟨i, by simp⟩

open MeasureTheory in
/-- **The marginal likelihood of the canonical DC-SBM with exponential priors**, by the
computation of Sec. IV: by Eq. (46) the likelihood is the product of a part in `λ`, which
depends on `θ` only through `θ̂_r = c_r`, and of `∏_i θ_i^{k_i}`; the first integrates pair by
pair into Gamma integrals, the second group by group into Dirichlet integrals. The priors are
exponential with mean `βd` on the diagonal and `βo` off it. -/
private theorem canonicalMarginal_exponential (A : Fin N → Fin N → ℕ) (hA : IsAdj A)
    (b : Fin N → Fin B) (hb : Function.Surjective b) {c : Fin B → ℝ} (hc : ∀ r, 0 < c r)
    {βd βo : ℝ} (hβd : 0 < βd) (hβo : 0 < βo) :
    canonicalMarginal A b c (fun q t => if q.1.1 = q.1.2 then Real.exp (-t / βd) / βd
      else Real.exp (-t / βo) / βo) =
      (∏ r, ((blockSize b r - 1)! : ℝ) / c r ^ (blockSize b r - 1)) *
        ((∏ r, c r ^ ((∑ i with b i = r, degree A i) + (blockSize b r - 1)) *
          (∏ i with b i = r, ((degree A i)! : ℝ)) /
            (((∑ i with b i = r, degree A i) + (blockSize b r - 1))! : ℝ)) *
        ((∏ r, ∏ s ∈ Ioi r, ((blockEdges A b r s)! : ℝ) * βo ^ blockEdges A b r s /
            (c r * c s * βo + 1) ^ (blockEdges A b r s + 1)) *
          ∏ r, ((blockEdges A b r r / 2)! : ℝ) * βd ^ (blockEdges A b r r / 2) /
            (c r ^ 2 / 2 * βd + 1) ^ (blockEdges A b r r / 2 + 1)) /
        ((∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ))) := by
  set e := blockEdges A b with he
  set D := (∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ) with hD
  let ρ' : Fin B → Fin B → ℝ → ℝ := fun r s t =>
    if r = s then Real.exp (-t / βd) / βd else Real.exp (-t / βo) / βo
  let g' : Fin B → Fin B → ℝ → ℝ := fun r s t =>
    if r = s then t ^ (e r r / 2) * Real.exp (-(t * c r ^ 2 / 2)) * (Real.exp (-t / βd) / βd)
    else t ^ (e r s) * Real.exp (-(t * c r * c s)) * (Real.exp (-t / βo) / βo)
  have hpoint : ∀ (x : FreeNode b → ℝ) (y : GroupPair B → ℝ),
      canonicalLikelihood A b (thetaOfFree b c x) (lamOfPairs y) *
        ∏ q : GroupPair B, ρ' q.1.1 q.1.2 (y q) =
      (∏ i, thetaOfFree b c x i ^ degree A i) / D * ∏ q : GroupPair B, g' q.1.1 q.1.2 (y q) := by
    intro x y
    rw [equation46 A hA b _ _ (lamOfPairs_symm y)]
    simp only [thetaHat_thetaOfFree b c x (blockSize_ne_zero hb _)]
    have hρ : ∏ q : GroupPair B, ρ' q.1.1 q.1.2 (y q) =
        (∏ r, ∏ s ∈ Ioi r, Real.exp (-lamOfPairs y r s / βo) / βo) *
          ∏ r, Real.exp (-lamOfPairs y r r / βd) / βd := by
      rw [Fintype.prod_congr _ _ fun q => by rw [← lamOfPairs_coe y q],
        prod_groupPair (fun r s => ρ' r s (lamOfPairs y r s))]
      congr 1
      · exact prod_congr rfl fun r _ => prod_congr rfl fun s hs => by
          simp [ρ', (mem_Ioi.mp hs).ne]
      · exact prod_congr rfl fun r _ => by simp [ρ']
    have hg : ∏ q : GroupPair B, g' q.1.1 q.1.2 (y q) =
        (∏ r, ∏ s ∈ Ioi r, lamOfPairs y r s ^ e r s *
          Real.exp (-(lamOfPairs y r s * c r * c s)) *
            (Real.exp (-lamOfPairs y r s / βo) / βo)) *
          ∏ r, lamOfPairs y r r ^ (e r r / 2) * Real.exp (-(lamOfPairs y r r * c r ^ 2 / 2)) *
            (Real.exp (-lamOfPairs y r r / βd) / βd) := by
      rw [Fintype.prod_congr _ _ fun q => by rw [← lamOfPairs_coe y q],
        prod_groupPair (fun r s => g' r s (lamOfPairs y r s))]
      congr 1
      · exact prod_congr rfl fun r _ => prod_congr rfl fun s hs => by
          simp [g', (mem_Ioi.mp hs).ne]
      · exact prod_congr rfl fun r _ => by simp [g']
    rw [hρ, hg]
    simp only [prod_mul_distrib]
    ring
  set Ilam := ∏ q : GroupPair B, ∫ t in Set.Ioi (0 : ℝ), g' q.1.1 q.1.2 t with hIlam_def
  have hinner : ∀ x : FreeNode b → ℝ,
      ∫ y in Set.univ.pi (fun _ : GroupPair B => Set.Ioi (0 : ℝ)),
        canonicalLikelihood A b (thetaOfFree b c x) (lamOfPairs y) *
          ∏ q : GroupPair B, ρ' q.1.1 q.1.2 (y q) =
      (∏ i, thetaOfFree b c x i ^ degree A i) / D * Ilam := by
    intro x
    simp_rw [hpoint x]
    rw [integral_const_mul, volume_pi, Measure.restrict_pi_pi]
    congr 1
    rw [hIlam_def]
    exact integral_fintype_prod_eq_prod (ι := GroupPair B) (E := fun _ => ℝ)
      (μ := fun _ => volume.restrict (Set.Ioi (0 : ℝ)))
      (fun (q : GroupPair B) (t : ℝ) => g' q.1.1 q.1.2 t)
  have hIlam : Ilam = (∏ r, ∏ s ∈ Ioi r, ((e r s)! : ℝ) * βo ^ e r s /
        (c r * c s * βo + 1) ^ (e r s + 1)) *
      ∏ r, ((e r r / 2)! : ℝ) * βd ^ (e r r / 2) / (c r ^ 2 / 2 * βd + 1) ^ (e r r / 2 + 1) := by
    rw [hIlam_def, prod_groupPair (fun r s => ∫ t in Set.Ioi (0 : ℝ), g' r s t)]
    congr 1
    · refine prod_congr rfl fun r _ => prod_congr rfl fun s hs => ?_
      have hne : r ≠ s := (mem_Ioi.mp hs).ne
      simp only [g', hne, ite_false, mul_assoc _ (c r) (c s)]
      exact integral_pow_mul_exp_density _ (mul_pos (hc r) (hc s)).le hβo
    · refine prod_congr rfl fun r _ => ?_
      simp only [g', ite_true, mul_div_assoc _ (c r ^ 2) (2 : ℝ)]
      exact integral_pow_mul_exp_density _ (by positivity) hβd
  calc _ = (∏ r, ((blockSize b r - 1)! : ℝ) / c r ^ (blockSize b r - 1)) *
        ∫ x in freeSimplex b c, (∏ i, thetaOfFree b c x i ^ degree A i) / D * Ilam := by
        unfold canonicalMarginal
        congr 1
        exact integral_congr_ae (Eventually.of_forall hinner)
    _ = _ := by
        rw [integral_mul_const, integral_div, integral_freeSimplex b hc, hIlam]
        ring

/-- `∑_{r<s} e_rs + ∑_r e_rr/2 = E`: the edge counts between groups count each edge once. -/
private theorem sum_pairs_blockEdges {A : Fin N → Fin N → ℕ} (hA : IsAdj A) (b : Fin N → Fin B) :
    ∑ r, ∑ s ∈ Ioi r, blockEdges A b r s + ∑ r, blockEdges A b r r / 2 = numEdges A := by
  have h1 := two_mul_sum_pairs (isAdj_blockEdges hA b) (fun _ _ => 1) (fun _ _ => rfl)
  have h2 := sum_mul_blockEdges (R := ℕ) A b (fun _ _ => 1)
  simp only [one_mul, Nat.cast_id] at h1 h2
  rw [numEdges, ← h2, ← h1, Nat.mul_div_cancel_left _ two_pos]

/-- A multigraph with at least one edge has at least one node. -/
private theorem natCast_pos_of_numEdges_pos {A : Fin N → Fin N → ℕ} (hE : 0 < numEdges A) :
    (0 : ℝ) < N := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [numEdges] at hE
  · exact_mod_cast hN

/-- Regrouping `Pre ⋅ (Th ⋅ X / D)` when `Pre ⋅ Th = Th' ⋅ K`. -/
private theorem marginal_algebra {Pre Th X D Th' K : ℝ} (h : Pre * Th = Th' * K) :
    Pre * (Th * X / D) = Th' * X * (K / D) := by
  rw [mul_div_assoc', ← mul_assoc, h]
  ring

/-- **Eq. (51)** (`peixoto2017:eq:canonical`). The marginal likelihood of option 1 (`θ̂_r = n_r`,
exponential priors of mean `p = 2E/N²`). Correction of a misprint: the paper prints the exponent
`e_rs/2 + 1` in the factor of the diagonal. The paper cites the result; the proof performs the
integral as Sec. IV does for Eq. (55): by Eq. (46), Gamma integrals in the `λ_rs` and Dirichlet
integrals on the simplices of the groups. -/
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
        xi A := by
  dsimp only
  have hp : (0 : ℝ) < 2 * numEdges A / (N : ℝ) ^ 2 := by
    have := natCast_pos_of_numEdges_pos hE
    have : (0 : ℝ) < numEdges A := by exact_mod_cast hE
    positivity
  have hn : ∀ r, 0 < blockSize b r := fun r => Nat.pos_of_ne_zero (blockSize_ne_zero hb r)
  have hρ : (fun (_ : GroupPair B) (t : ℝ) => Real.exp (-t / (2 * numEdges A / (N : ℝ) ^ 2)) /
      (2 * numEdges A / (N : ℝ) ^ 2)) = fun q t => if q.1.1 = q.1.2 then
        Real.exp (-t / (2 * numEdges A / (N : ℝ) ^ 2)) / (2 * numEdges A / (N : ℝ) ^ 2)
      else Real.exp (-t / (2 * numEdges A / (N : ℝ) ^ 2)) / (2 * numEdges A / (N : ℝ) ^ 2) := by
    funext q t
    split_ifs <;> rfl
  rw [marginalOption1]
  dsimp only
  rw [hρ, canonicalMarginal_exponential A hA b hb (fun r => by exact_mod_cast hn r) hp hp]
  simp only [sum_degree_eq_edgeTotal]
  set p : ℝ := 2 * numEdges A / (N : ℝ) ^ 2 with hp_def
  set e := blockEdges A b with he
  set n := blockSize b with hn_def
  have hTh : (∏ r, ((n r - 1)! : ℝ) / (n r : ℝ) ^ (n r - 1)) *
      (∏ r, (n r : ℝ) ^ (edgeTotal e r + (n r - 1)) * (∏ i with b i = r, ((degree A i)! : ℝ)) /
        ((edgeTotal e r + (n r - 1))! : ℝ)) =
      (∏ r, (n r : ℝ) ^ edgeTotal e r * ((n r - 1)! : ℝ) / ((edgeTotal e r + n r - 1)! : ℝ)) *
        ∏ i, ((degree A i)! : ℝ) := by
    rw [← prod_fiberwise univ b (fun i => ((degree A i)! : ℝ)), ← prod_mul_distrib,
      ← prod_mul_distrib]
    refine prod_congr rfl fun r _ => ?_
    have hnr : (n r : ℝ) ≠ 0 := by exact_mod_cast (hn r).ne'
    rw [show edgeTotal e r + n r - 1 = edgeTotal e r + (n r - 1) by have := hn r; omega, pow_add]
    field_simp
  have hOff : (∏ r, ∏ s ∈ Ioi r, ((e r s)! : ℝ) * p ^ e r s /
      ((n r : ℝ) * n s * p + 1) ^ (e r s + 1)) =
      (∏ r, ∏ s ∈ Ioi r, p ^ e r s) *
        ∏ r, ∏ s ∈ Ioi r, ((e r s)! : ℝ) / (p * n r * n s + 1) ^ (e r s + 1) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun r _ => ?_
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun s _ => by ring
  have hDg : (∏ r, ((e r r / 2)! : ℝ) * p ^ (e r r / 2) /
      ((n r : ℝ) ^ 2 / 2 * p + 1) ^ (e r r / 2 + 1)) =
      (∏ r, p ^ (e r r / 2)) *
        ∏ r, ((e r r / 2)! : ℝ) / (p * (n r : ℝ) ^ 2 / 2 + 1) ^ (e r r / 2 + 1) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun r _ => by ring
  have hpE : (∏ r, ∏ s ∈ Ioi r, p ^ e r s) * ∏ r, p ^ (e r r / 2) = p ^ numEdges A := by
    simp only [prod_pow_eq_pow_sum, ← pow_add, he, sum_pairs_blockEdges hA b]
  rw [marginal_algebra hTh, hOff, hDg, ← hpE, xi]
  ring

/-- `∑_r #{s > r} + B = B(B+1)/2`, the number of pairs of groups `r ≤ s`. -/
private theorem sum_card_Ioi_add (B : ℕ) : ∑ r : Fin B, #(Ioi r) + B = B * (B + 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => B - 1 - i) B]
  have h1 : ∑ i ∈ range B, (B - 1 - i) = ∑ i ∈ range B, i := sum_range_reflect (fun i => i) B
  have h2 := Finset.sum_range_id_mul_two B
  rw [h1]
  symm
  apply Nat.div_eq_of_eq_mul_left two_pos
  rcases B with _ | m
  · simp
  · simp only [Nat.add_sub_cancel] at h2
    nlinarith [h2]

/-- The number of pairs of groups `r ≤ s` is `B(B+1)/2`. -/
private theorem card_groupPair (B : ℕ) : Fintype.card (GroupPair B) = B * (B + 1) / 2 := by
  rw [← sum_card_Ioi_add]
  change Fintype.card {p : Fin B × Fin B // p.1 ≤ p.2} = _
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  have h : ∀ r : Fin B, (∑ s, if r ≤ s then 1 else 0) = #(Ioi r) + 1 := by
    intro r
    rw [← card_filter, filter_le_eq_Ici, Fin.card_Ici, Fin.card_Ioi]
    have := r.isLt
    omega
  simp only [h, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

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
        ∏ i, ((degree A i)! : ℝ) := by
  dsimp only
  have hN := natCast_pos_of_numEdges_pos hE
  have hB : (0 : ℝ) < B := by
    have : 0 < B := Fin.pos (b ⟨0, by exact_mod_cast hN⟩)
    exact_mod_cast this
  have hlb : (0 : ℝ) < 2 * numEdges A / ((B : ℝ) * (B + 1)) := by
    have : (0 : ℝ) < numEdges A := by exact_mod_cast hE
    positivity
  have hn : ∀ r, 0 < blockSize b r := fun r => Nat.pos_of_ne_zero (blockSize_ne_zero hb r)
  have heA := isAdj_blockEdges hA b
  rw [marginalOption2]
  dsimp only
  rw [canonicalMarginal_exponential A hA b hb (fun _ => one_pos) (by positivity) hlb]
  simp only [sum_degree_eq_edgeTotal, one_pow, div_one, one_mul, mul_one]
  set lb : ℝ := 2 * numEdges A / ((B : ℝ) * (B + 1)) with hlb_def
  set e := blockEdges A b with he
  set n := blockSize b with hn_def
  have hTh : (∏ r, ((n r - 1)! : ℝ)) *
      (∏ r, (∏ i with b i = r, ((degree A i)! : ℝ)) / ((edgeTotal e r + (n r - 1))! : ℝ)) =
      (∏ r, ((n r - 1)! : ℝ) / ((edgeTotal e r + n r - 1)! : ℝ)) * ∏ i, ((degree A i)! : ℝ) := by
    rw [← prod_fiberwise univ b (fun i => ((degree A i)! : ℝ)), ← prod_mul_distrib,
      ← prod_mul_distrib]
    refine prod_congr rfl fun r _ => ?_
    rw [show edgeTotal e r + n r - 1 = edgeTotal e r + (n r - 1) by have := hn r; omega]
    ring
  have hOff : (∏ r, ∏ s ∈ Ioi r, ((e r s)! : ℝ) * lb ^ e r s / (lb + 1) ^ (e r s + 1)) =
      (∏ r, ∏ s ∈ Ioi r, ((e r s)! : ℝ)) * (∏ r, ∏ s ∈ Ioi r, lb ^ e r s) /
        ((∏ r, ∏ s ∈ Ioi r, (lb + 1) ^ e r s) * ∏ r : Fin B, ∏ _s ∈ Ioi r, (lb + 1)) := by
    simp only [← prod_mul_distrib, ← prod_div_distrib]
    exact prod_congr rfl fun r _ => prod_congr rfl fun s _ => by ring
  have hDg : (∏ r, ((e r r / 2)! : ℝ) * (2 * lb) ^ (e r r / 2) /
      (1 / 2 * (2 * lb) + 1) ^ (e r r / 2 + 1)) =
      (∏ r, ((e r r)‼ : ℝ)) * (∏ r, lb ^ (e r r / 2)) /
        ((∏ r, (lb + 1) ^ (e r r / 2)) * ∏ _r : Fin B, (lb + 1)) := by
    simp only [← prod_mul_distrib, ← prod_div_distrib]
    refine prod_congr rfl fun r _ => ?_
    obtain ⟨m, hm⟩ := (heA.2 r).two_dvd
    rw [hm, Nat.mul_div_cancel_left m two_pos, Nat.doubleFactorial_two_mul]
    push_cast
    ring_nf
  have hP : (∏ r, ∏ s ∈ Ioi r, lb ^ e r s) * ∏ r, lb ^ (e r r / 2) = lb ^ numEdges A := by
    simp only [prod_pow_eq_pow_sum, ← pow_add, he, sum_pairs_blockEdges hA b]
  have hQ : (∏ r, ∏ s ∈ Ioi r, (lb + 1) ^ e r s) * ∏ r, (lb + 1) ^ (e r r / 2) =
      (lb + 1) ^ numEdges A := by
    simp only [prod_pow_eq_pow_sum, ← pow_add, he, sum_pairs_blockEdges hA b]
  have hR : (∏ r : Fin B, ∏ _s ∈ Ioi r, (lb + 1)) * ∏ _r : Fin B, (lb + 1) =
      (lb + 1) ^ (B * (B + 1) / 2) := by
    simp only [prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, ← pow_add,
      sum_card_Ioi_add]
  rw [marginal_algebra hTh, hOff, hDg, pow_add (lb + 1) (numEdges A), ← hP, ← hQ, ← hR]
  ring

/-- For symmetric edge counts with even diagonal, `∑_{r<s} e_rs + ∑_r e_rr/2 = (∑_{rs} e_rs)/2`. -/
private theorem sum_pairs_of_isAdj {e : Fin B → Fin B → ℕ} (he : IsAdj e) {E : ℕ}
    (hE : ∑ r, ∑ s, e r s = 2 * E) : ∑ r, ∑ s ∈ Ioi r, e r s + ∑ r, e r r / 2 = E := by
  have h := two_mul_sum_pairs he (fun _ _ => 1) (fun _ _ => rfl)
  simp only [one_mul] at h
  omega

/-- **Eq. (58)**: on the symmetric matrices with even diagonal and `E` edges, the geometric prior
of Eq. (57) is `λ̄^E / (λ̄ + 1)^{E + B(B+1)/2}`. -/
private theorem edgePriorGeometric_eq (lb : ℝ) {e : Fin B → Fin B → ℕ} (he : IsAdj e) {E : ℕ}
    (hE : ∑ r, ∑ s, e r s = 2 * E) :
    edgePriorGeometric lb e = lb ^ E / (lb + 1) ^ (E + B * (B + 1) / 2) := by
  have hform : edgePriorGeometric lb e =
      (1 - 1 / (lb + 1)) ^ E * (1 / (lb + 1)) ^ (B * (B + 1) / 2) := by
    unfold edgePriorGeometric
    simp only [prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, card_univ, Fintype.card_fin]
    rw [← sum_card_Ioi_add, ← sum_pairs_of_isAdj he hE, pow_add, pow_add]
    ring
  rw [hform]
  by_cases hl : lb + 1 = 0
  · rcases B.eq_zero_or_pos with rfl | hB
    · have : E = 0 := by simpa using hE.symm
      simp [this]
    · have hM : B * (B + 1) / 2 ≠ 0 := by
        have : 2 ≤ B * (B + 1) := by nlinarith
        omega
      rw [hl, div_zero, zero_pow hM, mul_zero, zero_pow (by omega), div_zero]
  · rw [show 1 - 1 / (lb + 1) = lb / (lb + 1) by field_simp; ring, div_pow, one_div_pow,
      pow_add]
    field_simp

/-- `1/((n e))` (multichoose) for a nonempty group: `e! (n-1)! / (e + n - 1)!`. -/
private theorem inv_multichoose {n m : ℕ} (hn : 0 < n) :
    ((Nat.multichoose n m : ℕ) : ℝ)⁻¹ = (m ! : ℝ) * ((n - 1)! / ((m + n - 1)! : ℝ)) := by
  rw [Nat.multichoose_eq, Nat.cast_choose ℝ (by omega : m ≤ n + m - 1),
    show n + m - 1 - m = n - 1 by omega, show n + m - 1 = m + n - 1 by omega]
  field_simp

/-- **Eq. (56)** (`peixoto2017:eq56`). The marginal likelihood of option 2 is the microcanonical
likelihood (Eq. (3)) times the uniform degree prior (Eq. (26)) times the edge counts as independent
geometric variables of mean `λ̄` (Eq. (57)). -/
theorem equation56 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) :
    marginalOption2 A b =
      likelihood (degree A) (blockEdges A b) b A *
        degreePrior .uniform (blockEdges A b) b (degree A) *
        edgePriorGeometric (2 * numEdges A / ((B : ℝ) * (B + 1))) (blockEdges A b) := by
  have h55 := equation55 A hA b hb hE
  dsimp only at h55
  have heA := isAdj_blockEdges hA b
  have hsum : ∑ r, ∑ s, blockEdges A b r s = 2 * numEdges A := by
    have h := two_mul_sum_pairs heA (fun _ _ => 1) (fun _ _ => rfl)
    simp only [one_mul] at h
    rw [← sum_pairs_blockEdges hA b, h]
  have hfit : DegreesFit (degree A) b (blockEdges A b) := sum_degree_eq_edgeTotal A b
  have hn : ∀ r, 0 < blockSize b r := fun r => Nat.pos_of_ne_zero (blockSize_ne_zero hb r)
  rw [h55, equation3, ite_eq_left ⟨hA, rfl, rfl⟩, degreePrior, ite_eq_left hfit,
    edgePriorGeometric_eq _ heA hsum]
  rw [prod_congr rfl fun r _ => inv_multichoose (m := edgeTotal (blockEdges A b) r) (hn r),
    prod_mul_distrib, xi, omega]
  have h1 : (∏ r, ((edgeTotal (blockEdges A b) r)! : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun r _ => by positivity
  have h2 : (∏ r, ∏ s ∈ Ioi r, ((blockEdges A b r s)! : ℝ)) *
      ∏ r, ((blockEdges A b r r)‼ : ℝ) ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr fun r _ => prod_ne_zero_iff.mpr fun s _ => by positivity)
      (prod_ne_zero_iff.mpr fun r _ => (doubleFactorial_cast_pos _).ne')
  field_simp

/-! ## Eqs. (57)-(58): the geometric prior of the edge counts -/

/-- **Eq. (58)** (`peixoto2017:eq58`). On the symmetric matrices with even diagonal and
`∑_{rs} e_rs = 2E`, the prior of Eq. (57) is `λ̄^E / (λ̄ + 1)^{E + B(B+1)/2}`. -/
theorem equation58 (lb : ℝ) (e : Fin B → Fin B → ℕ) (he : IsAdj e) (E : ℕ)
    (hE : ∑ r, ∑ s, e r s = 2 * E) :
    edgePriorGeometric lb e = lb ^ E / (lb + 1) ^ (E + B * (B + 1) / 2) := by
  exact edgePriorGeometric_eq lb he hE

/-- A sum over the pairs of groups `r ≤ s`, split into the pairs `r < s` and the diagonal. -/
private theorem sum_groupPair (f : Fin B → Fin B → ℕ) :
    ∑ q : GroupPair B, f q.1.1 q.1.2 = (∑ r, ∑ s ∈ Ioi r, f r s) + ∑ r, f r r := by
  have h := prod_groupPair (M := Multiplicative ℕ) (fun r s => Multiplicative.ofAdd (f r s))
  apply_fun Multiplicative.toAdd at h
  simpa [toAdd_prod] using h

/-- The pair of groups `{r, s}`, as an element `min ≤ max` of `GroupPair B`. -/
private def pairOf (r s : Fin B) : GroupPair B :=
  ⟨(min r s, max r s), min_le_max⟩

/-- The pair `{r, s}` of an element `r ≤ s` of `GroupPair B` is that element. -/
private theorem pairOf_coe (q : GroupPair B) : pairOf q.1.1 q.1.2 = q := by
  obtain ⟨⟨r, s⟩, h⟩ := q
  exact Subtype.ext (by simp [pairOf, min_eq_left h, max_eq_right h])

/-- The pair `{r, s}` does not depend on the order of `r` and `s`. -/
private theorem pairOf_comm (r s : Fin B) : pairOf r s = pairOf s r :=
  Subtype.ext (by simp [pairOf, min_comm, max_comm])

/-- The matrix of edge counts from the counts `y` of the pairs of groups `r ≤ s`: `e_rs = y_{rs}`
for `r ≠ s` and `e_rr = 2 y_rr`. -/
private def edgesOfPairs (y : GroupPair B → ℕ) (r s : Fin B) : ℕ :=
  (if r = s then 2 else 1) * y (pairOf r s)

/-- The matrix built from the counts of the pairs is symmetric with an even diagonal. -/
private theorem isAdj_edgesOfPairs (y : GroupPair B → ℕ) : IsAdj (edgesOfPairs y) := by
  refine ⟨fun r s => ?_, fun r => ?_⟩
  · simp only [edgesOfPairs, pairOf_comm r s, eq_comm (a := r)]
  · simp [edgesOfPairs]

/-- The counts of the pairs are read back from the matrix they build. -/
private theorem edgesOfPairs_injective : Function.Injective (edgesOfPairs (B := B)) := by
  intro y y' h
  funext q
  have := congrFun (congrFun h q.1.1) q.1.2
  simp only [edgesOfPairs, pairOf_coe] at this
  split_ifs at this <;> omega

/-- Every symmetric matrix with an even diagonal is built from the counts of the pairs. -/
private theorem exists_edgesOfPairs {e : Fin B → Fin B → ℕ} (he : IsAdj e) :
    e ∈ Set.range (edgesOfPairs (B := B)) := by
  refine ⟨fun q => if q.1.1 = q.1.2 then e q.1.1 q.1.1 / 2 else e q.1.1 q.1.2, ?_⟩
  funext r s
  by_cases h : r = s
  · subst h
    simp [edgesOfPairs, pairOf, Nat.two_mul_div_two_of_even (he.2 r)]
  · simp only [edgesOfPairs, h, ite_false, one_mul, pairOf]
    rcases le_total r s with hrs | hrs
    · simp [min_eq_left hrs, max_eq_right hrs, h]
    · simp [min_eq_right hrs, max_eq_left hrs, Ne.symm h, he.1 s r]

/-- `∑_{rs} e_rs = 2 ∑_q y_q` for the matrix built from the counts `y` of the pairs. -/
private theorem sum_edgesOfPairs (y : GroupPair B → ℕ) :
    ∑ r, ∑ s, edgesOfPairs y r s = 2 * ∑ q, y q := by
  have h := two_mul_sum_pairs (isAdj_edgesOfPairs y) (fun _ _ => 1) (fun _ _ => rfl)
  simp only [one_mul] at h
  rw [← h]
  congr 1
  have hq : ∀ q : GroupPair B, y q = y (pairOf q.1.1 q.1.2) := fun q => by rw [pairOf_coe]
  rw [Fintype.sum_congr _ _ hq, sum_groupPair (fun r s => y (pairOf r s))]
  congr 1
  · exact sum_congr rfl fun r _ => sum_congr rfl fun s hs => by
      simp [edgesOfPairs, (mem_Ioi.mp hs).ne]
  · exact sum_congr rfl fun r _ => by simp [edgesOfPairs]

/-- The geometric prior of the matrix built from the counts `y`: the product of the geometric
laws of the counts. -/
private theorem edgePriorGeometric_edgesOfPairs (lb : ℝ) (y : GroupPair B → ℕ) :
    edgePriorGeometric lb (edgesOfPairs y) =
      ∏ q, (1 - 1 / (lb + 1)) ^ y q * (1 / (lb + 1)) := by
  have hq : ∀ q : GroupPair B, (1 - 1 / (lb + 1)) ^ y q * (1 / (lb + 1)) =
      (1 - 1 / (lb + 1)) ^ y (pairOf q.1.1 q.1.2) * (1 / (lb + 1)) := fun q => by rw [pairOf_coe]
  rw [Fintype.prod_congr _ _ hq,
    prod_groupPair (fun r s => (1 - 1 / (lb + 1)) ^ y (pairOf r s) * (1 / (lb + 1)))]
  unfold edgePriorGeometric
  dsimp only
  congr 1
  · exact prod_congr rfl fun r _ => prod_congr rfl fun s hs => by
      simp [edgesOfPairs, (mem_Ioi.mp hs).ne]
  · exact prod_congr rfl fun r _ => by simp [edgesOfPairs]

/-- Products of summable nonnegative families over `Fin n`: `∑_y ∏_i f_i(y_i) = ∏_i ∑ f_i`. -/
private theorem hasSum_prod_fin {n : ℕ} (f : Fin n → ℕ → ℝ) (hf : ∀ i m, 0 ≤ f i m)
    (s : Fin n → ℝ) (h : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun y : Fin n → ℕ => ∏ i, f i (y i)) (∏ i, s i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, prod_empty]
    exact hasSum_single (f := fun _ : Fin 0 → ℕ => (1 : ℝ)) default
      (fun b hb => (hb (Subsingleton.elim _ _)).elim)
  | succ n ih =>
    have ih' := ih (fun i => f i.succ) (fun i m => hf _ _) (fun i => s i.succ) (fun i => h _)
    have h0 : (0 : ℕ → ℝ) ≤ f 0 := fun m => hf 0 m
    have h1 : (0 : (Fin n → ℕ) → ℝ) ≤ fun y => ∏ i : Fin n, f i.succ (y i) := by
      intro y
      exact prod_nonneg fun i _ => hf _ _
    have hsum0 := (Summable.mul_of_nonneg (h 0).summable ih'.summable h0 h1 :)
    have hmul := ((h 0).mul ih' hsum0 :)
    simp_rw [Fin.prod_univ_succ]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).hasSum_iff]
    convert hmul using 1
    funext p
    simp only [Function.comp, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]

/-- Products of summable nonnegative families over a finite type:
`∑_y ∏_i f_i(y_i) = ∏_i ∑ f_i`. -/
private theorem hasSum_prod_fintype {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ)
    (hf : ∀ i m, 0 ≤ f i m) (s : ι → ℝ) (h : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun y : ι → ℕ => ∏ i, f i (y i)) (∏ i, s i) := by
  let e := Fintype.equivFin ι
  have hfin := hasSum_prod_fin (fun j => f (e.symm j)) (fun j m => hf _ _) (fun j => s (e.symm j))
    (fun j => h _)
  rw [← (e.arrowCongr (Equiv.refl ℕ)).hasSum_iff] at hfin
  convert hfin using 1
  · funext y
    simp only [Function.comp, Equiv.arrowCongr_apply, Equiv.coe_refl]
    exact (e.symm.prod_comp (fun i => f i (y i))).symm
  · exact (e.symm.prod_comp s).symm

open scoped Classical in
/-- **Eq. (57)** (`peixoto2017:eq57`). For `λ̄ ≥ 0`, the prior of Eq. (57) is a probability
distribution on the symmetric matrices with even diagonal. The paper asserts it; the proof is the
standard one: these matrices are the counts of the `B(B+1)/2` pairs of groups, and a product of
geometric laws sums to the product of their sums, each `1`. -/
theorem equation57_hasSum {lb : ℝ} (hlb : 0 ≤ lb) :
    HasSum (fun e : Fin B → Fin B → ℕ => if IsAdj e then edgePriorGeometric lb e else 0) 1 := by
  rw [← edgesOfPairs_injective.hasSum_iff
    (fun e he => ite_eq_right fun h => he (exists_edgesOfPairs h))]
  have hfun : (fun e : Fin B → Fin B → ℕ => if IsAdj e then edgePriorGeometric lb e else 0) ∘
      edgesOfPairs = fun y => ∏ q, (1 - 1 / (lb + 1)) ^ y q * (1 / (lb + 1)) := by
    funext y
    simp only [Function.comp, isAdj_edgesOfPairs, ite_true, edgePriorGeometric_edgesOfPairs]
  rw [hfun]
  have hl : 0 < lb + 1 := by linarith
  have hr0 : 0 ≤ 1 - 1 / (lb + 1) := by rw [sub_nonneg, div_le_one hl]; linarith
  have hr1 : 1 - 1 / (lb + 1) < 1 := by
    have : 0 < 1 / (lb + 1) := by positivity
    linarith
  have hgeo : HasSum (fun m : ℕ => (1 - 1 / (lb + 1)) ^ m * (1 / (lb + 1))) 1 := by
    have := (hasSum_geometric_of_lt_one hr0 hr1).mul_right (1 / (lb + 1))
    rwa [sub_sub_cancel, inv_mul_cancel₀ (by positivity)] at this
  simpa using hasSum_prod_fintype
    (fun _ : GroupPair B => fun m => (1 - 1 / (lb + 1)) ^ m * (1 / (lb + 1)))
    (fun _ m => mul_nonneg (pow_nonneg hr0 _) (by positivity)) (fun _ => 1) (fun _ => hgeo)

/-- **Eq. (57)** (`peixoto2017:eq57`). Each factor `(1 - μ)^m μ`, `μ = 1/(λ̄ + 1)`, of Eq. (57) is
the geometric law of mean `λ̄` on `m ∈ ℕ`. The paper calls the `e_rs` "degree counts" and the
variables "exponential"; they are the edge counts, geometric (discrete) with mean `λ̄`. -/
theorem equation57_mean {lb : ℝ} (hlb : 0 ≤ lb) :
    HasSum (fun m : ℕ => (m : ℝ) * ((1 - 1 / (lb + 1)) ^ m * (1 / (lb + 1)))) lb := by
  have hl : 0 < lb + 1 := by linarith
  have hr0 : 0 ≤ 1 - 1 / (lb + 1) := by rw [sub_nonneg, div_le_one hl]; linarith
  have hr1 : 1 - 1 / (lb + 1) < 1 := by
    have : 0 < 1 / (lb + 1) := by positivity
    linarith
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := 1 - 1 / (lb + 1))
    (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)).mul_right (1 / (lb + 1))
  convert h using 1
  · funext m; ring
  · field_simp; ring

/-! ## Sec. IV: the geometric prior conditioned on the number of edges -/

/-- The probability `P(E | B) = ((B(B+1)/2  E)) λ̄^E / (λ̄ + 1)^{E + B(B+1)/2}` (a negative
binomial law) that the edge counts drawn from the prior of Eq. (57) have `E` edges in total. -/
noncomputable def totalEdgeProb (lb : ℝ) (B E : ℕ) : ℝ :=
  (Nat.multichoose (B * (B + 1) / 2) E : ℝ) * (lb ^ E / (lb + 1) ^ (E + B * (B + 1) / 2))

/-- The number of `ℕ`-valued functions on a finite type with sum `n` (stars and bars). -/
private theorem card_piAntidiag_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) :
    #(piAntidiag (univ : Finset ι) n) = Nat.multichoose (Fintype.card ι) n := by
  have := Finset.card_finsuppAntidiag_nat_eq_multichoose (s := (univ : Finset ι)) n
  rwa [finsuppAntidiag, card_map, card_attach, card_univ] at this

open scoped Classical in
/-- **Sec. IV** (`peixoto2017:sec4:same`). Under the prior of Eq. (57), the probability that the
edge counts have `E` edges, `∑_{rs} e_rs = 2E`, is `P(E | B)` (`totalEdgeProb`). Through the counts
of the pairs of groups, these edge counts are the `((B(B+1)/2  E))` tuples of `B(B+1)/2` counts
with sum `E` (stars and bars), each of probability `λ̄^E / (λ̄ + 1)^{E + B(B+1)/2}` (Eq. (58)). -/
theorem sec4_same_total (lb : ℝ) (E : ℕ) :
    HasSum (fun e : Fin B → Fin B → ℕ =>
        if IsAdj e ∧ ∑ r, ∑ s, e r s = 2 * E then edgePriorGeometric lb e else 0)
      (totalEdgeProb lb B E) := by
  rw [← edgesOfPairs_injective.hasSum_iff
    (fun e he => ite_eq_right fun h => he (exists_edgesOfPairs h.1))]
  set X : ℝ := lb ^ E / (lb + 1) ^ (E + B * (B + 1) / 2) with hX
  have hfun : (fun e : Fin B → Fin B → ℕ =>
      if IsAdj e ∧ ∑ r, ∑ s, e r s = 2 * E then edgePriorGeometric lb e else 0) ∘ edgesOfPairs =
      fun y => if ∑ q, y q = E then X else 0 := by
    funext y
    simp only [Function.comp, isAdj_edgesOfPairs, true_and, sum_edgesOfPairs]
    by_cases h : ∑ q, y q = E
    · rw [ite_eq_left (by rw [h]), ite_eq_left h,
        edgePriorGeometric_eq lb (isAdj_edgesOfPairs y) (by rw [sum_edgesOfPairs, h])]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  rw [hfun]
  have hS : HasSum (fun y : GroupPair B → ℕ => if ∑ q, y q = E then X else 0)
      (∑ y ∈ piAntidiag univ E, if ∑ q, y q = E then X else 0) :=
    hasSum_sum_of_ne_finset_zero fun y hy =>
      ite_eq_right fun h => hy (mem_piAntidiag.mpr ⟨h, fun _ _ => mem_univ _⟩)
  convert hS using 1
  rw [sum_congr rfl fun y hy => ite_eq_left (mem_piAntidiag.mp hy).1, sum_const, nsmul_eq_mul,
    totalEdgeProb, card_piAntidiag_univ, card_groupPair]

/-- **Sec. IV** (`peixoto2017:sec4:same`). Conditioned on the number of edges `E`, the prior of
Eq. (57) is the uniform prior of Eq. (40): `P(e) = P_{(40)}(e | E) P(E | B)`, so that
`P(e) / P(E | B) = P_{(40)}(e | E)` whenever `P(E | B) ≠ 0`. -/
theorem sec4_same_conditional (lb : ℝ) (e : Fin B → Fin B → ℕ) (he : IsAdj e) (E : ℕ)
    (hE : ∑ r, ∑ s, e r s = 2 * E) :
    edgePriorGeometric lb e = edgePriorUniform E e * totalEdgeProb lb B E := by
  have hmc : ((Nat.multichoose (B * (B + 1) / 2) E : ℕ) : ℝ) ≠ 0 := by
    rcases B.eq_zero_or_pos with rfl | hB
    · have : E = 0 := by simpa using hE.symm
      simp [this]
    · have hM : 0 < B * (B + 1) / 2 := by
        have : 2 ≤ B * (B + 1) := by nlinarith
        omega
      rw [Nat.multichoose_eq]
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [edgePriorUniform, ite_eq_left ⟨he, hE⟩, totalEdgeProb, edgePriorGeometric_eq lb he hE]
  field_simp

/-- `∑_{rs} e_rs = 2E` for the edge counts between the groups of a multigraph. -/
private theorem sum_blockEdges {A : Fin N → Fin N → ℕ} (hA : IsAdj A) (b : Fin N → Fin B) :
    ∑ r, ∑ s, blockEdges A b r s = 2 * numEdges A := by
  have h := two_mul_sum_pairs (isAdj_blockEdges hA b) (fun _ _ => 1) (fun _ _ => rfl)
  simp only [one_mul] at h
  rw [← sum_pairs_blockEdges hA b, h]

/-- **Sec. IV** (`peixoto2017:sec4:same`). The marginal likelihood of option 2 is the
microcanonical model of the main text, with the uniform degree prior (Eq. (26)) and the uniform
edge prior (Eq. (40)), times the probability `P(E | B)` of the number of edges. The factor
`P(E | B)` depends on `B` (through `λ̄ = 2E/(B(B+1))` and `B(B+1)/2`), so that the canonical and
microcanonical models assign proportional probabilities to the partitions only among partitions
with the same number of groups. -/
theorem sec4_same (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) :
    marginalOption2 A b =
      likelihood (degree A) (blockEdges A b) b A *
        degreePrior .uniform (blockEdges A b) b (degree A) *
        edgePriorUniform (numEdges A) (blockEdges A b) *
        totalEdgeProb (2 * numEdges A / ((B : ℝ) * (B + 1))) B (numEdges A) := by
  rw [equation56 A hA b hb hE,
    sec4_same_conditional _ _ (isAdj_blockEdges hA b) _ (sum_blockEdges hA b)]
  ring

/-- **Sec. IV** (`peixoto2017:sec4:P1noneq`). The marginal likelihood of option 1 is not that of
option 2, hence not the microcanonical model: for one edge between two nodes in two groups,
`P_1(A | b) = 32/225` and `P_2(A | b) = 27/256`. -/
theorem sec4_P1noneq :
    marginalOption1 (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ) (id : Fin 2 → Fin 2) ≠
      marginalOption2 (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ) (id : Fin 2 → Fin 2) := by
  have hA : IsAdj (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ) := by
    unfold IsAdj
    decide
  have hE : 0 < numEdges (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ) := by decide
  have h1 := equation51 _ hA id Function.surjective_id hE
  have h2 := equation55 _ hA id Function.surjective_id hE
  have hbe : blockEdges (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ) (id : Fin 2 → Fin 2) =
      ![![0, 1], ![1, 0]] := by
    funext r s
    fin_cases r <;> fin_cases s <;> decide
  have hbs : blockSize (id : Fin 2 → Fin 2) = fun _ => 1 := by
    funext r
    fin_cases r <;> decide
  have het : edgeTotal (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ) = fun _ => 1 := by
    funext r
    fin_cases r <;> decide
  have hdeg : degree (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ) = fun _ => 1 := by
    funext r
    fin_cases r <;> decide
  have hnum : numEdges (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℕ) = 1 := by decide
  dsimp only at h1 h2
  rw [hbe, hbs, het, hnum] at h1 h2
  rw [hdeg] at h2
  rw [h1, h2]
  have hIoi0 : Ioi (0 : Fin 2) = {1} := by decide
  have hIoi1 : Ioi (1 : Fin 2) = ∅ := by decide
  simp [Fin.prod_univ_two, hIoi0, hIoi1, xi, hdeg]
  norm_num

/-! ## Eqs. (59)-(60): the ratio of the marginal likelihoods -/

/-- **Eq. (59)** (`peixoto2017:eq59`). The ratio `Λ = P_2(A | b) / P_1(A | b)` of the marginal
likelihoods of option 2 (Eq. (55)) and option 1 (Eq. (51)) for the same partition. -/
noncomputable def lambdaRatio (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) : ℝ :=
  marginalOption2 A b / marginalOption1 A b

/-- A sum over the pairs `s ≤ r` of a symmetric function: the pairs `r < s` and the diagonal. -/
private theorem sum_Iic_eq (f : Fin B → Fin B → ℝ) (hf : ∀ r s, f r s = f s r) :
    ∑ r, ∑ s ∈ Iic r, f r s = (∑ r, ∑ s ∈ Ioi r, f r s) + ∑ r, f r r := by
  have h1 : ∀ r, ∑ s ∈ Iic r, f r s = ∑ s ∈ Iio r, f r s + f r r := by
    intro r
    rw [← Finset.insert_Iio, sum_insert (by simp), add_comm]
  simp only [h1, sum_add_distrib]
  congr 1
  rw [Finset.sum_comm' (t' := univ) (s' := fun s => Ioi s)]
  · exact sum_congr rfl fun s _ => sum_congr rfl fun r _ => hf r s
  · intro r s
    simp

/-- The factor of a pair of groups in the ratio of Eqs. (51) and (55):
`m!/(x + 1)^{m+1} ⋅ ((1 + 1/x)/(1 + 1/λ̄))^m (1 + x)/(1 + λ̄) = m! λ̄^m / (x^m (λ̄ + 1)^{m+1})`. -/
private theorem pair_factor {x L : ℝ} (hx : 0 < x) (hL : 0 < L) (m : ℕ) :
    (m ! : ℝ) / (x + 1) ^ (m + 1) * (((1 + 1 / x) / (1 + 1 / L)) ^ m * ((1 + x) / (1 + L))) =
      (m ! : ℝ) * L ^ m / (x ^ m * (L + 1) ^ (m + 1)) := by
  have key : (1 + 1 / x) / (1 + 1 / L) = ((x + 1) * L) / (x * (L + 1)) := by
    field_simp
  rw [key, div_pow, mul_pow, mul_pow, pow_succ, pow_succ]
  field_simp
  ring

/-- The logarithm of a ratio `P1 Q / P1` with `Q` a product over the pairs of groups of
`((1 + 1/x)/(1 + 1/λ̄))^m (1 + x)/(1 + λ̄)`. -/
private theorem log_ratio_eq {P1 lb : ℝ} (X ε : Fin B → Fin B → ℝ) (m : Fin B → Fin B → ℕ)
    (hm : ∀ r s, ε r s = m r s) (hX : ∀ r s, 0 < X r s) (hXs : ∀ r s, X r s = X s r)
    (hεs : ∀ r s, ε r s = ε s r) (hlb : 0 < lb) (hP1 : P1 ≠ 0) :
    Real.log (P1 * ((∏ r, ∏ s ∈ Ioi r, (((1 + 1 / X r s) / (1 + 1 / lb)) ^ m r s *
        ((1 + X r s) / (1 + lb)))) *
      ∏ r, (((1 + 1 / X r r) / (1 + 1 / lb)) ^ m r r * ((1 + X r r) / (1 + lb)))) / P1) =
      ∑ r, ∑ s ∈ Iic r, (ε r s * (Real.log (1 + 1 / X r s) - Real.log (1 + 1 / lb)) +
        Real.log ((1 + X r s) / (1 + lb))) := by
  rw [mul_div_cancel_left₀ _ hP1, sum_Iic_eq _ (fun r s => by rw [hXs, hεs])]
  have hT : ∀ r s, 0 < ((1 + 1 / X r s) / (1 + 1 / lb)) ^ m r s * ((1 + X r s) / (1 + lb)) := by
    intro r s
    have := hX r s
    positivity
  have hlogT : ∀ r s, Real.log (((1 + 1 / X r s) / (1 + 1 / lb)) ^ m r s *
      ((1 + X r s) / (1 + lb))) = ε r s * (Real.log (1 + 1 / X r s) - Real.log (1 + 1 / lb)) +
        Real.log ((1 + X r s) / (1 + lb)) := by
    intro r s
    have := hX r s
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_div (by positivity) (by positivity), hm]
  rw [Real.log_mul (prod_pos fun r _ => prod_pos fun s _ => hT r s).ne'
      (prod_pos fun r _ => hT r r).ne',
    Real.log_prod fun r _ => (prod_pos fun s _ => hT r s).ne',
    Real.log_prod fun r _ => (hT r r).ne']
  congr 1
  · exact sum_congr rfl fun r _ => by
      rw [Real.log_prod fun s _ => (hT r s).ne']
      exact sum_congr rfl fun s _ => hlogT r s
  · exact sum_congr rfl fun r _ => hlogT r r

/-- **Eq. (60)** (`peixoto2017:eq60`), the exact identity that the approximation of Eq. (60)
comes from. For a multigraph with at least one edge and a partition into nonempty groups, Eqs. (51)
and (55) give
`ln Λ = ∑_{r ≥ s} [ε_rs (ln(1 + 1/x_rs) - ln(1 + 1/λ̄)) + ln((1 + x_rs)/(1 + λ̄))]`, with
`x_rs = p n_r n_s/(1 + δ_rs)`, `ε_rs = e_rs/(1 + δ_rs)`, `p = 2E/N²` and `λ̄ = 2E/(B(B+1))`. When
the `x_rs` and `λ̄` are large, `ln(1 + 1/x) ≈ 1/x`, `ln((1 + x)/(1 + λ̄)) ≈ ln(x/λ̄)` and
`∑_{r ≥ s} ε_rs/λ̄ = E/λ̄ = B(B+1)/2`, which gives the right-hand side of Eq. (60)
(`lnLambdaApprox`). -/
theorem equation60_exact (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hE : 0 < numEdges A) :
    let p : ℝ := 2 * numEdges A / (N : ℝ) ^ 2
    let lb : ℝ := 2 * numEdges A / ((B : ℝ) * (B + 1))
    let x : Fin B → Fin B → ℝ := fun r s =>
      p * blockSize b r * blockSize b s / (if r = s then 2 else 1)
    let ε : Fin B → Fin B → ℝ := fun r s => (blockEdges A b r s : ℝ) / (if r = s then 2 else 1)
    Real.log (lambdaRatio A b) =
      ∑ r, ∑ s ∈ Iic r, (ε r s * (Real.log (1 + 1 / x r s) - Real.log (1 + 1 / lb)) +
        Real.log ((1 + x r s) / (1 + lb))) := by
  intro p lb x ε
  have h1 := equation51 A hA b hb hE
  have h2 := equation55 A hA b hb hE
  dsimp only at h1 h2
  have heA := isAdj_blockEdges hA b
  have hN := natCast_pos_of_numEdges_pos hE
  have hE' : (0 : ℝ) < numEdges A := by exact_mod_cast hE
  have hB : (0 : ℝ) < B := by
    have : 0 < B := Fin.pos (b ⟨0, by exact_mod_cast hN⟩)
    exact_mod_cast this
  have hp : 0 < p := by simp only [p]; positivity
  have hlb : 0 < lb := by simp only [lb]; positivity
  have hn : ∀ r, (0 : ℝ) < blockSize b r := fun r => by
    exact_mod_cast Nat.pos_of_ne_zero (blockSize_ne_zero hb r)
  have hx : ∀ r s, 0 < x r s := fun r s => by
    simp only [x]
    split_ifs <;> exact div_pos (mul_pos (mul_pos hp (hn r)) (hn s)) (by norm_num)
  let m : Fin B → Fin B → ℕ := fun r s =>
    if r = s then blockEdges A b r r / 2 else blockEdges A b r s
  have hεm : ∀ r s, ε r s = m r s := by
    intro r s
    simp only [ε, m]
    split_ifs with h
    · subst h
      rw [Nat.cast_div (even_iff_two_dvd.mp (heA.2 r)) two_ne_zero]
      push_cast
      ring
    · simp
  have hP1 : 0 < marginalOption1 A b := by
    rw [h1]
    have hxi : 0 < xi A := div_pos (prod_pos fun i _ => by positivity)
      (mul_pos (prod_pos fun i _ => prod_pos fun j _ => by positivity)
        (prod_pos fun i _ => doubleFactorial_cast_pos _))
    refine mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hp _) (prod_pos fun r _ => prod_pos
      fun s _ => by positivity)) (prod_pos fun r _ => by positivity)) (prod_pos fun r _ =>
        div_pos (mul_pos (pow_pos (hn r) _) (by positivity)) (by positivity))) hxi
  have hQ : marginalOption2 A b = marginalOption1 A b *
      ((∏ r, ∏ s ∈ Ioi r, (((1 + 1 / x r s) / (1 + 1 / lb)) ^ m r s *
        ((1 + x r s) / (1 + lb)))) *
      ∏ r, (((1 + 1 / x r r) / (1 + 1 / lb)) ^ m r r * ((1 + x r r) / (1 + lb)))) := by
    have hP0 : (0 : ℝ) < 2 * numEdges A / (N : ℝ) ^ 2 := hp
    have hL0 : (0 : ℝ) < 2 * numEdges A / ((B : ℝ) * (B + 1)) := hlb
    rw [h1, h2]
    simp only [x, m, p, lb, ite_true]
    set P : ℝ := 2 * numEdges A / (N : ℝ) ^ 2 with hP_def
    set L : ℝ := 2 * numEdges A / ((B : ℝ) * (B + 1)) with hL_def
    set e := blockEdges A b with he
    set n := blockSize b with hn_def
    set O := ∏ r, ∏ s ∈ Ioi r, ((e r s)! : ℝ) / (P * n r * n s + 1) ^ (e r s + 1) with hO
    set Dg := ∏ r, ((e r r / 2)! : ℝ) / (P * (n r : ℝ) ^ 2 / 2 + 1) ^ (e r r / 2 + 1) with hDg
    set H := ∏ r, (n r : ℝ) ^ edgeTotal e r * ((n r - 1)! : ℝ) / ((edgeTotal e r + n r - 1)! : ℝ)
      with hH
    set Q1 := ∏ r, ∏ s ∈ Ioi r, (((1 + 1 / (P * n r * n s / if r = s then 2 else 1)) /
      (1 + 1 / L)) ^ (if r = s then e r r / 2 else e r s) *
        ((1 + P * n r * n s / if r = s then 2 else 1) / (1 + L))) with hQ1
    set Q2 := ∏ r, (((1 + 1 / (P * n r * n r / 2)) / (1 + 1 / L)) ^ (e r r / 2) *
      ((1 + P * n r * n r / 2) / (1 + L))) with hQ2
    have hn' : ∀ r, (0 : ℝ) < n r := hn
    have hOQ : O * Q1 = (∏ r, ∏ s ∈ Ioi r, ((e r s)! : ℝ)) * (∏ r, ∏ s ∈ Ioi r, L ^ e r s) /
        ((∏ r, ∏ s ∈ Ioi r, (P * n r * n s) ^ e r s) *
          ∏ r, ∏ s ∈ Ioi r, (L + 1) ^ (e r s + 1)) := by
      rw [hO, hQ1]
      simp only [← prod_mul_distrib, ← prod_div_distrib]
      refine prod_congr rfl fun r _ => prod_congr rfl fun s hs => ?_
      have hne : r ≠ s := (mem_Ioi.mp hs).ne
      have hxp : 0 < P * n r * n s := mul_pos (mul_pos hP0 (hn' r)) (hn' s)
      simp only [hne, ite_false, div_one]
      exact pair_factor hxp hL0 _
    have hDQ : Dg * Q2 = (∏ r, ((e r r / 2)! : ℝ)) * (∏ r, L ^ (e r r / 2)) /
        ((∏ r, (P * n r * n r / 2) ^ (e r r / 2)) * ∏ r, (L + 1) ^ (e r r / 2 + 1)) := by
      rw [hDg, hQ2]
      simp only [← prod_mul_distrib, ← prod_div_distrib]
      refine prod_congr rfl fun r _ => ?_
      have hxp : 0 < P * n r * n r / 2 := by have := hn' r; positivity
      rw [show P * (n r : ℝ) ^ 2 / 2 = P * n r * n r / 2 by ring]
      exact pair_factor hxp hL0 _
    have hHs : H = (∏ r, (n r : ℝ) ^ edgeTotal e r) *
        ∏ r, ((n r - 1)! : ℝ) / ((edgeTotal e r + n r - 1)! : ℝ) := by
      rw [hH, ← prod_mul_distrib]
      exact prod_congr rfl fun r _ => by ring
    have hc : P ^ numEdges A * ∏ r, (n r : ℝ) ^ edgeTotal e r =
        (∏ r, ∏ s ∈ Ioi r, (P * n r * n s) ^ e r s) * (∏ r, (P * n r * n r / 2) ^ (e r r / 2)) *
          ∏ r, (2 : ℝ) ^ (e r r / 2) := by
      have hW1 : ∏ r, ∏ s ∈ Ioi r, (P * n r * n s) ^ e r s =
          (∏ r, ∏ s ∈ Ioi r, P ^ e r s) * ((∏ r, ∏ s ∈ Ioi r, (n r : ℝ) ^ e r s) *
            ∏ r, ∏ s ∈ Ioi r, (n s : ℝ) ^ e r s) := by
        simp only [mul_pow, prod_mul_distrib]
        ring
      have hW2 : (∏ r, (P * n r * n r / 2) ^ (e r r / 2)) * ∏ r, (2 : ℝ) ^ (e r r / 2) =
          (∏ r, P ^ (e r r / 2)) * ∏ r, (n r : ℝ) ^ e r r := by
        rw [← prod_mul_distrib, ← prod_mul_distrib]
        refine prod_congr rfl fun r _ => ?_
        obtain ⟨k, hk⟩ := (heA.2 r).two_dvd
        rw [hk, Nat.mul_div_cancel_left k two_pos, div_pow, mul_pow, mul_pow, pow_mul]
        field_simp
        ring
      have hPE : (∏ r, ∏ s ∈ Ioi r, P ^ e r s) * ∏ r, P ^ (e r r / 2) = P ^ numEdges A := by
        simp only [prod_pow_eq_pow_sum, ← pow_add, he, sum_pairs_blockEdges hA b]
      have hNn := prod_pow_degree heA (fun r => (n r : ℝ))
      have hdeg : ∀ r, degree e r = edgeTotal e r := fun r => rfl
      simp only [hdeg] at hNn
      rw [mul_assoc, hW2, hW1, ← hPE, ← hNn]
      ring
    have hd : ∏ r, ((e r r)‼ : ℝ) = (∏ r, (2 : ℝ) ^ (e r r / 2)) * ∏ r, ((e r r / 2)! : ℝ) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun r _ => ?_
      obtain ⟨k, hk⟩ := (heA.2 r).two_dvd
      rw [hk, Nat.mul_div_cancel_left k two_pos, Nat.doubleFactorial_two_mul]
      push_cast
      ring
    have ha : (∏ r, ∏ s ∈ Ioi r, L ^ e r s) * ∏ r, L ^ (e r r / 2) = L ^ numEdges A := by
      simp only [prod_pow_eq_pow_sum, ← pow_add, he, sum_pairs_blockEdges hA b]
    have hb : (∏ r, ∏ s ∈ Ioi r, (L + 1) ^ (e r s + 1)) * ∏ r, (L + 1) ^ (e r r / 2 + 1) =
        (L + 1) ^ (numEdges A + B * (B + 1) / 2) := by
      have hU : (∏ r, ∏ s ∈ Ioi r, (L + 1) ^ (e r s + 1)) * ∏ r, (L + 1) ^ (e r r / 2 + 1) =
          ((∏ r, ∏ s ∈ Ioi r, (L + 1) ^ e r s) * ∏ r, (L + 1) ^ (e r r / 2)) *
            ((∏ r : Fin B, ∏ _s ∈ Ioi r, (L + 1)) * ∏ _r : Fin B, (L + 1)) := by
        simp only [pow_succ, prod_mul_distrib]
        ring
      have hQ' : (∏ r, ∏ s ∈ Ioi r, (L + 1) ^ e r s) * ∏ r, (L + 1) ^ (e r r / 2) =
          (L + 1) ^ numEdges A := by
        simp only [prod_pow_eq_pow_sum, ← pow_add, he, sum_pairs_blockEdges hA b]
      have hR' : (∏ r : Fin B, ∏ _s ∈ Ioi r, (L + 1)) * ∏ _r : Fin B, (L + 1) =
          (L + 1) ^ (B * (B + 1) / 2) := by
        simp only [prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, ← pow_add,
          sum_card_Ioi_add]
      rw [hU, hQ', hR', pow_add]
    have hW1 : (∏ r, ∏ s ∈ Ioi r, (P * n r * n s) ^ e r s) ≠ 0 :=
      (prod_pos fun r _ => prod_pos fun s _ =>
        pow_pos (mul_pos (mul_pos hP0 (hn' r)) (hn' s)) _).ne'
    have hW2 : (∏ r, (P * n r * n r / 2) ^ (e r r / 2)) ≠ 0 :=
      (prod_pos fun r _ => pow_pos (by have := hn' r; positivity) _).ne'
    have hU1 : (∏ r, ∏ s ∈ Ioi r, (L + 1) ^ (e r s + 1)) ≠ 0 :=
      (prod_pos fun r _ => prod_pos fun s _ => by positivity).ne'
    have hU2 : (∏ r, (L + 1) ^ (e r r / 2 + 1)) ≠ 0 := (prod_pos fun r _ => by positivity).ne'
    have hD : (∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ) ≠ 0 :=
      mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => by positivity)
        (prod_ne_zero_iff.mpr fun i _ => (doubleFactorial_cast_pos _).ne')
    rw [show P ^ numEdges A * O * Dg * H * xi A * (Q1 * Q2) =
        (P ^ numEdges A * ∏ r, (n r : ℝ) ^ edgeTotal e r) * (O * Q1) * (Dg * Q2) *
          (∏ r, ((n r - 1)! : ℝ) / ((edgeTotal e r + n r - 1)! : ℝ)) * xi A by rw [hHs]; ring,
      hc, hOQ, hDQ, xi, hd, ← ha, ← hb]
    field_simp
    ring_nf
    exact (mul_inv_cancel₀ (prod_ne_zero_iff.mpr fun r _ => by
      have := hn' r
      positivity)).symm
  rw [lambdaRatio, hQ]
  exact log_ratio_eq x ε m hεm hx (fun r s => by simp only [x, eq_comm (a := r)]; ring)
    (fun r s => by simp only [ε, eq_comm (a := r), heA.1 r s]) hlb hP1.ne'

/-! ## Eqs. (60)-(62): the approximate log-ratio of the marginal likelihoods -/

/-- The right-hand side of Eq. (60), the approximation of the log-ratio
`ln Λ = ln P_2(A | b) - ln P_1(A | b)` for `N ≫ B²`:
`∑_{r ≥ s} [e_rs/(p n_r n_s) - ln((1 + δ_rs) N² / (B(B+1) n_r n_s)) - 1]` with `p = 2E/N²`, for
real group sizes `n` and edge counts `e`. -/
noncomputable def lnLambdaApprox {B : ℕ} (N E : ℝ) (n : Fin B → ℝ) (e : Fin B → Fin B → ℝ) :
    ℝ :=
  let p : ℝ := 2 * E / N ^ 2
  ∑ r, ∑ s ∈ Iic r, (e r s / (p * n r * n s) -
    Real.log ((if r = s then 2 else 1) * N ^ 2 / ((B : ℝ) * (B + 1) * n r * n s)) - 1)

/-- The edge counts of the planted partition model (Peixoto 2017, Eq. (61)),
`e_rs = 2E [c/B δ_rs + (1 - c)/(B(B - 1)) (1 - δ_rs)]`, with assortativity `c`. -/
noncomputable def assortativePlantedEdges (B : ℕ) (E c : ℝ) (r s : Fin B) : ℝ :=
  if r = s then 2 * E * (c / B) else 2 * E * ((1 - c) / ((B : ℝ) * ((B : ℝ) - 1)))

/-- `ln(eB/(B + 1)) = 1 - ln(1 + 1/B)` for `B ≥ 1`. -/
private theorem log_exp_mul_div (hB : 1 ≤ B) :
    Real.log (Real.exp 1 * B / (B + 1)) = 1 - Real.log (1 + 1 / B) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [show Real.exp 1 * B / (B + 1) = Real.exp 1 / (1 + 1 / B) by field_simp,
    Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp]

/-- `1/(B + 1) < ln(1 + 1/B) ≤ 1/B` for `B ≥ 1`, from `ln x ≤ x - 1`, strict for `x ≠ 1`. -/
private theorem log_one_add_inv_bounds (hB : 1 ≤ B) :
    1 / ((B : ℝ) + 1) < Real.log (1 + 1 / B) ∧ Real.log (1 + 1 / B) ≤ 1 / B := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨?_, ?_⟩
  · have h := Real.log_lt_sub_one_of_pos (x := (1 + 1 / (B : ℝ))⁻¹) (by positivity)
      (by rw [Ne, inv_eq_one]; intro h; have : (1 : ℝ) / B = 0 := by linarith
          exact (by positivity : (0:ℝ) < 1 / B).ne' this)
    rw [Real.log_inv] at h
    have : (1 + 1 / (B : ℝ))⁻¹ - 1 = -(1 / ((B : ℝ) + 1)) := by field_simp; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (x := 1 + 1 / (B : ℝ)) (by positivity)
    linarith

/-- A sum over the pairs `s ≤ r` of a function that takes the value `D` on the diagonal and `O`
off it: `B D + (B(B-1)/2) O`. -/
private theorem sum_Iic_ite (D O : ℝ) :
    ∑ r : Fin B, ∑ s ∈ Iic r, (if r = s then D else O) = B * D + B * (B - 1) / 2 * O := by
  have h1 : ∀ r : Fin B, ∑ s ∈ Iic r, (if r = s then D else O) = D + (r : ℕ) * O := by
    intro r
    have : ∀ s, (if r = s then D else O) = O + (if r = s then D - O else 0) := by
      intro s; split_ifs <;> ring
    simp only [this, sum_add_distrib, sum_const, Fin.card_Iic, nsmul_eq_mul, sum_ite_eq,
      mem_Iic, le_refl, ite_true]
    push_cast; ring
  simp only [h1, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_mul]
  have h2 : (∑ i : Fin B, ((i : ℕ) : ℝ)) * 2 = B * (B - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) B]
    rcases B.eq_zero_or_pos with rfl | hB
    · simp
    · have := Finset.sum_range_id_mul_two B
      have h' : ((∑ i ∈ range B, i : ℕ) : ℝ) * 2 = B * ((B - 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast [Nat.cast_sub hB] at h'
      exact h'
  linear_combination O / 2 * h2

/-- **Eq. (62)** (`peixoto2017:eq62`). For `B ≥ 2` equal groups `n_r = N/B` and the planted edge
counts of Eq. (61), the right-hand side of Eq. (60) is
`B²(c + 1)/2 - (B(B+1)/2) ln(eB/(B + 1)) - B ln 2`, independently of `N` and `E`. -/
theorem equation62 {B : ℕ} (hB : 2 ≤ B) {N E : ℝ} (hN : N ≠ 0) (hE : E ≠ 0) (c : ℝ) :
    lnLambdaApprox N E (fun _ : Fin B => N / B) (assortativePlantedEdges B E c) =
      (B : ℝ) ^ 2 * (c + 1) / 2 -
        (B : ℝ) * (B + 1) / 2 * Real.log (Real.exp 1 * B / (B + 1)) - B * Real.log 2 := by
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hB1 : (B : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hB2 : (B : ℝ) + 1 ≠ 0 := by positivity
  set L := Real.log (B / (B + 1)) with hL
  have hterm : ∀ r s : Fin B,
      assortativePlantedEdges B E c r s / (2 * E / N ^ 2 * (N / B) * (N / B)) -
        Real.log ((if r = s then 2 else 1) * N ^ 2 / ((B : ℝ) * (B + 1) * (N / B) * (N / B))) - 1 =
      if r = s then c * B - (Real.log 2 + L) - 1 else (1 - c) * B / (B - 1) - L - 1 := by
    intro r s
    by_cases h : r = s
    · simp only [assortativePlantedEdges, h, ite_true]
      rw [show (2 : ℝ) * N ^ 2 / ((B : ℝ) * (B + 1) * (N / B) * (N / B)) = 2 * (B / (B + 1)) by
        field_simp, Real.log_mul two_ne_zero (by positivity)]
      congr 2
      field_simp
    · simp only [assortativePlantedEdges, h, ite_false]
      rw [show (1 : ℝ) * N ^ 2 / ((B : ℝ) * (B + 1) * (N / B) * (N / B)) = B / (B + 1) by
        field_simp]
      congr 2
      field_simp
  unfold lnLambdaApprox
  simp only [hterm, sum_Iic_ite]
  rw [show Real.exp 1 * B / (B + 1) = Real.exp 1 * (B / (B + 1)) by ring,
    Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, ← hL]
  field_simp
  ring

/-- The right-hand side of Eq. (62), `B²(c + 1)/2 - (B(B+1)/2) ln(eB/(B + 1)) - B ln 2`: the
right-hand side of Eq. (60) for the planted partition with `B` equal groups and assortativity `c`
(`equation62`). -/
noncomputable def lnLambdaPlanted (B : ℕ) (c : ℝ) : ℝ :=
  (B : ℝ) ^ 2 * (c + 1) / 2 - (B : ℝ) * (B + 1) / 2 * Real.log (Real.exp 1 * B / (B + 1)) -
    B * Real.log 2

/-- The assortativity `c*(B) = (1 + 2 ln 2 - (B + 1) ln(1 + 1/B)) / B` at which the right-hand
side of Eq. (62) vanishes. For `B ≫ 1`, `c*(B) ≈ (2 ln 2)/B`, the threshold that the paper
states. -/
noncomputable def cStar (B : ℕ) : ℝ :=
  (1 + 2 * Real.log 2 - (B + 1) * Real.log (1 + 1 / B)) / B

/-- **Sec. IV** (`peixoto2017:sec4:threshold`). For `B ≥ 1` groups, the right-hand side of
Eq. (62) is affine in the assortativity `c`, with slope `B²/2`, hence increasing, and it is
positive, favouring option 2, exactly when `c > c*(B)`. -/
theorem sec4_threshold (hB : 1 ≤ B) :
    (∀ c, lnLambdaPlanted B c = lnLambdaPlanted B 0 + (B : ℝ) ^ 2 / 2 * c) ∧
      StrictMono (lnLambdaPlanted B) ∧ ∀ c, 0 < lnLambdaPlanted B c ↔ cStar B < c := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 : ∀ c, lnLambdaPlanted B c = lnLambdaPlanted B 0 + (B : ℝ) ^ 2 / 2 * c := by
    intro c; unfold lnLambdaPlanted; ring
  have hpos : (0 : ℝ) < (B : ℝ) ^ 2 / 2 := by positivity
  have h0 : lnLambdaPlanted B 0 = -((B : ℝ) ^ 2 / 2 * cStar B) := by
    unfold lnLambdaPlanted cStar
    rw [log_exp_mul_div hB]
    field_simp
    ring
  refine ⟨h1, fun a b hab => ?_, fun c => ?_⟩
  · rw [h1 a, h1 b]; nlinarith
  · rw [h1 c, h0]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-- **Sec. IV** (`peixoto2017:sec4:orderB2`). For `c ≤ 1`, the right-hand side of Eq. (62) is at
most `B²`: on the range `c ∈ (c*(B), 1]` where option 2 is favoured, `ln Λ = O(B²)`. -/
theorem sec4_orderB2 (B : ℕ) {c : ℝ} (hc : c ≤ 1) : lnLambdaPlanted B c ≤ (B : ℝ) ^ 2 := by
  rcases B.eq_zero_or_pos with rfl | hB
  · simp [lnLambdaPlanted]
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  obtain ⟨-, hℓ⟩ := log_one_add_inv_bounds hB
  unfold lnLambdaPlanted
  rw [log_exp_mul_div hB]
  have hBℓ : (B : ℝ) * Real.log (1 + 1 / B) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hℓ
    linarith [mul_comm (B : ℝ) (Real.log (1 + 1 / B))]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hBℓ (by positivity : (0 : ℝ) ≤ B + 1),
    mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ B ^ 2)]

/-- **Sec. IV** (`peixoto2017:sec4:threshold`). The paper's sufficient condition holds exactly: for
every `B ≥ 1`, `c > 2 ln 2 / B` makes the right-hand side of Eq. (62) positive, since
`c*(B) < 2 ln 2 / B` (because `(B + 1) ln(1 + 1/B) > 1`). -/
theorem sec4_threshold_printed {B : ℕ} (hB : 1 ≤ B) {c : ℝ} (hc : 2 * Real.log 2 / B < c) :
    0 < lnLambdaPlanted B c := by
  rw [(sec4_threshold hB).2.2]
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨hℓ, -⟩ := log_one_add_inv_bounds hB
  refine lt_trans ?_ hc
  unfold cStar
  rw [div_lt_div_iff_of_pos_right hB']
  rw [div_lt_iff₀ (by positivity)] at hℓ
  linarith [mul_comm (Real.log (1 + 1 / B)) ((B : ℝ) + 1)]

/-- **Sec. IV** (`peixoto2017:sec4:orderB2`). The right-hand side of Eq. (62) is at least
`B² c / 2 - B ln 2`, so that for a fixed `c > 0` it grows like `B²` (with `sec4_orderB2`, between
`B² c / 2 - B ln 2` and `B²`). -/
theorem sec4_orderB2_lower (B : ℕ) (c : ℝ) :
    (B : ℝ) ^ 2 * c / 2 - B * Real.log 2 ≤ lnLambdaPlanted B c := by
  rcases B.eq_zero_or_pos with rfl | hB
  · simp [lnLambdaPlanted]
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨hℓ, -⟩ := log_one_add_inv_bounds hB
  rw [div_lt_iff₀ (by positivity)] at hℓ
  unfold lnLambdaPlanted
  rw [log_exp_mul_div hB]
  nlinarith [mul_comm (Real.log (1 + 1 / B)) ((B : ℝ) + 1)]

/-- **Sec. IV** (`peixoto2017:sec4:random`). For equal groups `n_r = N/B` and the fully random
edge counts `e_rs = p n_r n_s`, the right-hand side of Eq. (60) is
`-B ln 2 + (B(B+1)/2) ln(1 + 1/B)`. -/
theorem sec4_random {B : ℕ} {N E : ℝ} (hN : N ≠ 0) (hE : E ≠ 0) :
    lnLambdaApprox N E (fun _ : Fin B => N / B)
        (fun _ _ => 2 * E / N ^ 2 * (N / B) * (N / B)) =
      -(B * Real.log 2) + (B : ℝ) * (B + 1) / 2 * Real.log (1 + 1 / B) := by
  rcases B.eq_zero_or_pos with rfl | hB
  · simp [lnLambdaApprox]
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  set ℓ := Real.log (1 + 1 / B) with hℓ
  have hL : Real.log (B / (B + 1)) = -ℓ := by
    rw [hℓ, ← Real.log_inv]; congr 1; field_simp
  have hterm : ∀ r s : Fin B,
      2 * E / N ^ 2 * (N / B) * (N / B) / (2 * E / N ^ 2 * (N / B) * (N / B)) -
        Real.log ((if r = s then 2 else 1) * N ^ 2 / ((B : ℝ) * (B + 1) * (N / B) * (N / B))) - 1 =
      if r = s then ℓ - Real.log 2 else ℓ := by
    intro r s
    rw [div_self (by positivity)]
    by_cases h : r = s
    · simp only [h, ite_true]
      rw [show (2 : ℝ) * N ^ 2 / ((B : ℝ) * (B + 1) * (N / B) * (N / B)) = 2 * (B / (B + 1)) by
        field_simp, Real.log_mul two_ne_zero (by positivity), hL]
      ring
    · simp only [h, ite_false]
      rw [show (1 : ℝ) * N ^ 2 / ((B : ℝ) * (B + 1) * (N / B) * (N / B)) = B / (B + 1) by
        field_simp, hL]
      ring
  unfold lnLambdaApprox
  simp only [hterm, sum_Iic_ite]
  ring

/-- **Sec. IV** (`peixoto2017:sec4:random`). The paper states that for equal groups, `B ≫ 1` and
`e_rs = p n_r n_s`, `ln Λ → -B ln 2`, which is false for the right-hand side of Eq. (60) that it
is derived from: its excess over `-B ln 2`, `(B(B+1)/2) ln(1 + 1/B)`, tends to `+∞` (it is
`B/2 + O(1)`). -/
theorem sec4_random_printed_false {N E : ℝ} (hN : N ≠ 0) (hE : E ≠ 0) :
    Tendsto (fun B : ℕ => lnLambdaApprox N E (fun _ : Fin B => N / B)
        (fun _ _ => 2 * E / N ^ 2 * (N / B) * (N / B)) - -(B * Real.log 2)) atTop atTop := by
  simp only [sec4_random hN hE, sub_neg_eq_add]
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [eventually_ge_atTop 1] with B hB
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨hℓ, -⟩ := log_one_add_inv_bounds hB
  rw [div_lt_iff₀ (by positivity)] at hℓ
  nlinarith [mul_comm (Real.log (1 + 1 / B)) ((B : ℝ) + 1)]

/-- **Sec. IV** (`peixoto2017:sec4:random`). For equal groups `n_r = N/B` and the fully random
edge counts `e_rs = p n_r n_s`, the right-hand side of Eq. (60) divided by `B` tends to
`1/2 - ln 2` as `B → ∞`. The paper states that `ln Λ → -B ln 2`, whose ratio to `B` would tend to
`-ln 2`; this is the correct form. -/
theorem sec4_random_limit {N E : ℝ} (hN : N ≠ 0) (hE : E ≠ 0) :
    Tendsto (fun B : ℕ => lnLambdaApprox N E (fun _ : Fin B => N / B)
        (fun _ _ => 2 * E / N ^ 2 * (N / B) * (N / B)) / B) atTop (nhds (1 / 2 - Real.log 2)) := by
  simp only [sec4_random hN hE]
  have hup : Tendsto (fun B : ℕ => 1 / 2 - Real.log 2 + (1 / 2) / (B : ℝ)) atTop
      (nhds (1 / 2 - Real.log 2)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).const_add (1 / 2 - Real.log 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with B hB
    have hB' : (0 : ℝ) < B := by exact_mod_cast hB
    obtain ⟨hℓ, -⟩ := log_one_add_inv_bounds hB
    rw [div_lt_iff₀ (by positivity)] at hℓ
    rw [le_div_iff₀ hB']
    nlinarith [mul_comm (Real.log (1 + 1 / B)) ((B : ℝ) + 1)]
  · filter_upwards [eventually_ge_atTop 1] with B hB
    have hB' : (0 : ℝ) < B := by exact_mod_cast hB
    obtain ⟨-, hℓ⟩ := log_one_add_inv_bounds hB
    rw [le_div_iff₀ hB'] at hℓ
    rw [div_le_iff₀ hB']
    have : (1 / 2 - Real.log 2 + 1 / 2 / (B : ℝ)) * B = (1 / 2 - Real.log 2) * B + 1 / 2 := by
      field_simp
    rw [this]
    nlinarith [mul_comm (Real.log (1 + 1 / B)) ((B : ℝ))]

/-- **Sec. IV** (`peixoto2017:sec4:randomc`). At `c = 1/B`, the planted edge counts of Eq. (61)
are the fully random ones, `e_rs = p n_r n_s` with `p = 2E/N²` and `n_r = N/B`. -/
theorem sec4_randomc {B : ℕ} {N : ℝ} (hN : N ≠ 0) (E : ℝ) (r s : Fin B) :
    assortativePlantedEdges B E (1 / B) r s = 2 * E / N ^ 2 * (N / B) * (N / B) := by
  have hB0 : (B : ℝ) ≠ 0 := by have := r.pos; positivity
  by_cases h : r = s
  · simp only [assortativePlantedEdges, h, ite_true]
    field_simp
  · have hB1 : (B : ℝ) - 1 ≠ 0 := by
      intro h1
      have : B = 1 := by exact_mod_cast (by linarith : (B : ℝ) = 1)
      subst this
      exact h (Subsingleton.elim r s)
    simp only [assortativePlantedEdges, h, ite_false]
    field_simp

end Peixoto2017
