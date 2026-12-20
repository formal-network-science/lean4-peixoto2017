module

public import Peixoto2017.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Peixoto2017.Model

/-! # Peixoto 2017, Sec. VII: model comparison

The model classes are the variants of the hierarchical model by their prior of the degrees
(`DegreePriorKind`: the NDC-SBM, the DC-SBM with the uniform degree prior and with the degree
prior of Eqs. (27)-(29)), with a prior `P(H)` over them. A state is a nested partition: the number
`B` of groups at the bottom, the bottom partition and the hierarchy above it. This file states the
posterior odds of two fits (Eq. (81)), the evidence and the posterior odds of two model classes
(Eqs. (82)-(83)), the decomposition of the log-evidence (Eqs. (84)-(86)), and the case of a
posterior concentrated on one partition. -/

@[expose] public section

namespace Peixoto2017

open Finset
open scoped Nat

variable {N : ℕ}

/-- The evidence `P(A | H) = ∑_{{b_l}} P(A, {b_l} | H)` of the model class `H` (Peixoto 2017,
Eq. (82)), the sum of the joint of the hierarchical model over the nested states. -/
noncomputable def modelEvidence (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ) : ℝ :=
  ∑' x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B, nestedJoint kind E A x.2.1 x.2.2

/-- The probability `P(A) = ∑_H P(A | H) P(H)` of the network over the model classes, with the
prior `P(H)` of the classes. -/
noncomputable def classMarginal (prior : DegreePriorKind → ℝ) (E : ℕ)
    (A : Fin N → Fin N → ℕ) : ℝ :=
  ∑' kind, prior kind * modelEvidence kind E A

/-- The joint posterior `P({b_l}, H | A) = P(A, {b_l} | H) P(H) / P(A)` of a nested partition and
a model class (Peixoto 2017, Sec. VII). -/
noncomputable def jointClassPosterior (prior : DegreePriorKind → ℝ) (E : ℕ)
    (A : Fin N → Fin N → ℕ) (kind : DegreePriorKind)
    (x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B) : ℝ :=
  nestedJoint kind E A x.2.1 x.2.2 * prior kind / classMarginal prior E A

/-- The description length `Σ = -log₂ P(A, {b_l} | H)` of a nested partition in the model class
`H`, in bits (Peixoto 2017, Eqs. (11)-(12)). -/
noncomputable def nestedDescriptionLength (kind : DegreePriorKind) (E : ℕ)
    (A : Fin N → Fin N → ℕ) (x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B) : ℝ :=
  -Real.logb 2 (nestedJoint kind E A x.2.1 x.2.2)

/-- The posterior odds `Λ_1 = P({b_l}, H | A) / P({b_l}', H' | A)` of two fits, each a nested
partition in a model class (Peixoto 2017, Eq. (81), first line). -/
noncomputable def lambdaOne (prior : DegreePriorKind → ℝ) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (kind₁ : DegreePriorKind) (x₁ : (B : ℕ) × (Fin N → Fin B) × Hierarchy B)
    (kind₂ : DegreePriorKind) (x₂ : (B : ℕ) × (Fin N → Fin B) × Hierarchy B) : ℝ :=
  jointClassPosterior prior E A kind₁ x₁ / jointClassPosterior prior E A kind₂ x₂

/-- **Eq. (81)** (`peixoto2017:eq:lambda1`), second line. The posterior odds of two fits are the
ratio of their joints times the ratio of the priors of the model classes. -/
theorem equation81 (prior : DegreePriorKind → ℝ) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (kind₁ : DegreePriorKind) (x₁ : (B : ℕ) × (Fin N → Fin B) × Hierarchy B)
    (kind₂ : DegreePriorKind) (x₂ : (B : ℕ) × (Fin N → Fin B) × Hierarchy B)
    (hA : classMarginal prior E A ≠ 0) :
    lambdaOne prior E A kind₁ x₁ kind₂ x₂ =
      nestedJoint kind₁ E A x₁.2.1 x₁.2.2 / nestedJoint kind₂ E A x₂.2.1 x₂.2.2 *
        (prior kind₁ / prior kind₂) := by
  rw [lambdaOne, jointClassPosterior, jointClassPosterior, div_div_div_cancel_right₀ hA,
    mul_div_mul_comm]

/-- **Eq. (81)** (`peixoto2017:eq:lambda1`), third line. When the two model classes are equally
likely a priori, the posterior odds of two fits of positive probability are `Λ_1 = 2^{-ΔΣ}`, with
`ΔΣ = Σ_1 - Σ_2` the difference of their description lengths. -/
theorem equation81_descriptionLength (prior : DegreePriorKind → ℝ) (E : ℕ)
    (A : Fin N → Fin N → ℕ)
    (kind₁ : DegreePriorKind) (x₁ : (B : ℕ) × (Fin N → Fin B) × Hierarchy B)
    (kind₂ : DegreePriorKind) (x₂ : (B : ℕ) × (Fin N → Fin B) × Hierarchy B)
    (hA : classMarginal prior E A ≠ 0) (hprior : prior kind₁ = prior kind₂)
    (hprior₀ : prior kind₁ ≠ 0) (h₁ : 0 < nestedJoint kind₁ E A x₁.2.1 x₁.2.2)
    (h₂ : 0 < nestedJoint kind₂ E A x₂.2.1 x₂.2.2) :
    lambdaOne prior E A kind₁ x₁ kind₂ x₂ =
      (2 : ℝ) ^ (-(nestedDescriptionLength kind₁ E A x₁ - nestedDescriptionLength kind₂ E A x₂)) := by
  rw [equation81 prior E A kind₁ x₁ kind₂ x₂ hA, hprior, div_self (hprior ▸ hprior₀), mul_one]
  have hΔ : -(nestedDescriptionLength kind₁ E A x₁ - nestedDescriptionLength kind₂ E A x₂) =
      Real.logb 2 (nestedJoint kind₁ E A x₁.2.1 x₁.2.2) -
        Real.logb 2 (nestedJoint kind₂ E A x₂.2.1 x₂.2.2) := by
    simp only [nestedDescriptionLength]
    ring
  rw [hΔ, Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) h₁,
    Real.rpow_logb two_pos (by norm_num) h₂]

/-- The posterior `P(H | A) = P(A | H) P(H) / P(A)` of a model class. -/
noncomputable def classPosterior (prior : DegreePriorKind → ℝ) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (kind : DegreePriorKind) : ℝ :=
  prior kind * modelEvidence kind E A / classMarginal prior E A

/-- The posterior odds `Λ_2 = P(H | A) / P(H' | A)` of two model classes (Peixoto 2017, Eq. (83),
first equality). -/
noncomputable def lambdaTwo (prior : DegreePriorKind → ℝ) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (kind₁ kind₂ : DegreePriorKind) : ℝ :=
  classPosterior prior E A kind₁ / classPosterior prior E A kind₂

/-- **Eq. (83)** (`peixoto2017:eq:lambda2`). The posterior odds of two model classes are the ratio
of their evidences (Eq. (82)) times the ratio of their priors; with equal priors, the Bayes
factor. -/
theorem equation83 (prior : DegreePriorKind → ℝ) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (kind₁ kind₂ : DegreePriorKind) (hA : classMarginal prior E A ≠ 0) :
    lambdaTwo prior E A kind₁ kind₂ =
      modelEvidence kind₁ E A / modelEvidence kind₂ E A * (prior kind₁ / prior kind₂) := by
  rw [lambdaTwo, classPosterior, classPosterior, div_div_div_cancel_right₀ hA, mul_div_mul_comm,
    mul_comm]

/-- **Eqs. (84)-(86)** (`peixoto2017:eq:free-energy`). For a nonnegative joint `P` on a set of
states, finite or infinite, with a positive sum `S` (the evidence) and the posterior `q = P / S`,
the log-evidence `ln S` is the posterior average of `ln P - ln q`, exactly: each term is
`q ln P - q ln q = q ln S`, the identity that the paper says holds exactly, and the states of joint
zero contribute nothing (`Real.log 0 = 0` and `q = 0` there). This form covers the hierarchical
model, whose nested states are infinitely many (a level that relabels the groups can be inserted
any number of times, as in `equation75_not_summable`). -/
theorem equation84_hasSum {ι : Type*} (P : ι → ℝ) (hP : ∀ i, 0 ≤ P i) {S : ℝ} (hS : HasSum P S)
    (hS0 : 0 < S) :
    HasSum (fun i => P i / S * Real.log (P i) - P i / S * Real.log (P i / S)) (Real.log S) := by
  -- with `q_i = P_i / S`, each term is `q_i ln P_i - q_i (ln P_i - ln S) = q_i ln S`
  have hterm : ∀ i, P i / S * Real.log (P i) - P i / S * Real.log (P i / S) =
      P i / S * Real.log S := by
    intro i
    rcases (hP i).eq_or_lt with h | h
    · rw [← h]
      simp
    · rw [Real.log_div h.ne' hS0.ne']
      ring
  simp only [hterm]
  simpa only [div_self hS0.ne', one_mul] using (hS.div_const S).mul_right (Real.log S)

/-- **Eqs. (84)-(86)** (`peixoto2017:eq:free-energy`). The log-evidence `ln ∑' P` is the average
log-joint `∑' q ln P` plus the entropy `-∑' q ln q` of the posterior `q = P / ∑' P`, for a
nonnegative joint `P` on a set of states, finite or infinite, with a positive sum, and a posterior
of finite entropy (the terms `q ln q` summable; the average log-joint is then summable too). This
is the split of `equation84_hasSum` into the two sums of Eq. (84). -/
theorem equation84_tsum {ι : Type*} (P : ι → ℝ) (hP : ∀ i, 0 ≤ P i) (hS : 0 < ∑' i, P i)
    (hH : Summable fun i => P i / (∑' j, P j) * Real.log (P i / ∑' j, P j)) :
    Real.log (∑' i, P i) =
      ∑' i, P i / (∑' j, P j) * Real.log (P i) -
        ∑' i, P i / (∑' j, P j) * Real.log (P i / ∑' j, P j) := by
  have hsum : Summable P := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h] at hS
    exact lt_irrefl 0 hS
  have h84 := equation84_hasSum P hP hsum.hasSum hS
  -- the average log-joint is the sum of the two summable families `q ln P - q ln q` and `q ln q`
  have havg : Summable fun i => P i / (∑' j, P j) * Real.log (P i) := by
    simpa only [sub_add_cancel] using h84.summable.add hH
  rw [← h84.tsum_eq, havg.tsum_sub hH]

/-- **Eqs. (84)-(86)** (`peixoto2017:eq:free-energy`), over a finite set of states. With
`q = P / ∑ P` the posterior, the log-evidence `ln ∑ P` is the average log-joint `∑ q ln P` plus the
entropy `-∑ q ln q`, exactly. The joint `P` is nonnegative with a positive sum, the evidence
`P(A) > 0` that defines the posterior; the states of joint zero contribute nothing
(`Real.log 0 = 0` and `q = 0` there). The case of a finite set of states of `equation84_hasSum`;
the evidence of the hierarchical model is a sum over infinitely many nested states, which
`equation84_tsum` covers. -/
theorem equation84 {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ i, 0 ≤ P i)
    (hS : 0 < ∑ i, P i) :
    Real.log (∑ i, P i) =
      ∑ i, P i / (∑ j, P j) * Real.log (P i) -
        ∑ i, P i / (∑ j, P j) * Real.log (P i / ∑ j, P j) := by
  rw [← sum_sub_distrib]
  exact (equation84_hasSum P hP (hasSum_fintype P) hS).unique (hasSum_fintype _)

/-- The posterior `q({b_l}) = P(A, {b_l} | H) / P(A | H)` of the nested partitions within the
model class `H` (Peixoto 2017, Eq. (87)). -/
noncomputable def partitionPosterior (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B) : ℝ :=
  nestedJoint kind E A x.2.1 x.2.2 / modelEvidence kind E A

/-- The entropy `H({b_l}) = -∑ q ln q` of the posterior of the nested partitions within the model
class `H` (Peixoto 2017, Eq. (89)). -/
noncomputable def posteriorEntropy (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ) :
    ℝ :=
  -∑' x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B,
    partitionPosterior kind E A x * Real.log (partitionPosterior kind E A x)

/-! ### Nonnegativity of the joint -/

private theorem nestedJoint_nonneg {B : ℕ} (kind : DegreePriorKind) (E : ℕ)
    (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (h : Hierarchy B) :
    0 ≤ nestedJoint kind E A b h := by
  unfold nestedJoint
  exact mul_nonneg (mul_nonneg (mul_nonneg (likelihood_nonneg _ _ _ _)
    (degreePrior_nonneg _ _ _ _)) (partitionPrior_nonneg _)) (hierarchyPrior_nonneg E _ h)

private theorem modelEvidence_nonneg (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ) :
    0 ≤ modelEvidence kind E A :=
  tsum_nonneg fun y => nestedJoint_nonneg kind E A y.2.1 y.2.2

/-- A posterior equal to one at the nested partition `x` is the point mass at `x`: the evidence is
positive, and the posterior, nonnegative and summing to one over the nested partitions, vanishes
at every other one. -/
private theorem pointMass (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B) (hx : partitionPosterior kind E A x = 1) :
    0 < modelEvidence kind E A ∧ ∀ y, y ≠ x → partitionPosterior kind E A y = 0 := by
  have hZ : modelEvidence kind E A ≠ 0 := fun h => by
    rw [partitionPosterior, h, div_zero] at hx
    exact zero_ne_one hx
  have hsum : Summable fun y : (B : ℕ) × (Fin N → Fin B) × Hierarchy B =>
      nestedJoint kind E A y.2.1 y.2.2 := by
    by_contra hns
    exact hZ (tsum_eq_zero_of_not_summable hns)
  have hq0 : ∀ y, 0 ≤ partitionPosterior kind E A y := fun y =>
    div_nonneg (nestedJoint_nonneg kind E A y.2.1 y.2.2) (modelEvidence_nonneg kind E A)
  -- the posterior sums to one
  have hq : HasSum (partitionPosterior kind E A) 1 := by
    have := hsum.hasSum.div_const (modelEvidence kind E A)
    rwa [show (∑' y : (B : ℕ) × (Fin N → Fin B) × Hierarchy B,
      nestedJoint kind E A y.2.1 y.2.2) = modelEvidence kind E A from rfl, div_self hZ] at this
  refine ⟨lt_of_le_of_ne (modelEvidence_nonneg kind E A) (Ne.symm hZ), fun y hy => ?_⟩
  -- `q x + q y ≤ ∑' q = 1 = q x`
  classical
  have hle := hq.summable.sum_le_tsum {x, y} fun z _ => hq0 z
  rw [sum_pair (Ne.symm hy), hq.tsum_eq, hx] at hle
  exact le_antisymm (by linarith) (hq0 y)

/-- A posterior concentrated on the nested partition `x` (`q = 1` there) has entropy zero, and by
Eq. (84) the log-evidence is then the average log-joint, which is the log-joint at `x`:
`ln P(A | H) = ⟨ln P(A, {b_l})⟩ + H = ln P(A, {b_l})`, so the evidence is the joint at `x`. -/
private theorem concentrated (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B) (hx : partitionPosterior kind E A x = 1) :
    modelEvidence kind E A = nestedJoint kind E A x.2.1 x.2.2 ∧
      posteriorEntropy kind E A = 0 := by
  obtain ⟨hZ, hzero⟩ := pointMass kind E A x hx
  -- the entropy `H = -∑ q ln q` is zero: `q ln q = 0` at `q = 0` and at `q = 1`
  have hterm : ∀ y,
      partitionPosterior kind E A y * Real.log (partitionPosterior kind E A y) = 0 := by
    intro y
    by_cases hy : y = x
    · rw [hy, hx, Real.log_one, mul_zero]
    · rw [hzero y hy, zero_mul]
  have hH : posteriorEntropy kind E A = 0 := by
    rw [posteriorEntropy, tsum_congr hterm, tsum_zero, neg_zero]
  -- Eq. (84): `ln P(A | H) = ⟨ln P⟩ + H`
  have h84 := equation84_tsum (fun y : (B : ℕ) × (Fin N → Fin B) × Hierarchy B =>
    nestedJoint kind E A y.2.1 y.2.2) (fun y => nestedJoint_nonneg kind E A y.2.1 y.2.2) hZ
    ((summable_congr fun y => hterm y).2 summable_zero)
  change Real.log (modelEvidence kind E A) =
    ∑' y, partitionPosterior kind E A y * Real.log (nestedJoint kind E A y.2.1 y.2.2) -
      ∑' y, partitionPosterior kind E A y * Real.log (partitionPosterior kind E A y) at h84
  -- the average log-joint under the point mass at `x` is the log-joint at `x`
  have havg : ∑' y, partitionPosterior kind E A y * Real.log (nestedJoint kind E A y.2.1 y.2.2) =
      Real.log (nestedJoint kind E A x.2.1 x.2.2) := by
    rw [tsum_eq_single x fun y hy => by rw [hzero y hy, zero_mul], hx, one_mul]
  rw [havg, tsum_congr hterm, tsum_zero, sub_zero] at h84
  have hJ : 0 < nestedJoint kind E A x.2.1 x.2.2 :=
    (div_pos_iff_of_pos_right hZ).1 (hx ▸ one_pos : (0 : ℝ) < partitionPosterior kind E A x)
  exact ⟨Real.log_injOn_pos hZ hJ h84, hH⟩

/-- **Sec. VII** (`peixoto2017:sec7:onepartition`). When, in each of two model classes, the
posterior is concentrated on one nested partition (`q = 1` there), both posterior entropies are
zero and the posterior odds of the two fits equal those of the two classes, `Λ_1 = Λ_2`.

The paper's argument: with the entropy `H = 0`, Eq. (84) (`equation84_tsum`) makes the
log-evidence `ln P(A | H)` the average log-joint, which under the point mass is the log-joint
`ln P(A, {b_l} | H)` of that partition; the evidence is that joint, and the ratio of the evidences
in Eq. (83) is the ratio of the joints in Eq. (81). -/
theorem sec7_onePartition (prior : DegreePriorKind → ℝ) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (kind₁ : DegreePriorKind) (x₁ : (B : ℕ) × (Fin N → Fin B) × Hierarchy B)
    (kind₂ : DegreePriorKind) (x₂ : (B : ℕ) × (Fin N → Fin B) × Hierarchy B)
    (h₁ : partitionPosterior kind₁ E A x₁ = 1) (h₂ : partitionPosterior kind₂ E A x₂ = 1) :
    posteriorEntropy kind₁ E A = 0 ∧ posteriorEntropy kind₂ E A = 0 ∧
      lambdaOne prior E A kind₁ x₁ kind₂ x₂ = lambdaTwo prior E A kind₁ kind₂ := by
  obtain ⟨hZ₁, hH₁⟩ := concentrated kind₁ E A x₁ h₁
  obtain ⟨hZ₂, hH₂⟩ := concentrated kind₂ E A x₂ h₂
  refine ⟨hH₁, hH₂, ?_⟩
  rw [lambdaOne, lambdaTwo, jointClassPosterior, jointClassPosterior, classPosterior,
    classPosterior, hZ₁, hZ₂]
  ring

/-- **Sec. VII** (`peixoto2017:sec7:entropy-meaning`). When two model classes are equally likely a
priori and the posterior averages of their log-joints agree, the logarithm of the posterior odds
of the classes (Eq. (83)) is the difference of the entropies of their posteriors (Eq. (89)),
`ln Λ_2 = H - H'`, by Eq. (84) (`equation84_tsum`): the class whose posterior has the larger
entropy is preferred (`Λ_2 > 1`), "even if their posterior probabilities are on average the same".
The entropies are those of posteriors of finite entropy (the terms `q ln q` summable). -/
theorem sec7_entropyMeaning (prior : DegreePriorKind → ℝ) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (kind₁ kind₂ : DegreePriorKind) (hA : classMarginal prior E A ≠ 0)
    (hprior : prior kind₁ = prior kind₂) (hprior₀ : prior kind₁ ≠ 0)
    (hZ₁ : 0 < modelEvidence kind₁ E A) (hZ₂ : 0 < modelEvidence kind₂ E A)
    (hH₁ : Summable fun x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B =>
      partitionPosterior kind₁ E A x * Real.log (partitionPosterior kind₁ E A x))
    (hH₂ : Summable fun x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B =>
      partitionPosterior kind₂ E A x * Real.log (partitionPosterior kind₂ E A x))
    (havg : ∑' x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B,
        partitionPosterior kind₁ E A x * Real.log (nestedJoint kind₁ E A x.2.1 x.2.2) =
      ∑' x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B,
        partitionPosterior kind₂ E A x * Real.log (nestedJoint kind₂ E A x.2.1 x.2.2)) :
    Real.log (lambdaTwo prior E A kind₁ kind₂) =
        posteriorEntropy kind₁ E A - posteriorEntropy kind₂ E A ∧
      (1 < lambdaTwo prior E A kind₁ kind₂ ↔
        posteriorEntropy kind₂ E A < posteriorEntropy kind₁ E A) := by
  -- Eq. (84) in each class: `ln P(A | H) = ⟨ln P(A, {b_l} | H)⟩ + H({b_l})`
  have h84 : ∀ kind, 0 < modelEvidence kind E A →
      Summable (fun x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B =>
        partitionPosterior kind E A x * Real.log (partitionPosterior kind E A x)) →
      Real.log (modelEvidence kind E A) =
        ∑' x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B,
          partitionPosterior kind E A x * Real.log (nestedJoint kind E A x.2.1 x.2.2) +
        posteriorEntropy kind E A := by
    intro kind hZ hH
    rw [posteriorEntropy, ← sub_eq_add_neg]
    exact equation84_tsum (fun x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B =>
      nestedJoint kind E A x.2.1 x.2.2) (fun x => nestedJoint_nonneg kind E A x.2.1 x.2.2) hZ hH
  -- Eq. (83) with equal priors: `Λ_2 = P(A | H) / P(A | H')`
  have hΛ : lambdaTwo prior E A kind₁ kind₂ = modelEvidence kind₁ E A / modelEvidence kind₂ E A := by
    rw [equation83 prior E A kind₁ kind₂ hA, hprior, div_self (hprior ▸ hprior₀), mul_one]
  have hlog : Real.log (lambdaTwo prior E A kind₁ kind₂) =
      posteriorEntropy kind₁ E A - posteriorEntropy kind₂ E A := by
    rw [hΛ, Real.log_div hZ₁.ne' hZ₂.ne', h84 kind₁ hZ₁ hH₁, h84 kind₂ hZ₂ hH₂, havg]
    ring
  refine ⟨hlog, ?_⟩
  rw [← Real.log_pos_iff (hΛ ▸ (div_pos hZ₁ hZ₂).le), hlog, sub_pos]

end Peixoto2017
