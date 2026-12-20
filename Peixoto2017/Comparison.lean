module

public import Peixoto2017.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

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

/-- **Eqs. (84)-(86)** (`peixoto2017:eq:free-energy`). With `q = P / ∑ P` the posterior, the
log-evidence `ln ∑ P` is the average log-joint `∑ q ln P` plus the entropy `-∑ q ln q`, exactly.
The joint `P` is nonnegative with a positive sum, the evidence `P(A) > 0` that defines the
posterior; the states of joint zero contribute nothing (`Real.log 0 = 0` and `q = 0` there). For
the hierarchical model the sum runs over the hierarchical partitions into nonempty groups of depth
at most `L_max`, of which there are finitely many. -/
theorem equation84 {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ i, 0 ≤ P i)
    (hS : 0 < ∑ i, P i) :
    Real.log (∑ i, P i) =
      ∑ i, P i / (∑ j, P j) * Real.log (P i) -
        ∑ i, P i / (∑ j, P j) * Real.log (P i / ∑ j, P j) := by
  set S := ∑ j, P j
  rw [← sum_sub_distrib]
  -- with `q_i = P_i / S`, each term is `q_i ln P_i - q_i (ln P_i - ln S) = q_i ln S`
  have hterm : ∀ i, P i / S * Real.log (P i) - P i / S * Real.log (P i / S) =
      P i / S * Real.log S := by
    intro i
    rcases (hP i).eq_or_lt with h | h
    · rw [← h]
      simp
    · rw [Real.log_div h.ne' hS.ne']
      ring
  rw [sum_congr rfl fun i _ => hterm i, ← sum_mul, ← sum_div, div_self hS.ne', one_mul]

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

private theorem likelihood_nonneg {B : ℕ} (k : Fin N → ℕ) (e : Fin B → Fin B → ℕ)
    (b : Fin N → Fin B) (A : Fin N → Fin N → ℕ) : 0 ≤ likelihood k e b A := by
  unfold likelihood
  positivity

private theorem degreePrior_nonneg {B : ℕ} (kind : DegreePriorKind) (e : Fin B → Fin B → ℕ)
    (b : Fin N → Fin B) (k : Fin N → ℕ) : 0 ≤ degreePrior kind e b k := by
  unfold degreePrior
  split_ifs
  · cases kind <;> dsimp only <;> positivity
  · exact le_rfl

private theorem partitionPrior_nonneg {n m : ℕ} (b : Fin n → Fin m) : 0 ≤ partitionPrior b := by
  unfold partitionPrior
  split_ifs
  · positivity
  · exact le_rfl

private theorem multigraphSBM_nonneg {n m : ℕ} (G : Fin n → Fin n → ℕ) (b : Fin n → Fin m) :
    0 ≤ multigraphSBM G b := by
  unfold multigraphSBM
  split_ifs
  · positivity
  · exact le_rfl

private theorem hierarchyPrior_nonneg (E : ℕ) :
    ∀ {n : ℕ} (e : Fin n → Fin n → ℕ) (h : Hierarchy n), 0 ≤ hierarchyPrior E e h
  | _, e, .top => by
    simp only [hierarchyPrior]
    split_ifs <;> norm_num
  | _, e, .step _ b h => by
    simp only [hierarchyPrior]
    exact mul_nonneg (mul_nonneg (multigraphSBM_nonneg e b) (partitionPrior_nonneg b))
      (hierarchyPrior_nonneg E _ h)

private theorem nestedJoint_nonneg {B : ℕ} (kind : DegreePriorKind) (E : ℕ)
    (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (h : Hierarchy B) :
    0 ≤ nestedJoint kind E A b h := by
  unfold nestedJoint
  exact mul_nonneg (mul_nonneg (mul_nonneg (likelihood_nonneg _ _ _ _)
    (degreePrior_nonneg _ _ _ _)) (partitionPrior_nonneg _)) (hierarchyPrior_nonneg E _ h)

/-- A posterior equal to one at the nested partition `x` puts all the evidence on `x`, and has
entropy zero: the other nested partitions have joint zero, since the joint is nonnegative. -/
private theorem concentrated (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (x : (B : ℕ) × (Fin N → Fin B) × Hierarchy B) (hx : partitionPosterior kind E A x = 1) :
    modelEvidence kind E A = nestedJoint kind E A x.2.1 x.2.2 ∧
      posteriorEntropy kind E A = 0 := by
  have hZ : modelEvidence kind E A ≠ 0 := fun h => by
    rw [partitionPosterior, h, div_zero] at hx
    exact zero_ne_one hx
  have hJx : nestedJoint kind E A x.2.1 x.2.2 = modelEvidence kind E A :=
    (div_eq_one_iff_eq hZ).1 hx
  have hsum : Summable fun y : (B : ℕ) × (Fin N → Fin B) × Hierarchy B =>
      nestedJoint kind E A y.2.1 y.2.2 := by
    by_contra hns
    exact hZ (tsum_eq_zero_of_not_summable hns)
  -- `J x + J y ≤ ∑' J = J x`, so `J y = 0` for every `y ≠ x`
  have hzero : ∀ y, y ≠ x → nestedJoint kind E A y.2.1 y.2.2 = 0 := by
    classical
    intro y hy
    have hle := hsum.sum_le_tsum {x, y} fun z _ => nestedJoint_nonneg kind E A z.2.1 z.2.2
    rw [sum_pair (Ne.symm hy)] at hle
    change _ ≤ modelEvidence kind E A at hle
    rw [← hJx] at hle
    exact le_antisymm (by linarith) (nestedJoint_nonneg kind E A y.2.1 y.2.2)
  refine ⟨hJx.symm, ?_⟩
  rw [posteriorEntropy, neg_eq_zero]
  refine (tsum_congr fun y => ?_).trans tsum_zero
  by_cases hy : y = x
  · rw [hy, hx, Real.log_one, mul_zero]
  · rw [partitionPosterior, hzero y hy, zero_div, zero_mul]

/-- **Sec. VII** (`peixoto2017:sec7:onepartition`). When, in each of two model classes, the
posterior is concentrated on one nested partition (`q = 1` there), both posterior entropies are
zero and the posterior odds of the two fits equal those of the two classes, `Λ_1 = Λ_2`.

The joint is nonnegative, so `q = 1` at one nested partition leaves joint zero to the others, and
the evidence `P(A | H)` is the joint `P(A, {b_l} | H)` at that partition. -/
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

end Peixoto2017
