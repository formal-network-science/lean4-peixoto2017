module

public import Peixoto2017.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Peixoto2017.Model

/-! # Peixoto 2017, Sec. III and III A: the posterior and the description length

The model evidence `P(A) = ∑_b P(A, b)` and the posterior `P(b | A) = P(A, b)/P(A)` of the
partitions (Eqs. (5)-(6)), in general for the marginal joint `P(A, b)` given as a function of the
partition, and for the flat model of Sec. III; the collapse of the sum over the degrees and the
edge counts to the single term `k = k̂(A)`, `e = ê(A, b)` (Eqs. (7)-(10)); and the description
length `Σ = -log₂ P(A, k, e, b) = S + L` of Sec. III A (Eqs. (11)-(14)), with the equivalence
between maximizing the posterior and minimizing `Σ`. -/

@[expose] public section

namespace Peixoto2017

open Finset
open scoped Nat

variable {N B : ℕ}

section Posterior

variable {β : Type*} [Fintype β]

/-- The model evidence `P(A) = ∑_b P(A, b)` (Peixoto 2017, Eq. (6)), for the marginal joint
`J b = P(A, b)` of the observed network `A` and a partition `b` ranging over a finite type `β`. -/
noncomputable def evidence (J : β → ℝ) : ℝ :=
  ∑ b, J b

/-- The posterior `P(b | A) = P(A, b)/P(A)` of the partitions (Peixoto 2017, Eq. (5)), for the
marginal joint `J b = P(A, b)`. -/
noncomputable def posterior (J : β → ℝ) (b : β) : ℝ :=
  J b / evidence J

end Posterior

/-- The partitions of the flat model of Sec. III: a number `B ≤ N` of groups with a partition of
the `N` nodes into them (a partition with an empty group has prior zero, Eq. (23)). -/
abbrev FlatPartition (N : ℕ) : Type :=
  (B : Fin (N + 1)) × (Fin N → Fin B)

/-- The model evidence `P(A) = ∑_b P(A, b)` (Peixoto 2017, Eq. (6)) of the flat model of Sec. III
(Eqs. (3), (4), (23), (40) and the degree prior of the given kind), for a network with `E` edges.
Its terms are the joints at `k = k̂(A)`, `e = ê(A, b)`, which are the marginals `P(A, b)`
(Eqs. (7)-(8)). -/
noncomputable def flatEvidence (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ) : ℝ :=
  evidence fun x : FlatPartition N => flatJoint kind E A x.2

/-- The posterior `P(b | A) = P(A, b)/P(A)` (Peixoto 2017, Eq. (5)) of the flat model of
Sec. III, for a network with `E` edges. -/
noncomputable def flatPosterior (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (x : FlatPartition N) : ℝ :=
  posterior (fun y : FlatPartition N => flatJoint kind E A y.2) x

/-- **Eq. (6)** (`peixoto2017:eq:evidence`). The evidence is the normalization constant of the
posterior: when it is not zero, the posterior is a probability distribution of the partitions. -/
theorem sum_posterior {β : Type*} [Fintype β] (J : β → ℝ) (hJ : evidence J ≠ 0) :
    ∑ b, posterior J b = 1 := by
  simp only [posterior]
  rw [← sum_div]
  exact div_self hJ

/-- **Eqs. (7)-(10)** (`peixoto2017:eq:joint-marginal`). Whatever the priors, the sum of the joint
`P(A | k, e, b) P(k | e, b) P(e | b) P(b)` over `k` and `e` is its value at `k = k̂(A)` and
`e = ê(A, b)`. -/
theorem equation7 (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (Pk : (Fin B → Fin B → ℕ) → (Fin N → ℕ) → ℝ) (Pe : (Fin B → Fin B → ℕ) → ℝ) (Pb : ℝ) :
    HasSum (fun p : (Fin N → ℕ) × (Fin B → Fin B → ℕ) =>
        likelihood p.1 p.2 b A * Pk p.2 p.1 * Pe p.2 * Pb)
      (likelihood (degree A) (blockEdges A b) b A * Pk (blockEdges A b) (degree A) *
        Pe (blockEdges A b) * Pb) := by
  -- by Eq. (3), the likelihood vanishes unless `k = k̂(A)` and `e = ê(A, b)`
  refine hasSum_single (f := fun p : (Fin N → ℕ) × (Fin B → Fin B → ℕ) =>
    likelihood p.1 p.2 b A * Pk p.2 p.1 * Pe p.2 * Pb) (degree A, blockEdges A b) ?_
  rintro ⟨k, e⟩ hne
  have hlik : likelihood k e b A = 0 := by
    classical
    rw [equation3, ite_eq_right]
    rintro ⟨-, hk, he⟩
    exact hne (Prod.ext hk.symm he.symm)
  simp only [hlik, zero_mul]

/-- The description length `Σ = -log₂ P`, in bits, of an outcome of probability `P`
(Peixoto 2017, Eqs. (11)-(14)). -/
noncomputable def descriptionLength (P : ℝ) : ℝ :=
  -Real.logb 2 P

/-- **Eq. (11)** (`peixoto2017:eq11`). A positive probability is `P = 2^{-Σ}`, `Σ` its
description length. Positivity is needed because Lean's logarithm is `0` at `0`, where the paper's
`Σ` is infinite. -/
theorem equation11 {P : ℝ} (hP : 0 < P) : (2 : ℝ) ^ (-descriptionLength P) = P := by
  rw [descriptionLength, neg_neg, Real.rpow_logb two_pos (by norm_num) hP]

/-- **Eqs. (12)-(14)** (`peixoto2017:eq12`). The description length of the joint is
`Σ = S + L`: `S = -log₂ P(A | k, e, b)` (Eq. (13)), the bits that describe the network once the
parameters are known, plus `L = -log₂ P(k, e, b)` (Eq. (14)), the bits that describe the
parameters, with `P(k, e, b) = P(k | e, b) P(e | b) P(b)`. The hypotheses that both probabilities
are positive are needed because Lean's logarithm is `0` at `0`, where the paper's description
lengths are infinite. -/
theorem equation12 (A : Fin N → Fin N → ℕ) (k : Fin N → ℕ) (e : Fin B → Fin B → ℕ)
    (b : Fin N → Fin B) (Pk : (Fin B → Fin B → ℕ) → (Fin N → ℕ) → ℝ)
    (Pe : (Fin B → Fin B → ℕ) → ℝ) (Pb : ℝ) (hS : 0 < likelihood k e b A)
    (hL : 0 < Pk e k * Pe e * Pb) :
    descriptionLength (likelihood k e b A * Pk e k * Pe e * Pb) =
      descriptionLength (likelihood k e b A) + descriptionLength (Pk e k * Pe e * Pb) := by
  rw [show likelihood k e b A * Pk e k * Pe e * Pb = likelihood k e b A * (Pk e k * Pe e * Pb) by
    ring, descriptionLength, Real.logb_mul hS.ne' hL.ne', neg_add]
  rfl

/-- **Sec. III A** (`peixoto2017:sec3a:mdl`). The partition that maximizes the posterior is the
one with the shortest description length: when the evidence is positive (so that the posterior is
defined), `b` maximizes the posterior if and only if its joint `J b = P(A, b)` is positive and its
description length is at most that of every partition of positive joint. A partition of joint zero
has infinite description length in the paper; Lean's logarithm is `0` at `0`, so these partitions
are excluded explicitly. -/
theorem posterior_isMax_iff {β : Type*} [Fintype β] (J : β → ℝ) (hJ : 0 < evidence J) (b : β) :
    (∀ b', posterior J b' ≤ posterior J b) ↔
      0 < J b ∧ ∀ b', 0 < J b' → descriptionLength (J b) ≤ descriptionLength (J b') := by
  -- by Eq. (11), `J = 2^{-Σ}` on the partitions of positive joint, and `2^{-Σ}` decreases in `Σ`
  have hdl : ∀ {x y : ℝ}, 0 < x → 0 < y → (x ≤ y ↔ descriptionLength y ≤ descriptionLength x) :=
    fun {x y} hx hy => by
      conv_lhs => rw [← equation11 hx, ← equation11 hy]
      rw [Real.rpow_le_rpow_left_iff one_lt_two, neg_le_neg_iff]
  simp only [posterior]
  constructor
  · intro h
    have hle : ∀ b', J b' ≤ J b := fun b' => (div_le_div_iff_of_pos_right hJ).1 (h b')
    obtain ⟨b₀, -, hb₀⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ)) (g := J)
      (by simpa [evidence] using hJ)
    have hb : 0 < J b := hb₀.trans_le (hle b₀)
    exact ⟨hb, fun b' hb' => (hdl hb' hb).1 (hle b')⟩
  · rintro ⟨hb, h⟩ b'
    refine div_le_div_of_nonneg_right ?_ hJ.le
    rcases le_or_gt (J b') 0 with hb' | hb'
    · exact hb'.trans hb.le
    · exact (hdl hb' hb).2 (h b' hb')

end Peixoto2017
