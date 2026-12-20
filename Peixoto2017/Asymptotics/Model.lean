module

public import Peixoto2017.Defs
public import Peixoto2017.PartitionPrior
public import Peixoto2017.AppendixA
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import IntegerPartitions.UpperBound.Basic
import NetworkScience.Partition.Basic
import NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import Peixoto2017.Model
import Peixoto2017.DegreePrior
import Peixoto2017.Bridges

/-! # Peixoto 2017, Secs. II and III: the asymptotic claims on the model and its priors

Precise readings of the approximate claims of Secs. II and III on the microcanonical model and on
the priors of the partition and of the degrees.

* The multiple edges of the configuration model (Sec. II): the exact expected numbers of
  self-loops and of pairs of parallel edges, a bound on their sum that depends on the largest
  degree only, hence `O(1/N)` of them per edge when `E ≥ cN`. The probability of some self-loop
  or multiple edge does not decrease with `N` (`3`-regular degrees), and the per-edge bound needs
  bounded degrees (a hub with `h` leaves). With more than one group, the constraints of the groups
  can force parallel edges with probability one.
* The entropy form of the prior of the partition (Eq. (18)): `ln P(b, n | B)` lies between
  `-N H(n) - (B - 1) ln(N + 1)` and `-N H(n)`, and no other prior of the group sizes gains more
  than `(B - 1) ln(N + 1)` over it.
* The degree of a node under the non-degree-corrected prior (binomial, tending to Poisson) and
  under the uniform prior of Eq. (26) (tending to geometric, the marginal of the canonical law of
  Appendix A), with the moments of the limit laws.
* The entropy form of the prior conditioned on the degree counts (Eq. (39)) with an explicit
  constant, and the bound on what the knowledge of the true degree counts gains over it. -/

@[expose] public section

namespace Peixoto2017

open Finset Filter Topology
open scoped Nat

variable {N B : ℕ}

/-! ## Multiple edges (Sec. II) -/

/-- The number `∑_i A_ii/2` of self-loops of a multigraph. -/
def selfLoopCount (A : Fin N → Fin N → ℕ) : ℕ :=
  ∑ i, A i i / 2

/-- The number `∑_{i<j} C(A_ij, 2)` of pairs of parallel edges of a multigraph: the pairs of
distinct edges with the same two distinct ends. -/
def parallelPairCount (A : Fin N → Fin N → ℕ) : ℕ :=
  ∑ i, ∑ j ∈ Ioi i, (A i j).choose 2

/-- The configuration model of the degrees `k` (Peixoto 2017, Sec. II): the likelihood of
Eq. (3) with one group, `e_11 = ∑_i k_i`, which is the law of the multigraph of a uniformly random
pairing of all the half-edges. -/
noncomputable def configModel (k : Fin N → ℕ) (A : Fin N → Fin N → ℕ) : ℝ :=
  likelihood k (fun _ _ : Fin 1 => ∑ i, k i) (fun _ => 0) A

/-! ### Uniformly random pairings -/

section Pairings

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] [DecidableEq S] in
private theorem model_pairing_apply_apply {σ : Equiv.Perm S} (hσ : IsPairing σ) (s : S) :
    σ (σ s) = s := by
  have := congrArg (fun π : Equiv.Perm S => π s) hσ.1
  simpa using this

omit [Fintype S] [DecidableEq S] in
/-- Conjugating a pairing by an involution gives a pairing. -/
private theorem model_isPairing_conj {τ σ : Equiv.Perm S} (hτ : τ * τ = 1) (hσ : IsPairing σ) :
    IsPairing (τ * σ * τ) := by
  have hττ : ∀ x, τ (τ x) = x := fun x => by
    have := congrArg (fun π : Equiv.Perm S => π x) hτ
    simpa using this
  refine ⟨?_, fun x hx => ?_⟩
  · ext x
    simp [hττ, model_pairing_apply_apply hσ]
  · simp only [Equiv.Perm.mul_apply] at hx
    have := congrArg τ hx
    rw [hττ] at this
    exact hσ.2 _ this

open scoped Classical in
/-- **One given pair.** Among the pairings of a finite set of size `n`, the two distinct elements
`s` and `t` are paired in a fraction `1/(n - 1)`: the partner `σ s` takes each of the `n - 1`
values `t ≠ s` equally often, the transposition of two of them conjugating the pairings with one
partner into those with the other. -/
private theorem model_card_pairing_apply {s t : S} (hst : s ≠ t) :
    (#{σ : Equiv.Perm S | IsPairing σ ∧ σ s = t} : ℝ) * ((Fintype.card S : ℝ) - 1) =
      #{σ : Equiv.Perm S | IsPairing σ} := by
  have hsymm : ∀ t' ≠ s, #{σ : Equiv.Perm S | IsPairing σ ∧ σ s = t'} =
      #{σ : Equiv.Perm S | IsPairing σ ∧ σ s = t} := by
    intro t' ht'
    set τ := Equiv.swap t' t
    have hτ : τ * τ = 1 := Equiv.swap_mul_self t' t
    have hτs : τ s = s := Equiv.swap_apply_of_ne_of_ne (Ne.symm ht') hst
    refine card_nbij' (fun σ => τ * σ * τ) (fun σ => τ * σ * τ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      refine ⟨model_isPairing_conj hτ hσ.1, ?_⟩
      simp [hτs, hσ.2, τ]
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      refine ⟨model_isPairing_conj hτ hσ.1, ?_⟩
      simp [hτs, hσ.2, τ]
    · intro σ _
      simp only [mul_assoc, hτ, mul_one]
      rw [← mul_assoc, hτ, one_mul]
    · intro σ _
      simp only [mul_assoc, hτ, mul_one]
      rw [← mul_assoc, hτ, one_mul]
  have hsum : #{σ : Equiv.Perm S | IsPairing σ} =
      ∑ t' ∈ univ.erase s, #{σ : Equiv.Perm S | IsPairing σ ∧ σ s = t'} := by
    rw [card_eq_sum_card_fiberwise (f := fun σ => σ s) (t := univ.erase s) fun σ hσ => by
      rw [mem_coe, mem_filter] at hσ
      exact mem_erase.2 ⟨hσ.2.2 s, mem_univ _⟩]
    refine sum_congr rfl fun t' _ => ?_
    rw [filter_filter]
  have hn : 1 ≤ Fintype.card S := Fintype.card_pos_iff.2 ⟨s⟩
  rw [hsum, sum_congr rfl fun t' ht' => hsymm t' (ne_of_mem_erase ht'), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul, Nat.cast_mul, Nat.cast_sub hn,
    Nat.cast_one]
  ring

open scoped Classical in
/-- **Two given disjoint pairs.** Among the pairings of a finite set of size `n` in which `s` and
`t` are paired, the two other distinct elements `u` and `v` are paired in a fraction `1/(n - 3)`:
the partner `σ u` takes each of the `n - 3` values outside `{s, t, u}` equally often. -/
private theorem model_card_pairing_apply₂ {s t u v : S} (hst : s ≠ t) (hsu : s ≠ u) (hsv : s ≠ v)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) :
    (#{σ : Equiv.Perm S | IsPairing σ ∧ σ s = t ∧ σ u = v} : ℝ) *
        ((Fintype.card S : ℝ) - 3) =
      #{σ : Equiv.Perm S | IsPairing σ ∧ σ s = t} := by
  set R : Finset S := ((univ.erase s).erase t).erase u with hR
  have hmemR : ∀ x, x ∈ R ↔ x ≠ u ∧ x ≠ t ∧ x ≠ s := fun x => by
    simp [hR]
  have hsymm : ∀ v' ∈ R, #{σ : Equiv.Perm S | IsPairing σ ∧ σ s = t ∧ σ u = v'} =
      #{σ : Equiv.Perm S | IsPairing σ ∧ σ s = t ∧ σ u = v} := by
    intro v' hv'
    rw [hmemR] at hv'
    set τ := Equiv.swap v' v
    have hτ : τ * τ = 1 := Equiv.swap_mul_self v' v
    have hτs : τ s = s := Equiv.swap_apply_of_ne_of_ne (Ne.symm hv'.2.2) hsv
    have hτt : τ t = t := Equiv.swap_apply_of_ne_of_ne (Ne.symm hv'.2.1) htv
    have hτu : τ u = u := Equiv.swap_apply_of_ne_of_ne (Ne.symm hv'.1) huv
    refine card_nbij' (fun σ => τ * σ * τ) (fun σ => τ * σ * τ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      refine ⟨model_isPairing_conj hτ hσ.1, ?_, ?_⟩
      · simp [hτs, hσ.2.1, hτt]
      · simp [hτu, hσ.2.2, τ]
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      refine ⟨model_isPairing_conj hτ hσ.1, ?_, ?_⟩
      · simp [hτs, hσ.2.1, hτt]
      · simp [hτu, hσ.2.2, τ]
    · intro σ _
      simp only [mul_assoc, hτ, mul_one]
      rw [← mul_assoc, hτ, one_mul]
    · intro σ _
      simp only [mul_assoc, hτ, mul_one]
      rw [← mul_assoc, hτ, one_mul]
  have hsum : #{σ : Equiv.Perm S | IsPairing σ ∧ σ s = t} =
      ∑ v' ∈ R, #{σ : Equiv.Perm S | IsPairing σ ∧ σ s = t ∧ σ u = v'} := by
    rw [card_eq_sum_card_fiberwise (f := fun σ => σ u) (t := R) fun σ hσ => by
      rw [mem_coe, mem_filter] at hσ
      obtain ⟨-, hσ, hσs⟩ := hσ
      rw [mem_coe, hmemR]
      refine ⟨hσ.2 u, fun h => ?_, fun h => ?_⟩
      · -- `σ u = t = σ s`
        exact hsu (σ.injective (h.trans hσs.symm)).symm
      · -- `σ u = s` gives `u = σ s = t`
        have := congrArg σ h
        rw [model_pairing_apply_apply hσ, hσs] at this
        exact htu this.symm]
    refine sum_congr rfl fun v' _ => ?_
    rw [filter_filter]
    congr 1
    ext σ
    simp [and_assoc]
  have hcard : #R = Fintype.card S - 3 := by
    rw [hR, card_erase_of_mem (by simp [htu.symm, hsu.symm]),
      card_erase_of_mem (by simp [hst.symm]), card_erase_of_mem (mem_univ _), card_univ]
    omega
  have hn : 3 ≤ Fintype.card S := by
    have : #({s, t, u} : Finset S) = 3 := by
      rw [card_insert_of_notMem (by simp [hst, hsu]), card_pair htu]
    rw [← this]
    exact card_le_univ _
  rw [hsum, sum_congr rfl hsymm, sum_const, hcard, smul_eq_mul, Nat.cast_mul, Nat.cast_sub hn]
  push_cast
  ring

open scoped Classical in
/-- **First moment over pairings.** For a function `g` of the pairs of elements,
`∑_σ ∑_s g(s, σ s) = (#pairings/(n - 1)) ∑_{s ≠ t} g(s, t)`: by `model_card_pairing_apply`,
each ordered pair of distinct elements is a pair of a pairing in a fraction `1/(n - 1)` of the
pairings. -/
private theorem model_sum_pairing_one (g : S → S → ℝ) :
    ∑ σ ∈ ({σ | IsPairing σ} : Finset (Equiv.Perm S)), ∑ s, g s (σ s) =
      (#{σ : Equiv.Perm S | IsPairing σ} : ℝ) / ((Fintype.card S : ℝ) - 1) *
        ∑ s, ∑ t, if s ≠ t then g s t else 0 := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_fiberwise_of_maps_to (g := fun σ => σ s) (t := univ) (fun _ _ => mem_univ _), mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl (fun σ hσ => by rw [(mem_filter.1 hσ).2]), sum_const, nsmul_eq_mul,
    filter_filter]
  split_ifs with hst
  · have h := model_card_pairing_apply hst
    have hn : (Fintype.card S : ℝ) - 1 ≠ 0 := by
      have : 2 ≤ Fintype.card S := by
        have := card_pair hst
        rw [← this]
        exact card_le_univ _
      have : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast this
      linarith
    rw [← h]
    field_simp
  · rw [not_ne_iff] at hst
    subst hst
    rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun σ _ h => h.1.2 s h.2), Nat.cast_zero, zero_mul,
      mul_zero]

open scoped Classical in
/-- **Second moment over pairings.** For a function `h` of two pairs of elements that vanishes
unless the pairs are disjoint (`s ≠ u`, `s ≠ v`, `t ≠ u`),
`∑_σ ∑_{s, u} h(s, σ s, u, σ u) = (#pairings/((n - 1)(n - 3))) ∑ h(s, t, u, v)` over the pairwise
distinct `s, t, u, v`: by `model_card_pairing_apply` and `model_card_pairing_apply₂`. -/
private theorem model_sum_pairing_two (h : S → S → S → S → ℝ)
    (hh : ∀ s t u v, h s t u v ≠ 0 → s ≠ u ∧ s ≠ v ∧ t ≠ u) :
    ∑ σ ∈ ({σ | IsPairing σ} : Finset (Equiv.Perm S)), ∑ s, ∑ u, h s (σ s) u (σ u) =
      (#{σ : Equiv.Perm S | IsPairing σ} : ℝ) /
          (((Fintype.card S : ℝ) - 1) * ((Fintype.card S : ℝ) - 3)) *
        ∑ s, ∑ u, ∑ t, ∑ v, if s ≠ t ∧ u ≠ v ∧ t ≠ v then h s t u v else 0 := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_fiberwise_of_maps_to (g := fun σ => σ s) (t := univ) (fun _ _ => mem_univ _), mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_fiberwise_of_maps_to (g := fun σ => σ u) (t := univ) (fun _ _ => mem_univ _), mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (fun σ hσ => by rw [(mem_filter.1 (mem_filter.1 hσ).1).2, (mem_filter.1 hσ).2]),
    sum_const, nsmul_eq_mul, filter_filter, filter_filter]
  by_cases h0 : h s t u v = 0
  · simp [h0]
  obtain ⟨hsu, hsv, htu⟩ := hh s t u v h0
  have hzero : ∀ (hσ : ∀ σ : Equiv.Perm S, ¬ (IsPairing σ ∧ σ s = t ∧ σ u = v)),
      (#{σ : Equiv.Perm S | IsPairing σ ∧ σ s = t ∧ σ u = v} : ℝ) * h s t u v = 0 := by
    intro hσ
    rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun σ _ => hσ σ), Nat.cast_zero, zero_mul]
  split_ifs with hc
  · obtain ⟨hst, huv, htv⟩ := hc
    have h1 := model_card_pairing_apply hst
    have h2 := model_card_pairing_apply₂ hst hsu hsv htu htv huv
    have hn4 : 4 ≤ Fintype.card S := by
      have : #({s, t, u, v} : Finset S) = 4 := by
        rw [card_insert_of_notMem (by simp [hst, hsu, hsv]),
          card_insert_of_notMem (by simp [htu, htv]), card_pair huv]
      rw [← this]
      exact card_le_univ _
    have hn4' : (4 : ℝ) ≤ Fintype.card S := by exact_mod_cast hn4
    have hn1 : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
    have hn3 : (Fintype.card S : ℝ) - 3 ≠ 0 := by linarith
    rw [← h1, ← h2]
    field_simp
  · rw [not_and_or, not_and_or, not_ne_iff, not_ne_iff, not_ne_iff] at hc
    rw [mul_zero]
    refine hzero fun σ hσ => ?_
    obtain ⟨hp, hs, hu⟩ := hσ
    rcases hc with rfl | rfl | rfl
    · exact hp.2 s hs
    · exact hp.2 u hu
    · exact hsu (σ.injective (hs.trans hu.symm))

end Pairings

open scoped Classical in
/-- The configuration model is the law of the multigraph of a uniformly random pairing of the
half-edges: the expectation of a function `f` of the multigraph is its average over the
pairings. -/
private theorem model_configModel_hasSum (k : Fin N → ℕ) (f : (Fin N → Fin N → ℕ) → ℝ) :
    HasSum (fun A => configModel k A * f A)
      ((∑ σ ∈ ({σ | IsPairing σ} : Finset (Equiv.Perm (Stub k))), f (pairingAdj k σ)) /
        #{σ : Equiv.Perm (Stub k) | IsPairing σ}) := by
  set P : Finset (Equiv.Perm (Stub k)) := {σ | IsPairing σ} with hP
  -- with one group, the edge count of the group is the number of half-edges, for every pairing
  have hblock : ∀ σ : Equiv.Perm (Stub k),
      blockEdges (pairingAdj k σ) (fun _ : Fin N => (0 : Fin 1)) = fun _ _ => ∑ i, k i := by
    intro σ
    funext r s
    obtain rfl : r = 0 := Subsingleton.elim _ _
    obtain rfl : s = 0 := Subsingleton.elim _ _
    have h := degree_pairingAdj k σ
    simp only [blockEdges, Fin.isValue, filter_true]
    exact sum_congr rfl fun i _ => congrFun h i
  have hlik : ∀ A, configModel k A = (#{σ ∈ P | pairingAdj k σ = A} : ℝ) / #P := by
    intro A
    rw [configModel, likelihood, numPairings]
    simp only [hblock, true_and, and_true, hP, filter_filter]
  have hsum : ∑ A ∈ P.image (pairingAdj k), configModel k A * f A =
      (∑ σ ∈ P, f (pairingAdj k σ)) / #P := by
    rw [sum_comp, sum_div]
    refine sum_congr rfl fun A _ => ?_
    rw [hlik, nsmul_eq_mul]
    ring
  refine hsum ▸ hasSum_sum_of_ne_finset_zero fun A hA => ?_
  have h0 : #{σ ∈ P | pairingAdj k σ = A} = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun σ hσ h => hA (mem_image.2 ⟨σ, hσ, h⟩))
  rw [hlik, h0, Nat.cast_zero, zero_div, zero_mul]

/-! ### Sums over the half-edges -/

section Stubs

variable (k : Fin N → ℕ)

/-- Node `x` has `k_x` half-edges. -/
private theorem model_sum_stub_ind (x : Fin N) :
    ∑ t : Stub k, (if t.1 = x then (1 : ℝ) else 0) = k x := by
  rw [Fintype.sum_sigma, sum_eq_single x (fun i _ hi => by simp [hi]) (by simp)]
  simp

/-- The half-edges number `∑_i k_i`. -/
private theorem model_card_stub : Fintype.card (Stub k) = ∑ i, k i := by
  simp [Fintype.card_sigma]

/-- The ordered pairs of distinct half-edges of node `x` number `k_x (k_x - 1)`. -/
private theorem model_sum_stub_pairs (x : Fin N) :
    ∑ s : Stub k, ∑ t : Stub k, (if s ≠ t ∧ s.1 = x ∧ t.1 = x then (1 : ℝ) else 0) =
      (k x : ℝ) * ((k x : ℝ) - 1) := by
  have h : ∀ s : Stub k, ∑ t : Stub k, (if s ≠ t ∧ s.1 = x ∧ t.1 = x then (1 : ℝ) else 0) =
      (if s.1 = x then 1 else 0) * ((k x : ℝ) - 1) := by
    intro s
    have h1 : ∀ t : Stub k, (if s ≠ t ∧ s.1 = x ∧ t.1 = x then (1 : ℝ) else 0) =
        (if s.1 = x then 1 else 0) * (if t.1 = x then 1 else 0) -
          (if s = t then (if s.1 = x then 1 else 0) else 0) := by
      intro t
      by_cases hst : s = t
      · subst hst
        split_ifs <;> simp_all
      · simp only [ne_eq, hst, not_false_eq_true, true_and, ite_false, sub_zero]
        split_ifs <;> simp_all
    rw [sum_congr rfl fun t _ => h1 t, sum_sub_distrib, ← mul_sum, model_sum_stub_ind,
      sum_ite_eq, ite_eq_left (mem_univ _)]
    ring
  rw [sum_congr rfl fun s _ => h s, ← sum_mul, model_sum_stub_ind]

open scoped Classical in
/-- The adjacency count `A_ij` of the multigraph of a permutation of the half-edges, as a sum of
indicators over the half-edges of `i`. -/
private theorem model_pairingAdj_cast (σ : Equiv.Perm (Stub k)) (i j : Fin N) :
    (pairingAdj k σ i j : ℝ) = ∑ s : Stub k, if s.1 = i ∧ (σ s).1 = j then 1 else 0 := by
  rw [pairingAdj, natCast_card_filter]

/-- `x (x - 1)` counts the ordered pairs of distinct elements of a set of size `x`. -/
private theorem model_sum_ind_mul_sub_one {S : Type*} [Fintype S] [DecidableEq S] (p : S → Prop)
    [DecidablePred p] :
    (∑ s, (if p s then (1 : ℝ) else 0)) * ((∑ s, (if p s then (1 : ℝ) else 0)) - 1) =
      ∑ s, ∑ u, if s ≠ u ∧ p s ∧ p u then 1 else 0 := by
  set a : S → ℝ := fun s => if p s then 1 else 0 with ha
  rw [mul_sub, mul_one, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  have h1 : ∀ u, (if s ≠ u ∧ p s ∧ p u then (1 : ℝ) else 0) =
      a s * a u - (if s = u then a s * a u else 0) := by
    intro u
    by_cases hsu : s = u
    · subst hsu
      simp only [ha, ne_eq, not_true_eq_false, false_and, ite_false, ite_true, sub_self]
    · simp only [ha, hsu, ite_false, sub_zero, ne_eq, not_false_eq_true, true_and]
      split_ifs <;> simp_all
  rw [sum_congr rfl fun u _ => h1 u, sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _)]
  congr 1
  simp only [ha]
  split_ifs <;> simp

open scoped Classical in
/-- The self-loops of the multigraph of a pairing: `∑_i A_ii/2`, half the number of half-edges
paired with a half-edge of the same node. -/
private theorem model_selfLoopCount_pairing {σ : Equiv.Perm (Stub k)} (hσ : IsPairing σ) :
    (selfLoopCount (pairingAdj k σ) : ℝ) =
      1 / 2 * ∑ s : Stub k, if s.1 = (σ s).1 then 1 else 0 := by
  have hA := isAdj_pairingAdj k hσ
  have hdiv : ∀ i, ((pairingAdj k σ i i / 2 : ℕ) : ℝ) = (pairingAdj k σ i i : ℝ) / 2 := fun i => by
    rw [Nat.cast_div_charZero (even_iff_two_dvd.1 (hA.2 i)), Nat.cast_ofNat]
  rw [selfLoopCount, Nat.cast_sum]
  simp only [hdiv, model_pairingAdj_cast]
  rw [← sum_div, sum_comm, div_eq_mul_inv, mul_comm, one_div]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single s.1 (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
  simp only [true_and, eq_comm]

open scoped Classical in
/-- **Expected self-loops**, summed over the pairings: each of the `∑_i k_i (k_i - 1)` ordered pairs
of distinct half-edges of one node is paired in a fraction `1/(n - 1)` of the pairings
(`model_sum_pairing_one`), and a self-loop is two such ordered pairs. -/
private theorem model_sum_selfLoopCount :
    ∑ σ ∈ ({σ | IsPairing σ} : Finset (Equiv.Perm (Stub k))),
        (selfLoopCount (pairingAdj k σ) : ℝ) =
      (#{σ : Equiv.Perm (Stub k) | IsPairing σ} : ℝ) / ((Fintype.card (Stub k) : ℝ) - 1) *
        ∑ i, ((k i).choose 2 : ℝ) := by
  rw [sum_congr rfl fun σ hσ => model_selfLoopCount_pairing k (mem_filter.1 hσ).2, ← mul_sum,
    model_sum_pairing_one (fun s t : Stub k => if s.1 = t.1 then (1 : ℝ) else 0)]
  have hcount : ∑ s : Stub k, ∑ t : Stub k,
      (if s ≠ t then (if s.1 = t.1 then (1 : ℝ) else 0) else 0) =
      ∑ x, (k x : ℝ) * ((k x : ℝ) - 1) := by
    calc ∑ s : Stub k, ∑ t : Stub k, (if s ≠ t then (if s.1 = t.1 then (1 : ℝ) else 0) else 0)
        = ∑ s : Stub k, ∑ t : Stub k, ∑ x,
            (if s ≠ t ∧ s.1 = x ∧ t.1 = x then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
          rw [sum_eq_single s.1 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
          by_cases hst : s = t <;> simp [hst, eq_comm]
      _ = ∑ s : Stub k, ∑ x, ∑ t : Stub k,
            (if s ≠ t ∧ s.1 = x ∧ t.1 = x then (1 : ℝ) else 0) :=
          sum_congr rfl fun s _ => sum_comm
      _ = ∑ x, ∑ s : Stub k, ∑ t : Stub k,
            (if s ≠ t ∧ s.1 = x ∧ t.1 = x then (1 : ℝ) else 0) := sum_comm
      _ = ∑ x, (k x : ℝ) * ((k x : ℝ) - 1) :=
          sum_congr rfl fun x _ => model_sum_stub_pairs k x
  rw [hcount]
  simp only [Nat.cast_choose_two]
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

open scoped Classical in
/-- **Expected pairs of parallel edges** between two distinct nodes, summed over the pairings:
`A_ij (A_ij - 1)` counts the ordered pairs of distinct half-edges of `i` both paired with a
half-edge of `j`, and two disjoint given pairs are both pairs of a pairing in a fraction
`1/((n - 1)(n - 3))` of the pairings (`model_sum_pairing_two`). -/
private theorem model_sum_parallel {i j : Fin N} (hij : i ≠ j) :
    ∑ σ ∈ ({σ | IsPairing σ} : Finset (Equiv.Perm (Stub k))),
        (pairingAdj k σ i j : ℝ) * ((pairingAdj k σ i j : ℝ) - 1) =
      (#{σ : Equiv.Perm (Stub k) | IsPairing σ} : ℝ) /
          (((Fintype.card (Stub k) : ℝ) - 1) * ((Fintype.card (Stub k) : ℝ) - 3)) *
        ((k i : ℝ) * ((k i : ℝ) - 1) * ((k j : ℝ) * ((k j : ℝ) - 1))) := by
  set h : Stub k → Stub k → Stub k → Stub k → ℝ := fun s t u v =>
    if s ≠ u ∧ (s.1 = i ∧ t.1 = j) ∧ (u.1 = i ∧ v.1 = j) then 1 else 0 with hh_def
  have hh : ∀ s t u v, h s t u v ≠ 0 → s ≠ u ∧ s ≠ v ∧ t ≠ u := by
    intro s t u v h0
    simp only [hh_def, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h0
    obtain ⟨hsu, ⟨hs, ht⟩, hu, hv⟩ := h0
    refine ⟨hsu, fun hsv => hij ?_, fun htu => hij ?_⟩
    · rw [← hs, ← hv, hsv]
    · rw [← hu, ← ht, htu]
  rw [sum_congr rfl fun σ _ => by rw [model_pairingAdj_cast, model_sum_ind_mul_sub_one],
    model_sum_pairing_two h hh]
  congr 1
  have hpt : ∀ s u t v : Stub k, (if s ≠ t ∧ u ≠ v ∧ t ≠ v then h s t u v else 0) =
      (if s ≠ u ∧ s.1 = i ∧ u.1 = i then (1 : ℝ) else 0) *
        (if t ≠ v ∧ t.1 = j ∧ v.1 = j then (1 : ℝ) else 0) := by
    intro s u t v
    simp only [hh_def]
    by_cases hall : s.1 = i ∧ u.1 = i ∧ t.1 = j ∧ v.1 = j
    · obtain ⟨hs, hu, ht, hv⟩ := hall
      have hst : s ≠ t := fun h => hij (by rw [← hs, ← ht, h])
      have huv : u ≠ v := fun h => hij (by rw [← hu, ← hv, h])
      simp only [ne_eq, hst, huv, not_false_eq_true, true_and, hs, hu, ht, hv, and_true]
      split_ifs <;> simp_all
    · split_ifs <;> simp_all
  simp only [hpt, ← mul_sum, ← sum_mul]
  rw [model_sum_stub_pairs, model_sum_stub_pairs]

open scoped Classical in
/-- **Expected pairs of self-loops** at two distinct nodes, summed over the pairings: `A_ii A_jj`
counts the ordered pairs of half-edges of `i` paired together and of `j` paired together
(`model_sum_pairing_two`). -/
private theorem model_sum_loops {i j : Fin N} (hij : i ≠ j) :
    ∑ σ ∈ ({σ | IsPairing σ} : Finset (Equiv.Perm (Stub k))),
        (pairingAdj k σ i i : ℝ) * (pairingAdj k σ j j : ℝ) =
      (#{σ : Equiv.Perm (Stub k) | IsPairing σ} : ℝ) /
          (((Fintype.card (Stub k) : ℝ) - 1) * ((Fintype.card (Stub k) : ℝ) - 3)) *
        ((k i : ℝ) * ((k i : ℝ) - 1) * ((k j : ℝ) * ((k j : ℝ) - 1))) := by
  set h : Stub k → Stub k → Stub k → Stub k → ℝ := fun s t u v =>
    (if s.1 = i ∧ t.1 = i then 1 else 0) * (if u.1 = j ∧ v.1 = j then 1 else 0) with hh_def
  have hh : ∀ s t u v, h s t u v ≠ 0 → s ≠ u ∧ s ≠ v ∧ t ≠ u := by
    intro s t u v h0
    simp only [hh_def, ne_eq, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false,
      not_or, not_not] at h0
    obtain ⟨⟨hs, ht⟩, hu, hv⟩ := h0
    refine ⟨fun h => hij ?_, fun h => hij ?_, fun h => hij ?_⟩
    · rw [← hs, ← hu, h]
    · rw [← hs, ← hv, h]
    · rw [← ht, ← hu, h]
  rw [sum_congr rfl fun σ _ => by rw [model_pairingAdj_cast, model_pairingAdj_cast, sum_mul_sum],
    model_sum_pairing_two h hh]
  congr 1
  have hpt : ∀ s u t v : Stub k, (if s ≠ t ∧ u ≠ v ∧ t ≠ v then h s t u v else 0) =
      (if s ≠ t ∧ s.1 = i ∧ t.1 = i then (1 : ℝ) else 0) *
        (if u ≠ v ∧ u.1 = j ∧ v.1 = j then (1 : ℝ) else 0) := by
    intro s u t v
    simp only [hh_def]
    by_cases hall : s.1 = i ∧ t.1 = i ∧ u.1 = j ∧ v.1 = j
    · obtain ⟨hs, ht, hu, hv⟩ := hall
      have htv : t ≠ v := fun h => hij (by rw [← ht, ← hv, h])
      simp only [ne_eq, htv, not_false_eq_true, and_true, hs, ht, hu, hv]
      split_ifs <;> simp_all
    · split_ifs <;> simp_all
  simp only [hpt]
  rw [sum_congr rfl fun s _ => sum_comm]
  simp only [← mul_sum, ← sum_mul]
  rw [model_sum_stub_pairs, model_sum_stub_pairs]

end Stubs

open scoped Classical in
/-- With `∑_i k_i = 2E`, the half-edges number `2E` and their pairings are `(2E - 1)!! > 0`. -/
private theorem model_card_pairings (k : Fin N → ℕ) {E : ℕ} (hk : ∑ i, k i = 2 * E) :
    (Fintype.card (Stub k) : ℝ) = 2 * E ∧
      (0 : ℝ) < #{σ : Equiv.Perm (Stub k) | IsPairing σ} := by
  have hc : Fintype.card (Stub k) = 2 * E := (model_card_stub k).trans hk
  refine ⟨by rw [hc]; push_cast; ring, ?_⟩
  rw [Nat.cast_pos]
  convert Nat.doubleFactorial_pos (2 * E - 1) using 1
  convert card_isPairing hc

/-- `2E - 1 ≠ 0` and `2E - 3 ≠ 0` for an integer `E`. -/
private theorem model_two_mul_sub_ne_zero (E : ℕ) :
    (2 * (E : ℝ) - 1) ≠ 0 ∧ (2 * (E : ℝ) - 3) ≠ 0 := by
  constructor <;> intro h
  · have : (2 * E : ℝ) = 1 := by linarith
    norm_cast at this
    omega
  · have : (2 * E : ℝ) = 3 := by linarith
    norm_cast at this
    omega

/-- **Sec. II** (`peixoto2017:sec2:multiedge`), the self-loops. In the configuration model with
`2E` half-edges, each pair of distinct half-edges is paired with probability `1/(2E - 1)`, so
that the expected number of self-loops is `∑_i C(k_i, 2)/(2E - 1)`. -/
theorem sec2_multiedge_selfLoops (k : Fin N → ℕ) (E : ℕ) (hk : ∑ i, k i = 2 * E) :
    HasSum (fun A : Fin N → Fin N → ℕ => configModel k A * selfLoopCount A)
      (∑ i, ((k i).choose 2 : ℝ) / (2 * E - 1)) := by
  classical
  have h := model_configModel_hasSum k (fun A => (selfLoopCount A : ℝ))
  rw [model_sum_selfLoopCount] at h
  obtain ⟨hn, hP⟩ := model_card_pairings k hk
  convert h using 1
  rw [hn, ← sum_div]
  field_simp

/-- **Sec. II** (`peixoto2017:sec2:multiedge`), the parallel edges. In the configuration model
with `2E` half-edges, two disjoint pairs of half-edges are both paired with probability
`1/((2E - 1)(2E - 3))`; two half-edges of `i` and two of `j ≠ i` form two edges between `i` and
`j` in two ways, so that the expected number of pairs of parallel edges is
`∑_{i<j} 2 C(k_i, 2) C(k_j, 2)/((2E - 1)(2E - 3))`. (For `E ≤ 1` both sides are zero.) -/
theorem sec2_multiedge_parallelPairs (k : Fin N → ℕ) (E : ℕ) (hk : ∑ i, k i = 2 * E) :
    HasSum (fun A : Fin N → Fin N → ℕ => configModel k A * parallelPairCount A)
      (∑ i, ∑ j ∈ Ioi i,
        2 * ((k i).choose 2 : ℝ) * (k j).choose 2 / ((2 * E - 1) * (2 * E - 3))) := by
  classical
  have h := model_configModel_hasSum k (fun A => (parallelPairCount A : ℝ))
  obtain ⟨hn, hP⟩ := model_card_pairings k hk
  have hsum : ∑ σ ∈ ({σ | IsPairing σ} : Finset (Equiv.Perm (Stub k))),
      (parallelPairCount (pairingAdj k σ) : ℝ) =
      ∑ i, ∑ j ∈ Ioi i, 1 / 2 * ((#{σ : Equiv.Perm (Stub k) | IsPairing σ} : ℝ) /
          (((Fintype.card (Stub k) : ℝ) - 1) * ((Fintype.card (Stub k) : ℝ) - 3)) *
        ((k i : ℝ) * ((k i : ℝ) - 1) * ((k j : ℝ) * ((k j : ℝ) - 1)))) := by
    simp only [parallelPairCount, Nat.cast_sum, Nat.cast_choose_two]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← model_sum_parallel k (ne_of_lt (mem_Ioi.1 hj)), mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    ring
  rw [hsum, hn] at h
  convert h using 1
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨h1, h3⟩ := model_two_mul_sub_ne_zero E
  simp only [Nat.cast_choose_two]
  field_simp

/-- The expected number of self-loops and pairs of parallel edges in the configuration model, in
terms of `a_i = k_i (k_i - 1)` and `K = ∑_i a_i`:
`K/(2(2E - 1)) + (K² - ∑_i a_i²)/(4(2E - 1)(2E - 3))`. -/
private theorem model_expected_multiedges (k : Fin N → ℕ) (E : ℕ) :
    ∑ i, ((k i).choose 2 : ℝ) / (2 * E - 1) + ∑ i, ∑ j ∈ Ioi i,
        2 * ((k i).choose 2 : ℝ) * (k j).choose 2 / ((2 * E - 1) * (2 * E - 3)) =
      (∑ i, (k i : ℝ) * ((k i : ℝ) - 1)) / (2 * (2 * E - 1)) +
        ((∑ i, (k i : ℝ) * ((k i : ℝ) - 1)) ^ 2 -
            ∑ i, ((k i : ℝ) * ((k i : ℝ) - 1)) ^ 2) / (4 * ((2 * E - 1) * (2 * E - 3))) := by
  set a : Fin N → ℝ := fun i => (k i : ℝ) * ((k i : ℝ) - 1) with ha
  have hpairs : ∑ i, ∑ j ∈ Ioi i, a i * a j = ((∑ i, a i) ^ 2 - ∑ i, a i ^ 2) / 2 := by
    have h := Fin.sum_lt_add_half_diag (F := fun i j => a i * a j) fun i j => mul_comm _ _
    simp only [filter_lt_eq_Ioi] at h
    rw [← sum_mul_sum, ← sq] at h
    simp only [← sq] at h
    rw [← sum_div] at h
    linarith
  have hA : ∑ i, ((k i).choose 2 : ℝ) / (2 * E - 1) = (∑ i, a i) / (2 * (2 * E - 1)) := by
    rw [← sum_div, ← div_div]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_choose_two]
  have hB : ∑ i, ∑ j ∈ Ioi i,
      2 * ((k i).choose 2 : ℝ) * (k j).choose 2 / ((2 * E - 1) * (2 * E - 3)) =
      ((∑ i, a i) ^ 2 - ∑ i, a i ^ 2) / (4 * ((2 * E - 1) * (2 * E - 3))) := by
    have h2 : ∀ i, ∑ j ∈ Ioi i,
        2 * ((k i).choose 2 : ℝ) * (k j).choose 2 / ((2 * E - 1) * (2 * E - 3)) =
        (∑ j ∈ Ioi i, a i * a j) / 2 / ((2 * E - 1) * (2 * E - 3)) := by
      intro i
      rw [sum_div, sum_div]
      refine sum_congr rfl fun j _ => ?_
      simp only [ha, Nat.cast_choose_two]
      ring
    rw [sum_congr rfl fun i _ => h2 i, ← sum_div, ← sum_div, hpairs, div_div, div_div]
    congr 1
    ring
  rw [hA, hB]

/-- **Sec. II** (`peixoto2017:sec2:multiedge`). In the configuration model with all degrees at
most `d`, the expected number of self-loops plus the expected number of pairs of parallel edges is
at most `d(d - 1)`, whatever the numbers of nodes and edges.

From the exact expectations (`sec2_multiedge_selfLoops`, `sec2_multiedge_parallelPairs`) and
`∑_i k_i(k_i - 1) ≤ 2E(d - 1)`, the sum is at most
`(d - 1)E/(2E - 1) + (d - 1)²E²/((2E - 1)(2E - 3))` for `E ≥ 2`, at most `(3/5) d(d - 1)` for
`E ≥ 3`, and it tends to `(d² - 1)/4` for `d`-regular degrees as `E → ∞`. For `E = 1` the second
term is not positive and the first is at most `d - 1`. For `E = 2`, with `a_i = k_i (k_i - 1)`,
the second term is `∑_i a_i ∑_{j ≠ i} a_j/12 ≤ (d - 1) ∑_i a_i (4 - k_i)/12 ≤ 2(d - 1)/3`, since
`k (k - 1)(4 - k) ≤ 2k` for `k ≤ 4`, so that the sum is at most `4(d - 1)/3`. -/
theorem sec2_multiedge (k : Fin N → ℕ) (E d : ℕ) (hk : ∑ i, k i = 2 * E) (hd : ∀ i, k i ≤ d) :
    ∑' A : Fin N → Fin N → ℕ,
        configModel k A * ((selfLoopCount A + parallelPairCount A : ℕ) : ℝ) ≤
      (d : ℝ) * ((d : ℝ) - 1) := by
  have hsum := (sec2_multiedge_selfLoops k E hk).add (sec2_multiedge_parallelPairs k E hk)
  rw [show (fun A : Fin N → Fin N → ℕ =>
      configModel k A * ((selfLoopCount A + parallelPairCount A : ℕ) : ℝ)) =
      fun A => configModel k A * selfLoopCount A + configModel k A * parallelPairCount A by
    funext A; push_cast; ring, hsum.tsum_eq, model_expected_multiedges]
  set a : Fin N → ℝ := fun i => (k i : ℝ) * ((k i : ℝ) - 1) with ha
  set K := ∑ i, a i with hK
  set x : ℝ := (d : ℝ) - 1 with hx
  have ha0 : ∀ i, 0 ≤ a i := fun i => by
    simp only [ha]
    rcases Nat.eq_zero_or_pos (k i) with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k i := by exact_mod_cast h
      nlinarith
  have hax : ∀ i, a i ≤ x * k i := fun i => by
    simp only [ha, hx]
    have : (k i : ℝ) ≤ d := by exact_mod_cast hd i
    nlinarith [Nat.cast_nonneg (α := ℝ) (k i)]
  have hkE : ∑ i, (k i : ℝ) = 2 * E := by exact_mod_cast hk
  have hK0 : 0 ≤ K := sum_nonneg fun i _ => ha0 i
  have hKx : K ≤ x * (2 * E) := by
    rw [← hkE, mul_sum]
    exact sum_le_sum fun i _ => hax i
  -- `R = K² - ∑ a_i² = ∑_i a_i (K - a_i)` lies between `0` and `K²`
  have hR : K ^ 2 - ∑ i, a i ^ 2 = ∑ i, a i * (K - a i) := by
    rw [sq K, hK, sum_mul]
    simp only [mul_sub, sum_sub_distrib, sq, ← hK]
  have hR0 : 0 ≤ K ^ 2 - ∑ i, a i ^ 2 := by
    rw [hR]
    refine sum_nonneg fun i _ => mul_nonneg (ha0 i) ?_
    rw [hK, sub_nonneg]
    exact single_le_sum (fun j _ => ha0 j) (mem_univ i)
  have hRK : K ^ 2 - ∑ i, a i ^ 2 ≤ K ^ 2 := by
    have : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hdd : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ d := by exact_mod_cast h
      nlinarith
  set R := K ^ 2 - ∑ i, a i ^ 2 with hRdef
  rcases Nat.lt_or_ge E 3 with hE | hE
  · interval_cases E
    · -- no half-edges
      have hK' : K = 0 := le_antisymm (by simpa using hKx) hK0
      have hR' : R = 0 := le_antisymm (by rw [hK'] at hRK; simpa using hRK) hR0
      rw [hK', hR']
      norm_num
      exact hdd
    · -- one edge: the second term is `-R/4 ≤ 0`
      norm_num at hKx ⊢
      have : K / 2 ≤ x := by linarith
      nlinarith
    · -- two edges: `R = ∑_i a_i (K - a_i) ≤ ∑_i 2 x k_i = 8x`
      norm_num at hKx hkE
      have hx0 : 0 ≤ x := by nlinarith
      have hRx : R ≤ 8 * x := by
        rw [hR]
        have hle : ∀ i, a i * (K - a i) ≤ 2 * x * k i := by
          intro i
          have hKa : K - a i ≤ x * (4 - k i) := by
            have h1 := add_sum_erase univ a (mem_univ i)
            have h2 := add_sum_erase univ (fun j => (k j : ℝ)) (mem_univ i)
            have h3 : ∑ j ∈ univ.erase i, a j ≤ ∑ j ∈ univ.erase i, x * k j :=
              sum_le_sum fun j _ => hax j
            rw [← mul_sum] at h3
            have hS' : ∑ j ∈ univ.erase i, (k j : ℝ) = 4 - k i := by linarith
            rw [hS'] at h3
            rw [hK]
            linarith
          have hki : k i ≤ 4 := by
            have := single_le_sum (f := k) (fun j _ => Nat.zero_le _) (mem_univ i)
            omega
          have hpt : a i * (4 - k i) ≤ 2 * k i := by
            simp only [ha]
            interval_cases (k i) <;> norm_num
          calc a i * (K - a i) ≤ a i * (x * (4 - k i)) :=
                mul_le_mul_of_nonneg_left hKa (ha0 i)
            _ = x * (a i * (4 - k i)) := by ring
            _ ≤ x * (2 * k i) := mul_le_mul_of_nonneg_left hpt hx0
            _ = 2 * x * k i := by ring
        calc ∑ i, a i * (K - a i) ≤ ∑ i, 2 * x * k i := sum_le_sum fun i _ => hle i
          _ = 8 * x := by rw [← mul_sum, hkE]; ring
      norm_num
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · interval_cases d
        · norm_num [hx] at hx0
        · norm_num [hx] at hKx hRx ⊢
          nlinarith
      · have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
        nlinarith
  · have hE' : (3 : ℝ) ≤ E := by exact_mod_cast hE
    have hx0 : 0 ≤ x := by nlinarith
    have hD1 : 0 < 2 * (E : ℝ) - 1 := by linarith
    have hD3 : 0 < 2 * (E : ℝ) - 3 := by linarith
    have h1 : K / (2 * (2 * E - 1)) ≤ 3 / 5 * x := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : R / (4 * ((2 * E - 1) * (2 * E - 3))) ≤ 3 / 5 * x ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hK2 : K ^ 2 ≤ (x * (2 * E)) ^ 2 := pow_le_pow_left₀ hK0 hKx 2
      have hE2 : 5 * (E : ℝ) ^ 2 ≤ 3 * ((2 * E - 1) * (2 * E - 3)) := by nlinarith
      nlinarith [sq_nonneg x]
    nlinarith

/-- **Sec. II** (`peixoto2017:sec2:multiedge`). "As is true with the traditional configuration
model, the probability of multiple edges will decrease with `1/N` for sparse networks with
`E ∝ N` edges": in the configuration model with all degrees at most `d` and `E ≥ cN` edges, the
expected number of self-loops and pairs of parallel edges per edge is at most `d(d - 1)/(cN)`.

The claim is read per edge: the expected number of self-loops and pairs of parallel edges divided
by the number of edges. The probability that the multigraph has some self-loop or some multiple
edge does not tend to zero: for `3`-regular degrees it is at least `1/2` for every `N`
(`sec2_multiedge_cubic`) and tends to `1 - e^{-2} ≈ 0.865`, by Bollobás's theorem that a random
`3`-regular configuration is simple with probability tending to `e^{-2}` (B. Bollobás, Eur. J.
Comb. 1 (1980), 311-316, Theorem 2; cited, not proved here).

The paper's condition, sparse networks with `E ∝ N`, is not enough. With `S = ∑_i k_i (k_i - 1)`,
the expected numbers of self-loops and of pairs of parallel edges per edge are of the orders
`S/E²` and `S²/E³`, which are `O(1/N)` for bounded degrees, or more generally when `S = O(E)`. A
hub of degree `h` joined to `h` leaves has `E = N - 1` edges and about `1/4` self-loop per edge in
expectation (`sec2_multiedge_star`). -/
theorem sec2_multiedge_perEdge (k : Fin N → ℕ) (E d : ℕ) (hk : ∑ i, k i = 2 * E)
    (hd : ∀ i, k i ≤ d) {c : ℝ} (hc : 0 < c) (hE : c * N ≤ E) :
    (∑' A : Fin N → Fin N → ℕ,
        configModel k A * ((selfLoopCount A + parallelPairCount A : ℕ) : ℝ)) / E ≤
      (d : ℝ) * ((d : ℝ) - 1) / (c * N) := by
  have h := sec2_multiedge k E d hk hd
  have hdd : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ d := by exact_mod_cast h
      nlinarith
  rcases Nat.eq_zero_or_pos E with hE0 | hE0
  · rw [hE0, Nat.cast_zero, div_zero]
    exact div_nonneg hdd (mul_nonneg hc.le (Nat.cast_nonneg N))
  · -- `E ≥ 1` half-edges need a node, so that `cN > 0`
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN
        simp at hk
        omega
      · exact hN
    have hcN : 0 < c * N := mul_pos hc (by exact_mod_cast hN)
    have hE' : (0 : ℝ) < E := by exact_mod_cast hE0
    calc (∑' A : Fin N → Fin N → ℕ,
          configModel k A * ((selfLoopCount A + parallelPairCount A : ℕ) : ℝ)) / E
        ≤ (d : ℝ) * ((d : ℝ) - 1) / E := div_le_div_of_nonneg_right h hE'.le
      _ ≤ (d : ℝ) * ((d : ℝ) - 1) / (c * N) := div_le_div_of_nonneg_left hdd hcN hE

/-- **Bonferroni's inequality** for the self-loops of a multigraph with at most one self-loop at
each node (`A_ii ∈ {0, 2}`): with `S = ∑_i A_ii/2` self-loops,
`1[some self-loop or multiple edge] ≥ 1[S ≥ 1] ≥ S - C(S, 2)`, and
`2 C(S, 2) = ∑_{i ≠ j} (A_ii/2)(A_jj/2)`. -/
private theorem model_bonferroni (A : Fin N → Fin N → ℕ) (hA : ∀ i, A i i = 0 ∨ A i i = 2) :
    (selfLoopCount A : ℝ) - 1 / 8 * ∑ i, ∑ j, (if i ≠ j then (A i i : ℝ) * A j j else 0) ≤
      if 0 < selfLoopCount A + parallelPairCount A then 1 else 0 := by
  set L : Fin N → ℝ := fun i => (A i i : ℝ) / 2 with hL
  have hL2 : ∀ i, L i * L i = L i := fun i => by
    rcases hA i with h | h <;> simp [hL, h]
  have hm : (selfLoopCount A : ℝ) = ∑ i, L i := by
    rw [selfLoopCount, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases hA i with h | h <;> simp [hL, h]
  have hpairs : ∑ i, ∑ j, (if i ≠ j then (A i i : ℝ) * A j j else 0) =
      4 * ((∑ i, L i) ^ 2 - ∑ i, L i) := by
    have hrow : ∀ i, ∑ j, (if i ≠ j then (A i i : ℝ) * A j j else 0) =
        4 * (L i * ∑ j, L j - L i) := by
      intro i
      have h1 : ∀ j, (if i ≠ j then (A i i : ℝ) * A j j else 0) =
          4 * (L i * L j) - (if i = j then 4 * (L i * L j) else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp
        · simp only [hL, hij, ne_eq, not_false_eq_true, ite_true, ite_false, sub_zero]
          ring
      rw [sum_congr rfl fun j _ => h1 j, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_eq,
        ite_eq_left (mem_univ _), hL2]
      ring
    rw [sum_congr rfl fun i _ => hrow i, ← mul_sum, sum_sub_distrib, ← sum_mul, sq]
  rw [hpairs, ← hm]
  set m := selfLoopCount A
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0]
    norm_num
    split_ifs <;> norm_num
  · rw [ite_eq_left (by omega)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast h0
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · have : m = 1 := by omega
      rw [this]
      norm_num
    · have : (2 : ℝ) ≤ m := by exact_mod_cast h2
      nlinarith

/-- **Sec. II** (`peixoto2017:sec2:multiedge`), counterexample to the printed claim "the
probability of multiple edges will decrease with `1/N`". For `3`-regular degrees on `N = 2m`
nodes, `m ≥ 1`, the probability that the multigraph of the configuration model has a self-loop or
a pair of parallel edges is at least `1/2`, for every `N`; it tends to `1 - e^{-2} ≈ 0.865`, by
Bollobás's theorem that a random `3`-regular configuration is simple with probability tending to
`e^{-2}` (B. Bollobás, Eur. J. Comb. 1 (1980), 311-316, Theorem 2; cited, not proved here: the
numbers of self-loops and of double edges tend to independent Poisson laws of means `1` and `1`).
The expected number per edge does tend to zero (`sec2_multiedge_perEdge`).

The bound comes from the self-loops alone: their number `S` satisfies
`1[S ≥ 1] ≥ S - C(S, 2)`, with `E[S] = 3N/(3N - 1)` (`sec2_multiedge_selfLoops`) and, since a node
of degree `3` carries at most one self-loop, `E[C(S, 2)] = 9 C(N, 2)/((3N - 1)(3N - 3)) =
3N/(2(3N - 1))`, so that a self-loop has probability at least `3N/(2(3N - 1)) > 1/2` (equality at
`N = 2`). Numbers: the probability is `1` at `N = 2` and `337/385 ≈ 0.875` at `N = 4` (exact),
and about `0.868, 0.864, 0.866` at `N = 10², 10³, 10⁴` (simulated). -/
theorem sec2_multiedge_cubic (m : ℕ) (hm : 1 ≤ m) :
    1 / 2 ≤ ∑' A : Fin (2 * m) → Fin (2 * m) → ℕ, configModel (fun _ => 3) A *
      (if 0 < selfLoopCount A + parallelPairCount A then 1 else 0) := by
  classical
  set k : Fin (2 * m) → ℕ := fun _ => 3 with hk_def
  have hki : ∀ i, k i = 3 := fun _ => rfl
  have hk : ∑ i, k i = 2 * (3 * m) := by
    simp only [hki, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  obtain ⟨hn, hP⟩ := model_card_pairings k hk
  rw [(model_configModel_hasSum k
    (fun A => if 0 < selfLoopCount A + parallelPairCount A then (1 : ℝ) else 0)).tsum_eq]
  -- at a node of degree `3` the multigraph of a pairing has `A_ii ∈ {0, 2}`
  have hloop : ∀ σ ∈ ({σ | IsPairing σ} : Finset (Equiv.Perm (Stub k))), ∀ i,
      pairingAdj k σ i i = 0 ∨ pairingAdj k σ i i = 2 := by
    intro σ hσ i
    have hσ' : IsPairing σ := (mem_filter.1 hσ).2
    have hev := (isAdj_pairingAdj k hσ').2 i
    have hle : pairingAdj k σ i i ≤ 3 := by
      have := single_le_sum (f := pairingAdj k σ i) (fun j _ => Nat.zero_le _) (mem_univ i)
      have hdeg := congrFun (degree_pairingAdj k σ) i
      simp only [degree] at hdeg
      rw [hdeg] at this
      exact this
    obtain ⟨r, hr⟩ := hev
    omega
  have hlow : ∑ σ ∈ ({σ | IsPairing σ} : Finset (Equiv.Perm (Stub k))),
      ((selfLoopCount (pairingAdj k σ) : ℝ) - 1 / 8 * ∑ i, ∑ j,
        (if i ≠ j then (pairingAdj k σ i i : ℝ) * pairingAdj k σ j j else 0)) ≤
      ∑ σ ∈ ({σ | IsPairing σ} : Finset (Equiv.Perm (Stub k))),
        (if 0 < selfLoopCount (pairingAdj k σ) + parallelPairCount (pairingAdj k σ)
          then (1 : ℝ) else 0) :=
    sum_le_sum fun σ hσ => model_bonferroni _ (hloop σ hσ)
  have hpair : ∑ σ ∈ ({σ | IsPairing σ} : Finset (Equiv.Perm (Stub k))), ∑ i, ∑ j,
      (if i ≠ j then (pairingAdj k σ i i : ℝ) * pairingAdj k σ j j else 0) =
      ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        (if i ≠ j then (#{σ : Equiv.Perm (Stub k) | IsPairing σ} : ℝ) /
          (((Fintype.card (Stub k) : ℝ) - 1) * ((Fintype.card (Stub k) : ℝ) - 3)) * 36
        else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [model_sum_loops k hij]
      congr 1
      norm_num [hki]
    · simp
  have hcount : ∀ c : ℝ, ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), (if i ≠ j then c else 0) =
      2 * m * (2 * m - 1) * c := by
    intro c
    have hrow : ∀ i : Fin (2 * m), ∑ j : Fin (2 * m), (if i ≠ j then c else 0) =
        (2 * m - 1) * c := by
      intro i
      rw [← sum_filter, sum_const, nsmul_eq_mul, filter_ne, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [sum_congr rfl fun i _ => hrow i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hC : ∑ i : Fin (2 * m), ((k i).choose 2 : ℝ) = 6 * m := by
    simp only [hki, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Nat.choose]
    ring
  have hval : ∑ σ ∈ ({σ | IsPairing σ} : Finset (Equiv.Perm (Stub k))),
      ((selfLoopCount (pairingAdj k σ) : ℝ) - 1 / 8 * ∑ i, ∑ j,
        (if i ≠ j then (pairingAdj k σ i i : ℝ) * pairingAdj k σ j j else 0)) =
      (#{σ : Equiv.Perm (Stub k) | IsPairing σ} : ℝ) * (3 * m / (6 * m - 1)) := by
    rw [sum_sub_distrib, model_sum_selfLoopCount, ← mul_sum, hpair, hcount, hC, hn]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h6 : (6 * (m : ℝ) - 1) ≠ 0 := by linarith
    have h3 : (6 * (m : ℝ) - 3) ≠ 0 := by linarith
    have h2 : (2 * (m : ℝ) - 1) ≠ 0 := by linarith
    push_cast
    rw [show 2 * (3 * (m : ℝ)) = 6 * m by ring]
    rw [show (6 * (m : ℝ) - 3) = 3 * (2 * m - 1) by ring]
    set X : ℝ := (#{σ : Equiv.Perm (Stub k) | IsPairing σ} : ℝ)
    have h : 2 * (m : ℝ) * (2 * m - 1) * (X / ((6 * m - 1) * (3 * (2 * m - 1))) * 36) =
        X * (24 * m) / (6 * m - 1) := by
      rw [div_mul_eq_mul_div, mul_div_assoc',
        div_eq_div_iff (mul_ne_zero h6 (mul_ne_zero three_ne_zero h2)) h6]
      ring
    rw [h]
    field_simp
    ring
  rw [le_div_iff₀ hP]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfrac : 1 / 2 ≤ 3 * (m : ℝ) / (6 * m - 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  calc 1 / 2 * (#{σ : Equiv.Perm (Stub k) | IsPairing σ} : ℝ)
      ≤ (#{σ : Equiv.Perm (Stub k) | IsPairing σ} : ℝ) * (3 * m / (6 * m - 1)) := by nlinarith
    _ = _ := hval.symm
    _ ≤ _ := hlow

/-- **Sec. II** (`peixoto2017:sec2:multiedge`), counterexample to the per-edge reading under the
paper's condition alone, sparse networks with `E ∝ N`. A hub of degree `h` joined to `h` leaves,
on `N = h + 1` nodes, has `E = h = N - 1` edges, and in the configuration model its expected
number of self-loops is `C(h, 2)/(2h - 1) ≥ (h - 1)/4`, so that the expected number per edge
tends to `1/4` and not to zero. The per-edge bound of `sec2_multiedge_perEdge` needs bounded
degrees. -/
theorem sec2_multiedge_star (h : ℕ) :
    let k : Fin (h + 1) → ℕ := fun i => if i = 0 then h else 1
    ∑ i, k i = 2 * h ∧
      HasSum (fun A : Fin (h + 1) → Fin (h + 1) → ℕ => configModel k A * selfLoopCount A)
        ((h.choose 2 : ℝ) / (2 * h - 1)) ∧
      ((h : ℝ) - 1) / 4 ≤ (h.choose 2 : ℝ) / (2 * h - 1) := by
  intro k
  have hk0 : k 0 = h := ite_eq_left rfl
  have hks : ∀ j : Fin h, k j.succ = 1 := fun j => ite_eq_right (Fin.succ_ne_zero j)
  have hsum : ∑ i, k i = 2 * h := by
    rw [Fin.sum_univ_succ, hk0]
    simp only [hks, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    ring
  refine ⟨hsum, ?_, ?_⟩
  · convert sec2_multiedge_selfLoops k h hsum using 1
    rw [Fin.sum_univ_succ, hk0]
    simp [hks]
  · rcases Nat.eq_zero_or_pos h with rfl | hh
    · norm_num
    · have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
      rw [Nat.cast_choose_two, div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith

/-- `Ξ(A) > 0`. -/
private theorem model_xi_pos (A : Fin N → Fin N → ℕ) : 0 < xi A :=
  div_pos (prod_pos fun i _ => by positivity)
    (mul_pos (prod_pos fun i _ => prod_pos fun j _ => by positivity)
      (prod_pos fun i _ => by exact_mod_cast Nat.doubleFactorial_pos _))

/-- With every node in a group of its own (`b = id`), the edge counts between groups are the
adjacency counts. -/
private theorem model_blockEdges_id (A : Fin N → Fin N → ℕ) : blockEdges A id = A := by
  funext r s
  simp [blockEdges, Finset.filter_eq']

/-- A multigraph `A` with every node in a group of its own and `e = A` has probability one under
the likelihood of Eq. (3): `Ξ(A)/Ω(A) = 1`. -/
private theorem model_likelihood_id (A : Fin N → Fin N → ℕ) (hA : IsAdj A) :
    likelihood (degree A) A id A = 1 := by
  rw [equation3, ite_eq_left ⟨hA, rfl, model_blockEdges_id A⟩, omega_eq_xi]
  exact div_self (model_xi_pos A).ne'

/-- **Sec. II** (`peixoto2017:sec2:multiedge`), with more than one group. The paper states that
multiple edges become rare in sparse networks for the model of Eq. (3) as for the configuration
model; with more than one group this needs assumptions on the groups. Two groups of one node
each, with `e_12 = E`: the likelihood of Eq. (3) gives probability one to the multigraph with `E`
parallel edges between the two nodes, which has `C(E, 2)` pairs of parallel edges. -/
theorem sec2_multiedge_twoSingletons (E : ℕ) :
    let A : Fin 2 → Fin 2 → ℕ := fun i j => if i = j then 0 else E
    likelihood (fun _ => E) A id A = 1 ∧ numEdges A = E ∧ parallelPairCount A = E.choose 2 := by
  intro A
  have hA : IsAdj A := ⟨fun i j => by simp only [A, eq_comm], fun i => by simp [A]⟩
  have hdeg : degree A = fun _ => E := by
    funext i
    fin_cases i <;> simp [degree, A, Fin.sum_univ_two]
  refine ⟨hdeg ▸ model_likelihood_id A hA, ?_, ?_⟩
  · simp only [numEdges, A, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, zero_add, add_zero]
    simp
    omega
  · have h0 : Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Ioi (1 : Fin 2) = ∅ := by decide
    simp [parallelPairCount, A, Fin.sum_univ_two, h0, h1]

/-- **Sec. II** (`peixoto2017:sec2:multiedge`), with more than one group, in the sparse regime.
The paper states that the multiple edges of the model of Eq. (3) decrease with `1/N` for sparse
networks with `E ∝ N` edges; with more than one group this is false without assumptions on the
groups, even with bounded degrees. The `N = 2m` nodes in `2m` groups of one node, the groups
`2t` and `2t + 1` joined by `e_rs = 2`: every degree is `2`, `E = N`, and the likelihood gives
probability one to the multigraph with a double edge between the nodes `2t` and `2t + 1`, which
has `N/2` pairs of parallel edges, one half per edge for every `N`. -/
theorem sec2_multiedge_pairedSingletons (m : ℕ) :
    let A : Fin (2 * m) → Fin (2 * m) → ℕ :=
      fun i j => if i ≠ j ∧ (i : ℕ) / 2 = (j : ℕ) / 2 then 2 else 0
    likelihood (fun _ => 2) A id A = 1 ∧ numEdges A = 2 * m ∧ parallelPairCount A = m := by
  intro A
  have hA : IsAdj A := ⟨fun i j => by simp only [A, ne_comm, eq_comm], fun i => by simp [A]⟩
  -- the partner of `i`: `i + 1` for `i` even, `i - 1` for `i` odd
  have hpartner : ∀ i : Fin (2 * m),
      #{j : Fin (2 * m) | i ≠ j ∧ (i : ℕ) / 2 = (j : ℕ) / 2} = 1 := by
    intro i
    rw [card_eq_one]
    refine ⟨⟨if (i : ℕ) % 2 = 0 then i + 1 else i - 1, by split_ifs <;> omega⟩, ?_⟩
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, ne_eq, Fin.ext_iff]
    split_ifs <;> omega
  have hdeg : degree A = fun _ => 2 := by
    funext i
    simp only [degree, A]
    rw [sum_ite, sum_const, sum_const_zero, smul_eq_mul, add_zero, hpartner]
  refine ⟨hdeg ▸ model_likelihood_id A hA, ?_, ?_⟩
  · have := congrFun hdeg
    simp only [numEdges]
    have hs : ∑ i, ∑ j, A i j = 2 * (2 * m) := by
      change ∑ i, degree A i = 2 * (2 * m)
      simp only [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [hs]
    omega
  · -- the pairs `i < j` with `i/2 = j/2` are the `{2t, 2t + 1}`, one for each even `i`
    have hinner : ∀ i : Fin (2 * m), ∑ j ∈ Ioi i, (A i j).choose 2 =
        if (i : ℕ) % 2 = 0 then 1 else 0 := by
      intro i
      have hc : ∀ j ∈ Ioi i, (A i j).choose 2 = if (i : ℕ) / 2 = (j : ℕ) / 2 then 1 else 0 := by
        intro j hj
        have hij : i ≠ j := (ne_of_lt (mem_Ioi.1 hj))
        simp only [A, ne_eq, hij, not_false_eq_true, true_and]
        split_ifs <;> rfl
      rw [sum_congr rfl hc, sum_boole]
      split_ifs with h
      · rw [Nat.cast_id, card_eq_one]
        refine ⟨⟨i + 1, by omega⟩, ?_⟩
        ext j
        simp only [mem_filter, mem_Ioi, mem_singleton, Fin.ext_iff, Fin.lt_def]
        omega
      · rw [Nat.cast_id, card_eq_zero, filter_eq_empty_iff]
        intro j hj
        simp only [mem_Ioi, Fin.lt_def] at hj
        omega
    simp only [parallelPairCount, hinner]
    rw [sum_boole, Nat.cast_id]
    refine (card_nbij' (t := (univ : Finset (Fin m)))
      (fun i : Fin (2 * m) => (⟨(i : ℕ) / 2, by have := i.isLt; omega⟩ : Fin m))
      (fun t : Fin m => (⟨2 * t, by have := t.isLt; omega⟩ : Fin (2 * m))) ?_ ?_ ?_ ?_).trans
        (Finset.card_fin m)
    · intro i _
      exact mem_univ _
    · intro t _
      simp
    · intro i hi
      rw [mem_coe, mem_filter] at hi
      ext
      dsimp only
      omega
    · intro t _
      ext
      simp

/-! ## The entropy form of the prior of the partition (Eq. (18)) -/

/-- The entropy `H(n) = -∑_r (n_r/N) ln(n_r/N)` of the group sizes of a partition of `N` nodes,
in natural logarithm (Peixoto 2017, after Eq. (18)). -/
noncomputable def groupSizeEntropy (b : Fin N → Fin B) : ℝ :=
  ∑ r, Real.negMulLog ((blockSize b r : ℝ) / N)

/-! ### Stirling's formula -/

/-- **Stirling's upper bound** `ln m! ≤ m ln m - m + ½ ln m + 1` for `m ≥ 1`: the sequence
`m!/(√(2m) (m/exp 1)^m)` decreases from its value `exp 1/√2` at `m = 1`. -/
private theorem model_log_factorial_le {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m ! : ℝ) ≤ m * Real.log m - m + Real.log m / 2 + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hanti : Stirling.stirlingSeq (j + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  have hlog := Real.log_le_log (Stirling.stirlingSeq'_pos j) hanti
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
    Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_sqrt (by norm_num)]
    at hlog
  have hj : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hj.ne', Real.log_div hj.ne' (Real.exp_pos 1).ne',
    Real.log_exp] at hlog
  push_cast at hlog ⊢
  nlinarith

/-- **Stirling's lower bound** `ln m! ≥ m ln m - m + ½ ln m` for `m ≥ 1`
(`Stirling.le_log_factorial_stirling`, dropping `½ ln 2π > 0`). -/
private theorem model_le_log_factorial {m : ℕ} (hm : 1 ≤ m) :
    m * Real.log m - m + Real.log m / 2 ≤ Real.log (m ! : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (n := m) (by omega)
  have h2 : 0 ≤ Real.log (2 * Real.pi) / 2 := by
    have : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.two_le_pi]
    have := Real.log_nonneg this
    linarith
  linarith

/-! ### The method of types -/

/-- The functions `κ : ι → ℕ` with support in `s` and `∑ κ = m` number `((|s| m))`. -/
private theorem model_card_piAntidiag {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ℕ) :
    #(piAntidiag s m) = (#s).multichoose m := by
  rw [← card_finsuppAntidiag_nat_eq_multichoose, finsuppAntidiag, card_map, card_attach]

/-- `n! n^m ≤ m! n^n` for all natural numbers `n` and `m`, that is `n^m/m! ≤ n^n/n!`: the terms
of the exponential series of `e^n` are largest at `m = n`. -/
private theorem model_factorial_mul_pow_le (n m : ℕ) : n ! * n ^ m ≤ m ! * n ^ n := by
  rcases le_total n m with h | h
  · -- `n! n^{m - n} ≤ n! (n + 1)^{m - n} ≤ m!`
    have h1 := Nat.factorial_mul_pow_le_factorial (m := n) (n := m - n)
    rw [Nat.add_sub_cancel' h] at h1
    calc n ! * n ^ m = n ! * n ^ (m - n) * n ^ n := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
      _ ≤ n ! * (n + 1) ^ (m - n) * n ^ n := by gcongr; omega
      _ ≤ m ! * n ^ n := by gcongr
  · -- `n! = m! n(n - 1)⋯(m + 1) ≤ m! n^{n - m}`
    have h1 := Nat.factorial_mul_descFactorial (n := n) (k := n - m) (Nat.sub_le n m)
    rw [Nat.sub_sub_self h] at h1
    calc n ! * n ^ m = m ! * n.descFactorial (n - m) * n ^ m := by rw [h1]
      _ ≤ m ! * n ^ (n - m) * n ^ m := by gcongr; exact Nat.descFactorial_le_pow _ _
      _ = m ! * n ^ n := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]

/-- **The method of types**, upper bound: `(∑ f)!/∏ f_i! ⋅ ∏ f_i^{f_i} ≤ (∑ f)^{∑ f}`, the term
`k = f` of the multinomial expansion of `(∑_i f_i)^{∑ f}`. -/
private theorem model_multinomial_mul_prod_pow_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) :
    Nat.multinomial s f * ∏ i ∈ s, f i ^ f i ≤ (∑ i ∈ s, f i) ^ ∑ i ∈ s, f i := by
  set S := ∑ i ∈ s, f i
  set g : ι → ℕ := fun i => if i ∈ s then f i else 0 with hg
  have hgs : ∀ i ∈ s, g i = f i := fun i hi => by simp [hg, hi]
  have hmt := Finset.sum_pow_eq_sum_piAntidiag s f S
  simp only [Nat.cast_id] at hmt
  have hmem : g ∈ piAntidiag s S := by
    rw [mem_piAntidiag, sum_congr rfl hgs]
    refine ⟨rfl, fun i hi => ?_⟩
    by_contra h
    exact hi (by simp [hg, h])
  rw [hmt]
  convert single_le_sum (f := fun k => Nat.multinomial s k * ∏ i ∈ s, f i ^ k i)
    (fun _ _ => Nat.zero_le _) hmem using 1
  rw [Nat.multinomial_congr hgs]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [hgs i hi]

/-- **The method of types**, lower bound: `(∑ f)^{∑ f} ≤ T ⋅ (∑ f)!/∏ f_i! ⋅ ∏ f_i^{f_i}`, where
`T` is the number of types (the functions on `s` with the same sum): every term of the
multinomial expansion of `(∑_i f_i)^{∑ f}` is at most the term `k = f`
(`model_factorial_mul_pow_le`). -/
private theorem model_pow_le_card_mul_multinomial {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ ∑ i ∈ s, f i ≤
      #(piAntidiag s (∑ i ∈ s, f i)) * (Nat.multinomial s f * ∏ i ∈ s, f i ^ f i) := by
  set S := ∑ i ∈ s, f i
  rw [Finset.sum_pow_eq_sum_piAntidiag s f S, ← smul_eq_mul]
  simp only [Nat.cast_id]
  refine sum_le_card_nsmul _ _ _ fun k hk => ?_
  have hkS : ∑ i ∈ s, k i = S := (mem_piAntidiag.1 hk).1
  have hpos : 0 < (∏ i ∈ s, (k i)!) * ∏ i ∈ s, (f i)! := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have hk := Nat.multinomial_spec s k
  have hf := Nat.multinomial_spec s f
  rw [hkS] at hk
  calc (Nat.multinomial s k * ∏ i ∈ s, f i ^ k i) * ((∏ i ∈ s, (k i)!) * ∏ i ∈ s, (f i)!)
      = ((∏ i ∈ s, (k i)!) * Nat.multinomial s k) * ∏ i ∈ s, ((f i)! * f i ^ k i) := by
        rw [prod_mul_distrib]; ring
    _ ≤ ((∏ i ∈ s, (k i)!) * Nat.multinomial s k) * ∏ i ∈ s, ((k i)! * f i ^ f i) := by
        exact Nat.mul_le_mul_left _ (prod_le_prod₀ (fun i _ => Nat.zero_le _)
          fun i _ => model_factorial_mul_pow_le (f i) (k i))
    _ = (Nat.multinomial s f * ∏ i ∈ s, f i ^ f i) * ((∏ i ∈ s, (k i)!) * ∏ i ∈ s, (f i)!) := by
        rw [hk, ← hf, prod_mul_distrib]; ring

/-- The number of types: `((B N)) ≤ (N + 1)^{B - 1}` for `B ≥ 1`, since
`((B N)) = C(N + B - 1, B - 1) = ∏_{j=1}^{B-1} (N + j)/j` and `(N + j)/j ≤ N + 1`. -/
private theorem model_multichoose_le_succ_pow {B : ℕ} (hB : 1 ≤ B) (N : ℕ) :
    Nat.multichoose B N ≤ (N + 1) ^ (B - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, B = c + 1 := ⟨B - 1, by omega⟩
  rw [Nat.multichoose_eq, show c + 1 + N - 1 = N + c by omega, Nat.add_sub_cancel,
    Nat.choose_symm_add]
  induction c with
  | zero => simp
  | succ c ih =>
    have h := Nat.add_one_mul_choose_eq (N + c) c
    refine Nat.le_of_mul_le_mul_right (c := c + 1) ?_ (Nat.succ_pos c)
    rw [show N + (c + 1) = N + c + 1 by ring, ← h, pow_succ]
    calc (N + c + 1) * (N + c).choose c ≤ (N + c + 1) * (N + 1) ^ c := by
          gcongr; exact ih (by omega)
      _ ≤ (N + 1) ^ c * (N + 1) * (c + 1) := by
        rw [mul_comm (N + c + 1), mul_assoc]
        gcongr
        nlinarith

/-- `n H = n ln n - ∑_i f_i ln f_i` for counts `f` adding up to `n`, `H` the entropy of `f/n`. -/
private theorem model_mul_entropy {ι : Type*} (s : Finset ι) (f : ι → ℕ) {n : ℕ}
    (hn : ∑ i ∈ s, f i = n) :
    (n : ℝ) * ∑ i ∈ s, Real.negMulLog ((f i : ℝ) / n) =
      (n : ℝ) * Real.log n - ∑ i ∈ s, (f i : ℝ) * Real.log (f i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hN
  · have h0 : ∀ i ∈ s, f i = 0 := (sum_eq_zero_iff.1 hn)
    have h1 : ∑ i ∈ s, (f i : ℝ) * Real.log (f i) = 0 :=
      sum_eq_zero fun i hi => by simp [h0 i hi]
    rw [h1]
    simp
  have hsum : ∑ i ∈ s, (f i : ℝ) = n := by exact_mod_cast hn
  have hN' : (n : ℝ) ≠ 0 := by positivity
  rw [mul_sum, ← hsum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.eq_zero_or_pos (f i) with h0 | h0
  · simp [h0]
  · rw [hsum, Real.negMulLog, Real.log_div (by positivity) hN']
    field_simp
    ring

/-- `N H(n) = N ln N - ∑_r n_r ln n_r`. -/
private theorem model_mul_groupSizeEntropy (b : Fin N → Fin B) :
    (N : ℝ) * groupSizeEntropy b =
      (N : ℝ) * Real.log N - ∑ r, (blockSize b r : ℝ) * Real.log (blockSize b r) := by
  have h := NetworkScience.sum_blockSize b
  rw [Fintype.card_fin] at h
  exact model_mul_entropy univ (blockSize b) h

/-- `ln ∏_r n_r^{n_r} = ∑_r n_r ln n_r`. -/
private theorem model_log_prod_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Real.log (∏ i ∈ s, ((f i : ℝ) ^ f i)) = ∑ i ∈ s, (f i : ℝ) * Real.log (f i) := by
  rw [Real.log_prod fun i _ => ?_]
  · exact sum_congr rfl fun i _ => Real.log_pow _ _
  · rcases Nat.eq_zero_or_pos (f i) with h | h
    · simp [h]
    · positivity

/-- The method of types for the group sizes, in logarithms: with `M = N!/∏_r n_r!` and
`S = ∑_r n_r ln n_r`, `ln M + S ≤ N ln N ≤ ln ((B N)) + ln M + S`. -/
private theorem model_log_multinomial_bounds (b : Fin N → Fin B) :
    Real.log (Nat.multinomial univ (blockSize b)) +
        ∑ r, (blockSize b r : ℝ) * Real.log (blockSize b r) ≤ (N : ℝ) * Real.log N ∧
      (N : ℝ) * Real.log N ≤ Real.log (Nat.multichoose B N) +
        Real.log (Nat.multinomial univ (blockSize b)) +
        ∑ r, (blockSize b r : ℝ) * Real.log (blockSize b r) := by
  have hsum : ∑ r, blockSize b r = N := by
    have h := NetworkScience.sum_blockSize b
    rwa [Fintype.card_fin] at h
  have h1 := model_multinomial_mul_prod_pow_le univ (blockSize b)
  have h2 := model_pow_le_card_mul_multinomial univ (blockSize b)
  rw [hsum] at h1 h2
  rw [model_card_piAntidiag, card_univ, Fintype.card_fin] at h2
  have hM : (0 : ℝ) < Nat.multinomial univ (blockSize b) := by
    exact_mod_cast Nat.multinomial_pos _ _
  have hP : (0 : ℝ) < ∏ r, ((blockSize b r : ℝ) ^ blockSize b r) := prod_pos fun r _ => by
    rcases Nat.eq_zero_or_pos (blockSize b r) with h | h
    · simp [h]
    · positivity
  have hmc : (0 : ℝ) < Nat.multichoose B N := by
    have : 0 < #(piAntidiag (univ : Finset (Fin B)) N) := by
      rw [← hsum]
      exact card_pos.2 ⟨blockSize b, mem_piAntidiag.2 ⟨rfl, by simp⟩⟩
    rw [model_card_piAntidiag, card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hNN : Real.log ((N : ℝ) ^ N) = (N : ℝ) * Real.log N := Real.log_pow _ _
  constructor
  · have h1' : (Nat.multinomial univ (blockSize b) : ℝ) * ∏ r, ((blockSize b r : ℝ) ^ blockSize b r)
        ≤ (N : ℝ) ^ N := by exact_mod_cast h1
    have := Real.log_le_log (mul_pos hM hP) h1'
    rwa [Real.log_mul hM.ne' hP.ne', model_log_prod_pow, hNN] at this
  · have h2' : (N : ℝ) ^ N ≤ (Nat.multichoose B N : ℝ) *
        ((Nat.multinomial univ (blockSize b) : ℝ) *
          ∏ r, ((blockSize b r : ℝ) ^ blockSize b r)) := by
      exact_mod_cast h2
    have hNpos : (0 : ℝ) < (N : ℝ) ^ N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · simp [h]
      · positivity
    have := Real.log_le_log hNpos h2'
    rwa [Real.log_mul hmc.ne' (mul_pos hM hP).ne', Real.log_mul hM.ne' hP.ne', model_log_prod_pow,
      hNN, ← add_assoc] at this

/-- `ln ((B N)) ≤ (B - 1) ln(N + 1)`, also for `B = N = 0`. -/
private theorem model_log_multichoose_le (b : Fin N → Fin B) :
    Real.log (Nat.multichoose B N) ≤ ((B : ℝ) - 1) * Real.log (N + 1) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · have hN : N = 0 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · exact h
      · exact (b ⟨0, h⟩).elim0
    subst hN
    simp
  · have h := model_multichoose_le_succ_pow hB N
    have hpos : (0 : ℝ) < Nat.multichoose B N := by
      rw [Nat.multichoose_eq]
      exact_mod_cast Nat.choose_pos (by omega)
    have h' : (Nat.multichoose B N : ℝ) ≤ ((N : ℝ) + 1) ^ (B - 1) := by exact_mod_cast h
    calc Real.log (Nat.multichoose B N) ≤ Real.log (((N : ℝ) + 1) ^ (B - 1)) :=
          Real.log_le_log hpos h'
      _ = ((B : ℝ) - 1) * Real.log (N + 1) := by
          rw [Real.log_pow, Nat.cast_sub hB, Nat.cast_one]

/-- The prior `P(b, n | B)` is `1/(M ((B N)))`, `M = N!/∏_r n_r!`. -/
private theorem model_partitionPriorGivenB_eq (b : Fin N → Fin B) :
    partitionPriorGivenB b =
      ((Nat.multinomial univ (blockSize b) : ℝ) * (Nat.multichoose B N : ℝ))⁻¹ := by
  have hsum : ∑ r, blockSize b r = N := by
    have h := NetworkScience.sum_blockSize b
    rwa [Fintype.card_fin] at h
  have hspec := Nat.multinomial_spec univ (blockSize b)
  rw [hsum] at hspec
  rw [partitionPriorGivenB, ← hspec, Nat.cast_mul, Nat.cast_prod]
  have hP : (∏ r, ((blockSize b r)! : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun r _ => by positivity
  field_simp

/-- `ln P(b, n | B) = ∑_r ln n_r! - ln N! - ln ((B N))`. -/
private theorem model_log_partitionPriorGivenB (b : Fin N → Fin B) :
    Real.log (partitionPriorGivenB b) =
      ∑ r, Real.log ((blockSize b r)! : ℝ) - Real.log (N ! : ℝ) -
        Real.log (Nat.multichoose B N : ℝ) := by
  have hmc0 : (0 : ℝ) < Nat.multichoose B N := by
    rw [Nat.multichoose_eq]
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · exact (b ⟨0, hN⟩).elim0
    · exact_mod_cast Nat.choose_pos (by omega)
  have hP : (0 : ℝ) < ∏ r, ((blockSize b r)! : ℝ) := prod_pos fun r _ => by positivity
  rw [partitionPriorGivenB, Real.log_div (div_pos hP (by positivity)).ne' hmc0.ne',
    Real.log_div hP.ne' (by positivity), Real.log_prod fun r _ => by positivity]

/-- The core inequality of the Stirling route to the upper bound of Eq. (18): for real `M ≥ 1` and
`N ≥ M + 1`, the sum `((M + 1)/2) ln(N/(M + 1)) + M + 2 + N ln N + M ln M + ½ ln M` is at most
`(N + M) ln(N + M) + ½ ln(N + M) + ½ ln 2π`. By `ln(1 + x) ≥ 2x/(x + 2)`,
`N ln(1 + M/N) ≥ 2NM/(2N + M) ≥ 2M(M + 1)/(3M + 2)`; by `(N + M)²(M + 1) ≥ (2M + 1)² N`,
`M ln((N + M)/M) - (M/2) ln(N/(M + 1)) ≥ M ln((2M + 1)/M)`, which is at least
`M ln 2 + 2M/(4M + 1)`; and `½ ln((N + M)(M + 1)/(N M)) ≥ ½ ln(1 + 1/M) ≥ 1/(2M + 1)`. The rest is
`ln 2 > 0.69314` and `ln 2π ≥ 1 + ln 2` (`π > e`). -/
private theorem model_eq18_core {M N : ℝ} (hM : 1 ≤ M) (hN : M + 1 ≤ N) :
    (M + 1) / 2 * Real.log (N / (M + 1)) + (M + 2) + N * Real.log N + M * Real.log M +
        Real.log M / 2 ≤
      (N + M) * Real.log (N + M) + Real.log (N + M) / 2 + Real.log (2 * Real.pi) / 2 := by
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hNM : 0 < N + M := by linarith
  have hM1 : 0 < M + 1 := by linarith
  have hd : 0 ≤ N - M - 1 := by linarith
  -- `N ln(1 + M/N) ≥ 2NM/(2N + M) ≥ 2M(M + 1)/(3M + 2)`
  have h1 : 2 * M * (M + 1) / (3 * M + 2) ≤ N * Real.log (N + M) - N * Real.log N := by
    have h := Real.le_log_one_add_of_nonneg (x := M / N) (by positivity)
    rw [show 1 + M / N = (N + M) / N by field_simp, Real.log_div hNM.ne' hN0.ne'] at h
    have h' : 2 * (M / N) / (M / N + 2) = 2 * M / (M + 2 * N) := by
      field_simp
    rw [h'] at h
    have h2 : 2 * M * (M + 1) / (3 * M + 2) ≤ N * (2 * M / (M + 2 * N)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hM0.le hd, mul_nonneg (mul_nonneg hM0.le hd) hM0.le]
    nlinarith [mul_le_mul_of_nonneg_left h hN0.le]
  -- `M ln((N + M)/M) - (M/2) ln(N/(M + 1)) ≥ M ln((2M + 1)/M)`
  have hpoly : (2 * M + 1) ^ 2 * N ≤ (N + M) ^ 2 * (M + 1) := by
    nlinarith [mul_nonneg hd hd, mul_nonneg (mul_nonneg hd hd) hM0.le, mul_nonneg hd hM0.le]
  have hlogpoly := Real.log_le_log (by positivity) hpoly
  rw [Real.log_mul (by positivity) hN0.ne', Real.log_mul (by positivity) hM1.ne',
    Real.log_pow, Real.log_pow] at hlogpoly
  simp only [Nat.cast_ofNat] at hlogpoly
  have hdivN : Real.log (N / (M + 1)) = Real.log N - Real.log (M + 1) :=
    Real.log_div hN0.ne' hM1.ne'
  -- `ln((2M + 1)/M) = ln 2 + ln(1 + 1/(2M)) ≥ ln 2 + 2/(4M + 1)`
  have h2M : Real.log 2 + 2 / (4 * M + 1) ≤ Real.log (2 * M + 1) - Real.log M := by
    have h := Real.le_log_one_add_of_nonneg (x := 1 / (2 * M)) (by positivity)
    have he : 1 + 1 / (2 * M) = (2 * M + 1) / (2 * M) := by field_simp
    have he' : 2 * (1 / (2 * M)) / (1 / (2 * M) + 2) = 2 / (4 * M + 1) := by
      field_simp
      ring
    rw [he, he', Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) hM0.ne'] at h
    linarith
  -- `ln(1 + 1/M) ≥ 2/(2M + 1)`
  have hM1M : 2 / (2 * M + 1) ≤ Real.log (M + 1) - Real.log M := by
    have h := Real.le_log_one_add_of_nonneg (x := 1 / M) (by positivity)
    have he : 1 + 1 / M = (M + 1) / M := by field_simp
    have he' : 2 * (1 / M) / (1 / M + 2) = 2 / (2 * M + 1) := by
      field_simp
      ring
    rw [he, he', Real.log_div hM1.ne' hM0.ne'] at h
    exact h
  have hNle : Real.log N ≤ Real.log (N + M) := Real.log_le_log hN0 (by linarith)
  -- the constants: `ln 2 > 0.69314` and `ln 2π ≥ 1 + ln 2`, since `π > e`
  have hl2 : 0.69314 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hl2pi : 1 + Real.log 2 ≤ Real.log (2 * Real.pi) := by
    have hpi : Real.exp 1 ≤ Real.pi := by
      have := Real.exp_one_lt_d9
      have := Real.pi_gt_three
      linarith
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
    have := (Real.le_log_iff_exp_le Real.pi_pos).2 hpi
    linarith
  -- `2M(M + 1)/(3M + 2) ≥ 2M/3 + 2/15`, `2M/(4M + 1) ≥ 2/5`
  have hr1 : 2 * M / 3 + 2 / 15 ≤ 2 * M * (M + 1) / (3 * M + 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hr2 : 2 / 5 ≤ 2 * M / (4 * M + 1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hr3 : 2 * M / (4 * M + 1) = M * (2 / (4 * M + 1)) := by ring
  have hr4 : 0.621 ≤ 0.3598 * M + 2 / (2 * M + 1) / 2 := by
    have e : 0.3598 * M + 2 / (2 * M + 1) / 2 = (0.3598 * M * (2 * M + 1) + 1) / (2 * M + 1) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (M - 0.6)]
  have hMl2 : M * 0.69314 ≤ M * Real.log 2 := mul_le_mul_of_nonneg_left hl2.le hM0.le
  have hMl2M : M * (Real.log 2 + 2 / (4 * M + 1)) ≤
      M * (Real.log (2 * M + 1) - Real.log M) := mul_le_mul_of_nonneg_left h2M hM0.le
  have hA : M * (2 * Real.log (2 * M + 1) + Real.log N) ≤
      M * (2 * Real.log (N + M) + Real.log (M + 1)) := mul_le_mul_of_nonneg_left hlogpoly hM0.le
  rw [hdivN]
  linarith [hr1, hr2, hr3, hr4, hMl2, hMl2M, hA, hM1M, hNle, hl2pi, h1]

/-- **Eq. (18)** (`peixoto2017:eq18`). The prior `P(b, n | B) = P(b | n) P(n | B)` of
Eqs. (16)-(17), at the group sizes `n` of `b`, satisfies
`-N H(n) - (B - 1) ln(N + 1) ≤ ln P(b, n | B) ≤ -N H(n)`.

The paper writes `ln P(b, n | B) ≈ -N H(n) - B ln N`, from Stirling's approximation with `B ≪ N`,
and uses it as `ln P(b, n | B) = -N H(n) + O(B ln N)`; these bounds are that statement with
explicit constants, for every `N` and `B`. The term `-B ln N` itself is not the second-order term:
for fixed `B` and group sizes proportional to `N`,
`ln P(b, n | B) = -N H(n) - ((B - 1)/2) ln N + O(1)` (Stirling's formula with its `√(2πn)`
factors).

Proof: Stirling's formula with explicit bounds,
`m ln m - m + ½ ln(2πm) ≤ ln m! ≤ m ln m - m + ½ ln m + 1` for `m ≥ 1` (the sequence
`m!/(√(2m) (m/e)^m)` decreases from `e/√2` to `√π`), applied to the factorials of
`P(b | n) = ∏_r n_r!/N!` and of `P(n | B) = ((B N))^{-1}`. With `R(m) = ln m! - m ln m`,
`ln P(b, n | B) = -N H(n) + D - ln ((B N))`, `D = ∑_r R(n_r) - R(N)`. Let `k` be the number of
nonempty groups. If `k ≤ 1`, `D = 0`. If `k ≥ 2`, Stirling's bounds and `N ≤ k ∏_r n_r` (over the
nonempty groups) give `D ≥ ½ k ln 2π - ½ ln k - 1 ≥ 0`; and, since
`((B N)) ≥ ((k N)) = (N + k - 1)!/(N! (k - 1)!)`, Stirling's bounds at `(N + k - 1)!` and
`(k - 1)!` (the factor `N!` cancels against that of `P(b | n)`), with `∑_r ln n_r ≤ k ln(N/k)`
(concavity of the logarithm), give `D ≤ ln ((k N))` (`model_eq18_core`). The lower bound also uses
`((B N)) ≤ (N + 1)^{B - 1}`. -/
theorem equation18 (b : Fin N → Fin B) :
    -(N : ℝ) * groupSizeEntropy b - ((B : ℝ) - 1) * Real.log (N + 1) ≤
        Real.log (partitionPriorGivenB b) ∧
      Real.log (partitionPriorGivenB b) ≤ -(N : ℝ) * groupSizeEntropy b := by
  set n := blockSize b with hn_def
  set R : ℕ → ℝ := fun m => Real.log (m ! : ℝ) - m * Real.log m with hR
  set K := univ.filter fun r => n r ≠ 0 with hK
  have hsum : ∑ r, n r = N := by
    have h := NetworkScience.sum_blockSize b
    rwa [Fintype.card_fin] at h
  have hsumK : ∑ r ∈ K, n r = N := by
    rw [hK, sum_filter_ne_zero, hsum]
  have hsumKR : ∑ r ∈ K, (n r : ℝ) = N := by exact_mod_cast hsumK
  have hposK : ∀ r ∈ K, 1 ≤ n r := fun r hr => Nat.one_le_iff_ne_zero.2 (mem_filter.1 hr).2
  -- `ln P(b, n | B) = -N H(n) + D - ln ((B N))`
  have hD : ∑ r, R (n r) = ∑ r ∈ K, R (n r) := by
    rw [hK, sum_filter_of_ne]
    intro r _ hr
    by_contra h0
    exact hr (by simp [hR, h0])
  have hlogP : Real.log (partitionPriorGivenB b) =
      -(N : ℝ) * groupSizeEntropy b + (∑ r ∈ K, R (n r) - R N) -
        Real.log (Nat.multichoose B N : ℝ) := by
    rw [model_log_partitionPriorGivenB, neg_mul, model_mul_groupSizeEntropy, ← hD]
    simp only [hR, sum_sub_distrib]
    ring
  have hmc := model_log_multichoose_le b
  -- the bounds `0 ≤ D ≤ ln ((B N))`
  suffices h : 0 ≤ ∑ r ∈ K, R (n r) - R N ∧
      ∑ r ∈ K, R (n r) - R N ≤ Real.log (Nat.multichoose B N : ℝ) by
    rw [hlogP]
    constructor <;> linarith [h.1, h.2]
  rcases le_or_gt #K 1 with hk | hk
  · -- at most one nonempty group: `D = 0`
    have hD0 : ∑ r ∈ K, R (n r) = R N := by
      rcases K.eq_empty_or_nonempty with h | ⟨r₀, hr₀⟩
      · rw [h, sum_empty]
        rw [h, sum_empty] at hsumK
        rw [← hsumK]
        simp [hR]
      · have hK1 : K = {r₀} := Finset.eq_singleton_iff_unique_mem.2
          ⟨hr₀, fun r hr => Finset.card_le_one.1 hk r hr r₀ hr₀⟩
        rw [hK1, sum_singleton]
        rw [hK1, sum_singleton] at hsumK
        rw [hsumK]
    have hmc0 : 0 ≤ Real.log (Nat.multichoose B N : ℝ) := Real.log_natCast_nonneg _
    rw [hD0, sub_self]
    exact ⟨le_rfl, hmc0⟩
  · -- two nonempty groups or more: Stirling's bounds
    set k := #K with hk_def
    have hN1 : 1 ≤ N := by
      obtain ⟨r, hr⟩ := card_pos.1 (by omega : 0 < #K)
      have := single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hr
      have := hposK r hr
      omega
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlogK : ∀ r ∈ K, 0 < (n r : ℝ) := fun r hr => by
      have := hposK r hr
      positivity
    -- Stirling at each nonempty group
    have hlow : -(N : ℝ) + (∑ r ∈ K, Real.log (n r)) / 2 + k * (Real.log (2 * Real.pi) / 2) ≤
        ∑ r ∈ K, R (n r) := by
      calc -(N : ℝ) + (∑ r ∈ K, Real.log (n r)) / 2 + k * (Real.log (2 * Real.pi) / 2)
          = ∑ r ∈ K, (-(n r : ℝ) + Real.log (n r) / 2 + Real.log (2 * Real.pi) / 2) := by
            rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib, hsumKR, sum_div, sum_const,
              nsmul_eq_mul]
        _ ≤ ∑ r ∈ K, R (n r) := sum_le_sum fun r hr => by
            have := Stirling.le_log_factorial_stirling (n := n r) (by have := hposK r hr; omega)
            simp only [hR]
            linarith
    have hup : ∑ r ∈ K, R (n r) ≤ -(N : ℝ) + (∑ r ∈ K, Real.log (n r)) / 2 + k := by
      calc ∑ r ∈ K, R (n r) ≤ ∑ r ∈ K, (-(n r : ℝ) + Real.log (n r) / 2 + 1) :=
            sum_le_sum fun r hr => by
              have := model_log_factorial_le (hposK r hr)
              simp only [hR]
              linarith
        _ = -(N : ℝ) + (∑ r ∈ K, Real.log (n r)) / 2 + k := by
            rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib, hsumKR, sum_div, sum_const,
              nsmul_eq_mul, mul_one]
    have hRN : R N ≤ -(N : ℝ) + Real.log N / 2 + 1 := by
      have := model_log_factorial_le hN1
      simp only [hR]
      linarith
    have hl2pi : 1 + Real.log 2 ≤ Real.log (2 * Real.pi) := by
      have hpi : Real.exp 1 ≤ Real.pi := by
        have := Real.exp_one_lt_d9
        have := Real.pi_gt_three
        linarith
      rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
      have := (Real.le_log_iff_exp_le Real.pi_pos).2 hpi
      linarith
    have hl2 : 0.6931 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    refine ⟨?_, ?_⟩
    · -- `ln N ≤ ln k + ∑_r ln n_r`, from `N ≤ k ∏_r n_r`
      have hprod : N ≤ k * ∏ r ∈ K, n r := by
        calc N = ∑ r ∈ K, n r := hsumK.symm
          _ ≤ ∑ _r ∈ K, ∏ s ∈ K, n s := sum_le_sum fun r hr => single_le_prod hposK hr
          _ = k * ∏ r ∈ K, n r := by rw [sum_const, smul_eq_mul]
      have hprodR : (N : ℝ) ≤ (k : ℝ) * ∏ r ∈ K, (n r : ℝ) := by exact_mod_cast hprod
      have hlogN : Real.log N ≤ Real.log k + ∑ r ∈ K, Real.log (n r) := by
        have hpos : (0 : ℝ) < ∏ r ∈ K, (n r : ℝ) := prod_pos hlogK
        have := Real.log_le_log (by positivity) hprodR
        rwa [Real.log_mul (by positivity) hpos.ne',
          Real.log_prod fun r hr => (hlogK r hr).ne'] at this
      have hlogk : Real.log k ≤ k - 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
        linarith
      have hk2 : (0 : ℝ) ≤ k - 2 := by linarith
      linarith [mul_le_mul_of_nonneg_left hl2pi hk2, mul_nonneg hk2 (hl2.le.trans' (by norm_num))]
    · -- `((B N)) ≥ ((k N)) = (N + k - 1)!/(N! (k - 1)!)`
      obtain ⟨M, hM⟩ : ∃ M, k = M + 1 := ⟨k - 1, by omega⟩
      have hM1 : 1 ≤ M := by omega
      have hkB : k ≤ B := by
        have := card_le_univ K
        rwa [Fintype.card_fin] at this
      have hmcle : Nat.multichoose k N ≤ Nat.multichoose B N := by
        rw [Nat.multichoose_eq, Nat.multichoose_eq]
        exact Nat.choose_le_choose N (by omega)
      have hmck : Nat.multichoose k N * M ! * N ! = (M + N)! := by
        rw [Nat.multichoose_eq, show k + N - 1 = M + N by omega]
        exact Nat.add_choose_mul_factorial_mul_factorial M N
      have hmck0 : (0 : ℝ) < Nat.multichoose k N := by
        rw [Nat.multichoose_eq]
        exact_mod_cast Nat.choose_pos (by omega)
      have hlogmc : Real.log (Nat.multichoose k N : ℝ) ≤ Real.log (Nat.multichoose B N : ℝ) :=
        Real.log_le_log hmck0 (by exact_mod_cast hmcle)
      have hlogmck : Real.log (Nat.multichoose k N : ℝ) + Real.log (M ! : ℝ) + Real.log (N ! : ℝ) =
          Real.log ((M + N)! : ℝ) := by
        rw [← Real.log_mul hmck0.ne' (by positivity), ← Real.log_mul (by positivity)
          (by positivity), ← hmck]
        norm_cast
      -- `∑_r ln n_r ≤ k ln(N/k)`, by the tangents of the logarithm at `N/k`
      have hkR0 : (0 : ℝ) < k := by positivity
      have hNR0 : (0 : ℝ) < N := by positivity
      have hmean : ∑ r ∈ K, Real.log (n r) ≤ k * Real.log (N / k) := by
        have ha : (0 : ℝ) < N / k := by positivity
        have ht : ∀ r ∈ K, Real.log (n r) ≤ Real.log (N / k) + (n r : ℝ) / (N / k) - 1 :=
          fun r hr => by
            have := Real.log_le_sub_one_of_pos (div_pos (hlogK r hr) ha)
            rw [Real.log_div (hlogK r hr).ne' ha.ne'] at this
            linarith
        calc ∑ r ∈ K, Real.log (n r) ≤ ∑ r ∈ K, (Real.log (N / k) + (n r : ℝ) / (N / k) - 1) :=
              sum_le_sum ht
          _ = k * Real.log (N / k) := by
              rw [sum_sub_distrib, sum_add_distrib, ← sum_div, hsumKR, sum_const, sum_const,
                nsmul_eq_mul, nsmul_eq_mul, mul_one]
              field_simp
              ring
      have hMf := model_log_factorial_le hM1
      have hMNf := Stirling.le_log_factorial_stirling (n := M + N) (by omega)
      -- `k ≤ N`: every nonempty group has a node
      have hkN : k ≤ N :=
        calc k = ∑ _r ∈ K, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ r ∈ K, n r := sum_le_sum hposK
          _ = N := hsumK
      have hcore := model_eq18_core (M := (M : ℝ)) (N := (N : ℝ)) (by exact_mod_cast hM1)
        (by exact_mod_cast (show M + 1 ≤ N by omega))
      have hkM : (k : ℝ) = M + 1 := by exact_mod_cast hM
      rw [hkM] at hmean hup
      push_cast at hMNf
      rw [show ((M : ℝ) + N) = N + M from add_comm _ _] at hMNf
      have hRN' : R N = Real.log (N ! : ℝ) - N * Real.log N := rfl
      rw [hRN']
      linarith [hlogmc, hlogmck, hmean, hup, hMf, hMNf, hcore]

/-- **Eq. (18)** (`peixoto2017:eq18`), alternative proof by the method of types. The bounds of
`equation18`, `-N H(n) - (B - 1) ln(N + 1) ≤ ln P(b, n | B) ≤ -N H(n)`, from the multinomial
expansion of `N^N = (∑_r n_r)^N`: its term at `n` is `(N!/∏_r n_r!) ∏_r n_r^{n_r}`, and it is the
largest of the `((B N)) ≤ (N + 1)^{B - 1}` terms (the type class of `n` has the largest
probability under `n/N`), so that `e^{N H(n)}/((B N)) ≤ N!/∏_r n_r! ≤ e^{N H(n)}`. This is an
alternative proof, which no proof of the paper's results uses; `equation18` follows the paper's
derivation by Stirling's formula. -/
theorem equation18_methodOfTypes (b : Fin N → Fin B) :
    -(N : ℝ) * groupSizeEntropy b - ((B : ℝ) - 1) * Real.log (N + 1) ≤
        Real.log (partitionPriorGivenB b) ∧
      Real.log (partitionPriorGivenB b) ≤ -(N : ℝ) * groupSizeEntropy b := by
  obtain ⟨h1, h2⟩ := model_log_multinomial_bounds b
  have hmc := model_log_multichoose_le b
  have hH := model_mul_groupSizeEntropy b
  have hM : (0 : ℝ) < Nat.multinomial univ (blockSize b) := by
    exact_mod_cast Nat.multinomial_pos _ _
  have hmc0 : (0 : ℝ) < Nat.multichoose B N := by
    rw [Nat.multichoose_eq]
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · exact (b ⟨0, hN⟩).elim0
    · exact_mod_cast Nat.choose_pos (by omega)
  have hlog : Real.log (partitionPriorGivenB b) =
      -Real.log (Nat.multinomial univ (blockSize b)) - Real.log (Nat.multichoose B N) := by
    rw [model_partitionPriorGivenB_eq, Real.log_inv, Real.log_mul hM.ne' hmc0.ne']
    ring
  rw [hlog, neg_mul, hH]
  constructor <;> linarith

/-- **Sec. III B** (`peixoto2017:sec3b:marginal`). Replacing the hyperprior `P(n | B)` of
Eq. (17) by any other prior of the group sizes (a deeper Bayesian hierarchy) gains at most
`(B - 1) ln(N + 1)` in log-probability: if the other prior gives probability `Q ∈ (0, 1]` to the
group sizes `n` of `b`, then `ln(P(b | n) Q) - ln P(b, n | B) ≤ (B - 1) ln(N + 1)`. This is the
paper's "fairly marginal improvement proportional to `ln N`", at most `ln(N + 1)` per group.
(The hypothesis `0 < Q` is needed only because Lean's `log 0` is `0`.)

Proof: the gain is `ln Q + ln ((B N)) ≤ ln ((B N))`, the cost of the hyperprior, and Eq. (18) at
the partition with all the nodes in one group, where `P(b | n) = 1` and `H(n) = 0`, reads
`ln ((B N)) ≤ (B - 1) ln(N + 1)`. -/
theorem sec3b_marginal (b : Fin N → Fin B) {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q ≤ 1) :
    Real.log (partitionGivenSizes (blockSize b) b * Q) - Real.log (partitionPriorGivenB b) ≤
      ((B : ℝ) - 1) * Real.log (N + 1) := by
  -- the gain is `ln Q + ln ((B N)) ≤ ln ((B N))`, the cost of the hyperprior
  have hG : partitionGivenSizes (blockSize b) b =
      (∏ r, ((blockSize b r)! : ℝ)) / (N ! : ℝ) := by
    rw [partitionGivenSizes, ite_eq_left rfl]
  have hGpos : 0 < (∏ r, ((blockSize b r)! : ℝ)) / (N ! : ℝ) :=
    div_pos (prod_pos fun r _ => by positivity) (by positivity)
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · have hN : N = 0 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · exact h
      · exact (b ⟨0, h⟩).elim0
    subst hN
    rw [hG, partitionPriorGivenB]
    simp only [univ_eq_empty, prod_empty, Nat.factorial_zero, Nat.cast_one, div_one,
      Nat.multichoose_zero_right, one_mul, Real.log_one, sub_zero, CharP.cast_eq_zero, zero_add,
      mul_zero]
    exact Real.log_nonpos hQ0.le hQ1
  have hmc0 : (0 : ℝ) < Nat.multichoose B N := by
    rw [Nat.multichoose_eq]
    exact_mod_cast Nat.choose_pos (by omega)
  have hgain : Real.log (partitionGivenSizes (blockSize b) b * Q) -
      Real.log (partitionPriorGivenB b) = Real.log Q + Real.log (Nat.multichoose B N) := by
    rw [hG, partitionPriorGivenB, Real.log_mul hGpos.ne' hQ0.ne', Real.log_div hGpos.ne' hmc0.ne']
    ring
  -- `ln ((B N)) ≤ (B - 1) ln (N + 1)`: Eq. (18) at the partition with all nodes in one group,
  -- where `P(b | n) = 1` and `H = 0`
  set b₀ : Fin N → Fin B := fun _ => ⟨0, hB⟩ with hb₀
  have hsize : ∀ r, blockSize b₀ r = if r = ⟨0, hB⟩ then N else 0 := by
    intro r
    split_ifs with hr
    · subst hr
      simp [blockSize, hb₀]
    · simp [blockSize, hb₀, Ne.symm hr]
  have hH0 : groupSizeEntropy b₀ = 0 := by
    refine sum_eq_zero fun r _ => ?_
    rw [hsize]
    split_ifs
    · rcases Nat.eq_zero_or_pos N with h | h
      · simp [h]
      · rw [div_self (by positivity), Real.negMulLog_one]
    · simp
  have hP0 : partitionPriorGivenB b₀ = 1 / (Nat.multichoose B N : ℝ) := by
    rw [partitionPriorGivenB, prod_eq_single (⟨0, hB⟩ : Fin B) (fun r _ hr => by
      rw [hsize, ite_eq_right hr, Nat.factorial_zero, Nat.cast_one]) (by simp), hsize,
      ite_eq_left rfl, div_self (by positivity)]
  have h18 := (equation18 b₀).1
  rw [hH0, hP0, mul_zero, zero_sub, one_div, Real.log_inv] at h18
  have hQ : Real.log Q ≤ 0 := Real.log_nonpos hQ0.le hQ1
  rw [hgain]
  linarith

/-! ## The degree of a node under the non-degree-corrected prior (Sec. III C) -/

/-- The binomial law `Bin(e, 1/n)` at `d`: `C(e, d) (1/n)^d (1 - 1/n)^{e - d}`, the law of the
degree of a node in a group of `n` nodes with `e` half-edges under the non-degree-corrected prior
(Eq. (24)). -/
noncomputable def ndcDegreeLaw (e n d : ℕ) : ℝ :=
  (e.choose d : ℝ) * (1 / (n : ℝ)) ^ d * (1 - 1 / (n : ℝ)) ^ (e - d)

/-! ### The law of the degree of one node under a prior that is a product over the groups -/

/-- The sum over the degree sequences of a product over the groups, each factor depending only
on the degrees of its group, is the product over the groups of the sums over their degrees. -/
private theorem model_sum_prod_groups (b : Fin N → Fin B) (t : Fin B → Finset ℕ)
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

/-- The law of the degree of the node `i` under a distribution of the degree sequences that is a
product over the groups of factors `g r`, each vanishing unless the degrees of its group are at
most `M r`, and summing to `1` over them for every group other than that of `i`: the sum of the
factor of the group of `i` over the degree sequences of the group in which `i` has degree `d`. -/
private theorem model_hasSum_marginal (b : Fin N → Fin B) (M : Fin B → ℕ)
    (g : (r : Fin B) → ({j // b j = r} → ℕ) → ℝ)
    (hg : ∀ r κ, g r κ ≠ 0 → ∀ j, κ j ≤ M r) (i : Fin N)
    (h1 : ∀ r, r ≠ b i →
      ∑ κ ∈ Fintype.piFinset (fun _ : {j // b j = r} => range (M r + 1)), g r κ = 1)
    (d : ℕ) :
    HasSum (fun k : Fin N → ℕ => if k i = d then ∏ r, g r (fun j => k j.1) else 0)
      (∑ κ ∈ Fintype.piFinset (fun _ : {j // b j = b i} => range (M (b i) + 1)) with
        κ ⟨i, rfl⟩ = d, g (b i) κ) := by
  set g' : (r : Fin B) → ({j // b j = r} → ℕ) → ℝ := fun r κ =>
    if h : b i = r then (if κ ⟨i, h⟩ = d then g r κ else 0) else g r κ with hg'
  have hfun : ∀ k : Fin N → ℕ, (if k i = d then ∏ r, g r (fun j => k j.1) else 0) =
      ∏ r, g' r (fun j => k j.1) := by
    intro k
    by_cases hk : k i = d
    · rw [ite_eq_left hk]
      refine prod_congr rfl fun r _ => ?_
      rcases eq_or_ne (b i) r with rfl | h
      · simp only [hg', dite_true]
        exact (ite_eq_left hk).symm
      · simp only [hg', dite_eq_right h]
    · rw [ite_eq_right hk]
      refine (prod_eq_zero (mem_univ (b i)) ?_).symm
      simp only [hg', dite_true]
      exact ite_eq_right hk
  simp only [hfun]
  have hzero : ∀ k ∉ Fintype.piFinset (fun j => range (M (b j) + 1)),
      ∏ r, g' r (fun j => k j.1) = 0 := by
    intro k hk
    simp only [Fintype.mem_piFinset, mem_range, not_forall, not_lt] at hk
    obtain ⟨j, hj⟩ := hk
    refine prod_eq_zero (mem_univ (b j)) ?_
    have hgz : g (b j) (fun l => k l.1) = 0 := by
      by_contra hne
      have := hg (b j) _ hne ⟨j, rfl⟩
      simp only at this
      omega
    simp only [hg']
    split_ifs <;> simp [hgz]
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) hzero
  rw [model_sum_prod_groups b (fun r => range (M r + 1)) g'] at h
  convert h using 1
  rw [prod_eq_single (b i)]
  · simp only [hg', dite_true]
    rw [sum_filter]
  · intro r _ hr
    simp only [hg', dite_eq_right (Ne.symm hr)]
    exact h1 r hr
  · intro h
    exact absurd (mem_univ _) h

/-- The functions `κ : ι → ℕ` with `∑ κ = m` have their values in `{0, …, m}`: they are the
antidiagonal `piAntidiag univ m`. -/
private theorem model_filter_sum_eq_piAntidiag {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) :
    {κ ∈ Fintype.piFinset (fun _ : ι => range (m + 1)) | ∑ i, κ i = m} =
      piAntidiag univ m := by
  ext κ
  simp only [mem_filter, Fintype.mem_piFinset, mem_range, mem_piAntidiag, mem_univ,
    implies_true, and_true]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  exact Nat.lt_succ_of_le
    (le_of_le_of_eq (single_le_sum (f := κ) (fun j _ => Nat.zero_le _) (mem_univ i)) h)

/-- The degree sequences `κ` of a group with sum `e` in which the node `i₀` has degree `d ≤ e`
are those of the other nodes with sum `e - d`, completed by `κ i₀ = d`. -/
private theorem model_sum_piAntidiag_filter {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {e d : ℕ} (hd : d ≤ e) (F : (ι → ℕ) → ℝ) :
    ∑ κ ∈ piAntidiag univ e with κ i₀ = d, F κ =
      ∑ κ ∈ piAntidiag (univ.erase i₀) (e - d), F (Function.update κ i₀ d) := by
  refine sum_nbij' (fun κ => Function.update κ i₀ 0) (fun κ => Function.update κ i₀ d)
    ?_ ?_ ?_ ?_ ?_
  · intro κ hκ
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hκ
    obtain ⟨h1, h2⟩ := hκ
    simp only [mem_piAntidiag, mem_erase, ne_eq, mem_univ, and_true]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _]
      have := add_sum_erase univ κ (mem_univ i₀)
      have h1' : ∑ x, κ x = e := h1
      omega
    · rintro rfl
      simp at hj
  · intro κ hκ
    simp only [mem_piAntidiag, mem_erase, ne_eq, mem_univ, and_true] at hκ
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true,
      Function.update_self]
    rw [← add_sum_erase univ _ (mem_univ i₀), Function.update_self,
      sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _, hκ.1]
    omega
  · intro κ hκ
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hκ
    simp only [Function.update_idem]
    rw [← hκ.2, Function.update_eq_self]
  · intro κ hκ
    simp only [mem_piAntidiag, mem_erase, ne_eq, mem_univ, and_true] at hκ
    simp only [Function.update_idem]
    have h0 : κ i₀ = 0 := by
      by_contra h
      exact hκ.2 i₀ h rfl
    rw [← h0, Function.update_eq_self]
  · intro κ hκ
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hκ
    simp only [Function.update_idem]
    rw [← hκ.2, Function.update_eq_self]

/-- The sum over the degree sequences `κ ∈ {0, …, e}^ι` with `κ i₀ = d` of a factor that vanishes
unless `∑ κ = e`, as a sum over the degree sequences of the other nodes with sum `e - d`. -/
private theorem model_sum_piFinset_filter {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {e d : ℕ} (hd : d ≤ e) (F : (ι → ℕ) → ℝ) :
    ∑ κ ∈ Fintype.piFinset (fun _ : ι => range (e + 1)) with κ i₀ = d,
        (if ∑ j, κ j = e then F κ else 0) =
      ∑ κ ∈ piAntidiag (univ.erase i₀) (e - d), F (Function.update κ i₀ d) := by
  rw [← model_sum_piAntidiag_filter i₀ hd, ← model_filter_sum_eq_piAntidiag, filter_filter,
    ← sum_filter, filter_filter]
  congr 1
  ext κ
  simp only [mem_filter]
  tauto

/-- The factor of group `r` in the non-degree-corrected prior (Eq. (24)), as a function of the
degrees `κ` of the nodes of the group. -/
private noncomputable def model_ndcFactor (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B) (r : Fin B)
    (κ : {i // b i = r} → ℕ) : ℝ :=
  if ∑ i, κ i = edgeTotal e r then
    ((edgeTotal e r)! : ℝ) / ((blockSize b r : ℝ) ^ edgeTotal e r * ∏ i, ((κ i)! : ℝ))
  else 0

/-- The degrees of a group with a nonzero factor are at most its number of half-edges. -/
private theorem model_le_of_sum_eq {r : Fin B} {b : Fin N → Fin B} {κ : {i // b i = r} → ℕ}
    {m : ℕ} (hs : ∑ i, κ i = m) (i : {i // b i = r}) : κ i ≤ m := by
  rw [← hs]
  exact single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)

private theorem model_degreesFit_iff (k : Fin N → ℕ) (b : Fin N → Fin B) (e : Fin B → Fin B → ℕ) :
    DegreesFit k b e ↔ ∀ r, ∑ i : {i // b i = r}, k i.1 = edgeTotal e r := by
  refine forall_congr' fun r => ?_
  rw [degreeTotal, sum_subtype (p := fun i => b i = r) _ (by simp)]

private theorem model_degreePrior_ndc (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (k : Fin N → ℕ) :
    degreePrior .ndc e b k = ∏ r, model_ndcFactor e b r (fun i => k i.1) := by
  by_cases h : DegreesFit k b e
  · have hr := (model_degreesFit_iff k b e).1 h
    rw [degreePrior.eq_def, ite_eq_left h]
    refine prod_congr rfl fun r _ => ?_
    rw [model_ndcFactor, ite_eq_left (hr r),
      prod_subtype (p := fun i => b i = r) (univ.filter fun i => b i = r) (by simp)
        fun i => ((k i)! : ℝ)]
  · rw [degreePrior.eq_def, ite_eq_right h]
    obtain ⟨r, hr⟩ := not_forall.1 (mt (model_degreesFit_iff k b e).2 h)
    refine (prod_eq_zero (mem_univ r) ?_).symm
    rw [model_ndcFactor, ite_eq_right hr]

/-- The group sums of the non-degree-corrected prior: by the multinomial theorem,
`∑_κ e_r!/∏_i κ_i! = n_r^{e_r}` over the degree sequences of the group with sum `e_r`. -/
private theorem model_sum_ndcFactor (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B) (r : Fin B)
    (h : blockSize b r = 0 → edgeTotal e r = 0) :
    ∑ κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => range (edgeTotal e r + 1)),
      model_ndcFactor e b r κ = 1 := by
  have hn : (blockSize b r : ℝ) ^ edgeTotal e r ≠ 0 := by
    by_cases h0 : blockSize b r = 0
    · rw [h h0, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (Nat.cast_ne_zero.2 h0)
  have hmt := sum_pow_eq_sum_piAntidiag (univ : Finset {i // b i = r}) (fun _ => (1 : ℝ))
    (edgeTotal e r)
  simp only [sum_const, card_univ, one_pow, prod_const_one, mul_one, nsmul_eq_mul] at hmt
  rw [Fintype.card_subtype] at hmt
  unfold model_ndcFactor
  rw [← sum_filter, model_filter_sum_eq_piAntidiag]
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
  simp only [blockSize] at hn ⊢
  exact div_self hn

/-- The marginal group sum of the non-degree-corrected prior: the node `i₀` of a group of `n`
nodes with `m` half-edges has degree `d` with probability `C(m, d) (1/n)^d (1 - 1/n)^{m - d}`. -/
private theorem model_ndc_marginal {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (m d : ℕ) :
    ∑ κ ∈ Fintype.piFinset (fun _ : ι => range (m + 1)) with κ i₀ = d,
        (if ∑ j, κ j = m then
          (m ! : ℝ) / ((Fintype.card ι : ℝ) ^ m * ∏ j, ((κ j)! : ℝ)) else 0) =
      ndcDegreeLaw m (Fintype.card ι) d := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  set n := Fintype.card ι with hn_def
  rcases le_or_gt d m with hd | hd
  · rw [model_sum_piFinset_filter i₀ hd]
    have hcard : #(univ.erase i₀) = n - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ]
    have hmt := sum_pow_eq_sum_piAntidiag (univ.erase i₀) (fun _ => (1 : ℝ)) (m - d)
    simp only [sum_const, hcard, one_pow, prod_const_one, mul_one, nsmul_eq_mul] at hmt
    have hterm : ∀ κ ∈ piAntidiag (univ.erase i₀) (m - d),
        (m ! : ℝ) / ((n : ℝ) ^ m * ∏ j, ((Function.update κ i₀ d j)! : ℝ)) =
          (m ! : ℝ) / ((n : ℝ) ^ m * d ! * (m - d)!) * (Nat.multinomial (univ.erase i₀) κ : ℝ) := by
      intro κ hκ
      have hspec := Nat.multinomial_spec (univ.erase i₀) κ
      rw [(mem_piAntidiag.1 hκ).1] at hspec
      rw [← mul_prod_erase univ _ (mem_univ i₀), Function.update_self,
        prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
      have hP : (∏ j ∈ univ.erase i₀, ((κ j)! : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun j _ => by
        positivity
      have hM : (Nat.multinomial (univ.erase i₀) κ : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.multinomial_pos _ _).ne'
      rw [← Nat.cast_inj (R := ℝ), Nat.cast_mul, Nat.cast_prod] at hspec
      rw [← hspec]
      field_simp
    rw [sum_congr rfl hterm, ← mul_sum, ← hmt, ndcDegreeLaw, Nat.cast_choose ℝ hd]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hn1, show (1 : ℝ) - 1 / n = ((n : ℝ) - 1) / n by field_simp, div_pow, div_pow, one_pow,
      show (n : ℝ) ^ m = (n : ℝ) ^ d * (n : ℝ) ^ (m - d) by rw [← pow_add, Nat.add_sub_cancel' hd]]
    field_simp
  · rw [sum_eq_zero, ndcDegreeLaw, Nat.choose_eq_zero_of_lt hd, Nat.cast_zero, zero_mul, zero_mul]
    intro κ hκ
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hκ
    have := hκ.1 i₀
    omega

/-- **Sec. III C** (`peixoto2017:sec3c:poisson`), the exact law. Under the non-degree-corrected
prior of Eq. (24), the `e_r` half-edges of group `r` are placed independently and uniformly on its
`n_r` nodes, so that the degree of a node `i` of group `r` has the law `Bin(e_r, 1/n_r)`. Since
the nodes of a group are exchangeable, this is also the expected fraction of the nodes of group `r`
with degree `d`. The hypothesis on the empty groups makes the prior a probability distribution
(`equation24_hasSum`).

Proof: the prior is a product over the groups; the factors of the other groups sum to `1`, and in
the group of `i` the degree sequences with `k_i = d` contribute
`C(e_r, d) (n_r - 1)^{e_r - d}/n_r^{e_r}`, by the multinomial theorem over the other nodes. -/
theorem sec3c_poisson_exact (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (h : ∀ r, blockSize b r = 0 → edgeTotal e r = 0) (i : Fin N) (d : ℕ) :
    HasSum (fun k : Fin N → ℕ => if k i = d then degreePrior .ndc e b k else 0)
      (ndcDegreeLaw (edgeTotal e (b i)) (blockSize b (b i)) d) := by
  simp only [model_degreePrior_ndc]
  convert model_hasSum_marginal b (fun r => edgeTotal e r) (model_ndcFactor e b) (fun r κ hκ j =>
      model_le_of_sum_eq (by by_contra hs; exact hκ (by rw [model_ndcFactor, ite_eq_right hs])) j)
    i (fun r _ => model_sum_ndcFactor e b r (h r)) d using 1
  have hcard : blockSize b (b i) = Fintype.card {j // b j = b i} := by
    rw [Fintype.card_subtype]; rfl
  unfold model_ndcFactor
  rw [hcard, model_ndc_marginal]

/-- The ratio of consecutive terms of the binomial law `Bin(e, 1/n)`, `n ≥ 2`:
`P(d + 1) = P(d) (e - d)/((d + 1)(n - 1))`. -/
private theorem model_ndcDegreeLaw_succ (e : ℕ) {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    ndcDegreeLaw e n (d + 1) =
      ndcDegreeLaw e n d * (((e : ℝ) - d) / ((d + 1) * ((n : ℝ) - 1))) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases lt_or_ge d e with hde | hde
  · have hc := Nat.choose_succ_right_eq e d
    have hc' : ((e.choose (d + 1) : ℕ) : ℝ) * (d + 1) = (e.choose d : ℝ) * ((e : ℝ) - d) := by
      rw [← Nat.cast_sub hde.le]
      exact_mod_cast hc
    have hsub : e - d = (e - (d + 1)) + 1 := by omega
    simp only [ndcDegreeLaw]
    rw [hsub, pow_succ, pow_succ]
    have h1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (n : ℝ) ≠ 0 := by linarith
    rw [show ((e.choose (d + 1) : ℕ) : ℝ) = (e.choose d : ℝ) * ((e : ℝ) - d) / (d + 1) by
      rw [eq_div_iff h1]; exact hc']
    field_simp
  · rcases hde.lt_or_eq with hde | rfl
    · simp [ndcDegreeLaw, Nat.choose_eq_zero_of_lt hde,
        Nat.choose_eq_zero_of_lt (hde.trans (Nat.lt_succ_self d))]
    · simp [ndcDegreeLaw]

/-- **Sec. III C** (`peixoto2017:sec3c:poisson`), the limit. The degree distribution inside a
group "approaches asymptotically a Poisson": as `n_r → ∞` with `e_r/n_r → c`, the law
`Bin(e_r, 1/n_r)` of the degree of a node (`sec3c_poisson_exact`) tends pointwise to the Poisson
law of mean `c`, `e^{-c} c^d/d!`.

Proof: by induction on `d`. At `d = 0`, `(1 - 1/n)^e = exp(e ln(1 - 1/n))` and
`e ln(1 - 1/n) = (e/n) (n ln(1 - 1/n)) → -c`; and for `n ≥ 2` the ratio of consecutive terms is
`(e - d)/((d + 1)(n - 1)) → c/(d + 1)`. -/
theorem sec3c_poisson {c : ℝ} (n e : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (he : Tendsto (fun j => (e j : ℝ) / n j) atTop (𝓝 c)) (d : ℕ) :
    Tendsto (fun j => ndcDegreeLaw (e j) (n j) d) atTop
      (𝓝 (Real.exp (-c) * c ^ d / d !)) := by
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hn2 : ∀ᶠ j in atTop, 2 ≤ n j := hn.eventually_ge_atTop 2
  have hinv : Tendsto (fun j => 1 / (n j : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hnR
  induction d with
  | zero =>
    -- `(1 - 1/n)^e = exp(e log(1 - 1/n))` and `e log(1 - 1/n) = (e/n) (n log(1 - 1/n)) → -c`
    have hlog : Tendsto (fun j => (n j : ℝ) * Real.log (1 + (-1) / (n j : ℝ))) atTop (𝓝 (-1)) :=
      (Real.tendsto_mul_log_one_add_div_atTop (-1)).comp hnR
    have hprod := (he.mul hlog).congr' (f₁ := fun j => (e j : ℝ) / n j *
        ((n j : ℝ) * Real.log (1 + (-1) / (n j : ℝ))))
      (f₂ := fun j => (e j : ℝ) * Real.log (1 - 1 / (n j : ℝ))) (by
        filter_upwards [hn2] with j hj
        have : (n j : ℝ) ≠ 0 := by positivity
        rw [neg_div, ← sub_eq_add_neg]
        field_simp)
    have hexp := (Real.continuous_exp.tendsto _).comp hprod
    refine (hexp.congr' ?_).trans_eq (by simp)
    filter_upwards [hn2] with j hj
    have hpos : 0 < 1 - 1 / (n j : ℝ) := by
      have : (2 : ℝ) ≤ n j := by exact_mod_cast hj
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    simp only [Function.comp_apply, ndcDegreeLaw, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      one_mul, Nat.sub_zero]
    rw [← Real.exp_log (pow_pos hpos _), Real.log_pow]
  | succ d ih =>
    have hratio : Tendsto (fun j => ((e j : ℝ) - d) / ((d + 1) * ((n j : ℝ) - 1))) atTop
        (𝓝 (c / (d + 1))) := by
      have h : Tendsto (fun j => ((e j : ℝ) / n j - d * (1 / n j)) / ((d + 1) * (1 - 1 / n j)))
          atTop (𝓝 ((c - d * 0) / ((d + 1) * (1 - 0)))) :=
        (he.sub (hinv.const_mul (d : ℝ))).div
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul ((d : ℝ) + 1))
          (by positivity)
      simp only [mul_zero, sub_zero, mul_one] at h
      refine h.congr' ?_
      filter_upwards [hn2] with j hj
      have : (n j : ℝ) ≠ 0 := by positivity
      field_simp
    refine ((ih.mul hratio).congr' ?_).trans_eq ?_
    · filter_upwards [hn2] with j hj
      exact (model_ndcDegreeLaw_succ (e j) hj d).symm
    · rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp

/-- **Sec. III C** (`peixoto2017:sec3c:poisson`), the moments. The Poisson law of mean `c` has
mean `c` and variance `c`, so that the standard deviation of the degrees inside group `r` is
`σ_k = √⟨k⟩_r` in the limit of `sec3c_poisson`, with `⟨k⟩_r = e_r/n_r → c`.

Proof: shifting the index by one and by two, `∑_d d P(d) = c` and `∑_d d (d - 1) P(d) = c²`,
where `∑_d P(d) = 1`. -/
theorem sec3c_poisson_moments {c : ℝ} (hc : 0 ≤ c) :
    HasSum (fun d : ℕ => (d : ℝ) * (Real.exp (-c) * c ^ d / d !)) c ∧
      HasSum (fun d : ℕ => ((d : ℝ) - c) ^ 2 * (Real.exp (-c) * c ^ d / d !)) c := by
  -- the Poisson law of mean `c ≥ 0` is a probability distribution
  have h0 : HasSum (fun d : ℕ => Real.exp (-c) * c ^ d / d !) 1 := by
    exact ProbabilityTheory.hasSum_one_poissonMeasure ⟨c, hc⟩
  -- `∑ d P(d) = c` and `∑ d (d - 1) P(d) = c²`, by shifting the index
  have h1 : HasSum (fun d : ℕ => (d : ℝ) * (Real.exp (-c) * c ^ d / d !)) c := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    convert h0.mul_left c using 1
    · funext d
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    · ring
  have h2 : HasSum (fun d : ℕ => (d : ℝ) * ((d : ℝ) - 1) * (Real.exp (-c) * c ^ d / d !))
      (c ^ 2) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      Nat.cast_one, zero_mul, sub_self, mul_zero, zero_add, sub_zero]
    convert h0.mul_left (c ^ 2) using 1
    · funext d
      rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
      push_cast
      field_simp
      ring
    · ring
  refine ⟨h1, ?_⟩
  convert (h2.add h1).add ((h1.mul_left (-2 * c)).add (h0.mul_left (c ^ 2))) using 1
  · funext d
    ring
  · ring

/-! ## The degree of a node under the uniform prior (Sec. III C, Appendix A) -/

/-- The law `C(e - d + n - 2, n - 2)/C(e + n - 1, n - 1)` of the degree `d ≤ e` of a node in a
group of `n ≥ 2` nodes with `e` half-edges under the uniform prior of Eq. (26): the other `n - 1`
nodes share the remaining `e - d` half-edges in `((n - 1  e - d))` ways among the `((n  e))`
degree sequences. Zero for `d > e`. -/
noncomputable def uniformDegreeLaw (e n d : ℕ) : ℝ :=
  if d ≤ e then ((e - d + n - 2).choose (n - 2) : ℝ) / ((e + n - 1).choose (n - 1) : ℝ) else 0

/-- The factor of group `r` in the uniform prior (Eq. (26)). -/
private noncomputable def model_uniformFactor (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (r : Fin B) (κ : {i // b i = r} → ℕ) : ℝ :=
  if ∑ i, κ i = edgeTotal e r then ((Nat.multichoose (blockSize b r) (edgeTotal e r) : ℕ) : ℝ)⁻¹
  else 0

private theorem model_degreePrior_uniform (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (k : Fin N → ℕ) :
    degreePrior .uniform e b k = ∏ r, model_uniformFactor e b r (fun i => k i.1) := by
  by_cases h : DegreesFit k b e
  · have hr := (model_degreesFit_iff k b e).1 h
    rw [degreePrior.eq_def, ite_eq_left h]
    refine prod_congr rfl fun r _ => ?_
    rw [model_uniformFactor, ite_eq_left (hr r)]
  · rw [degreePrior.eq_def, ite_eq_right h]
    obtain ⟨r, hr⟩ := not_forall.1 (mt (model_degreesFit_iff k b e).2 h)
    refine (prod_eq_zero (mem_univ r) ?_).symm
    rw [model_uniformFactor, ite_eq_right hr]

/-- The group sums of the uniform prior: `((n_r e_r))` degree sequences (Eq. (26)). -/
private theorem model_sum_uniformFactor (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B) (r : Fin B)
    (h : blockSize b r = 0 → edgeTotal e r = 0) :
    ∑ κ ∈ Fintype.piFinset (fun _ : {i // b i = r} => range (edgeTotal e r + 1)),
      model_uniformFactor e b r κ = 1 := by
  unfold model_uniformFactor
  rw [← sum_filter, sum_const, equation26, nsmul_eq_mul, mul_inv_cancel₀]
  rw [Nat.cast_ne_zero, Nat.multichoose_eq]
  by_cases h0 : blockSize b r = 0
  · rw [h h0, Nat.choose_zero_right]
    exact one_ne_zero
  · exact (Nat.choose_pos (by omega)).ne'

/-- The marginal group sum of the uniform prior: the node `i₀` of a group of `n ≥ 2` nodes with
`m` half-edges has degree `d ≤ m` in `((n - 1  m - d))` of the `((n  m))` degree sequences. -/
private theorem model_uniform_marginal {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (m d : ℕ)
    (h2 : 2 ≤ Fintype.card ι) :
    ∑ κ ∈ Fintype.piFinset (fun _ : ι => range (m + 1)) with κ i₀ = d,
        (if ∑ j, κ j = m then ((Nat.multichoose (Fintype.card ι) m : ℕ) : ℝ)⁻¹ else 0) =
      uniformDegreeLaw m (Fintype.card ι) d := by
  set n := Fintype.card ι with hn_def
  rcases le_or_gt d m with hd | hd
  · rw [model_sum_piFinset_filter i₀ hd, sum_const, model_card_piAntidiag,
      card_erase_of_mem (mem_univ _), card_univ, ← hn_def, nsmul_eq_mul, uniformDegreeLaw,
      ite_eq_left hd, Nat.multichoose_eq, Nat.multichoose_eq, ← div_eq_mul_inv]
    congr 2
    · rw [show n - 1 + (m - d) - 1 = m - d + n - 2 by omega, Nat.choose_symm_of_eq_add]
      omega
    · rw [show n + m - 1 = m + n - 1 by omega, Nat.choose_symm_of_eq_add]
      omega
  · rw [sum_eq_zero, uniformDegreeLaw, ite_eq_right (by omega)]
    intro κ hκ
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hκ
    have := hκ.1 i₀
    omega

/-- **Sec. III C** (`peixoto2017:sec3c:geometric`), the exact law. Under the uniform prior of
Eq. (26), the degree of a node `i` of group `r` with `n_r ≥ 2` nodes is `d ≤ e_r` with
probability `C(e_r - d + n_r - 2, n_r - 2)/C(e_r + n_r - 1, n_r - 1)`. Since the nodes of a group
are exchangeable, this is also the expected fraction of the nodes of group `r` with degree `d`.
The hypothesis `n_r ≥ 2` is that of the formula (with `n_r = 1` the node has degree `e_r`); the
hypothesis on the empty groups makes the prior a probability distribution
(`degreePrior_hasSum`). -/
theorem sec3c_geometric_exact (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (h : ∀ r, blockSize b r = 0 → edgeTotal e r = 0) (i : Fin N) (hi : 2 ≤ blockSize b (b i))
    (d : ℕ) :
    HasSum (fun k : Fin N → ℕ => if k i = d then degreePrior .uniform e b k else 0)
      (uniformDegreeLaw (edgeTotal e (b i)) (blockSize b (b i)) d) := by
  simp only [model_degreePrior_uniform]
  convert model_hasSum_marginal b (fun r => edgeTotal e r) (model_uniformFactor e b)
    (fun r κ hκ j => model_le_of_sum_eq
      (by by_contra hs; exact hκ (by rw [model_uniformFactor, ite_eq_right hs])) j)
    i (fun r _ => model_sum_uniformFactor e b r (h r)) d using 1
  have hcard : blockSize b (b i) = Fintype.card {j // b j = b i} := by
    rw [Fintype.card_subtype]; rfl
  unfold model_uniformFactor
  rw [hcard] at hi ⊢
  rw [model_uniform_marginal _ _ _ hi]

/-- The ratio of consecutive terms of the law of the degree under the uniform prior, `n ≥ 2`:
`P(d + 1) = P(d) (e - d)/(e - d + n - 2)`. -/
private theorem model_uniformDegreeLaw_succ (e : ℕ) {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    uniformDegreeLaw e n (d + 1) =
      uniformDegreeLaw e n d * (((e : ℝ) - d) / ((e : ℝ) - d + n - 2)) := by
  have hC : (0 : ℝ) < ((e + n - 1).choose (n - 1) : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rcases lt_or_ge d e with hde | hde
  · have hc := Nat.choose_mul_succ_eq (e - (d + 1) + n - 2) (n - 2)
    rw [show e - (d + 1) + n - 2 + 1 = e - d + n - 2 by omega,
      show e - d + n - 2 - (n - 2) = e - d by omega] at hc
    have hc' : ((e - (d + 1) + n - 2).choose (n - 2) : ℝ) * ((e : ℝ) - d + n - 2) =
        ((e - d + n - 2).choose (n - 2) : ℝ) * ((e : ℝ) - d) := by
      have h5 : ((e - d + n - 2 : ℕ) : ℝ) = (e : ℝ) - d + n - 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hde.le]
        push_cast
        ring
      have h6 : ((e - d : ℕ) : ℝ) = (e : ℝ) - d := by rw [Nat.cast_sub hde.le]
      rw [← h5, ← h6]
      exact_mod_cast hc
    have hpos : (0 : ℝ) < (e : ℝ) - d + n - 2 := by
      have : (d : ℝ) + 1 ≤ e := by exact_mod_cast hde
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp only [uniformDegreeLaw, ite_eq_left (show d + 1 ≤ e by omega), ite_eq_left hde.le]
    rw [div_mul_div_comm, div_eq_div_iff hC.ne' (mul_pos hC hpos).ne']
    linear_combination ((e + n - 1).choose (n - 1) : ℝ) * hc'
  · rcases hde.lt_or_eq with hde | rfl
    · simp [uniformDegreeLaw, show ¬ d ≤ e by omega, show ¬ d + 1 ≤ e by omega]
    · simp [uniformDegreeLaw]

/-- **Sec. III C** (`peixoto2017:sec3c:geometric`) and **Appendix A**
(`peixoto2017:appA:approach`), the limit. Under the uniform prior of Eq. (26), the degree of a
node "approaches" the geometric law `p (1 - p)^d`: as `n → ∞` with `e/n → c`, the exact law of
`sec3c_geometric_exact` tends pointwise to `p (1 - p)^d` with `p = 1/(1 + c)`. For `c > 0` this
geometric law is the marginal of Eq. (A4) of the canonical law of Appendix A (Eq. (A2)) at the
multiplier `λ = ln(1 + N/E)` of Eq. (A3), `E/N = c`, with the mean `E/N` of Eq. (A5)
(`sec3c_geometric_canonical`), so the limit is also Appendix A's claim that the microcanonical
ensemble approaches the canonical one in the thermodynamic limit.

Proof: by induction on `d`. At `d = 0` the law is `(n - 1)/(e + n - 1) → 1/(1 + c)`; and for
`n ≥ 2` the ratio of consecutive terms is `(e - d)/(e - d + n - 2) → c/(1 + c)`.

Departure from the paper: the paper refers to Appendix A, which derives the geometric law in the
canonical ensemble (Eqs. (A1)-(A5)) and asserts, without proof, that the microcanonical ensemble
approaches it in the thermodynamic limit. That step is the whole content of the claim, and the
proof supplies it by computing the limit of the microcanonical law directly; the canonical law of
Appendix A enters only to identify the limit (`sec3c_geometric_canonical`). -/
theorem sec3c_geometric {c : ℝ} (n e : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (he : Tendsto (fun j => (e j : ℝ) / n j) atTop (𝓝 c)) (d : ℕ) :
    Tendsto (fun j => uniformDegreeLaw (e j) (n j) d) atTop
      (𝓝 (1 / (1 + c) * (1 - 1 / (1 + c)) ^ d)) := by
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hn2 : ∀ᶠ j in atTop, 2 ≤ n j := hn.eventually_ge_atTop 2
  have hinv : Tendsto (fun j => 1 / (n j : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hnR
  have hc : 0 ≤ c := ge_of_tendsto' he fun j => by positivity
  have h1c : (1 + c) ≠ 0 := by positivity
  induction d with
  | zero =>
    -- `P(0) = (n - 1)/(e + n - 1) = (1 - 1/n)/(e/n + 1 - 1/n)`
    have h : Tendsto (fun j => (1 - 1 / (n j : ℝ)) / ((e j : ℝ) / n j + (1 - 1 / n j))) atTop
        (𝓝 ((1 - 0) / (c + (1 - 0)))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).div
        (he.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)) (by
          rw [sub_zero]; positivity)
    refine (h.congr' ?_).trans_eq (by rw [sub_zero, pow_zero, mul_one, add_comm])
    filter_upwards [hn2] with j hj
    have hC : ((e j + n j - 1).choose (n j - 1) : ℝ) * (n j - 1) =
        (e j + n j - 1) * ((e j + n j - 2).choose (n j - 2) : ℝ) := by
      have := Nat.add_one_mul_choose_eq (e j + n j - 2) (n j - 2)
      rw [show e j + n j - 2 + 1 = e j + n j - 1 by omega,
        show n j - 2 + 1 = n j - 1 by omega] at this
      have h5 : ((e j + n j - 1 : ℕ) : ℝ) = (e j : ℝ) + n j - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h6 : ((n j - 1 : ℕ) : ℝ) = (n j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← h5, ← h6]
      exact_mod_cast this.symm
    have hpos : (0 : ℝ) < ((e j + n j - 1).choose (n j - 1) : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hn' : (2 : ℝ) ≤ n j := by exact_mod_cast hj
    have hen : (0 : ℝ) < (e j : ℝ) + n j - 1 := by
      have : (0 : ℝ) ≤ e j := Nat.cast_nonneg _
      linarith
    have hn0 : (n j : ℝ) ≠ 0 := by positivity
    simp only [uniformDegreeLaw, ite_eq_left (Nat.zero_le _), Nat.sub_zero]
    have h1 : (1 - 1 / (n j : ℝ)) = ((n j : ℝ) - 1) / n j := by field_simp
    have h2 : (e j : ℝ) / n j + (1 - 1 / n j) = ((e j : ℝ) + n j - 1) / n j := by
      field_simp
      ring
    rw [h2, h1, div_div_div_cancel_right₀ hn0, div_eq_div_iff hen.ne' hpos.ne']
    linear_combination hC
  | succ d ih =>
    have hratio : Tendsto (fun j => ((e j : ℝ) - d) / ((e j : ℝ) - d + n j - 2)) atTop
        (𝓝 (c / (c + 1))) := by
      have h : Tendsto (fun j => ((e j : ℝ) / n j - d * (1 / n j)) /
          ((e j : ℝ) / n j - d * (1 / n j) + (1 - 2 * (1 / n j)))) atTop
          (𝓝 ((c - d * 0) / ((c - d * 0) + (1 - 2 * 0)))) :=
        (he.sub (hinv.const_mul (d : ℝ))).div
          ((he.sub (hinv.const_mul (d : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul 2)))
          (by simp only [mul_zero, sub_zero]; positivity)
      simp only [mul_zero, sub_zero] at h
      refine h.congr' ?_
      filter_upwards [hn2] with j hj
      have : (n j : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    refine ((ih.mul hratio).congr' ?_).trans_eq ?_
    · filter_upwards [hn2] with j hj
      exact (model_uniformDegreeLaw_succ (e j) hj d).symm
    · rw [pow_succ]
      congr 1
      field_simp
      ring

/-- **Sec. III C** (`peixoto2017:sec3c:geometric`) and **Appendix A**, the limit law. The limit
`p (1 - p)^d`, `p = 1/(1 + c)`, of `sec3c_geometric` at `c = E/N > 0` is the law of the degree of
a node under the canonical distribution of Appendix A (Eq. (A2), `maxEntDegreeLaw`) at the
multiplier `λ = ln(1 + N/E)` of Eq. (A3), `N ≥ 1` nodes and `E > 0` half-edges on average: that
distribution is a probability law on `ℕ^N` (`equationA2`); its marginal at a node is
`(1 - e^{-λ}) e^{-λd}` (Eq. (A4), `equationA4`), which is `p (1 - p)^d` since
`e^{-λ} = E/(N + E) = 1 - p`; and the mean of this marginal is `E/N = c` (Eq. (A5),
`equationA5`). -/
theorem sec3c_geometric_canonical {N : ℕ} (hN : 0 < N) {E : ℝ} (hE : 0 < E) (i : Fin N) (d : ℕ) :
    HasSum (fun k : Fin N → ℕ => maxEntDegreeLaw N (Real.log (1 + N / E)) k) 1 ∧
      HasSum
        (fun k : Fin N → ℕ => if k i = d then maxEntDegreeLaw N (Real.log (1 + N / E)) k else 0)
        (1 / (1 + E / N) * (1 - 1 / (1 + E / N)) ^ d) ∧
      HasSum (fun d : ℕ => (d : ℝ) * (1 / (1 + E / N) * (1 - 1 / (1 + E / N)) ^ d)) (E / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 0 < 1 + (N : ℝ) / E := by positivity
  have hl0 : 0 < Real.log (1 + N / E) := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  -- `e^{-λ} = E/(N + E) = 1 - 1/(1 + E/N)` and `1 - e^{-λ} = 1/(1 + E/N)`
  have hp : Real.exp (-Real.log (1 + N / E)) = 1 - 1 / (1 + E / N) := by
    rw [Real.exp_neg, Real.exp_log h1]
    field_simp
    ring
  have hp1 : 1 - Real.exp (-Real.log (1 + N / E)) = 1 / (1 + E / N) := by
    rw [hp]
    ring
  refine ⟨(equationA2 hN hE).2.1, ?_, ?_⟩
  · convert equationA4 hl0 i d using 1
    rw [hp1, mul_comm (-Real.log (1 + N / E)), Real.exp_natCast_mul, hp]
  · convert equationA5 hN hE using 1
    funext d
    rw [hp1, hp]

/-- **Sec. III C** (`peixoto2017:sec3c:geometric`), the moments. The geometric law `p (1 - p)^d`,
`0 < p ≤ 1`, has mean `⟨k⟩ = (1 - p)/p` and variance `(1 - p)/p²`, so that its standard
deviation is `σ_k = √(1 - p)/p`.

Proof: the mean is that of the geometric law of Eq. (A5) at `1 - p` (`equationA5_mean`); the
variance follows from the series `∑_d d r^d = r/(1 - r)²` and `∑_d d (d - 1) r^d = 2r²/(1 - r)³`
at `r = 1 - p`. -/
theorem sec3c_geometric_moments {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun d : ℕ => (d : ℝ) * (p * (1 - p) ^ d)) ((1 - p) / p) ∧
      HasSum (fun d : ℕ => ((d : ℝ) - (1 - p) / p) ^ 2 * (p * (1 - p) ^ d)) ((1 - p) / p ^ 2) := by
  set r := 1 - p with hr
  have hr0 : 0 ≤ r := by linarith
  have hr1 : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; linarith
  have h1r : 1 - r = p := by ring
  have h0 : HasSum (fun d : ℕ => r ^ d) (1 / p) := by
    have := hasSum_geometric_of_lt_one hr0 (by linarith)
    rwa [h1r, ← one_div] at this
  have h1 : HasSum (fun d : ℕ => (d : ℝ) * r ^ d) (r / p ^ 2) := by
    have := hasSum_coe_mul_geometric_of_norm_lt_one hr1
    rwa [h1r] at this
  have h2 : HasSum (fun d : ℕ => ((d.descFactorial 2 : ℕ) : ℝ) * r ^ d) (2 * r ^ 2 / p ^ 3) := by
    have := hasSum_descFactorial_mul_geometric_of_norm_lt_one 2 hr1
    rw [h1r] at this
    convert this using 1
    norm_num
  have hdf : ∀ d : ℕ, ((d.descFactorial 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
    intro d
    rcases d with _ | d
    · simp
    · rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      push_cast
      ring
  simp only [hdf] at h2
  refine ⟨?_, ?_⟩
  · -- the mean of Eq. (A5), at `1 - p`
    convert equationA5_mean hr0 (by linarith : r < 1) using 1
    · funext d
      rw [h1r]
    · rw [h1r]
  · convert ((h2.add h1).mul_left p).add
      ((h1.mul_left (-2 * (r / p) * p)).add (h0.mul_left ((r / p) ^ 2 * p))) using 1
    · funext d
      ring
    · field_simp
      ring

/-- **Sec. III C** (`peixoto2017:sec3c:geometric`), `σ_k = O(⟨k⟩)`. At `p = 1/(1 + c)`, the
geometric law has mean `(1 - p)/p = c` and standard deviation `√(1 - p)/p = √(c(1 + c))`, which
lies between `c` and `c + 1/2`, and is at least the Poisson value `√c`. -/
theorem sec3c_geometric_sd {c : ℝ} (hc : 0 ≤ c) :
    let p : ℝ := 1 / (1 + c)
    (1 - p) / p = c ∧ √(1 - p) / p = √(c * (1 + c)) ∧ c ≤ √(1 - p) / p ∧
      √(1 - p) / p ≤ c + 1 / 2 ∧ √c ≤ √(1 - p) / p := by
  intro p
  have h1c : 0 < 1 + c := by linarith
  have hp : 1 - p = c / (1 + c) := by
    simp only [p]
    field_simp
    ring
  have hsd : √(1 - p) / p = √(c * (1 + c)) := by
    rw [hp]
    simp only [p]
    rw [div_div_eq_mul_div, div_one, Real.sqrt_div' _ h1c.le]
    rw [Real.sqrt_mul hc, div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    rw [div_eq_iff (Real.sqrt_pos.2 h1c).ne', Real.mul_self_sqrt h1c.le]
  refine ⟨?_, hsd, ?_, ?_, ?_⟩
  · rw [hp]
    simp only [p]
    field_simp
  · rw [hsd]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  · rw [hsd, Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  · rw [hsd]
    exact Real.sqrt_le_sqrt (by nlinarith)

/-! ## The entropy form of the prior conditioned on the degree counts (Eq. (39)) -/

/-- The entropy `H(η_r) = -∑_d (η_d^r/n_r) ln(η_d^r/n_r)` of the degree counts of group `r`, over
the degrees `d ≤ m` (with `m = e_r`, every degree of the group is at most `e_r`), in natural
logarithm (Peixoto 2017, after Eq. (39)). -/
noncomputable def degreeCountEntropy (k : Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) (m : ℕ) :
    ℝ :=
  ∑ d ∈ range (m + 1), Real.negMulLog ((degreeCount k b r d : ℝ) / blockSize b r)

/-- The probability `P(k | η) = ∏_r ∏_d η_d^r!/n_r!` (Peixoto 2017, Eq. (28)) of the degree
sequence `k` given its own degree counts, the degrees of group `r` running over `d ≤ e_r`. -/
noncomputable def degreeGivenCounts (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (k : Fin N → ℕ) : ℝ :=
  ∏ r, (∏ d ∈ range (edgeTotal e r + 1), ((degreeCount k b r d)! : ℝ)) / ((blockSize b r)! : ℝ)

/-- `m! ≤ ∏_{d ∈ S} d` for a set `S` of `m` positive integers. -/
private theorem model_factorial_card_le_prod {S : Finset ℕ} (hS : 0 ∉ S) :
    (#S)! ≤ ∏ d ∈ S, d := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    have haT : a ∉ T := fun h => lt_irrefl a (hlt a h)
    have h0T : 0 ∉ T := fun h => hS (mem_insert_of_mem h)
    have ha0 : a ≠ 0 := fun h => hS (h ▸ mem_insert_self a T)
    have hT : #T ≤ a - 1 := by
      have hsub : T ⊆ Ioo 0 a := fun x hx => mem_Ioo.2
        ⟨Nat.pos_of_ne_zero fun h => h0T (h ▸ hx), hlt x hx⟩
      have := card_le_card hsub
      rw [Nat.card_Ioo] at this
      exact this
    rw [card_insert_of_notMem haT, prod_insert haT, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (ih h0T)

/-- `m (m - 1) ≤ 2 ∑_{d ∈ S} d` for a set `S` of `m` natural numbers. -/
private theorem model_card_mul_pred_le_sum (S : Finset ℕ) :
    #S * (#S - 1) ≤ 2 * ∑ d ∈ S, d := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    have haT : a ∉ T := fun h => lt_irrefl a (hlt a h)
    have hT : #T ≤ a := by
      have hsub : T ⊆ range a := fun x hx => mem_range.2 (hlt x hx)
      have := card_le_card hsub
      rwa [card_range] at this
    rw [card_insert_of_notMem haT, sum_insert haT, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos #T with h | h
    · rw [h]; omega
    · have : #T * (#T - 1) + 2 * #T = (#T + 1) * #T := by
        cases h' : #T with
        | zero => omega
        | succ t => simp; ring
      nlinarith

/-- `x ln(t/x) ≤ t/exp 1` for `x ≥ 0`, `t > 0`: `ln y ≤ y/exp 1`. -/
private theorem model_mul_log_div_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x * Real.log (t / x) ≤ t / Real.exp 1 := by
  rcases hx.lt_or_eq with hx | rfl
  · have hy : 0 < t / x := div_pos ht hx
    have h := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
    rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    calc x * Real.log (t / x) ≤ x * (t / x / Real.exp 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hx.le
      _ = t / Real.exp 1 := by field_simp
  · simp only [zero_mul]
    positivity

/-- `ln m! ≥ m ln m - m` for every `m`. -/
private theorem model_le_log_factorial' (m : ℕ) :
    m * Real.log m - m ≤ Real.log (m ! : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h := model_le_log_factorial hm
    have : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    linarith

/-- The counts of distinct positive values: if `η_d ≥ 1` for the values `d` of a set `S` of
positive integers and `∑_{d ∈ S} d η_d ≤ e`, then `∑_{d ∈ S} ln η_d ≤ e/t + t/exp 1` for every
`t > 0`. By the tangents `ln η_d ≤ d η_d/t - 1 + ln(t/d)`, the sum is at most
`e/t + |S| (ln t - 1) - ln |S|! ≤ e/t + |S| ln(t/|S|)`, and `x ln(t/x) ≤ t/exp 1`. -/
private theorem model_sum_log_le (η : ℕ → ℕ) {S : Finset ℕ} (h0 : 0 ∉ S)
    (hpos : ∀ d ∈ S, η d ≠ 0) {e t : ℝ} (ht : 0 < t)
    (hmom : ∑ d ∈ S, (d : ℝ) * η d ≤ e) :
    ∑ d ∈ S, Real.log (η d) ≤ e / t + t / Real.exp 1 := by
  have htan : ∀ d ∈ S, Real.log (η d) ≤
      (d : ℝ) * η d / t - 1 + Real.log t - Real.log d := by
    intro d hd
    have hd0 : (0 : ℝ) < d := by
      have : d ≠ 0 := fun h => h0 (h ▸ hd)
      positivity
    have hη : (0 : ℝ) < η d := by
      have := hpos d hd
      positivity
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (d : ℝ) * η d / t by positivity)
    rw [Real.log_div (by positivity) ht.ne', Real.log_mul hd0.ne' hη.ne'] at h1
    linarith
  have hfact : Real.log ((#S)! : ℝ) ≤ ∑ d ∈ S, Real.log d := by
    rw [← Real.log_prod (fun d hd => by
      have : d ≠ 0 := fun h => h0 (h ▸ hd)
      positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [← Nat.cast_prod]
    exact_mod_cast model_factorial_card_le_prod h0
  have hsum := sum_le_sum htan
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
  have hst := model_le_log_factorial' #S
  have hxlog := model_mul_log_div_le (Nat.cast_nonneg #S) ht
  have hlog : (#S : ℝ) * Real.log t - #S * Real.log #S ≤ (#S : ℝ) * Real.log (t / #S) := by
    rcases Nat.eq_zero_or_pos #S with h | h
    · simp [h]
    · rw [Real.log_div ht.ne' (by positivity)]
      linarith
  have he : (∑ d ∈ S, (d : ℝ) * η d) / t ≤ e / t := div_le_div_of_nonneg_right hmom ht.le
  linarith

/-- **The excess of the entropy over the logarithm of the multinomial coefficient**, for counts
`η_d` of `n ≥ 1` items with values `d ≤ m` and total value `∑_d d η_d = e`:
`n ln n - ∑_d η_d ln η_d - ln(n!/∏_d η_d!) ≤ 1 + (√2 + 3/4) √e`.

By Stirling's bounds the left side is at most `D + ½ (∑_d ln η_d - ln n)`, `D` the number of
values `d` with `η_d ≥ 1`; `ln η_0 ≤ ln n`; the positive values contribute at most
`½ (e/t + t/exp 1) ≤ (3/4) √e` at `t = √e` (`model_sum_log_le`); and `D (D - 1)/2 ≤ e`, since the
`D` distinct values add up to at least `0 + 1 + ⋯ + (D - 1)`, so that `D ≤ 1 + √(2e)`. -/
private theorem model_types_excess {m n e : ℕ} (η : ℕ → ℕ) (hn : 1 ≤ n)
    (hsum : ∑ d ∈ range (m + 1), η d = n) (hmom : ∑ d ∈ range (m + 1), d * η d = e) :
    (n : ℝ) * Real.log n - ∑ d ∈ range (m + 1), (η d : ℝ) * Real.log (η d) -
        Real.log (n ! : ℝ) + ∑ d ∈ range (m + 1), Real.log ((η d)! : ℝ) ≤
      1 + (√2 + 3 / 4) * √(e : ℝ) := by
  set R := range (m + 1) with hR
  set Sp := R.filter (fun d => η d ≠ 0) with hSp
  set D := #Sp with hD
  -- Stirling's bounds
  have hup : ∀ d ∈ R, Real.log ((η d)! : ℝ) ≤ (η d : ℝ) * Real.log (η d) - η d +
      Real.log (η d) / 2 + (if η d ≠ 0 then 1 else 0) := by
    intro d _
    rcases Nat.eq_zero_or_pos (η d) with h | h
    · simp [h]
    · rw [ite_eq_left (by omega)]
      exact model_log_factorial_le h
  have hlow := model_le_log_factorial hn
  have hsumR : ∑ d ∈ R, (η d : ℝ) = n := by exact_mod_cast hsum
  have hD' : ∑ d ∈ R, (if η d ≠ 0 then (1 : ℝ) else 0) = D := by
    rw [sum_boole]
  have h1 : (n : ℝ) * Real.log n - ∑ d ∈ R, (η d : ℝ) * Real.log (η d) - Real.log (n ! : ℝ) +
      ∑ d ∈ R, Real.log ((η d)! : ℝ) ≤
      D + (∑ d ∈ R, Real.log (η d) - Real.log n) / 2 := by
    have := sum_le_sum hup
    rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_div, hD', hsumR] at this
    linarith
  -- the value `0` costs at most `ln n`
  have h0R : 0 ∈ R := mem_range.2 (Nat.succ_pos m)
  have h2 : ∑ d ∈ R, Real.log (η d) - Real.log n ≤ ∑ d ∈ R.erase 0, Real.log (η d) := by
    rw [← add_sum_erase R _ h0R]
    have hη0 : η 0 ≤ n := hsum ▸ single_le_sum (fun d _ => Nat.zero_le _) h0R
    have : Real.log (η 0) ≤ Real.log n := by
      rcases Nat.eq_zero_or_pos (η 0) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg n
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hη0)
    linarith
  -- the positive values
  set Sp' := (R.erase 0).filter (fun d => η d ≠ 0) with hSp'
  have h3 : ∑ d ∈ R.erase 0, Real.log (η d) = ∑ d ∈ Sp', Real.log (η d) := by
    rw [hSp', sum_filter]
    refine sum_congr rfl fun d _ => ?_
    split_ifs with h
    · rfl
    · simp at h; simp [h]
  have hmomR : ∑ d ∈ Sp', (d : ℝ) * η d ≤ e := by
    have : ∑ d ∈ Sp', (d : ℝ) * η d ≤ ∑ d ∈ R, (d : ℝ) * η d :=
      sum_le_sum_of_subset_of_nonneg (fun d hd => mem_of_mem_erase (mem_filter.1 hd).1)
        fun d _ _ => by positivity
    have hm' : ∑ d ∈ R, (d : ℝ) * η d = e := by exact_mod_cast hmom
    linarith
  have h0Sp' : 0 ∉ Sp' := fun h => by simp [hSp'] at h
  have hposSp' : ∀ d ∈ Sp', η d ≠ 0 := fun d hd => (mem_filter.1 hd).2
  -- the number of distinct values: `D (D - 1) ≤ 2e`
  have h4 : (D : ℝ) ≤ 1 + √2 * √(e : ℝ) := by
    have hDD := model_card_mul_pred_le_sum Sp
    have hle : ∑ d ∈ Sp, d ≤ e := by
      rw [← hmom]
      calc ∑ d ∈ Sp, d ≤ ∑ d ∈ Sp, d * η d :=
            sum_le_sum fun d hd => Nat.le_mul_of_pos_right d
              (Nat.pos_of_ne_zero (mem_filter.1 hd).2)
        _ ≤ ∑ d ∈ R, d * η d :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    rcases Nat.eq_zero_or_pos D with hD0 | hD0
    · rw [hD0, Nat.cast_zero]
      positivity
    · have hreal : ((D : ℝ) - 1) ^ 2 ≤ 2 * e := by
        have : D * (D - 1) ≤ 2 * e := le_trans hDD (by omega)
        have h' : (D : ℝ) * ((D : ℝ) - 1) ≤ 2 * e := by
          have := (Nat.cast_le (α := ℝ)).2 this
          push_cast [Nat.cast_sub (show 1 ≤ D by omega)] at this
          linarith
        have : (1 : ℝ) ≤ D := by exact_mod_cast hD0
        nlinarith
      have hsq : (D : ℝ) - 1 ≤ √(2 * e) := Real.le_sqrt_of_sq_le hreal
      rw [Real.sqrt_mul (by norm_num)] at hsq
      linarith
  rcases Nat.eq_zero_or_pos e with he0 | he0
  · -- no positive value
    have hSp'0 : Sp' = ∅ := by
      refine eq_empty_of_forall_notMem fun d hd => ?_
      have := hposSp' d hd
      have hd0 : d ≠ 0 := fun h => h0Sp' (h ▸ hd)
      have : (d : ℝ) * η d ≤ 0 := by
        have := single_le_sum (f := fun d : ℕ => (d : ℝ) * η d) (fun _ _ => by positivity) hd
        rw [he0, Nat.cast_zero] at hmomR
        linarith
      have : (0 : ℝ) < d * η d := by positivity
      linarith
    rw [h3, hSp'0, sum_empty] at h2
    rw [he0, Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero] at h4 ⊢
    linarith
  · have ht : 0 < √(e : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast he0)
    have h5 := model_sum_log_le η h0Sp' hposSp' ht hmomR
    have hee : (e : ℝ) / √(e : ℝ) = √(e : ℝ) := by
      rw [div_eq_iff ht.ne', Real.mul_self_sqrt (Nat.cast_nonneg e)]
    have hexp : √(e : ℝ) / Real.exp 1 ≤ √(e : ℝ) / 2 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      exact div_le_div_of_nonneg_left ht.le (by norm_num) this
    rw [hee] at h5
    rw [h3] at h2
    nlinarith

/-- **Eq. (39)** (`peixoto2017:eq:k_dist_asym`), the hyperprior. For "sparse" groups,
`ln q(e_r, n_r) = O(√n_r)`: if `e_r ≤ c n_r`, then
`0 ≤ ln q(e_r, n_r) ≤ π √(2c/3) √n_r`, from `q(m, n) ≤ p(m) ≤ e^{π √(2m/3)}`.

Departure from the paper: the paper reads `ln q(e_r, n_r) = O(√n_r)` off Eqs. (36) and (38),
which are limits and bound `q(m, n)` at no given `m`. The bound for all `m` and `n` uses
`q(m, n) ≤ p(m)` and the elementary generating-function bound `p(m) ≤ e^{π √(2m/3)}`
(`Nat.partitionNumberAtMost_le_exp`), whose exponent is that of the Hardy-Ramanujan formula of
Eq. (38). -/
theorem equation39_log_q {c : ℝ} {m n : ℕ} (h : (m : ℝ) ≤ c * n) :
    0 ≤ Real.log (restrictedPartitionCount m n) ∧
      Real.log (restrictedPartitionCount m n) ≤ Real.pi * √(2 * c / 3) * √(n : ℝ) := by
  refine ⟨Real.log_natCast_nonneg _, ?_⟩
  have hq : Real.log (restrictedPartitionCount m n) ≤ Real.pi * √(2 * m / 3) := by
    rcases Nat.eq_zero_or_pos (restrictedPartitionCount m n) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0), restrictedPartitionCount_eq]
      exact Nat.partitionNumberAtMost_le_exp m n
  rw [mul_assoc]
  refine hq.trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  rw [← Real.sqrt_mul' _ (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ?_
  linarith

/-- `q(m, n) ≥ 1` unless `n = 0 < m`: the partition of `m` into one part (none for `m = 0`). -/
private theorem model_restrictedPartitionCount_pos {m n : ℕ} (h : n = 0 → m = 0) :
    0 < restrictedPartitionCount m n := by
  refine card_pos.2 ⟨Nat.Partition.indiscrete m, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.Partition.indiscrete_parts hm.ne', Multiset.card_singleton]
    by_contra hn
    exact hm.ne' (h (by omega))

/-- The degree counts of a group whose degrees fit its half-edges: they count the `n_r` nodes of
the group, and `∑_d d η_d = e_r`. -/
private theorem model_degreeCount_sums {e : Fin B → Fin B → ℕ} {b : Fin N → Fin B}
    {k : Fin N → ℕ} (hk : DegreesFit k b e) (r : Fin B) :
    ∑ d ∈ range (edgeTotal e r + 1), degreeCount k b r d = blockSize b r ∧
      ∑ d ∈ range (edgeTotal e r + 1), d * degreeCount k b r d = edgeTotal e r := by
  have hle : ∀ i ∈ ({i | b i = r} : Finset (Fin N)), k i ∈ range (edgeTotal e r + 1) := by
    intro i hi
    rw [mem_range, Nat.lt_succ_iff, ← hk r, degreeTotal]
    exact single_le_sum (fun j _ => Nat.zero_le _) hi
  refine ⟨?_, ?_⟩
  · rw [blockSize, card_eq_sum_card_fiberwise hle]
    refine sum_congr rfl fun d _ => ?_
    rw [degreeCount, filter_filter]
  · refine Eq.trans ?_ (hk r)
    rw [degreeTotal, ← sum_fiberwise_of_maps_to hle]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_congr rfl fun i hi => (mem_filter.1 hi).2, sum_const, smul_eq_mul, mul_comm,
      degreeCount, filter_filter]

/-- `√2 + 3/4 ≤ π √(2/3)`. -/
private theorem model_const_le : √2 + 3 / 4 ≤ Real.pi * √(2 / 3) := by
  have h2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h23 : 4 / 5 ≤ √(2 / 3) := Real.le_sqrt_of_sq_le (by norm_num)
  have hpi := Real.pi_gt_three
  nlinarith

/-- **One group of Eq. (39).** For a group with `e_r ≤ c n_r`, the excess
`X_r = n_r H(η_r) - ln(n_r!/∏_d η_d^r!)` of the entropy over the logarithm of the number of
degree sequences with the degree counts `η_r` satisfies `0 ≤ X_r ≤ (π √(2c/3) + 1) √n_r`: the
lower bound is the method of types (`model_multinomial_mul_prod_pow_le`), the upper bound
`X_r ≤ 1 + (√2 + 3/4) √e_r` is Stirling's (`model_types_excess`). -/
private theorem model_group_excess {c : ℝ} {e : Fin B → Fin B → ℕ} {b : Fin N → Fin B}
    {k : Fin N → ℕ} (hk : DegreesFit k b e) (r : Fin B)
    (hr : (edgeTotal e r : ℝ) ≤ c * blockSize b r) :
    0 ≤ (blockSize b r : ℝ) * degreeCountEntropy k b r (edgeTotal e r) -
        Real.log ((blockSize b r)! : ℝ) +
        ∑ d ∈ range (edgeTotal e r + 1), Real.log ((degreeCount k b r d)! : ℝ) ∧
      (blockSize b r : ℝ) * degreeCountEntropy k b r (edgeTotal e r) -
          Real.log ((blockSize b r)! : ℝ) +
          ∑ d ∈ range (edgeTotal e r + 1), Real.log ((degreeCount k b r d)! : ℝ) ≤
        (Real.pi * √(2 * c / 3) + 1) * √(blockSize b r : ℝ) := by
  obtain ⟨hsum, hmom⟩ := model_degreeCount_sums hk r
  set m := edgeTotal e r
  set n := blockSize b r
  set η := degreeCount k b r
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · have hη0 : ∀ d ∈ range (m + 1), η d = 0 := sum_eq_zero_iff.1 (hsum.trans hn0)
    rw [hn0, sum_eq_zero fun d hd => by rw [hη0 d hd]; simp]
    simp
  have hent := model_mul_entropy (range (m + 1)) η hsum
  rw [degreeCountEntropy, hent]
  refine ⟨?_, ?_⟩
  · -- the method of types
    have h1 := model_multinomial_mul_prod_pow_le (range (m + 1)) η
    rw [hsum] at h1
    have hspec := Nat.multinomial_spec (range (m + 1)) η
    rw [hsum] at hspec
    have hM : (0 : ℝ) < Nat.multinomial (range (m + 1)) η := by
      exact_mod_cast Nat.multinomial_pos _ _
    have hP : (0 : ℝ) < ∏ d ∈ range (m + 1), ((η d : ℝ) ^ η d) := prod_pos fun d _ => by
      rcases Nat.eq_zero_or_pos (η d) with h | h
      · simp [h]
      · positivity
    have h1' : (Nat.multinomial (range (m + 1)) η : ℝ) *
        ∏ d ∈ range (m + 1), ((η d : ℝ) ^ η d) ≤ (n : ℝ) ^ n := by exact_mod_cast h1
    have hlog := Real.log_le_log (mul_pos hM hP) h1'
    rw [Real.log_mul hM.ne' hP.ne', model_log_prod_pow, Real.log_pow] at hlog
    have hfact : Real.log (n ! : ℝ) = ∑ d ∈ range (m + 1), Real.log ((η d)! : ℝ) +
        Real.log (Nat.multinomial (range (m + 1)) η) := by
      rw [← hspec, Nat.cast_mul, Nat.cast_prod, Real.log_mul (prod_ne_zero_iff.2 fun d _ => by
        positivity) hM.ne', Real.log_prod fun d _ => by positivity]
    linarith
  · -- Stirling's bounds
    have h := model_types_excess η hn hsum hmom
    have hn1 : (1 : ℝ) ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n), one_pow]
      exact_mod_cast hn
    have hc0 : 0 ≤ c := by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      by_contra hc
      have : c * n < 0 := mul_neg_of_neg_of_pos (by linarith) hn'
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hsq : √(m : ℝ) ≤ √c * √(n : ℝ) := by
      rw [← Real.sqrt_mul hc0]
      exact Real.sqrt_le_sqrt hr
    have hc23 : √(2 * c / 3) = √(2 / 3) * √c := by
      rw [← Real.sqrt_mul (by norm_num)]
      ring_nf
    have hK := model_const_le
    have hcn : 0 ≤ √c * √(n : ℝ) := by positivity
    have e1 : (√2 + 3 / 4) * √(m : ℝ) ≤ (√2 + 3 / 4) * (√c * √(n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have e2 : (√2 + 3 / 4) * (√c * √(n : ℝ)) ≤ Real.pi * √(2 / 3) * (√c * √(n : ℝ)) :=
      mul_le_mul_of_nonneg_right hK hcn
    rw [hc23]
    linarith

/-- **Eq. (39)** (`peixoto2017:eq:k_dist_asym`). If every group has `e_r ≤ c n_r`, the prior
conditioned on the degree counts (Eqs. (27)-(29)) satisfies
`|ln P(k | e, b) + ∑_r n_r H(η_r)| ≤ (π √(2c/3) + 1) ∑_r √n_r`.

The paper writes `ln P(k | e, b) ≈ -∑_r n_r H(η_r) + O(√n_r)` for groups with `e_r ∝ n_r` and
`n_r ≫ 1`; this is that statement with an explicit constant, for all group sizes. The factor of
group `r` contributes `X_r - ln q(e_r, n_r)` to the left-hand side, with
`X_r = n_r H(η_r) - ln(n_r!/∏_d η_d!)`, a difference of two nonnegative terms (`X_r ≥ 0` by the
method of types), so that its absolute value is at most the larger of them. By Stirling's bounds
`m ln m - m + ½ ln m ≤ ln m! ≤ m ln m - m + ½ ln m + 1` (`m ≥ 1`),
`X_r ≤ D - ½ ln n_r + ½ ∑_d ln η_d`, where `D` is the number of distinct degrees of the group.
These degrees add up to at most `e_r`, so that `D(D - 1)/2 ≤ e_r`; `η_0 ≤ n_r`; and the counts of
the `D'` nonzero degrees satisfy `∑_{d ≥ 1} ln η_d ≤ e_r/t + t/exp 1` for every `t > 0`, from the
tangents `ln η_d ≤ d η_d/t - 1 + ln(t/d)`, `∑_d d η_d ≤ e_r` and `∏_{d ≥ 1, η_d ≥ 1} d ≥ D'!`. At
`t = √e_r`, `X_r ≤ 1 + (√2 + 3/4) √e_r ≤ (π √(2c/3) + 1) √n_r`. And
`ln q(e_r, n_r) ≤ π √(2 e_r/3)` (`equation39_log_q`). No `ln n_r` term is needed. The paper gives
no derivation of the multinomial part, `ln P(k | η) ≈ -∑_r n_r H(η_r)` ("and hence").

Departure from the paper: the paper reads the bound `ln q(e_r, n_r) = O(√n_r)` off Eqs. (36) and
(38), which are limits and bound `q(m, n)` at no given `m`. The bound for all `m` and `n` uses
`q(m, n) ≤ p(m)` and the elementary generating-function bound `p(m) ≤ e^{π √(2m/3)}`
(`Nat.partitionNumberAtMost_le_exp`), whose exponent is that of the Hardy-Ramanujan formula of
Eq. (38), as in `equation39_log_q`. -/
theorem equation39 {c : ℝ} (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B) (k : Fin N → ℕ)
    (hk : DegreesFit k b e) (hsparse : ∀ r, (edgeTotal e r : ℝ) ≤ c * blockSize b r) :
    |Real.log (degreePrior .distributed e b k) +
        ∑ r, (blockSize b r : ℝ) * degreeCountEntropy k b r (edgeTotal e r)| ≤
      (Real.pi * √(2 * c / 3) + 1) * ∑ r, √(blockSize b r : ℝ) := by
  -- `ln P(k | e, b) + ∑_r n_r H(η_r) = ∑_r (X_r - ln q(e_r, n_r))`, both terms between `0` and
  -- `(π √(2c/3) + 1) √n_r`
  have hq : ∀ r, 0 < restrictedPartitionCount (edgeTotal e r) (blockSize b r) := fun r =>
    model_restrictedPartitionCount_pos fun hn => by
      rw [← hk r, degreeTotal]
      refine sum_eq_zero fun i hi => ?_
      have : #({i | b i = r} : Finset (Fin N)) = 0 := hn
      exact absurd hi (by simp [card_eq_zero.1 this])
  have hP : degreePrior .distributed e b k = ∏ r,
      (∏ d ∈ range (edgeTotal e r + 1), ((degreeCount k b r d)! : ℝ)) /
        ((blockSize b r)! : ℝ) /
          (restrictedPartitionCount (edgeTotal e r) (blockSize b r) : ℝ) := by
    rw [degreePrior, ite_eq_left hk]
  have hlogF : ∀ r, Real.log ((∏ d ∈ range (edgeTotal e r + 1), ((degreeCount k b r d)! : ℝ)) /
      ((blockSize b r)! : ℝ) / (restrictedPartitionCount (edgeTotal e r) (blockSize b r) : ℝ)) =
      ∑ d ∈ range (edgeTotal e r + 1), Real.log ((degreeCount k b r d)! : ℝ) -
        Real.log ((blockSize b r)! : ℝ) -
        Real.log (restrictedPartitionCount (edgeTotal e r) (blockSize b r)) := by
    intro r
    have hq' : (0 : ℝ) < restrictedPartitionCount (edgeTotal e r) (blockSize b r) := by
      exact_mod_cast hq r
    rw [Real.log_div (by positivity) hq'.ne', Real.log_div (by positivity) (by positivity),
      Real.log_prod fun d _ => by positivity]
  have hFpos : ∀ r, (∏ d ∈ range (edgeTotal e r + 1), ((degreeCount k b r d)! : ℝ)) /
      ((blockSize b r)! : ℝ) / (restrictedPartitionCount (edgeTotal e r) (blockSize b r) : ℝ) ≠ 0 :=
    fun r => by
      have hq' : (0 : ℝ) < restrictedPartitionCount (edgeTotal e r) (blockSize b r) := by
        exact_mod_cast hq r
      positivity
  rw [hP, Real.log_prod fun r _ => hFpos r, sum_congr rfl fun r _ => hlogF r, ← sum_add_distrib,
    mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  obtain ⟨hX0, hX1⟩ := model_group_excess hk r (hsparse r)
  obtain ⟨hY0, hY1⟩ := equation39_log_q (hsparse r)
  rw [abs_le]
  constructor <;> nlinarith [Real.sqrt_nonneg (blockSize b r : ℝ)]

/-- **Eq. (39)** (`peixoto2017:eq:k_dist_asym`), the remark after it. "An exact prior knowledge
of the true degree distribution in each group would improve the log-probability only by a factor
`O(√n_r)`": if a prior of the degree counts gives probability `Q ∈ (0, 1]` to the degree counts
of `k` (`Q = 1` for the exact knowledge), the gain `ln(P(k | η) Q) - ln P(k | e, b)` over the
prior of Eqs. (27)-(29) is at most `∑_r ln q(e_r, n_r) ≤ π √(2c/3) ∑_r √n_r` when
`e_r ≤ c n_r`. (The hypothesis `0 < Q` is needed only because Lean's `log 0` is `0`.) -/
theorem equation39_trueCounts {c : ℝ} (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (k : Fin N → ℕ) (hk : DegreesFit k b e)
    (hsparse : ∀ r, (edgeTotal e r : ℝ) ≤ c * blockSize b r) {Q : ℝ} (hQ0 : 0 < Q)
    (hQ1 : Q ≤ 1) :
    Real.log (degreeGivenCounts e b k * Q) - Real.log (degreePrior .distributed e b k) ≤
      Real.pi * √(2 * c / 3) * ∑ r, √(blockSize b r : ℝ) := by
  -- the gain is `ln Q + ∑_r ln q(e_r, n_r) ≤ ∑_r ln q(e_r, n_r)`
  have hq : ∀ r, (0 : ℝ) < restrictedPartitionCount (edgeTotal e r) (blockSize b r) := fun r => by
    exact_mod_cast model_restrictedPartitionCount_pos fun hn => by
      rw [← hk r, degreeTotal]
      refine sum_eq_zero fun i hi => ?_
      have : #({i | b i = r} : Finset (Fin N)) = 0 := hn
      exact absurd hi (by simp [card_eq_zero.1 this])
  have hG : ∀ r, (0 : ℝ) < (∏ d ∈ range (edgeTotal e r + 1), ((degreeCount k b r d)! : ℝ)) /
      ((blockSize b r)! : ℝ) := fun r => by positivity
  have hP : degreePrior .distributed e b k = ∏ r,
      (∏ d ∈ range (edgeTotal e r + 1), ((degreeCount k b r d)! : ℝ)) /
        ((blockSize b r)! : ℝ) /
          (restrictedPartitionCount (edgeTotal e r) (blockSize b r) : ℝ) := by
    rw [degreePrior, ite_eq_left hk]
  rw [hP, degreeGivenCounts, Real.log_mul (prod_pos fun r _ => hG r).ne' hQ0.ne',
    Real.log_prod fun r _ => (hG r).ne',
    Real.log_prod fun r _ => (div_pos (hG r) (hq r)).ne', mul_sum]
  simp only [fun r => Real.log_div (hG r).ne' (hq r).ne']
  rw [sum_sub_distrib]
  have hQ : Real.log Q ≤ 0 := Real.log_nonpos hQ0.le hQ1
  have hsum : ∑ r, Real.log (restrictedPartitionCount (edgeTotal e r) (blockSize b r)) ≤
      ∑ r, Real.pi * √(2 * c / 3) * √(blockSize b r : ℝ) :=
    sum_le_sum fun r _ => (equation39_log_q (hsparse r)).2
  linarith

end Peixoto2017
