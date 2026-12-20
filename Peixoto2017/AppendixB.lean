module

public import Peixoto2017.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.GroupTheory.Perm.DomMulAct
import NetworkScience.Count.Directed
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Peixoto 2017, Appendix B: directed networks (exact parts)

The directed variants of the model. A directed multigraph is given by its adjacency counts
`A : Fin N → Fin N → ℕ`, `A i j` the number of edges from `i` to `j`, a self-loop at `i` counted
once in `A i i`; nothing is required of `A`. As in the paper, `k⁺_i = ∑_j A_ji` is the in-degree
(`inDegree`), `k⁻_i = ∑_j A_ij` the out-degree (`degree` of `Peixoto2017.Defs`),
`e_rs = ∑_{ij} A_ij [b_i = r][b_j = s]` the number of edges from group `r` to group `s`
(`blockEdges`), `e⁺_r = ∑_s e_sr` (`edgeInTotal`) and `e⁻_r = ∑_s e_rs` (`edgeTotal`).

The directed likelihood is the law of the multigraph of a uniformly random bijection from the
out-half-edges to the in-half-edges, among those with `e_rs` edges from `r` to `s`, and its
formula is Eq. (B1); the directed multigraph SBM of the hierarchy (Eq. (B2)), the uniform degree
prior (Eq. (B3)) and the non-degree-corrected degree probability (Eq. (B6)) are probability
distributions, and Eq. (B7) is the resulting likelihood. The prior conditioned on the joint
(in, out)-degree counts of Eqs. (B4)-(B5) is not a probability distribution, because the number of
joint count tables is not `q(e⁺_r, n_r) q(e⁻_r, n_r)`; it is one with the uniform hyperprior over
the joint count tables in place of Eq. (B5) (`dirDegreePriorJointCorrected`). graph-tool
conditions on the separate in- and out-degree counts instead, which also gives a probability
distribution (`dirDegreePrior .distributed`). -/

@[expose] public section

namespace Peixoto2017

open Finset
open scoped Nat

variable {N B : ℕ}

/-! ## Counting bijections with given class-pair counts -/

section Count

variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z]

/-- The bijections `ψ : X ≃ Z` that carry a labelling `u` of `X` to a labelling `h` of `Z`, whose
fibers have the same sizes, number `∏_l |h⁻¹(l)|!`: they are `ψ₀ ∘ π` for one of them `ψ₀` and
the permutations `π` of `X` that preserve `u`. -/
theorem appendixB_card_equiv_label {L : Type*} [Fintype L] [DecidableEq L] (u : X → L)
    (h : Z → L) (hu : ∀ l, #{x | u x = l} = #{z | h z = l}) :
    #{ψ : X ≃ Z | ∀ x, h (ψ x) = u x} = ∏ l, (#{z | h z = l})! := by
  have e : ∀ l, {x // u x = l} ≃ {z // h z = l} := fun l =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hu])
  set ψ₀ := Equiv.ofFiberEquiv e
  have hψ₀ : ∀ x, h (ψ₀ x) = u x := Equiv.ofFiberEquiv_map e
  have hstab := DomMulAct.stabilizer_card u
  have hprod : ∏ l, (#{z | h z = l})! = ∏ l, (Fintype.card {x // u x = l})! :=
    Finset.prod_congr rfl fun l _ => by rw [Fintype.card_subtype, hu]
  rw [hprod, ← hstab, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ψ => ⟨ψ.1.trans ψ₀.symm, funext fun x => ?_⟩
      invFun := fun g => ⟨g.1.trans ψ₀, fun x => ?_⟩
      left_inv := fun ψ => Subtype.ext (Equiv.ext fun x => by simp)
      right_inv := fun g => Subtype.ext (Equiv.ext fun x => by simp) }
  · simp only [Function.comp_apply, Equiv.trans_apply]
    rw [← hψ₀, Equiv.apply_symm_apply]
    exact ψ.2 x
  · simp only [Equiv.trans_apply]
    rw [hψ₀]
    exact congr_fun g.2 x

/-- The labellings `τ : X → D` with `M c d` elements of class `c` (of `f`) labelled `d` number
`∏_c n_c! / ∏_{c, d} M_cd!` when `∑_d M_cd = n_c`, the size of class `c`: a product of
multinomial coefficients. Counted as the bijections from `X` to the disjoint union of sets of
sizes `M_cd`, fibered by their labels `d`. -/
theorem appendixB_card_label_count {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] (f : X → C) (M : C → D → ℕ) (hM : ∀ c, ∑ d, M c d = #{x | f x = c}) :
    #{τ : X → D | ∀ c d, #{x | f x = c ∧ τ x = d} = M c d} * ∏ c, ∏ d, (M c d)! =
      ∏ c, (#{x | f x = c})! := by
  let W := Σ p : C × D, Fin (M p.1 p.2)
  have hW : ∀ p : C × D, #{w : W | w.1 = p} = M p.1 p.2 := by
    intro p
    rw [← Fintype.card_subtype]
    rw [Fintype.card_congr (Equiv.sigmaSubtype p), Fintype.card_fin]
  have hWc : ∀ c, #{x | f x = c} = #{w : W | w.1.1 = c} := by
    intro c
    rw [← hM c, Finset.card_eq_sum_card_fiberwise (f := fun w : W => w.1.2) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.filter_filter, ← hW (c, d)]
    congr 1
  -- all bijections `ψ : X ≃ W` with `(ψ x).1.1 = f x`
  have hall := appendixB_card_equiv_label f (fun w : W => w.1.1) hWc
  -- the fiber over the labelling `τ = (ψ ·).1.2` is the set of `ψ` with `(ψ x).1 = (f x, τ x)`
  have hmaps : ((Finset.univ.filter fun ψ : X ≃ W => ∀ x, (ψ x).1.1 = f x : Finset (X ≃ W)) :
      Set (X ≃ W)).MapsTo (fun ψ x => (ψ x).1.2)
      (Finset.univ.filter fun τ : X → D => ∀ c d, #{x | f x = c ∧ τ x = d} = M c d) := by
    intro ψ hψ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hψ ⊢
    intro c d
    rw [← hW (c, d)]
    refine Finset.card_nbij' ψ ψ.symm ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact Prod.ext ((hψ x).trans hx.1) hx.2
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      refine ⟨?_, ?_⟩
      · rw [← hψ, Equiv.apply_symm_apply, hw]
      · rw [Equiv.apply_symm_apply, hw]
    · intro x _; simp
    · intro w _; simp
  rw [Finset.card_eq_sum_card_fiberwise hmaps] at hall
  have hfiber : ∀ τ ∈ (Finset.univ.filter fun τ : X → D =>
      ∀ c d, #{x | f x = c ∧ τ x = d} = M c d),
      #{ψ ∈ (Finset.univ.filter fun ψ : X ≃ W => ∀ x, (ψ x).1.1 = f x) |
        (fun x => (ψ x).1.2) = τ} = ∏ c, ∏ d, (M c d)! := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    have hlab := appendixB_card_equiv_label (fun x => (f x, τ x)) (fun w : W => w.1) (fun p => by
      rw [hW p, ← hτ p.1 p.2]
      congr 1)
    rw [Finset.filter_filter]
    convert hlab using 2
    · ext ψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, rfl⟩ x
        exact Prod.ext (h1 x) rfl
      · intro h
        exact ⟨fun x => congrArg Prod.fst (h x), funext fun x => congrArg Prod.snd (h x)⟩
    · rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun d _ => ?_
      rw [hW (c, d)]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hall
  rw [hall]
  exact Finset.prod_congr rfl fun c _ => by rw [hWc c]

/-- The bijections `σ : X ≃ Y` with `M c d` elements `x` of class `c` (of `f`) sent to an element
of class `d` (of `g`), when the row sums of `M` are the class sizes `n_c` of `f` and its column
sums the class sizes `m_d` of `g`, number `∏_c n_c! ∏_d m_d! / ∏_{c, d} M_cd!`: each labelling
`τ = g ∘ σ` with these counts (`appendixB_card_label_count`) comes from `∏_d m_d!` bijections
(`appendixB_card_equiv_label`). -/
theorem appendixB_card_equiv_classPair {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] (f : X → C) (g : Y → D) (M : C → D → ℕ)
    (hrow : ∀ c, ∑ d, M c d = #{x | f x = c}) (hcol : ∀ d, ∑ c, M c d = #{y | g y = d}) :
    #{σ : X ≃ Y | ∀ c d, #{x | f x = c ∧ g (σ x) = d} = M c d} * ∏ c, ∏ d, (M c d)! =
      (∏ c, (#{x | f x = c})!) * ∏ d, (#{y | g y = d})! := by
  have hmaps : ((Finset.univ.filter fun σ : X ≃ Y =>
      ∀ c d, #{x | f x = c ∧ g (σ x) = d} = M c d : Finset (X ≃ Y)) : Set (X ≃ Y)).MapsTo
      (fun σ x => g (σ x))
      (Finset.univ.filter fun τ : X → D => ∀ c d, #{x | f x = c ∧ τ x = d} = M c d) := by
    intro σ hσ
    simpa using hσ
  have hfiber : ∀ τ ∈ (Finset.univ.filter fun τ : X → D =>
      ∀ c d, #{x | f x = c ∧ τ x = d} = M c d),
      #{σ ∈ (Finset.univ.filter fun σ : X ≃ Y => ∀ c d, #{x | f x = c ∧ g (σ x) = d} = M c d) |
        (fun x => g (σ x)) = τ} = ∏ d, (#{y | g y = d})! := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    have hlab := appendixB_card_equiv_label τ g (fun d => by
      rw [← hcol d, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.filter_filter, ← hτ c d]
      congr 1
      ext x
      simp [and_comm])
    rw [← hlab, Finset.filter_filter]
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, rfl⟩ x
      rfl
    · intro h
      exact ⟨fun c d => by simp only [h]; exact hτ c d, funext h⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
    smul_eq_mul, mul_right_comm, appendixB_card_label_count f M hrow]

end Count

/-! ## The half-edges -/

/-- The half-edges of `k` at node `i` number `k i`. -/
theorem appendixB_card_stub_fst (k : Fin N → ℕ) (i : Fin N) : #{x : Stub k | x.1 = i} = k i := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype i), Fintype.card_fin]

/-- The half-edges of `k` in group `r` number `∑_{i ∈ r} k_i`. -/
theorem appendixB_card_stub_block (k : Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) :
    #{x : Stub k | b x.1 = r} = degreeTotal k b r := by
  rw [degreeTotal, Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (t := {i | b i = r})
    (fun x hx => by simpa using hx)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.filter_filter, ← appendixB_card_stub_fst k i]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨h ▸ (Finset.mem_filter.1 hi).2, h⟩

/-! ## Degrees and edge counts -/

/-! ## Degrees and edge counts -/

/-- The in-degree `k⁺_i = ∑_j A_ji` of a directed multigraph (Peixoto 2017, Appendix B); the
out-degree `k⁻_i = ∑_j A_ij` is `degree A i`. -/
def inDegree (A : Fin N → Fin N → ℕ) (i : Fin N) : ℕ :=
  ∑ j, A j i

/-- The number `e⁺_r = ∑_s e_sr` of edges into group `r` (Peixoto 2017, Appendix B); the number
`e⁻_r = ∑_s e_rs` of edges out of `r` is `edgeTotal e r`. -/
def edgeInTotal (e : Fin B → Fin B → ℕ) (r : Fin B) : ℕ :=
  ∑ s, e s r

/-- The in-degrees `k⁺` and out-degrees `k⁻` match the edge counts `e` on the groups of `b`:
`∑_{i ∈ r} k⁺_i = e⁺_r` and `∑_{i ∈ r} k⁻_i = e⁻_r`. -/
def DirDegreesFit (kin kout : Fin N → ℕ) (b : Fin N → Fin B) (e : Fin B → Fin B → ℕ) : Prop :=
  ∀ r, degreeTotal kin b r = edgeInTotal e r ∧ degreeTotal kout b r = edgeTotal e r

/-! ## Eq. (B1): the directed likelihood -/

/-- The directed multigraph of a bijection `σ` from the out-half-edges (`Stub kout`) to the
in-half-edges (`Stub kin`): `A_ij` is the number of out-half-edges of `i` sent to an in-half-edge
of `j`. -/
noncomputable def dirPairingAdj (kin kout : Fin N → ℕ) (σ : Stub kout ≃ Stub kin) (i j : Fin N) :
    ℕ :=
  open scoped Classical in #{s : Stub kout | s.1 = i ∧ (σ s).1 = j}

/-- The number of bijections from the out-half-edges of `kout` to the in-half-edges of `kin` with
`e_rs` edges from group `r` to group `s`. -/
noncomputable def numDirPairings (kin kout : Fin N → ℕ) (b : Fin N → Fin B)
    (e : Fin B → Fin B → ℕ) : ℕ :=
  open scoped Classical in
  #{σ : Stub kout ≃ Stub kin | blockEdges (dirPairingAdj kin kout σ) b = e}

/-- The directed microcanonical DC-SBM likelihood `P(A | k, e, b)` (Peixoto 2017, Appendix B): the
probability that the multigraph of a uniformly random bijection from the out-half-edges of `kout`
to the in-half-edges of `kin`, among those with `e_rs` edges from group `r` to group `s`, is
`A`. -/
noncomputable def dirLikelihood (kin kout : Fin N → ℕ) (e : Fin B → Fin B → ℕ)
    (b : Fin N → Fin B) (A : Fin N → Fin N → ℕ) : ℝ :=
  open scoped Classical in
  (#{σ : Stub kout ≃ Stub kin | blockEdges (dirPairingAdj kin kout σ) b = e ∧
      dirPairingAdj kin kout σ = A} : ℝ) / numDirPairings kin kout b e

/-- The out-degrees in group `r` add up to the edges out of `r`:
`∑_{i ∈ r} k̂⁻_i(A) = ê⁻_r(A, b)`. -/
theorem appendixB_degreeTotal_degree (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) :
    degreeTotal (degree A) b r = edgeTotal (blockEdges A b) r := by
  rw [degreeTotal, edgeTotal]
  simp only [blockEdges, degree]
  rw [Finset.sum_congr rfl fun i _ => (Finset.sum_fiberwise Finset.univ b (A i)).symm]
  exact Finset.sum_comm

/-- The in-degrees in group `r` add up to the edges into `r`: `∑_{i ∈ r} k̂⁺_i(A) = ê⁺_r(A, b)`. -/
theorem appendixB_degreeTotal_inDegree (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) :
    degreeTotal (inDegree A) b r = edgeInTotal (blockEdges A b) r := by
  rw [degreeTotal, edgeInTotal]
  simp only [blockEdges, inDegree]
  rw [Finset.sum_fiberwise Finset.univ b (fun j => ∑ i with b i = r, A j i), Finset.sum_comm]

/-- An empty group carries no half-edges. -/
theorem appendixB_degreeTotal_of_blockSize (k : Fin N → ℕ) {b : Fin N → Fin B} {r : Fin B}
    (h : blockSize b r = 0) : degreeTotal k b r = 0 := by
  rw [blockSize, Finset.card_eq_zero] at h
  rw [degreeTotal, h, Finset.sum_empty]

/-- The multigraph of a bijection `σ`, as a condition on the counts of half-edges. -/
theorem appendixB_dirPairingAdj_eq_iff (kin kout : Fin N → ℕ) (σ : Stub kout ≃ Stub kin)
    (A : Fin N → Fin N → ℕ) :
    dirPairingAdj kin kout σ = A ↔ ∀ i j, #{x | x.1 = i ∧ (σ x).1 = j} = A i j := by
  constructor
  · rintro rfl i j
    rw [dirPairingAdj]
  · intro h
    funext i j
    rw [← h i j, dirPairingAdj]

/-- The out-degrees of the multigraph of a bijection are `kout`. -/
theorem appendixB_degree_dirPairingAdj (kin kout : Fin N → ℕ) (σ : Stub kout ≃ Stub kin) :
    degree (dirPairingAdj kin kout σ) = kout := by
  funext i
  rw [degree, ← appendixB_card_stub_fst kout i, Finset.card_eq_sum_card_fiberwise
    (f := fun x => (σ x).1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.filter_filter, dirPairingAdj]

/-- The in-degrees of the multigraph of a bijection are `kin`. -/
theorem appendixB_inDegree_dirPairingAdj (kin kout : Fin N → ℕ) (σ : Stub kout ≃ Stub kin) :
    inDegree (dirPairingAdj kin kout σ) = kin := by
  funext j
  have h1 : #{x : Stub kout | (σ x).1 = j} = kin j := by
    rw [← appendixB_card_stub_fst kin j]
    refine Finset.card_nbij' σ σ.symm ?_ ?_ ?_ ?_ <;> intro x hx <;> simp_all
  rw [inDegree, ← h1, Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.filter_filter, dirPairingAdj]
  congr 1
  ext x
  simp [and_comm]

/-- The edge counts between the groups of the multigraph of a bijection `σ` count the
out-half-edges of `r` sent to `s`. -/
theorem appendixB_blockEdges_dirPairingAdj (kin kout : Fin N → ℕ) (σ : Stub kout ≃ Stub kin)
    (b : Fin N → Fin B) (r s : Fin B) :
    blockEdges (dirPairingAdj kin kout σ) b r s = #{x | b x.1 = r ∧ b (σ x).1 = s} := by
  rw [blockEdges, Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (t := {i | b i = r})
    (fun x hx => by simp only [Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hx ⊢; exact hx.1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.filter_filter, Finset.card_eq_sum_card_fiberwise (f := fun x => (σ x).1)
    (t := {j | b j = s}) (fun x hx => by simp only [Finset.coe_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq] at hx ⊢; exact hx.1.2)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.filter_filter, dirPairingAdj]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨h1 ▸ hi, h2 ▸ hj⟩, h1⟩, h2⟩
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact ⟨h1, h2⟩

/-- **Eq. (B1)**, the count of the denominator: when the degrees match the edge counts, the
bijections with `e_rs` edges from `r` to `s` number `∏_r e⁻_r! e⁺_r! / ∏_{rs} e_rs!` (the
out-half-edges of each group are assigned target groups, the in-half-edges source groups, and
the two are matched within each pair of groups). -/
theorem appendixB_numDirPairings_mul (kin kout : Fin N → ℕ) (b : Fin N → Fin B)
    (e : Fin B → Fin B → ℕ) (hk : DirDegreesFit kin kout b e) :
    numDirPairings kin kout b e * ∏ r, ∏ s, (e r s)! =
      (∏ r, (edgeTotal e r)!) * ∏ s, (edgeInTotal e s)! := by
  have h := appendixB_card_equiv_classPair (X := Stub kout) (Y := Stub kin)
    (fun x => b x.1) (fun y => b y.1) e
    (fun r => by rw [appendixB_card_stub_block, (hk r).2, edgeTotal])
    (fun s => by rw [appendixB_card_stub_block, (hk s).1, edgeInTotal])
  simp only [appendixB_card_stub_block, (hk _).1, (hk _).2] at h
  rw [← h, numDirPairings]
  congr 2
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h r s
    rw [← appendixB_blockEdges_dirPairingAdj, h]
  · intro h
    funext r s
    rw [appendixB_blockEdges_dirPairingAdj, h]

/-- **Eq. (B1)**, the count of the numerator: the bijections whose multigraph is `A` number
`∏_i k⁻_i! k⁺_i! / ∏_{ij} A_ij!` (the same count with the nodes as the classes). -/
theorem appendixB_card_dirPairingAdj_mul (A : Fin N → Fin N → ℕ) :
    #{σ : Stub (degree A) ≃ Stub (inDegree A) | dirPairingAdj (inDegree A) (degree A) σ = A} *
        ∏ i, ∏ j, (A i j)! =
      (∏ i, (degree A i)!) * ∏ j, (inDegree A j)! := by
  have h := appendixB_card_equiv_classPair (X := Stub (degree A)) (Y := Stub (inDegree A))
    Sigma.fst Sigma.fst A
    (fun i => by rw [appendixB_card_stub_fst]; rfl) (fun j => by rw [appendixB_card_stub_fst]; rfl)
  simp only [appendixB_card_stub_fst] at h
  rw [← h]
  congr 2
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact appendixB_dirPairingAdj_eq_iff _ _ σ A

open scoped Classical in
/-- **Eq. (B1)** (`peixoto2017:eqB1`). The directed likelihood is
`∏_i k⁺_i! k⁻_i! ∏_{rs} e_rs! / (∏_r e⁺_r! e⁻_r! ∏_{ij} A_ij!)` when `A` meets the hard
constraints `k̂⁺(A) = k⁺`, `k̂⁻(A) = k⁻`, `ê(A, b) = e`, and zero otherwise. It is the ratio
of two counts of bijections from the out-half-edges to the in-half-edges: those with `e_rs`
edges from `r` to `s`, `∏_r e⁻_r! e⁺_r! / ∏_{rs} e_rs!` of them
(`appendixB_numDirPairings_mul`), and those whose multigraph is `A`,
`∏_i k⁻_i! k⁺_i! / ∏_{ij} A_ij!` of them (`appendixB_card_dirPairingAdj_mul`). -/
theorem equationB1 (kin kout : Fin N → ℕ) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (A : Fin N → Fin N → ℕ) :
    dirLikelihood kin kout e b A =
      if inDegree A = kin ∧ degree A = kout ∧ blockEdges A b = e then
        (∏ i, ((kin i)! : ℝ) * ((kout i)! : ℝ)) * (∏ r, ∏ s, ((e r s)! : ℝ)) /
          ((∏ r, ((edgeInTotal e r)! : ℝ) * ((edgeTotal e r)! : ℝ)) *
            ∏ i, ∏ j, ((A i j)! : ℝ))
      else 0 := by
  -- the ratio of the two counts of bijections
  rw [dirLikelihood]
  split_ifs with hc
  · obtain ⟨rfl, rfl, rfl⟩ := hc
    have hfit : DirDegreesFit (inDegree A) (degree A) b (blockEdges A b) := fun r =>
      ⟨appendixB_degreeTotal_inDegree A b r, appendixB_degreeTotal_degree A b r⟩
    have hnum : #{σ : Stub (degree A) ≃ Stub (inDegree A) |
        blockEdges (dirPairingAdj (inDegree A) (degree A) σ) b = blockEdges A b ∧
          dirPairingAdj (inDegree A) (degree A) σ = A} =
        #{σ : Stub (degree A) ≃ Stub (inDegree A) |
          dirPairingAdj (inDegree A) (degree A) σ = A} := by
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h], h⟩⟩
    have hnode := congrArg (Nat.cast : ℕ → ℝ) (appendixB_card_dirPairingAdj_mul A)
    have hblock := congrArg (Nat.cast : ℕ → ℝ)
      (appendixB_numDirPairings_mul (inDegree A) (degree A) b (blockEdges A b) hfit)
    push_cast at hnode hblock
    rw [hnum]
    have hd : (numDirPairings (inDegree A) (degree A) b (blockEdges A b) : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hblock
      exact (mul_pos (Finset.prod_pos fun r _ => by positivity)
        (Finset.prod_pos fun r _ => by positivity)).ne' hblock.symm
    rw [div_eq_div_iff hd (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun r _ => by positivity)
      (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => by positivity)),
      Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    linear_combination ((∏ r, ((edgeInTotal (blockEdges A b) r)! : ℝ)) *
      ∏ r, ((edgeTotal (blockEdges A b) r)! : ℝ)) * hnode -
        ((∏ i, ((inDegree A i)! : ℝ)) * ∏ i, ((degree A i)! : ℝ)) * hblock
  · -- a bijection whose multigraph is `A` gives `A` the degrees `kin`, `kout` and the counts `e`
    rw [Finset.card_eq_zero.2, Nat.cast_zero, zero_div]
    rw [Finset.filter_eq_empty_iff]
    rintro σ - ⟨h1, h2⟩
    exact hc ⟨h2 ▸ appendixB_inDegree_dirPairingAdj kin kout σ,
      h2 ▸ appendixB_degree_dirPairingAdj kin kout σ, h2 ▸ h1⟩

/-- **Eq. (B1)** (`peixoto2017:eqB1`). The directed likelihood is a probability distribution of
the directed multigraphs, when the degrees match the edge counts: the bijections with the counts
`e` are partitioned by their multigraphs. -/
theorem equationB1_hasSum (kin kout : Fin N → ℕ) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (hk : DirDegreesFit kin kout b e) :
    HasSum (fun A : Fin N → Fin N → ℕ => dirLikelihood kin kout e b A) 1 := by
  -- the bijections with the counts `e` are partitioned by their multigraphs
  classical
  set S := (Finset.univ : Finset (Stub kout ≃ Stub kin)).image (dirPairingAdj kin kout)
  have hzero : ∀ A ∉ S, dirLikelihood kin kout e b A = 0 := by
    intro A hA
    rw [dirLikelihood, Finset.card_eq_zero.2, Nat.cast_zero, zero_div]
    rw [Finset.filter_eq_empty_iff]
    rintro σ - ⟨-, rfl⟩
    exact hA (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  have hS : HasSum _ _ := hasSum_sum_of_ne_finset_zero hzero
  convert hS using 1
  have hblock := appendixB_numDirPairings_mul kin kout b e hk
  have hd : numDirPairings kin kout b e ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hblock
    exact (Nat.mul_pos (Finset.prod_pos fun r _ => Nat.factorial_pos _)
      (Finset.prod_pos fun r _ => Nat.factorial_pos _)).ne' hblock.symm
  simp only [dirLikelihood]
  rw [← Finset.sum_div, ← Nat.cast_sum, eq_div_iff (by exact_mod_cast hd), one_mul]
  congr 1
  rw [numDirPairings, Finset.card_eq_sum_card_fiberwise (f := dirPairingAdj kin kout) (t := S)
    (fun σ _ => Finset.mem_image_of_mem _ (Finset.mem_univ σ))]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.filter_filter]

/-! ## Eq. (B2): the directed multigraph SBM -/

/-- The uniform non-degree-corrected SBM of directed multigraphs (Peixoto 2017, Eq. (B2)), the
level prior of the directed hierarchy: the probability of the directed multigraph `G` on `Fin n`
given its edge counts `ê(G, b)` between the groups of `b : Fin n → Fin m`,
`∏_{rs} ((n_r n_s  ê_rs))⁻¹` (the product over all ordered pairs of groups, `r = s` included). -/
noncomputable def dirMultigraphSBM {n m : ℕ} (G : Fin n → Fin n → ℕ) (b : Fin n → Fin m) : ℝ :=
  ∏ r, ∏ s, ((Nat.multichoose (blockSize b r * blockSize b s) (blockEdges G b r s) : ℕ) : ℝ)⁻¹

/-- `((n k)) ≠ 0` unless `n = 0 < k`. -/
theorem appendixB_multichoose_ne_zero {n k : ℕ} (h : n = 0 → k = 0) : Nat.multichoose n k ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h rfl, Nat.multichoose_zero_right]
    exact one_ne_zero
  · rw [Nat.multichoose_eq]
    exact (Nat.choose_pos (by omega)).ne'

/-- **Eq. (B2)**, the count (Peixoto 2012, Eq. (27), `peixoto2012:eq:omega_multi_dir`): the
directed multigraphs with edge counts `e` between the groups of `b` number
`∏_{rs} ((n_r n_s  e_rs))`, placing the `e_rs` edges from `r` to `s` on the `n_r n_s` ordered
pairs of nodes. A matrix `G` is the directed multigraph `Multigraph.Directed.mk G` of
`NetworkScience`, with the same edge counts between groups, and the count is that of
`NetworkScience.Count` (`NetworkScience.Multigraph.Directed.card_blockEdges_eq`, which
acknowledges Peixoto 2012). -/
theorem appendixB_card_dirMultigraphs {n m : ℕ} (b : Fin n → Fin m) (e : Fin m → Fin m → ℕ) :
    Nat.card {G : Fin n → Fin n → ℕ // blockEdges G b = e} =
      ∏ r, ∏ s, Nat.multichoose (blockSize b r * blockSize b s) (e r s) := by
  refine (Nat.card_congr ?_).trans (NetworkScience.Multigraph.Directed.card_blockEdges_eq b e)
  refine Equiv.subtypeEquiv ⟨NetworkScience.Multigraph.Directed.mk,
    NetworkScience.Multigraph.Directed.adj, fun _ => rfl, fun _ => rfl⟩ fun G => ?_
  simp only [funext_iff]
  rfl

open scoped Classical in
/-- **Eq. (B2)** (`peixoto2017:eqB2`). For given edge counts `e` between the groups (none
involving an empty group), the directed multigraph SBM is a probability distribution on the
directed multigraphs `G` with `ê(G, b) = e`: `((n_r n_s  e_rs))` counts the ways of placing
`e_rs` edges from the `n_r` nodes of `r` to the `n_s` nodes of `s` (Peixoto 2012, Eq. (27),
`appendixB_card_dirMultigraphs`), and the law is uniform on these multigraphs. -/
theorem equationB2_hasSum {n m : ℕ} (b : Fin n → Fin m) (e : Fin m → Fin m → ℕ)
    (he : ∀ r s, blockSize b r * blockSize b s = 0 → e r s = 0) :
    HasSum (fun G : Fin n → Fin n → ℕ => if blockEdges G b = e then dirMultigraphSBM G b else 0)
      1 := by
  -- the law is uniform on the `∏_{rs} ((n_r n_s  e_rs))` multigraphs with counts `e`
  set K := ∏ r, ∏ s, Nat.multichoose (blockSize b r * blockSize b s) (e r s) with hK
  have hK0 : K ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ => Finset.prod_ne_zero_iff.2 fun s _ =>
    appendixB_multichoose_ne_zero (he r s)
  have hcard := appendixB_card_dirMultigraphs b e
  have hfin : Set.Finite {G : Fin n → Fin n → ℕ | blockEdges G b = e} := by
    have : Finite {G : Fin n → Fin n → ℕ // blockEdges G b = e} :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact hK0)
    exact Set.toFinite _
  have hzero : ∀ G ∉ hfin.toFinset,
      (if blockEdges G b = e then dirMultigraphSBM G b else 0) = 0 := by
    intro G hG
    rw [Set.Finite.mem_toFinset] at hG
    exact ite_eq_right hG
  have hS : HasSum _ _ := hasSum_sum_of_ne_finset_zero hzero
  convert hS using 1
  have hval : ∀ G ∈ hfin.toFinset,
      (if blockEdges G b = e then dirMultigraphSBM G b else 0) = ((K : ℕ) : ℝ)⁻¹ := by
    intro G hG
    have hG' : blockEdges G b = e := by simpa using hG
    rw [ite_eq_left hG', dirMultigraphSBM, hG', hK, Nat.cast_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
    ← Nat.card_eq_card_finite_toFinset hfin]
  have : Nat.card {G : Fin n → Fin n → ℕ | blockEdges G b = e} = K := hcard
  rw [this, mul_inv_cancel₀ (by exact_mod_cast hK0)]

/-! ## The priors of one degree sequence, group by group -/

/-- The degree sequences of the nodes as the families of the degree sequences of the groups. -/
def appendixB_groupEquiv (b : Fin N → Fin B) (L : Type*) :
    (Fin N → L) ≃ ∀ r, ({i // b i = r} → L) where
  toFun k r v := k v.1
  invFun κ i := κ (b i) ⟨i, rfl⟩
  left_inv k := rfl
  right_inv κ := by
    funext r v
    obtain ⟨i, rfl⟩ := v
    rfl

/-- The sum over `∏_r X_r` of a product `∏_r F_r(x_r)` of nonnegative families with sums `s_r` is
`∏_r s_r`. -/
private theorem appendixB_hasSum_pi_prod {n : ℕ} {X : Fin n → Type*} (F : ∀ i, X i → ℝ)
    (s : Fin n → ℝ) (h0 : ∀ i x, 0 ≤ F i x) (h : ∀ i, HasSum (F i) (s i)) :
    HasSum (fun x : (∀ i, X i) => ∏ i, F i (x i)) (∏ i, s i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique (fun _ : (∀ i : Fin 0, X i) => (1 : ℝ))
  | succ n ih =>
    have hrest := ih (fun i => F i.succ) (fun i => s i.succ) (fun i => h0 i.succ)
      (fun i => h i.succ)
    have hmul := (h 0).mul hrest ((h 0).summable.mul_of_nonneg hrest.summable (fun x => h0 0 x)
      (fun x => Finset.prod_nonneg fun i _ => h0 _ _))
    rw [← (Fin.consEquiv X).hasSum_iff, Fin.prod_univ_succ]
    convert hmul using 1
    funext x
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- A law of the degree sequences that is a product over the groups of laws of the degree
sequences of each group has the product of their sums. -/
theorem appendixB_hasSum_groups (b : Fin N → Fin B) {L : Type*}
    (F : ∀ r, ({i // b i = r} → L) → ℝ) (s : Fin B → ℝ) (h0 : ∀ r κ, 0 ≤ F r κ)
    (h : ∀ r, HasSum (F r) (s r)) :
    HasSum (fun k : Fin N → L => ∏ r, F r (fun v => k v.1)) (∏ r, s r) :=
  (appendixB_groupEquiv b L).hasSum_iff.2 (appendixB_hasSum_pi_prod F s h0 h)

/-- Counting the nodes of a group with a property. -/
theorem appendixB_card_subtype_filter {α : Type*} [Fintype α] (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] : #{v : {i // p i} | q v.1} = #{i | p i ∧ q i} := by
  refine Finset.card_bij (fun v _ => v.1) (fun v hv => ?_) (fun v _ w _ h => Subtype.ext h)
    (fun i hi => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨v.2, hv⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i, hi.1⟩, by simpa using hi.2, rfl⟩

/-- A sum over the nodes, grouped by their labels: `∑_v g(τ_v) = ∑_d g(d) #{v | τ_v = d}`. -/
theorem appendixB_sum_comp_eq {V D : Type*} [Fintype V] [Fintype D] [DecidableEq D] (τ : V → D)
    (g : D → ℕ) : ∑ v, g (τ v) = ∑ d, g d * #{v | τ v = d} := by
  rw [← Finset.sum_fiberwise Finset.univ τ (fun v => g (τ v))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2], Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- The degree sequences of `n` nodes with sum `m`, `((n  m))` of them (stars and bars). -/
theorem appendixB_card_piAntidiag (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) :
    #(Finset.piAntidiag (Finset.univ : Finset V) m) = Nat.multichoose (Fintype.card V) m := by
  rw [← Finset.card_univ, ← Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.finsuppAntidiag,
    Finset.card_map, Finset.card_attach]

/-- **Eq. (B3)**, one group: the uniform law `((n  m))⁻¹` of the degree sequences of `n` nodes
with sum `m`, by stars and bars (`n = 0` only with `m = 0`). -/
theorem appendixB_hasSum_uniform (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ)
    (hV : Fintype.card V = 0 → m = 0) :
    HasSum (fun κ : V → ℕ =>
      if ∑ v, κ v = m then ((Nat.multichoose (Fintype.card V) m : ℕ) : ℝ)⁻¹ else 0) 1 := by
  have hzero : ∀ κ ∉ Finset.piAntidiag (Finset.univ : Finset V) m,
      (if ∑ v, κ v = m then ((Nat.multichoose (Fintype.card V) m : ℕ) : ℝ)⁻¹ else 0) = 0 :=
    fun κ hκ => ite_eq_right fun h => hκ (Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩)
  have hS : HasSum _ _ := hasSum_sum_of_ne_finset_zero hzero
  convert hS using 1
  rw [Finset.sum_congr rfl fun κ hκ => ite_eq_left (Finset.mem_piAntidiag.1 hκ).1,
    Finset.sum_const, appendixB_card_piAntidiag, nsmul_eq_mul, mul_inv_cancel₀]
  exact_mod_cast appendixB_multichoose_ne_zero hV

/-- **Eq. (B6)**, one group: the law `m!/(n^m ∏_v κ_v!)` of the degree sequences `κ` of `n` nodes
with sum `m`, the degrees of `m` half-edges placed independently and uniformly on the nodes; it
sums to one by the multinomial theorem `(∑_v 1)^m = ∑_κ m!/∏_v κ_v!`. -/
theorem appendixB_hasSum_ndc (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ)
    (hV : Fintype.card V = 0 → m = 0) :
    HasSum (fun κ : V → ℕ => if ∑ v, κ v = m then
      (m ! : ℝ) / ((Fintype.card V : ℝ) ^ m * ∏ v, ((κ v)! : ℝ)) else 0) 1 := by
  have hzero : ∀ κ ∉ Finset.piAntidiag (Finset.univ : Finset V) m,
      (if ∑ v, κ v = m then
        (m ! : ℝ) / ((Fintype.card V : ℝ) ^ m * ∏ v, ((κ v)! : ℝ)) else 0) = 0 :=
    fun κ hκ => ite_eq_right fun h => hκ (Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩)
  have hS : HasSum _ _ := hasSum_sum_of_ne_finset_zero hzero
  convert hS using 1
  have hpow : (Fintype.card V : ℝ) ^ m ≠ 0 := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · rw [hV h, pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (by exact_mod_cast h.ne')
  have hmult : ∀ κ ∈ Finset.piAntidiag (Finset.univ : Finset V) m,
      (if ∑ v, κ v = m then
        (m ! : ℝ) / ((Fintype.card V : ℝ) ^ m * ∏ v, ((κ v)! : ℝ)) else 0) =
        (Nat.multinomial Finset.univ κ : ℝ) / (Fintype.card V : ℝ) ^ m := by
    intro κ hκ
    have hsum := (Finset.mem_piAntidiag.1 hκ).1
    rw [ite_eq_left hsum]
    have hspec := Nat.multinomial_spec Finset.univ κ
    rw [hsum] at hspec
    have hprod : ∏ v, ((κ v)! : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => by positivity
    rw [← hspec]
    push_cast
    field_simp
  have htotal := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset V) (fun _ => (1 : ℝ)) m
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_pow,
    Finset.prod_const_one] at htotal
  rw [Finset.sum_congr rfl hmult, ← Finset.sum_div, ← htotal, div_self hpow]

/-- The numbers of nodes with each label `d` (`#{v | τ_v = d}`), for the labellings `τ` of `n`
nodes, grouped: `∑_τ ∏_d #{v | τ_v = d}! = n! T`, `T` the number of count vectors `η` with
`∑_d η_d = n` (and a property `P` that depends only on `η`), since each count vector comes from
`n!/∏_d η_d!` labellings. -/
theorem appendixB_sum_prod_factorial {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    [DecidableEq D] (P : (D → ℕ) → Prop) [DecidablePred P] :
    ∑ τ : V → D with P (fun d => #{v | τ v = d}), ∏ d, (#{v | τ v = d})! =
      (Fintype.card V)! * #{η ∈ Fintype.piFinset (fun _ : D => range (Fintype.card V + 1)) |
        ∑ d, η d = Fintype.card V ∧ P η} := by
  have hmaps : ∀ τ ∈ (Finset.univ.filter fun τ : V → D => P (fun d => #{v | τ v = d})),
      (fun d => #{v | τ v = d}) ∈ ((Fintype.piFinset fun _ : D => range (Fintype.card V + 1)).filter
        fun η => ∑ d, η d = Fintype.card V ∧ P η) := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    rw [Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.2 fun d => Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.card_le_univ _)), ?_, hτ⟩
    have := appendixB_sum_comp_eq τ (fun _ => 1)
    simp only [one_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at this
    exact this.symm
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun η hη => ?_
  rw [Finset.mem_filter] at hη
  rw [Finset.sum_congr rfl fun τ hτ => Finset.prod_congr rfl fun d _ => by
      rw [congrFun (Finset.mem_filter.1 hτ).2 d], Finset.sum_const, smul_eq_mul]
  have hb := appendixB_card_label_count (X := V) (C := Unit) (D := D) (fun _ => ())
    (fun _ d => η d) (fun c => by
      rw [hη.2.1]
      simp)
  simp only [Finset.univ_unique, Finset.prod_singleton, true_and, forall_const] at hb
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ] at hb
  rw [← hb]
  congr 2
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, h⟩ d
    exact congrFun h d
  · intro h
    have h' : (fun d => #{v | τ v = d}) = η := funext h
    exact ⟨h' ▸ hη.2.2, h'⟩

/-- The partition of `m` with `η_d` parts equal to `d`, for `d = 1, …, m`. -/
private def appendixB_toPartition {m : ℕ} (η : Fin (m + 1) → ℕ)
    (h : ∑ d : Fin (m + 1), (d : ℕ) * η d = m) : Nat.Partition m where
  parts := ∑ d ∈ Finset.univ.erase 0, Multiset.replicate (η d) (d : ℕ)
  parts_pos := by
    intro i hi
    obtain ⟨d, hd, hi⟩ := Multiset.mem_sum.1 hi
    rw [(Multiset.mem_replicate.1 hi).2]
    exact Nat.pos_of_ne_zero fun h0 => Finset.ne_of_mem_erase hd (Fin.ext h0)
  parts_sum := by
    rw [Multiset.sum_sum]
    simp only [Multiset.sum_replicate, smul_eq_mul]
    rw [Finset.sum_erase _ (by simp)]
    exact (Finset.sum_congr rfl fun d _ => mul_comm _ _).trans h

/-- **Eq. (29)**: `q(m, n)`, the number of partitions of `m` into at most `n` parts, counts the
degree counts `η_0, …, η_m` of `n` nodes with degree sum `m` (`∑_d η_d = n`, `∑_d d η_d = m`):
the partition has `η_d` parts equal to `d ≥ 1`, and `η_0 = n` minus its number of parts. -/
theorem appendixB_card_degreeCounts (m n : ℕ) :
    #{η ∈ Fintype.piFinset (fun _ : Fin (m + 1) => range (n + 1)) |
        ∑ d, η d = n ∧ ∑ d : Fin (m + 1), (d : ℕ) * η d = m} = restrictedPartitionCount m n := by
  rw [restrictedPartitionCount]
  refine Finset.card_bij' (fun η hη => appendixB_toPartition η (Finset.mem_filter.1 hη).2.2)
    (fun p _ d => if d = 0 then n - p.parts.card else p.parts.count (d : ℕ)) ?_ ?_ ?_ ?_
  · intro η hη
    have hsum := (Finset.mem_filter.1 hη).2.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    show (∑ d ∈ Finset.univ.erase 0, Multiset.replicate (η d) (d : ℕ)).card ≤ n
    rw [Multiset.card_sum]
    simp only [Multiset.card_replicate]
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  · intro p hp
    have hcard : p.parts.card ≤ n := by simpa using hp
    have hle : ∀ x ∈ p.parts, x ≤ m := fun x hx => p.parts_sum ▸ Multiset.le_sum_of_mem hx
    have h0 : p.parts.count 0 = 0 :=
      Multiset.count_eq_zero.2 fun h => (lt_irrefl 0) (p.parts_pos h)
    have hsub : ∀ x ∈ p.parts, x ∈ range (m + 1) := fun x hx =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (hle x hx))
    have hconv : ∀ g : ℕ → ℕ, ∑ d : Fin (m + 1),
        g d * (if d = 0 then n - p.parts.card else p.parts.count (d : ℕ)) =
        g 0 * (n - p.parts.card) + ∑ x ∈ range m, g (x + 1) * p.parts.count (x + 1) := by
      intro g
      rw [Fin.sum_univ_succ, ← Fin.sum_univ_eq_sum_range
        (fun x => g (x + 1) * p.parts.count (x + 1))]
      simp [Fin.succ_ne_zero]
    have hcount : ∑ x ∈ range m, p.parts.count (x + 1) = p.parts.card := by
      rw [← Multiset.sum_count_eq_card hsub, Finset.sum_range_succ', h0, add_zero]
    have hsumx : ∑ x ∈ range m, (x + 1) * p.parts.count (x + 1) = m := by
      have := Finset.sum_multiset_count_of_subset p.parts (range (m + 1))
        (fun x hx => hsub x (Multiset.mem_toFinset.1 hx))
      rw [p.parts_sum, Finset.sum_range_succ', h0, zero_smul, add_zero] at this
      refine Eq.trans ?_ this.symm
      exact Finset.sum_congr rfl fun x _ => by rw [smul_eq_mul, mul_comm]
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun d => ?_, ?_, ?_⟩
    · split_ifs
      · omega
      · have := Multiset.count_le_card (d : ℕ) p.parts
        omega
    · have := hconv (fun _ => 1)
      simp only [one_mul] at this
      rw [this, hcount]
      omega
    · have := hconv (fun x => x)
      simp only [zero_mul, zero_add] at this
      rw [this, hsumx]
  · intro η hη
    obtain ⟨-, hsum, -⟩ := Finset.mem_filter.1 hη
    funext d
    show (if d = 0 then n - (∑ d ∈ Finset.univ.erase 0, Multiset.replicate (η d) (d : ℕ)).card
      else (∑ d ∈ Finset.univ.erase 0, Multiset.replicate (η d) (d : ℕ)).count (d : ℕ)) = η d
    split_ifs with hd
    · subst hd
      rw [Multiset.card_sum]
      simp only [Multiset.card_replicate]
      have := Finset.add_sum_erase Finset.univ η (Finset.mem_univ 0)
      omega
    · rw [Multiset.count_sum']
      simp only [Multiset.count_replicate, Fin.val_inj]
      rw [Finset.sum_ite_eq']
      simp [hd]
  · intro p hp
    have hle : ∀ x ∈ p.parts, x ≤ m := fun x hx => p.parts_sum ▸ Multiset.le_sum_of_mem hx
    ext x
    show (∑ d ∈ Finset.univ.erase (0 : Fin (m + 1)), Multiset.replicate
      (if d = 0 then n - p.parts.card else p.parts.count (d : ℕ)) (d : ℕ)).count x = _
    rw [Multiset.count_sum']
    simp only [Multiset.count_replicate]
    by_cases hx : 1 ≤ x ∧ x ≤ m
    · rw [Finset.sum_eq_single (⟨x, by omega⟩ : Fin (m + 1))]
      · have hne : (⟨x, by omega⟩ : Fin (m + 1)) ≠ 0 := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · intro d hd hdx
        rw [ite_eq_right]
        intro h
        exact hdx (Fin.ext h)
      · intro h
        exact absurd (Finset.mem_erase.2 ⟨fun h0 => by
          have := congrArg Fin.val h0; simp at this; omega, Finset.mem_univ _⟩) h
    · rw [Finset.sum_eq_zero]
      · symm
        refine Multiset.count_eq_zero.2 fun hmem => hx ⟨p.parts_pos hmem, hle x hmem⟩
      · intro d hd
        rw [ite_eq_right]
        intro h
        have hd0 : (d : ℕ) ≠ 0 := fun h0 => Finset.ne_of_mem_erase hd (Fin.ext h0)
        exact absurd ⟨by omega, by have := d.2; omega⟩ hx

/-- A labelling of the nodes by `0, …, m` with sum `m` (all of `m` on one node), when the set of
nodes is empty only for `m = 0`. -/
private theorem appendixB_exists_label (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ)
    (hV : Fintype.card V = 0 → m = 0) : ∃ τ : V → Fin (m + 1), ∑ v, (τ v : ℕ) = m := by
  rcases isEmpty_or_nonempty V with hE | ⟨⟨v₀⟩⟩
  · refine ⟨fun v => (hE.false v).elim, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, hV Fintype.card_eq_zero]
  · refine ⟨fun v => if v = v₀ then Fin.last m else 0, ?_⟩
    rw [Finset.sum_eq_single v₀ (fun v _ hv => by simp [hv])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp

/-- **Eqs. (27)-(29)**, one group: the law `∏_d η_d! / n! ⋅ q(m, n)⁻¹` of the degree sequences
`κ` of `n` nodes with sum `m`, `η_d` the number of nodes of degree `d`: grouped by their degree
counts (`appendixB_sum_prod_factorial`), the sequences of each count vector carry
`n!/∏_d η_d! ⋅ ∏_d η_d!/n! = 1`, and the count vectors are `q(m, n)` in number
(`appendixB_card_degreeCounts`). -/
theorem appendixB_hasSum_distributed (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ)
    (hV : Fintype.card V = 0 → m = 0) :
    HasSum (fun κ : V → ℕ => if ∑ v, κ v = m then
      (∏ d ∈ range (m + 1), ((#{v | κ v = d})! : ℝ)) / ((Fintype.card V)! : ℝ) /
        (restrictedPartitionCount m (Fintype.card V) : ℝ) else 0) 1 := by
  have hι : Function.Injective (fun (τ : V → Fin (m + 1)) (v : V) => (τ v : ℕ)) :=
    fun τ τ' h => funext fun v => Fin.ext (congrFun h v)
  rw [← hι.hasSum_iff fun κ hκ => ite_eq_right fun hs => hκ ⟨fun v => ⟨κ v, by
    have := Finset.single_le_sum (fun v _ => Nat.zero_le (κ v)) (Finset.mem_univ v)
    omega⟩, rfl⟩]
  suffices h : ∑ τ : V → Fin (m + 1), (if ∑ v, (τ v : ℕ) = m then
      (∏ d ∈ range (m + 1), ((#{v | (τ v : ℕ) = d})! : ℝ)) / ((Fintype.card V)! : ℝ) /
        (restrictedPartitionCount m (Fintype.card V) : ℝ) else 0) = 1 by
    rw [← h]
    exact hasSum_fintype _
  have hterm : ∀ τ : V → Fin (m + 1),
      (if ∑ v, (τ v : ℕ) = m then
        (∏ d ∈ range (m + 1), ((#{v | (τ v : ℕ) = d})! : ℝ)) / ((Fintype.card V)! : ℝ) /
          (restrictedPartitionCount m (Fintype.card V) : ℝ) else 0) =
      if ∑ d : Fin (m + 1), (d : ℕ) * #{v | τ v = d} = m then
        ((∏ d, (#{v | τ v = d})! : ℕ) : ℝ) / ((Fintype.card V)! : ℝ) /
          (restrictedPartitionCount m (Fintype.card V) : ℝ) else 0 := by
    intro τ
    rw [appendixB_sum_comp_eq τ (fun d => (d : ℕ)), ← Fin.prod_univ_eq_prod_range
      (fun d => ((#{v | (τ v : ℕ) = d})! : ℝ)), Nat.cast_prod]
    congr 3
  have hgroup := appendixB_sum_prod_factorial (V := V)
    (fun η : Fin (m + 1) → ℕ => ∑ d : Fin (m + 1), (d : ℕ) * η d = m)
  simp only at hgroup
  have hq : restrictedPartitionCount m (Fintype.card V) ≠ 0 := by
    obtain ⟨τ₀, hτ₀⟩ := appendixB_exists_label V m hV
    have hpos : 0 < ∑ τ : V → Fin (m + 1) with
        ∑ d : Fin (m + 1), (d : ℕ) * #{v | τ v = d} = m, ∏ d, (#{v | τ v = d})! :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨τ₀, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by rw [← appendixB_sum_comp_eq τ₀ (fun d => (d : ℕ))]; exact hτ₀⟩,
        Finset.prod_pos fun _ _ => Nat.factorial_pos _⟩
    rw [hgroup, appendixB_card_degreeCounts] at hpos
    exact (Nat.pos_of_mul_pos_left hpos).ne'
  rw [Finset.sum_congr rfl fun τ _ => hterm τ, ← Finset.sum_filter, ← Finset.sum_div,
    ← Finset.sum_div, ← Nat.cast_sum, hgroup, appendixB_card_degreeCounts]
  push_cast
  have : ((Fintype.card V)! : ℝ) ≠ 0 := by positivity
  have : (restrictedPartitionCount m (Fintype.card V) : ℝ) ≠ 0 := by exact_mod_cast hq
  field_simp

/-! ## Eqs. (B3)-(B7): the directed degree priors -/

/-- The directed prior `P(k⁺, k⁻ | e, b)` of the in- and out-degree sequences, of each kind:
* `ndc`: `∏_r e⁺_r! / (n_r^{e⁺_r} ∏_{i ∈ r} k⁺_i!) ∏_r e⁻_r! / (n_r^{e⁻_r} ∏_{i ∈ r} k⁻_i!)`
  (Eq. (B6));
* `uniform`: `∏_r ((n_r  e⁺_r))⁻¹ ((n_r  e⁻_r))⁻¹` (Eq. (B3));
* `distributed`: the prior conditioned on the separate in- and out-degree counts `η⁺`, `η⁻`,
  with the uniform hyperprior: `∏_r ∏_d η⁺_d! η⁻_d! / n_r!² ⋅ q(e⁺_r, n_r)⁻¹ q(e⁻_r, n_r)⁻¹`
  (graph-tool's form of Eqs. (B4)-(B5); the paper conditions on the joint counts,
  printed as `dirDegreePriorJoint`, normalized in `dirDegreePriorJointCorrected`).
Each is zero unless the degrees match the edge counts. -/
noncomputable def dirDegreePrior (kind : DegreePriorKind) (e : Fin B → Fin B → ℕ)
    (b : Fin N → Fin B) (kin kout : Fin N → ℕ) : ℝ :=
  open scoped Classical in
  if DirDegreesFit kin kout b e then
    match kind with
    | .ndc =>
        (∏ r, ((edgeInTotal e r)! : ℝ) /
          ((blockSize b r : ℝ) ^ edgeInTotal e r * ∏ i with b i = r, ((kin i)! : ℝ))) *
        ∏ r, ((edgeTotal e r)! : ℝ) /
          ((blockSize b r : ℝ) ^ edgeTotal e r * ∏ i with b i = r, ((kout i)! : ℝ))
    | .uniform => ∏ r, ((Nat.multichoose (blockSize b r) (edgeInTotal e r) : ℕ) : ℝ)⁻¹ *
        ((Nat.multichoose (blockSize b r) (edgeTotal e r) : ℕ) : ℝ)⁻¹
    | .distributed => ∏ r,
        (∏ d ∈ range (edgeInTotal e r + 1), ((degreeCount kin b r d)! : ℝ)) *
          (∏ d ∈ range (edgeTotal e r + 1), ((degreeCount kout b r d)! : ℝ)) /
          ((blockSize b r)! : ℝ) ^ 2 /
          ((restrictedPartitionCount (edgeInTotal e r) (blockSize b r) : ℝ) *
            (restrictedPartitionCount (edgeTotal e r) (blockSize b r) : ℝ))
  else 0

/-- A sum over the nodes of group `r`, as a type. -/
theorem appendixB_sum_group {M : Type*} [AddCommMonoid M] (g : Fin N → M) (b : Fin N → Fin B)
    (r : Fin B) : ∑ v : {i // b i = r}, g v.1 = ∑ i with b i = r, g i :=
  (Finset.sum_subtype _ (fun i => by simp) g).symm

/-- A product over the nodes of group `r`, as a type. -/
theorem appendixB_prod_group {M : Type*} [CommMonoid M] (g : Fin N → M) (b : Fin N → Fin B)
    (r : Fin B) : ∏ v : {i // b i = r}, g v.1 = ∏ i with b i = r, g i :=
  (Finset.prod_subtype _ (fun i => by simp) g).symm

/-- The size of group `r`, as a type. -/
theorem appendixB_card_group (b : Fin N → Fin B) (r : Fin B) :
    Fintype.card {i // b i = r} = blockSize b r :=
  Fintype.card_subtype _

/-- The number `η_d^r` of nodes of degree `d` in group `r`, over the nodes of `r` as a type. -/
theorem appendixB_card_group_filter (k : Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) (d : ℕ) :
    #{v : {i // b i = r} | k v.1 = d} = degreeCount k b r d :=
  appendixB_card_subtype_filter (fun i => b i = r) (fun i => k i = d)

/-- The directed degrees match the edge counts, group by group. -/
theorem appendixB_dirFit_iff (kin kout : Fin N → ℕ) (b : Fin N → Fin B) (e : Fin B → Fin B → ℕ) :
    DirDegreesFit kin kout b e ↔ (∀ r, ∑ v : {i // b i = r}, kin v.1 = edgeInTotal e r) ∧
      ∀ r, ∑ v : {i // b i = r}, kout v.1 = edgeTotal e r := by
  simp only [DirDegreesFit, degreeTotal, appendixB_sum_group, forall_and]

/-- A prior of the in- and out-degree sequences that is the product of a prior of each, each a
product over the groups of laws `F_r` of the degree sequences of the group with given sums, is a
probability distribution. -/
theorem appendixB_hasSum_dir (b : Fin N → Fin B) (F : ∀ r, ℕ → ({i // b i = r} → ℕ) → ℝ)
    (h0 : ∀ r m κ, 0 ≤ F r m κ)
    (hF : ∀ r m, (Fintype.card {i // b i = r} = 0 → m = 0) → HasSum (F r m) 1)
    (tin tout : Fin B → ℕ) (h : ∀ r, blockSize b r = 0 → tin r = 0 ∧ tout r = 0) :
    HasSum (fun k : (Fin N → ℕ) × (Fin N → ℕ) =>
      (∏ r, F r (tin r) (fun v => k.1 v.1)) * ∏ r, F r (tout r) (fun v => k.2 v.1)) 1 := by
  have hg : ∀ t : Fin B → ℕ, (∀ r, blockSize b r = 0 → t r = 0) →
      HasSum (fun k : Fin N → ℕ => ∏ r, F r (t r) (fun v => k v.1)) 1 := by
    intro t ht
    have := appendixB_hasSum_groups b (fun r => F r (t r)) (fun _ => 1) (fun r κ => h0 r (t r) κ)
      (fun r => hF r (t r) fun h1 => ht r (by rw [← appendixB_card_group]; exact h1))
    rwa [Finset.prod_const_one] at this
  have hin := hg tin fun r h1 => (h r h1).1
  have hout := hg tout fun r h1 => (h r h1).2
  have hmul := hin.mul hout (hin.summable.mul_of_nonneg hout.summable
    (fun k => Finset.prod_nonneg fun r _ => h0 _ _ _)
    (fun k => Finset.prod_nonneg fun r _ => h0 _ _ _))
  rwa [one_mul] at hmul

/-- **Eq. (B3)** (`peixoto2017:eqB3`). The uniform prior of the in- and out-degree sequences is a
probability distribution, when every empty group has no half-edges: in each group, the degree
sequences with sum `m` are `((n_r  m))` in number (stars and bars). -/
theorem equationB3_hasSum (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (h : ∀ r, blockSize b r = 0 → edgeInTotal e r = 0 ∧ edgeTotal e r = 0) :
    HasSum (fun k : (Fin N → ℕ) × (Fin N → ℕ) => dirDegreePrior .uniform e b k.1 k.2) 1 := by
  -- the product over the groups of the uniform laws of Eq. (26), for the in- and the out-degrees
  convert appendixB_hasSum_dir b (fun r m κ => if ∑ v, κ v = m then
      ((Nat.multichoose (Fintype.card {i // b i = r}) m : ℕ) : ℝ)⁻¹ else 0)
    (fun r m κ => by split_ifs <;> positivity)
    (fun r m hm => appendixB_hasSum_uniform _ m hm) (edgeInTotal e) (edgeTotal e) h using 1
  funext k
  rw [Fintype.prod_ite_zero, Fintype.prod_ite_zero, ite_zero_mul_ite_zero, dirDegreePrior]
  by_cases hfit : DirDegreesFit k.1 k.2 b e
  · rw [ite_eq_left hfit, ite_eq_left ((appendixB_dirFit_iff _ _ _ _).1 hfit)]
    simp only [appendixB_card_group]
    exact Finset.prod_mul_distrib
  · rw [ite_eq_right hfit, ite_eq_right (mt (appendixB_dirFit_iff _ _ _ _).2 hfit)]

/-- **Eq. (B6)** (`peixoto2017:eqB6`). The non-degree-corrected degree probability of the
directed model is a probability distribution of the in- and out-degree sequences, when every
empty group has no half-edges: in each group, `∑_κ m!/∏_{i ∈ r} κ_i! = n_r^m` by the multinomial
theorem. -/
theorem equationB6_hasSum (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (h : ∀ r, blockSize b r = 0 → edgeInTotal e r = 0 ∧ edgeTotal e r = 0) :
    HasSum (fun k : (Fin N → ℕ) × (Fin N → ℕ) => dirDegreePrior .ndc e b k.1 k.2) 1 := by
  -- the product over the groups of the multinomial laws of Eq. (24), for the in- and the
  -- out-degrees
  convert appendixB_hasSum_dir b (fun r m κ => if ∑ v, κ v = m then
      (m ! : ℝ) / ((Fintype.card {i // b i = r} : ℝ) ^ m * ∏ v, ((κ v)! : ℝ)) else 0)
    (fun r m κ => by split_ifs <;> positivity)
    (fun r m hm => appendixB_hasSum_ndc _ m hm) (edgeInTotal e) (edgeTotal e) h using 1
  funext k
  rw [Fintype.prod_ite_zero, Fintype.prod_ite_zero, ite_zero_mul_ite_zero, dirDegreePrior]
  by_cases hfit : DirDegreesFit k.1 k.2 b e
  · rw [ite_eq_left hfit, ite_eq_left ((appendixB_dirFit_iff _ _ _ _).1 hfit)]
    simp only [appendixB_card_group, appendixB_prod_group (fun i => ((k.1 i)! : ℝ)),
      appendixB_prod_group (fun i => ((k.2 i)! : ℝ))]
  · rw [ite_eq_right hfit, ite_eq_right (mt (appendixB_dirFit_iff _ _ _ _).2 hfit)]

/-- **Eq. (B7)** (`peixoto2017:eqB7`). The directed non-degree-corrected likelihood: the directed
likelihood of Eq. (B1) times the degree probability of Eq. (B6) is
`∏_{rs} e_rs! / ∏_r n_r^{e⁺_r} n_r^{e⁻_r} ⋅ 1/∏_{ij} A_ij!`, with `e = ê(A, b)`. -/
theorem equationB7 (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    let e := blockEdges A b
    dirLikelihood (inDegree A) (degree A) e b A * dirDegreePrior .ndc e b (inDegree A) (degree A) =
      (∏ r, ∏ s, ((e r s)! : ℝ)) /
        ((∏ r, (blockSize b r : ℝ) ^ edgeInTotal e r * (blockSize b r : ℝ) ^ edgeTotal e r) *
          ∏ i, ∏ j, ((A i j)! : ℝ)) := by
  -- Eq. (B1) at `k⁺ = k̂⁺(A)`, `k⁻ = k̂⁻(A)`, `e = ê(A, b)`, times Eq. (B6): the factorials of the
  -- degrees and of `e⁺_r`, `e⁻_r` cancel
  intro e
  have hfit : DirDegreesFit (inDegree A) (degree A) b e := fun r =>
    ⟨appendixB_degreeTotal_inDegree A b r, appendixB_degreeTotal_degree A b r⟩
  have hpow : ∀ (k : Fin N → ℕ) r, (blockSize b r : ℝ) ^ degreeTotal k b r ≠ 0 := by
    intro k r
    rcases Nat.eq_zero_or_pos (blockSize b r) with h | h
    · rw [appendixB_degreeTotal_of_blockSize k h, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (by exact_mod_cast h.ne')
  have hin : ∀ r, (blockSize b r : ℝ) ^ edgeInTotal e r ≠ 0 := fun r =>
    (hfit r).1 ▸ hpow (inDegree A) r
  have hout : ∀ r, (blockSize b r : ℝ) ^ edgeTotal e r ≠ 0 := fun r =>
    (hfit r).2 ▸ hpow (degree A) r
  rw [equationB1, ite_eq_left ⟨rfl, rfl, rfl⟩, dirDegreePrior, ite_eq_left hfit]
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [Finset.prod_fiberwise Finset.univ b (fun i => ((inDegree A i)! : ℝ)),
    Finset.prod_fiberwise Finset.univ b (fun i => ((degree A i)! : ℝ))]
  have h1 : ∏ r, (blockSize b r : ℝ) ^ edgeInTotal e r ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => hin r
  have h2 : ∏ r, (blockSize b r : ℝ) ^ edgeTotal e r ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => hout r
  have h3 : ∏ i, ((inDegree A i)! : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by positivity
  have h4 : ∏ i, ((degree A i)! : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by positivity
  have h5 : ∏ r, ((edgeInTotal e r)! : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ => by positivity
  have h6 : ∏ r, ((edgeTotal e r)! : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ => by positivity
  have h7 : ∏ i, ∏ j, ((A i j)! : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    Finset.prod_ne_zero_iff.2 fun j _ => by positivity
  field_simp

/-- **Eqs. (B4)-(B5)** (`peixoto2017:eqB5`). graph-tool's form of the conditioned prior: the
prior of the in- and out-degree sequences conditioned on the separate in- and out-degree counts,
with the uniform hyperprior `∏_r q(e⁺_r, n_r)⁻¹ q(e⁻_r, n_r)⁻¹`, is a probability distribution,
when every empty group has no half-edges: in each group, the degree sequences grouped by their
degree counts each carry `1`, and the degree counts are `q(m, n_r)` in number
(`appendixB_hasSum_distributed`). The paper conditions on the joint (in, out)-degree counts
instead (`equationB5_printed_sum`, `equationB5_jointCorrected_hasSum`). -/
theorem equationB5_hasSum (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (h : ∀ r, blockSize b r = 0 → edgeInTotal e r = 0 ∧ edgeTotal e r = 0) :
    HasSum (fun k : (Fin N → ℕ) × (Fin N → ℕ) => dirDegreePrior .distributed e b k.1 k.2) 1 := by
  -- the product over the groups of the laws of Eqs. (27)-(29), for the in- and the out-degrees
  convert appendixB_hasSum_dir b (fun r m κ => if ∑ v, κ v = m then
      (∏ d ∈ range (m + 1), ((#{v | κ v = d})! : ℝ)) / ((Fintype.card {i // b i = r})! : ℝ) /
        (restrictedPartitionCount m (Fintype.card {i // b i = r}) : ℝ) else 0)
    (fun r m κ => by split_ifs <;> positivity)
    (fun r m hm => appendixB_hasSum_distributed _ m hm) (edgeInTotal e) (edgeTotal e) h using 1
  funext k
  rw [Fintype.prod_ite_zero, Fintype.prod_ite_zero, ite_zero_mul_ite_zero, dirDegreePrior]
  by_cases hfit : DirDegreesFit k.1 k.2 b e
  · rw [ite_eq_left hfit, ite_eq_left ((appendixB_dirFit_iff _ _ _ _).1 hfit)]
    simp only [appendixB_card_group, appendixB_card_group_filter]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    ring
  · rw [ite_eq_right hfit, ite_eq_right (mt (appendixB_dirFit_iff _ _ _ _).2 hfit)]

/-- The number `η^r_{d⁺, d⁻}` of nodes of group `r` with in-degree `d⁺` and out-degree `d⁻`. -/
def jointDegreeCount (kin kout : Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) (din dout : ℕ) :
    ℕ :=
  #{i | b i = r ∧ kin i = din ∧ kout i = dout}

/-- The directed degree prior as the paper prints it in Eqs. (B4)-(B5): the uniform law
`∏_r ∏_{d⁺, d⁻} η^r_{d⁺, d⁻}! / n_r!` given the joint (in, out)-degree counts (Eq. (B4)), times
the hyperprior `∏_r q(e⁺_r, n_r)⁻¹ q(e⁻_r, n_r)⁻¹` (Eq. (B5)); zero unless the degrees match the
edge counts. -/
noncomputable def dirDegreePriorJoint (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (kin kout : Fin N → ℕ) : ℝ :=
  open scoped Classical in
  if DirDegreesFit kin kout b e then
    ∏ r, (∏ d ∈ range (edgeInTotal e r + 1) ×ˢ range (edgeTotal e r + 1),
        ((jointDegreeCount kin kout b r d.1 d.2)! : ℝ)) /
      ((blockSize b r)! : ℝ) /
      ((restrictedPartitionCount (edgeInTotal e r) (blockSize b r) : ℝ) *
        (restrictedPartitionCount (edgeTotal e r) (blockSize b r) : ℝ))
  else 0

/-- **Eqs. (B4)-(B5)** (`peixoto2017:eqB5`). The paper states that the directed degree prior
conditioned on the joint (in, out)-degree counts, with the hyperprior
`∏_r q(e⁺_r, n_r)⁻¹ q(e⁻_r, n_r)⁻¹`, is a prior of the degree sequences, which is false: for two
nodes in one group with `e⁺ = e⁻ = 1`, every pair of degree sequences with one in- and one
out-half-edge has probability `1/2`, and the total is `2`. The number of joint count tables is not
`q(e⁺_r, n_r) q(e⁻_r, n_r)`: here there are two tables (one node of in- and out-degree `1`, or one
node of in-degree `1` and the other of out-degree `1`), while `q(1, 2)² = 1`. Dividing by the
number of tables instead gives a probability distribution
(`equationB5_jointCorrected_hasSum`). -/
theorem equationB5_printed_sum :
    HasSum (fun k : (Fin 2 → ℕ) × (Fin 2 → ℕ) =>
      dirDegreePriorJoint (N := 2) (B := 1) ![![1]] (fun _ => 0) k.1 k.2) 2 := by
  -- the four pairs of degree sequences with one in- and one out-half-edge, each of probability
  -- `1/2`
  have hfit : ∀ kin kout : Fin 2 → ℕ,
      DirDegreesFit kin kout (fun _ : Fin 2 => (0 : Fin 1)) ![![1]] ↔
        kin 0 + kin 1 = 1 ∧ kout 0 + kout 1 = 1 := by
    intro kin kout
    simp [DirDegreesFit, degreeTotal, edgeInTotal, edgeTotal, Fin.forall_fin_one, Fin.sum_univ_two]
  have hq : restrictedPartitionCount 1 2 = 1 := by
    rw [restrictedPartitionCount]
    decide
  have hval : ∀ kin kout : Fin 2 → ℕ, kin 0 + kin 1 = 1 → kout 0 + kout 1 = 1 →
      (∏ d ∈ range 2 ×ˢ range 2,
        (jointDegreeCount kin kout (fun _ : Fin 2 => (0 : Fin 1)) 0 d.1 d.2)!) = 1 →
      dirDegreePriorJoint (N := 2) (B := 1) ![![1]] (fun _ => 0) kin kout = 1 / 2 := by
    intro kin kout h1 h2 h3
    have he1 : edgeInTotal (B := 1) ![![1]] 0 = 1 := by decide
    have he2 : edgeTotal (B := 1) ![![1]] 0 = 1 := by decide
    have hb : blockSize (fun _ : Fin 2 => (0 : Fin 1)) 0 = 2 := by decide
    rw [dirDegreePriorJoint, ite_eq_left ((hfit kin kout).2 ⟨h1, h2⟩), Fin.prod_univ_one, he1, he2,
      hb, hq, ← Nat.cast_prod, h3]
    norm_num
  set S : Finset ((Fin 2 → ℕ) × (Fin 2 → ℕ)) :=
    {(![1, 0], ![1, 0]), (![1, 0], ![0, 1]), (![0, 1], ![1, 0]), (![0, 1], ![0, 1])} with hS
  have hzero : ∀ k ∉ S, dirDegreePriorJoint (N := 2) (B := 1) ![![1]] (fun _ => 0) k.1 k.2 = 0 := by
    intro k hk
    rw [dirDegreePriorJoint, ite_eq_right]
    intro hk'
    obtain ⟨h1, h2⟩ := (hfit k.1 k.2).1 hk'
    apply hk
    have hv : ∀ x : Fin 2 → ℕ, x 0 + x 1 = 1 → x = ![1, 0] ∨ x = ![0, 1] := by
      intro x hx
      rcases Nat.eq_zero_or_pos (x 0) with h0 | h0
      · right
        funext i
        fin_cases i <;> simp <;> omega
      · left
        funext i
        fin_cases i <;> simp <;> omega
    obtain ⟨kin, kout⟩ := k
    rcases hv kin h1 with rfl | rfl <;> rcases hv kout h2 with rfl | rfl <;> simp [hS]
  have hsum : HasSum _ _ := hasSum_sum_of_ne_finset_zero hzero
  convert hsum using 1
  rw [hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only
  rw [hval _ _ (by decide) (by decide) (by decide), hval _ _ (by decide) (by decide) (by decide),
    hval _ _ (by decide) (by decide) (by decide), hval _ _ (by decide) (by decide) (by decide)]
  norm_num

/-- The number of joint count tables of `n` nodes with in-degree sum `m⁺` and out-degree sum `m⁻`:
the tables `η_{d⁺, d⁻} ≥ 0`, `d⁺ ≤ m⁺`, `d⁻ ≤ m⁻`, with `∑ η = n`, `∑ d⁺ η_{d⁺, d⁻} = m⁺` and
`∑ d⁻ η_{d⁺, d⁻} = m⁻`. It plays for the joint counts the part that `q(m, n)` plays for the
counts of one degree (Eq. (29)). -/
def jointTableCount (n mIn mOut : ℕ) : ℕ :=
  #{η ∈ Fintype.piFinset (fun _ : Fin (mIn + 1) × Fin (mOut + 1) => range (n + 1)) |
    ∑ d, η d = n ∧ ∑ d, (d.1 : ℕ) * η d = mIn ∧ ∑ d, (d.2 : ℕ) * η d = mOut}

/-- The directed degree prior conditioned on the joint (in, out)-degree counts, as the paper's
Eq. (B4) has it, with the uniform hyperprior over the joint count tables in place of the
hyperprior of Eq. (B5): `∏_r (∏_{d⁺, d⁻} η^r_{d⁺, d⁻}! / n_r!) ⋅ T(n_r, e⁺_r, e⁻_r)⁻¹`, with `T`
the number of joint count tables (`jointTableCount`); zero unless the degrees match the edge
counts. -/
noncomputable def dirDegreePriorJointCorrected (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (kin kout : Fin N → ℕ) : ℝ :=
  open scoped Classical in
  if DirDegreesFit kin kout b e then
    ∏ r, (∏ d ∈ range (edgeInTotal e r + 1) ×ˢ range (edgeTotal e r + 1),
        ((jointDegreeCount kin kout b r d.1 d.2)! : ℝ)) /
      ((blockSize b r)! : ℝ) /
      (jointTableCount (blockSize b r) (edgeInTotal e r) (edgeTotal e r) : ℝ)
  else 0

/-- A labelling of the nodes by pairs `(d₁, d₂)`, `d₁ ≤ m₁`, `d₂ ≤ m₂`, with sums `m₁` and `m₂`
(all on one node), when the set of nodes is empty only for `m₁ = m₂ = 0`. -/
private theorem appendixB_exists_label₂ (V : Type*) [Fintype V] [DecidableEq V] (m₁ m₂ : ℕ)
    (hV : Fintype.card V = 0 → m₁ = 0 ∧ m₂ = 0) :
    ∃ τ : V → Fin (m₁ + 1) × Fin (m₂ + 1),
      ∑ v, ((τ v).1 : ℕ) = m₁ ∧ ∑ v, ((τ v).2 : ℕ) = m₂ := by
  rcases isEmpty_or_nonempty V with hE | ⟨⟨v₀⟩⟩
  · obtain ⟨h1, h2⟩ := hV Fintype.card_eq_zero
    refine ⟨fun v => (hE.false v).elim, ?_, ?_⟩ <;>
      rw [Finset.univ_eq_empty, Finset.sum_empty] <;> simp [h1, h2]
  · refine ⟨fun v => if v = v₀ then (Fin.last m₁, Fin.last m₂) else (0, 0), ?_, ?_⟩ <;>
    rw [Finset.sum_eq_single v₀ (fun v _ hv => by simp [hv])
      (fun h => absurd (Finset.mem_univ _) h)] <;> simp

/-- A product over `{0, …, m₁} × {0, …, m₂}` as a product over `Fin (m₁ + 1) × Fin (m₂ + 1)`. -/
private theorem appendixB_prod_range_product (m₁ m₂ : ℕ) (g : ℕ × ℕ → ℝ) :
    ∏ d ∈ range (m₁ + 1) ×ˢ range (m₂ + 1), g d =
      ∏ d : Fin (m₁ + 1) × Fin (m₂ + 1), g ((d.1 : ℕ), (d.2 : ℕ)) := by
  rw [Finset.prod_product, Fintype.prod_prod_type,
    ← Fin.prod_univ_eq_prod_range (fun x => ∏ y ∈ range (m₂ + 1), g (x, y))]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Fin.prod_univ_eq_prod_range (fun y => g ((a : ℕ), y))]

/-- **Eqs. (B4)-(B5)** corrected, one group: the law `∏_{d⁺, d⁻} η_{d⁺, d⁻}! / n! ⋅ T⁻¹` of the
(in, out)-degree sequences `κ` of `n` nodes with sums `m⁺`, `m⁻`, `η` their joint degree counts
and `T` the number of joint count tables: grouped by their joint counts
(`appendixB_sum_prod_factorial`), the sequences of each table carry
`n!/∏ η! ⋅ ∏ η!/n! = 1`, and the tables are `T` in number. -/
theorem appendixB_hasSum_joint (V : Type*) [Fintype V] [DecidableEq V] (m₁ m₂ : ℕ)
    (hV : Fintype.card V = 0 → m₁ = 0 ∧ m₂ = 0) :
    HasSum (fun κ : V → ℕ × ℕ => if ∑ v, (κ v).1 = m₁ ∧ ∑ v, (κ v).2 = m₂ then
      (∏ d ∈ range (m₁ + 1) ×ˢ range (m₂ + 1), ((#{v | κ v = d})! : ℝ)) /
        ((Fintype.card V)! : ℝ) / (jointTableCount (Fintype.card V) m₁ m₂ : ℝ) else 0) 1 := by
  have hι : Function.Injective (fun (τ : V → Fin (m₁ + 1) × Fin (m₂ + 1)) (v : V) =>
      (((τ v).1 : ℕ), ((τ v).2 : ℕ))) := fun τ τ' h => funext fun v =>
    Prod.ext (Fin.ext (congrArg Prod.fst (congrFun h v)))
      (Fin.ext (congrArg Prod.snd (congrFun h v)))
  rw [← hι.hasSum_iff fun κ hκ => ite_eq_right fun hs => hκ ⟨fun v => (⟨(κ v).1, by
    have := Finset.single_le_sum (fun v _ => Nat.zero_le (κ v).1) (Finset.mem_univ v)
    omega⟩, ⟨(κ v).2, by
    have := Finset.single_le_sum (fun v _ => Nat.zero_le (κ v).2) (Finset.mem_univ v)
    omega⟩), rfl⟩]
  suffices h : ∑ τ : V → Fin (m₁ + 1) × Fin (m₂ + 1),
      (if ∑ v, ((τ v).1 : ℕ) = m₁ ∧ ∑ v, ((τ v).2 : ℕ) = m₂ then
        (∏ d ∈ range (m₁ + 1) ×ˢ range (m₂ + 1),
          ((#{v | (((τ v).1 : ℕ), ((τ v).2 : ℕ)) = d})! : ℝ)) /
          ((Fintype.card V)! : ℝ) / (jointTableCount (Fintype.card V) m₁ m₂ : ℝ) else 0) = 1 by
    rw [← h]
    exact hasSum_fintype _
  have hterm : ∀ τ : V → Fin (m₁ + 1) × Fin (m₂ + 1),
      (if ∑ v, ((τ v).1 : ℕ) = m₁ ∧ ∑ v, ((τ v).2 : ℕ) = m₂ then
        (∏ d ∈ range (m₁ + 1) ×ˢ range (m₂ + 1),
          ((#{v | (((τ v).1 : ℕ), ((τ v).2 : ℕ)) = d})! : ℝ)) /
          ((Fintype.card V)! : ℝ) / (jointTableCount (Fintype.card V) m₁ m₂ : ℝ) else 0) =
      if ∑ d : Fin (m₁ + 1) × Fin (m₂ + 1), (d.1 : ℕ) * #{v | τ v = d} = m₁ ∧
          ∑ d : Fin (m₁ + 1) × Fin (m₂ + 1), (d.2 : ℕ) * #{v | τ v = d} = m₂ then
        ((∏ d, (#{v | τ v = d})! : ℕ) : ℝ) / ((Fintype.card V)! : ℝ) /
          (jointTableCount (Fintype.card V) m₁ m₂ : ℝ) else 0 := by
    intro τ
    rw [appendixB_sum_comp_eq τ (fun d => (d.1 : ℕ)), appendixB_sum_comp_eq τ (fun d => (d.2 : ℕ)),
      appendixB_prod_range_product, Nat.cast_prod]
    congr 3
  have hgroup := appendixB_sum_prod_factorial (V := V)
    (fun η : Fin (m₁ + 1) × Fin (m₂ + 1) → ℕ =>
      ∑ d : Fin (m₁ + 1) × Fin (m₂ + 1), (d.1 : ℕ) * η d = m₁ ∧
        ∑ d : Fin (m₁ + 1) × Fin (m₂ + 1), (d.2 : ℕ) * η d = m₂)
  simp only at hgroup
  have hT : #{η ∈ Fintype.piFinset (fun _ : Fin (m₁ + 1) × Fin (m₂ + 1) =>
      range (Fintype.card V + 1)) | ∑ d, η d = Fintype.card V ∧
        ∑ d : Fin (m₁ + 1) × Fin (m₂ + 1), (d.1 : ℕ) * η d = m₁ ∧
          ∑ d : Fin (m₁ + 1) × Fin (m₂ + 1), (d.2 : ℕ) * η d = m₂} =
      jointTableCount (Fintype.card V) m₁ m₂ := rfl
  have hq : jointTableCount (Fintype.card V) m₁ m₂ ≠ 0 := by
    obtain ⟨τ₀, h₁, h₂⟩ := appendixB_exists_label₂ V m₁ m₂ hV
    have hpos : 0 < ∑ τ : V → Fin (m₁ + 1) × Fin (m₂ + 1) with
        (∑ d : Fin (m₁ + 1) × Fin (m₂ + 1), (d.1 : ℕ) * #{v | τ v = d} = m₁ ∧
          ∑ d : Fin (m₁ + 1) × Fin (m₂ + 1), (d.2 : ℕ) * #{v | τ v = d} = m₂),
        ∏ d, (#{v | τ v = d})! :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨τ₀, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by rw [← appendixB_sum_comp_eq τ₀ (fun d => (d.1 : ℕ)),
          ← appendixB_sum_comp_eq τ₀ (fun d => (d.2 : ℕ))]; exact ⟨h₁, h₂⟩⟩,
        Finset.prod_pos fun _ _ => Nat.factorial_pos _⟩
    rw [hgroup, hT] at hpos
    exact (Nat.pos_of_mul_pos_left hpos).ne'
  rw [Finset.sum_congr rfl fun τ _ => hterm τ, ← Finset.sum_filter, ← Finset.sum_div,
    ← Finset.sum_div, ← Nat.cast_sum, hgroup, hT]
  push_cast
  have : ((Fintype.card V)! : ℝ) ≠ 0 := by positivity
  have : (jointTableCount (Fintype.card V) m₁ m₂ : ℝ) ≠ 0 := by exact_mod_cast hq
  field_simp

/-- The joint degree counts of group `r`, over the nodes of `r` as a type. -/
theorem appendixB_card_group_filter₂ (k : Fin N → ℕ × ℕ) (b : Fin N → Fin B) (r : Fin B)
    (d : ℕ × ℕ) : #{v : {i // b i = r} | k v.1 = d} =
      jointDegreeCount (fun i => (k i).1) (fun i => (k i).2) b r d.1 d.2 := by
  rw [appendixB_card_subtype_filter (fun i => b i = r) (fun i => k i = d), jointDegreeCount]
  congr 1

/-- **Eqs. (B4)-(B5)** (`peixoto2017:eqB5`). The paper's Eq. (B4), the uniform law of the in- and
out-degree sequences given the joint (in, out)-degree counts, with the uniform hyperprior over the
joint count tables of each group, is a probability distribution of the degree sequences, when
every empty group has no half-edges. This is the correction of Eq. (B5) that keeps Eq. (B4): the
hyperprior `∏_r q(e⁺_r, n_r)⁻¹ q(e⁻_r, n_r)⁻¹` of Eq. (B5) is replaced by the inverse number of
joint count tables (`equationB5_printed_sum`). In each group, the (in, out)-degree sequences
grouped by their joint counts each carry `1`, and the joint counts are the joint count tables
(`appendixB_hasSum_joint`). -/
theorem equationB5_jointCorrected_hasSum (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (h : ∀ r, blockSize b r = 0 → edgeInTotal e r = 0 ∧ edgeTotal e r = 0) :
    HasSum (fun k : (Fin N → ℕ) × (Fin N → ℕ) => dirDegreePriorJointCorrected e b k.1 k.2) 1 := by
  -- the product over the groups of the laws of the joint degree sequences of each group
  rw [← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => ℕ) (fun _ => ℕ)).hasSum_iff]
  have := appendixB_hasSum_groups b (L := ℕ × ℕ) (fun r κ =>
      if ∑ v, (κ v).1 = edgeInTotal e r ∧ ∑ v, (κ v).2 = edgeTotal e r then
        (∏ d ∈ range (edgeInTotal e r + 1) ×ˢ range (edgeTotal e r + 1), ((#{v | κ v = d})! : ℝ)) /
          ((Fintype.card {i // b i = r})! : ℝ) /
          (jointTableCount (Fintype.card {i // b i = r}) (edgeInTotal e r) (edgeTotal e r) : ℝ)
      else 0) (fun _ => 1) (fun r κ => by split_ifs <;> positivity)
    (fun r => appendixB_hasSum_joint _ _ _ fun h0 =>
      h r (by rw [← appendixB_card_group]; exact h0))
  rw [Finset.prod_const_one] at this
  convert this using 1
  funext k
  rw [Function.comp_apply, Fintype.prod_ite_zero, dirDegreePriorJointCorrected]
  have hiff : DirDegreesFit (fun i => (k i).1) (fun i => (k i).2) b e ↔
      ∀ r, ∑ v : {i // b i = r}, (k v.1).1 = edgeInTotal e r ∧
        ∑ v : {i // b i = r}, (k v.1).2 = edgeTotal e r := by
    simp only [DirDegreesFit, degreeTotal, appendixB_sum_group (fun i => (k i).1),
      appendixB_sum_group (fun i => (k i).2)]
  split_ifs with h1 h2 h2
  · simp only [appendixB_card_group, appendixB_card_group_filter₂]
    rfl
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

end Peixoto2017
