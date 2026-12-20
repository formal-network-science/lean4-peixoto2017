module

public import Peixoto2017.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.IntermediateValue
import NetworkScience.Partition.Basic
import Peixoto2017.Model

/-! # Peixoto 2017, Sec. V: the planted partition model (exact parts)

The quantities of the degree-corrected planted partition model of Sec. V as specializations of the
model of Sec. III: `B` groups of equal size `N/B`, each with `E/B` edges and no edges between groups
(`e_rs = 2E δ_rs / B`), with the noninformative priors (Eqs. (63)-(66)); the merging of the planted
groups into `q` equal groups (the "re-scaled" partition `b(q)`), and why a merged partition of
larger joint rules out the planted one; the maximizer of the right-hand side of Eq. (68)
(Eqs. (69)-(70)); and the hierarchical edge prior of a uniform hierarchy (Eq. (71)). The
approximations of Sec. V (Eqs. (68), (72)-(73)) are not stated here. -/

@[expose] public section

namespace Peixoto2017

open Finset
open scoped Nat

variable {N B : ℕ}

/-- The edge counts of the planted partition model (Peixoto 2017, Sec. V): `e_rs = 2E δ_rs / B`,
all the edges inside the `B` groups, `E/B` in each. -/
def plantedEdges (B E : ℕ) (r s : Fin B) : ℕ :=
  if r = s then 2 * E / B else 0

/-- `e_r = 2E/B` for the planted edge counts. -/
private theorem edgeTotal_plantedEdges (B E : ℕ) (r : Fin B) :
    edgeTotal (plantedEdges B E) r = 2 * E / B := by
  simp [edgeTotal, plantedEdges]

/-- The planted edge counts form a multigraph on the groups when `B` divides `E`. -/
private theorem isAdj_plantedEdges {B E : ℕ} (hBE : B ∣ E) : IsAdj (plantedEdges B E) := by
  refine ⟨fun r s => by simp only [plantedEdges, eq_comm], fun r => ?_⟩
  obtain ⟨d, rfl⟩ := hBE
  have hB : 0 < B := Nat.pos_of_ne_zero fun h => (h ▸ r).elim0
  rw [plantedEdges, ite_eq_left rfl, mul_left_comm, Nat.mul_div_cancel_left _ hB]
  exact even_two_mul d

/-- **Eq. (63)** (`peixoto2017:eq:pp_l`). The likelihood of a network `A` of the planted partition
model, whose edge counts between the groups of `b` are `e_rs = 2E δ_rs / B`:
`(2E/B)!!^B / (2E/B)!^B ⋅ ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
theorem equation63 (A : Fin N → Fin N → ℕ) (hA : IsAdj A) (b : Fin N → Fin B) (E : ℕ)
    (he : blockEdges A b = plantedEdges B E) :
    likelihood (degree A) (plantedEdges B E) b A =
      ((2 * E / B)‼ : ℝ) ^ B / ((2 * E / B)! : ℝ) ^ B *
        ((∏ i, ((degree A i)! : ℝ)) /
          ((∏ i, ∏ j ∈ Ioi i, ((A i j)! : ℝ)) * ∏ i, ((A i i)‼ : ℝ))) := by
  rw [equation3, ite_eq_left ⟨hA, rfl, he⟩]
  have hom : omega (plantedEdges B E) = ((2 * E / B)! : ℝ) ^ B / ((2 * E / B)‼ : ℝ) ^ B := by
    have h1 : ∀ r, ∏ s ∈ Ioi r, ((plantedEdges B E r s)! : ℝ) = 1 := fun r =>
      prod_eq_one fun s hs => by
        rw [plantedEdges, ite_eq_right (ne_of_lt (mem_Ioi.1 hs))]
        simp
    rw [omega]
    simp only [edgeTotal_plantedEdges, h1, prod_const_one, one_mul]
    simp only [plantedEdges, ite_true, prod_const, card_univ, Fintype.card_fin]
  have hd : (0 : ℝ) < ((2 * E / B)‼ : ℝ) ^ B :=
    pow_pos (by exact_mod_cast Nat.doubleFactorial_pos _) _
  have hf : (0 : ℝ) < ((2 * E / B)! : ℝ) ^ B := by positivity
  rw [hom, xi]
  field_simp

/-- **Eq. (64)** (`peixoto2017:eq:pp_b`). The prior of a partition into `B` groups of equal size
`N/B`: `(N/B)!^B / N! ⋅ C(N - 1, B - 1)⁻¹ ⋅ 1/N`. -/
theorem equation64 (b : Fin N → Fin B) (hb : ∀ r, blockSize b r = N / B) :
    partitionPrior b =
      ((N / B)! : ℝ) ^ B / (N ! : ℝ) * ((N - 1).choose (B - 1) : ℝ)⁻¹ * (N : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · unfold partitionPrior
    split_ifs <;> simp
  have hsum : ∑ r, blockSize b r = N :=
    (NetworkScience.sum_blockSize b).trans (Fintype.card_fin N)
  have hB : B * (N / B) = N := by
    have : ∑ r, blockSize b r = B * (N / B) := by simp [hb]
    exact this.symm.trans hsum
  have hpos : 0 < N / B := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hB
    omega
  have hsurj : Function.Surjective b := by
    intro r
    obtain ⟨i, hi⟩ := card_pos.1 (hb r ▸ hpos : 0 < blockSize b r)
    exact ⟨i, (mem_filter.1 hi).2⟩
  unfold partitionPrior
  rw [ite_eq_left hsurj]
  simp only [hb, prod_const, card_univ, Fintype.card_fin, div_eq_mul_inv]

/-- **Eq. (65)** (`peixoto2017:eq:pp_e`). The uniform edge prior (Eq. (40)) of the planted edge
counts is `((B(B+1)/2 E))⁻¹`, when `B` divides `E` (each group has `E/B` edges). Correction of a
misprint: the paper prints `((B(B+1)/2 E))`, without the exponent `-1`. -/
theorem equation65 (B E : ℕ) (hBE : B ∣ E) :
    edgePriorUniform E (plantedEdges B E) =
      ((Nat.multichoose (B * (B + 1) / 2) E : ℕ) : ℝ)⁻¹ := by
  unfold edgePriorUniform
  refine ite_eq_left ⟨isAdj_plantedEdges hBE, ?_⟩
  -- the `B` diagonal entries `2E/B` add up to `2E`
  obtain ⟨d, rfl⟩ := hBE
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  · simp only [plantedEdges, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [mul_left_comm 2 B d, Nat.mul_div_cancel_left _ hB]

/-- **Eq. (66)** (`peixoto2017:eq:pp_k`). The uniform degree prior (Eq. (26)) of a degree sequence
of the planted partition model, `B` groups of size `N/B` with `2E/B` half-edges each:
`((N/B  2E/B))^{-B}`. -/
theorem equation66 (b : Fin N → Fin B) (k : Fin N → ℕ) (E : ℕ)
    (hb : ∀ r, blockSize b r = N / B) (hk : DegreesFit k b (plantedEdges B E)) :
    degreePrior .uniform (plantedEdges B E) b k =
      ((Nat.multichoose (N / B) (2 * E / B) : ℕ) : ℝ)⁻¹ ^ B := by
  unfold degreePrior
  rw [ite_eq_left hk]
  simp only [hb, edgeTotal_plantedEdges, prod_const, card_univ, Fintype.card_fin]

/-- The merging of `B` groups into `q ≥ 1` groups of Sec. V, `b(q)_i = ⌈b_i q / B⌉` for groups
numbered from 1; for groups numbered from 0, group `r` goes to `⌈(r + 1) q / B⌉ - 1`, which is
`((r + 1) q - 1) / B`. When `q` divides `B`, it merges consecutive blocks of `B/q` groups. -/
def mergeGroups (B q : ℕ) [NeZero q] (r : Fin B) : Fin q :=
  ⟨((r + 1) * q - 1) / B, Nat.div_lt_of_lt_mul <|
    lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos r.val.succ_pos (NeZero.pos q)) Nat.one_pos)
      (Nat.mul_le_mul_right q r.isLt)⟩

/-- Merging groups by `f`: the sum over the merged group `t` of the sums over the groups `r`
is the sum over the nodes of `t`. -/
private theorem sum_fiber_comp {n m q : ℕ} (b : Fin n → Fin m) (f : Fin m → Fin q) (t : Fin q)
    (g : Fin n → ℕ) : ∑ r with f r = t, ∑ i with b i = r, g i = ∑ i with f (b i) = t, g i := by
  rw [← sum_fiberwise_of_maps_to (s := {i | f (b i) = t}) (t := {r | f r = t}) (g := b)
    (fun i hi => by simpa using hi)]
  refine sum_congr rfl fun r hr => ?_
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  constructor
  · rintro rfl
    exact ⟨hr, rfl⟩
  · exact fun h => h.2

/-- Merging the groups of `b` by `f` adds up their edge counts: `ê(A, f ∘ b) = ê(ê(A, b), f)`. -/
private theorem blockEdges_comp {n m q : ℕ} (A : Fin n → Fin n → ℕ) (b : Fin n → Fin m)
    (f : Fin m → Fin q) : blockEdges A (f ∘ b) = blockEdges (blockEdges A b) f := by
  funext t u
  simp only [blockEdges, Function.comp_apply]
  rw [← sum_fiber_comp b f t (fun i => ∑ j with f (b j) = u, A i j)]
  refine sum_congr rfl fun r _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => (sum_fiber_comp b f u (A i)).symm

/-- The groups `r` of `Fin (q d)` with `⌊r/d⌋ = t` are `d` in number. -/
private theorem card_filter_div_eq {n q d : ℕ} (hn : n = q * d) (t : Fin q) :
    #{r : Fin n | (r : ℕ) / d = t} = d := by
  subst hn
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Nat.le_zero.1 ((card_filter_le _ _).trans (by simp))
  rw [card_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have h : ∀ (t' : Fin q) (j : Fin d), ((finProdFinEquiv (t', j) : Fin (q * d)) : ℕ) / d = t' :=
    fun t' j => by
      rw [finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt j.isLt,
        zero_add]
  simp only [h, Fin.val_inj]
  simp

/-- The planted edge counts of `n = q d` groups, merged by a map `f` with `d` groups in each
fiber, are the planted edge counts of `q` groups, when `n` divides `2E`. -/
private theorem blockEdges_plantedEdges {n q d : ℕ} (hn : n = q * d) (hq : 0 < q) (E : ℕ)
    (hE : n ∣ 2 * E) (f : Fin n → Fin q) (hf : ∀ t, #{r | f r = t} = d) :
    blockEdges (plantedEdges n E) f = plantedEdges q E := by
  funext t u
  simp only [blockEdges, plantedEdges, sum_ite_eq, mem_filter, mem_univ, true_and]
  have hval : d * (2 * E / n) = 2 * E / q := by
    obtain ⟨m, hm⟩ := hE
    rw [hm, hn]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [Nat.mul_div_cancel_left _ (Nat.mul_pos hq hd), mul_assoc,
        Nat.mul_div_cancel_left _ hq]
  by_cases htu : t = u
  · subst htu
    rw [ite_eq_left rfl, sum_congr rfl fun r hr => ite_eq_left (mem_filter.1 hr).2, sum_const,
      hf, smul_eq_mul, hval]
  · rw [ite_eq_right htu]
    exact sum_eq_zero fun r hr => ite_eq_right fun h => htu ((mem_filter.1 hr).2.symm.trans h)

/-- The groups of a partition merged by a map `f` with `d` groups in each fiber, all of size
`k`, have size `d k`. -/
private theorem blockSize_comp_eq {N n q d k : ℕ} (b : Fin N → Fin n) (f : Fin n → Fin q)
    (hf : ∀ t, #{r | f r = t} = d) (hb : ∀ r, blockSize b r = k) (t : Fin q) :
    blockSize (f ∘ b) t = d * k := by
  change NetworkScience.blockSize (f ∘ b) t = _
  have hb' : ∀ r, NetworkScience.blockSize b r = k := hb
  rw [NetworkScience.blockSize_comp]
  simp only [hb', sum_const, hf, smul_eq_mul]

/-- For `B = q d`, `mergeGroups` sends group `r` to `⌊r/d⌋`: it merges consecutive blocks of `d`
groups. -/
private theorem mergeGroups_val {q d : ℕ} [NeZero q] (r : Fin (q * d)) :
    (mergeGroups (q * d) q r : ℕ) = r / d := by
  have hq : 0 < q := NeZero.pos q
  have hd : 0 < d := Nat.pos_of_ne_zero fun h =>
    (Nat.zero_lt_of_lt r.isLt).ne' (Nat.mul_eq_zero.2 (Or.inr h))
  simp only [mergeGroups]
  set a := (r : ℕ) / d with ha
  have h1 : a * d ≤ r := Nat.div_mul_le_self r d
  have h2 : (r : ℕ) < a * d + d := Nat.lt_div_mul_add hd
  have h3 : 1 ≤ ((r : ℕ) + 1) * q := Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨M, hM⟩ : ∃ M, ((r : ℕ) + 1) * q = M + 1 := ⟨_, (Nat.sub_add_cancel h3).symm⟩
  rw [hM, Nat.add_sub_cancel]
  apply Nat.div_eq_of_lt_le
  · nlinarith
  · nlinarith

/-- **Sec. V** (`peixoto2017:sec5:rescale`). Merging the `B` planted groups into `q` equal groups,
`q` dividing `B`, gives the planted partition with `q` groups: the merged groups have size `N/q`
and the edge counts between them are `e'_rs = 2E δ_rs / q`. The counts `2E/B` are exact (`B`
divides `2E`). The paper lets `q` range over `[1, B]` (Eq. (67)); the rescaling is exact only for
`q ∣ B`, the merged groups being of unequal sizes otherwise. -/
theorem sec5_rescale (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (E q : ℕ) [NeZero q]
    (hqB : q ∣ B) (hBE : B ∣ 2 * E) (hb : ∀ r, blockSize b r = N / B)
    (he : blockEdges A b = plantedEdges B E) :
    (∀ t, blockSize (mergeGroups B q ∘ b) t = N / q) ∧
      blockEdges A (mergeGroups B q ∘ b) = plantedEdges q E := by
  obtain ⟨d, rfl⟩ := hqB
  have hq : 0 < q := NeZero.pos q
  -- each merged group is made of `d` planted groups
  have hfib : ∀ t : Fin q, #{r : Fin (q * d) | mergeGroups (q * d) q r = t} = d := by
    intro t
    refine Eq.trans ?_ (card_filter_div_eq rfl t)
    congr 1
    ext r
    simp [Fin.ext_iff, mergeGroups_val]
  refine ⟨fun t => ?_, ?_⟩
  · rw [blockSize_comp_eq b _ hfib hb t]
    -- `N = q d (N/(q d))`, the sizes adding up to `N`
    have hsum : ∑ r, blockSize b r = N :=
      (NetworkScience.sum_blockSize b).trans (Fintype.card_fin N)
    have hN : q * d * (N / (q * d)) = N := by
      have : ∑ r, blockSize b r = q * d * (N / (q * d)) := by simp [hb]
      exact this.symm.trans hsum
    conv_rhs => rw [← hN, mul_assoc, Nat.mul_div_cancel_left _ hq]
  · rw [blockEdges_comp, he]
    exact blockEdges_plantedEdges rfl hq E hBE _ hfib

/-- **Sec. V** (`peixoto2017:sec5:sufficient`). If the partition `b(q)` that merges the planted
groups into `q` groups has a larger joint `P(A, k, e, b)` than the planted partition `b`, then the
planted partition does not maximize the joint over the partitions into any number of groups: it is
not the one found by maximum likelihood. -/
theorem sec5_sufficient (kind : DegreePriorKind) (E : ℕ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (q : ℕ) [NeZero q]
    (h : flatJoint kind E A b < flatJoint kind E A (mergeGroups B q ∘ b)) :
    ¬ ∀ (B' : ℕ) (b' : Fin N → Fin B'), flatJoint kind E A b' ≤ flatJoint kind E A b :=
  fun hmax => absurd (hmax q (mergeGroups B q ∘ b)) (not_le.2 h)

/-! ## Eqs. (68)-(70): the maximizer of the approximate joint -/

/-- The right-hand side of Eq. (68), `F(q) = (E - N) ln q - (E + q²/2) h(E/(E + q²/2))`, with `h`
the binary entropy in nats (`Real.binEntropy`): the paper's approximation of the log-joint of the
planted partition merged into `q` groups, up to terms that do not depend on `q`, for real `N`, `E`
and `q`. -/
noncomputable def plantedLogJointApprox (N E q : ℝ) : ℝ :=
  (E - N) * Real.log q - (E + q ^ 2 / 2) * Real.binEntropy (E / (E + q ^ 2 / 2))

/-- The function `f(y) = y h(1/y)` of Eq. (70), with `h` the binary entropy in nats. -/
noncomputable def scaledBinEntropy (y : ℝ) : ℝ :=
  y * Real.binEntropy (1 / y)

/-- The derivative of `f(y) = y h(1/y)` is `f'(y) = ln(y/(y - 1))` for `y > 1`: a step of the
derivation of Eq. (70), which the paper uses without stating it. -/
theorem scaledBinEntropy_hasDerivAt {y : ℝ} (hy : 1 < y) :
    HasDerivAt scaledBinEntropy (Real.log (y / (y - 1))) y := by
  have hy0 : y ≠ 0 := by positivity
  have hy1 : y - 1 ≠ 0 := by linarith
  have hp0 : 1 / y ≠ 0 := by positivity
  have hp1 : 1 / y ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hy0]
    linarith
  have hinv : HasDerivAt (fun y : ℝ => 1 / y) (-(y ^ 2)⁻¹) y := by
    simpa [one_div] using hasDerivAt_inv hy0
  have h : HasDerivAt (fun y => y * Real.binEntropy (1 / y)) (1 * Real.binEntropy (1 / y) +
      y * ((Real.log (1 - 1 / y) - Real.log (1 / y)) * -(y ^ 2)⁻¹)) y :=
    (hasDerivAt_id y).mul ((Real.hasDerivAt_binEntropy hp0 hp1).comp y hinv)
  unfold scaledBinEntropy
  convert h using 1
  have e1 : 1 - 1 / y = (y - 1) / y := by field_simp
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, e1,
    one_div, Real.log_inv, Real.log_div hy0 hy1, Real.log_div hy1 hy0]
  field_simp
  ring

/-- `φ(u) = u ln(1 + c/u)` is strictly increasing on `(0, ∞)` for `c > 0`: its derivative
`ln(1 + c/u) - c/(u + c)` is positive, by `ln x < x - 1` at `x = u/(u + c)`. -/
private theorem strictMonoOn_mul_log_one_add_div {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun u : ℝ => u * Real.log (1 + c / u)) (Set.Ioi 0) := by
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt (fun u : ℝ => u * Real.log (1 + c / u))
      (Real.log (1 + c / u) - c / (u + c)) u := by
    intro u hu
    have h1 : 0 < 1 + c / u := by positivity
    have h := (hasDerivAt_id u).mul
      (((hasDerivAt_inv hu.ne').const_mul c).const_add 1 |>.log h1.ne')
    convert h using 1
    · funext v
      simp [div_eq_mul_inv]
    · simp only [id, one_mul]
      field_simp
      ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Ioi] at hu
  have hu : (0 : ℝ) < u := hu
  rw [(hd u hu).deriv]
  -- with `x = u/(u + c)`: `ln(1 + c/u) = -ln x > 1 - x = c/(u + c)`
  have hx0 : 0 < u / (u + c) := by positivity
  have hx1 : u / (u + c) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq (by positivity)]
    linarith
  have hlog := Real.log_lt_sub_one_of_pos hx0 hx1
  have e : 1 + c / u = (u / (u + c))⁻¹ := by
    field_simp
  rw [e, Real.log_inv]
  have : 1 - u / (u + c) = c / (u + c) := by
    field_simp
    ring
  linarith

/-- `F(q) = (E - N) ln q - E f(1 + q²/(2E))`, with `f(y) = y h(1/y)`. -/
private theorem plantedLogJointApprox_eq {N E : ℝ} (hE : 0 < E) (q : ℝ) :
    plantedLogJointApprox N E q =
      (E - N) * Real.log q - E * scaledBinEntropy (1 + q ^ 2 / (2 * E)) := by
  have h1 : E / (E + q ^ 2 / 2) = 1 / (1 + q ^ 2 / (2 * E)) := by
    field_simp
  rw [plantedLogJointApprox, scaledBinEntropy, h1]
  congr 1
  field_simp

/-- `y/(y - 1) = 1 + 2E/q²` at `y = 1 + q²/(2E)`. -/
private theorem div_sub_one_eq {E q : ℝ} (hE : 0 < E) (hq : q ≠ 0) :
    (1 + q ^ 2 / (2 * E)) / (1 + q ^ 2 / (2 * E) - 1) = 1 + 2 * E / q ^ 2 := by
  field_simp
  ring

/-- The derivative of the right-hand side `F` of Eq. (68), by the chain rule from `f'`:
`F'(q) = (E - N)/q - q ln(1 + 2E/q²)` for `q > 0`. -/
private theorem plantedLogJointApprox_hasDerivAt {N E q : ℝ} (hE : 0 < E) (hq : 0 < q) :
    HasDerivAt (plantedLogJointApprox N E)
      (((E - N) - q ^ 2 * Real.log (1 + 2 * E / q ^ 2)) / q) q := by
  have hy : 1 < 1 + q ^ 2 / (2 * E) := by
    have : 0 < q ^ 2 / (2 * E) := by positivity
    linarith
  have hin : HasDerivAt (fun q : ℝ => 1 + q ^ 2 / (2 * E)) (2 * q / (2 * E)) q := by
    have := ((hasDerivAt_pow 2 q).div_const (2 * E)).const_add 1
    convert this using 1
    simp
  have h := ((Real.hasDerivAt_log hq.ne').const_mul (E - N)).sub
    (((scaledBinEntropy_hasDerivAt hy).comp q hin).const_mul E)
  convert h using 1
  · funext x
    simp only [Pi.sub_apply, Function.comp_apply]
    exact plantedLogJointApprox_eq hE x
  · rw [div_sub_one_eq hE hq.ne']
    field_simp

/-- `G(q) = (E - N) - q² ln(1 + 2E/q²)`, the numerator of `F'(q) = G(q)/q`. -/
private noncomputable def eq70Numerator (N E q : ℝ) : ℝ :=
  (E - N) - q ^ 2 * Real.log (1 + 2 * E / q ^ 2)

/-- `G` is strictly decreasing on `(0, ∞)`. -/
private theorem eq70Numerator_strictAntiOn {N E : ℝ} (hE : 0 < E) :
    StrictAntiOn (eq70Numerator N E) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha : (0 : ℝ) < a := ha
  have hb : (0 : ℝ) < b := hb
  have : a ^ 2 * Real.log (1 + 2 * E / a ^ 2) < b ^ 2 * Real.log (1 + 2 * E / b ^ 2) :=
    strictMonoOn_mul_log_one_add_div (by positivity : 0 < 2 * E)
      (show 0 < a ^ 2 by positivity) (show 0 < b ^ 2 by positivity)
      (pow_lt_pow_left₀ hab ha.le two_ne_zero)
  simp only [eq70Numerator]
  linarith

/-- `G` has a zero on `(0, ∞)` when `E > N > 0`: by the intermediate value theorem on
`[0, √(2E)]`, for the continuous extension `(E - N) - (q² ln(q² + 2E) - q² ln q²)` of `G`, which is
`E - N > 0` at `0` and `(E - N) - 2E ln 2 < 0` at `√(2E)`. -/
private theorem exists_eq70Numerator_eq_zero {N E : ℝ} (hN : 0 < N) (hNE : N < E) :
    ∃ q, 0 < q ∧ eq70Numerator N E q = 0 := by
  have hE : 0 < E := hN.trans hNE
  set G' : ℝ → ℝ := fun q => (E - N) - (q ^ 2 * Real.log (q ^ 2 + 2 * E) - q ^ 2 * Real.log (q ^ 2))
    with hG'
  have hGG : ∀ q, q ≠ 0 → eq70Numerator N E q = G' q := by
    intro q hq
    have hq2 : 0 < q ^ 2 := by positivity
    rw [eq70Numerator, hG', show 1 + 2 * E / q ^ 2 = (q ^ 2 + 2 * E) / q ^ 2 by field_simp,
      Real.log_div (by positivity) hq2.ne']
    ring
  have hcont : Continuous G' := by
    refine continuous_const.sub
      (Continuous.sub ?_ (Real.continuous_mul_log.comp (continuous_pow 2)))
    exact (continuous_pow 2).mul ((continuous_pow 2).add continuous_const |>.log fun q =>
      (by positivity : (0 : ℝ) < q ^ 2 + 2 * E).ne')
  set b := Real.sqrt (2 * E) with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
  have hG0 : G' 0 = E - N := by simp [hG']
  have hGb : G' b < 0 := by
    simp only [hG', hb2]
    rw [show 2 * E + 2 * E = 2 * (2 * E) by ring, Real.log_mul two_ne_zero (by positivity)]
    have := Real.log_two_gt_d9
    nlinarith
  obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc' hb0.le hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (G' b) (G' 0) by rw [hG0]; exact ⟨hGb.le, by linarith⟩)
  have hqpos : 0 < q := by
    rcases hq.1.eq_or_lt with h | h
    · rw [← h, hG0] at hq0
      linarith
    · exact h
  exact ⟨q, hqpos, (hGG q hqpos.ne').trans hq0⟩

/-- The right-hand side of Eq. (70) at `y > 0` is `2y² f'(1 + y²/⟨k⟩) = (2/N) q² ln(1 + 2E/q²)`
with `q = y √N`. -/
private theorem eq70_rhs {N E y : ℝ} (hN : 0 < N) (hE : 0 < E) (hy : 0 < y) :
    2 * y ^ 2 * deriv scaledBinEntropy (1 + y ^ 2 / (2 * E / N)) =
      2 / N * ((y * Real.sqrt N) ^ 2 * Real.log (1 + 2 * E / (y * Real.sqrt N) ^ 2)) := by
  have hq : 0 < y * Real.sqrt N := mul_pos hy (Real.sqrt_pos.2 hN)
  have hsq : (y * Real.sqrt N) ^ 2 = y ^ 2 * N := by rw [mul_pow, Real.sq_sqrt hN.le]
  have hyarg : 1 + y ^ 2 / (2 * E / N) = 1 + (y * Real.sqrt N) ^ 2 / (2 * E) := by
    rw [hsq]
    field_simp
  have h1 : 1 < 1 + (y * Real.sqrt N) ^ 2 / (2 * E) := by
    have : 0 < (y * Real.sqrt N) ^ 2 / (2 * E) := by positivity
    linarith
  rw [hyarg, (scaledBinEntropy_hasDerivAt h1).deriv, div_sub_one_eq hE hq.ne', hsq]
  field_simp

/-- **Eqs. (69)-(70)** (`peixoto2017:eq70`). For `E > N > 0` (mean degree `⟨k⟩ = 2E/N > 2`), the
right-hand side `F` of Eq. (68) has a unique maximizer `q*` on `(0, ∞)`, and `q* = x √N`
(Eq. (69)), where `x` is the unique positive solution of `⟨k⟩ - 2 = 2x² f'(1 + x²/⟨k⟩)`
(Eq. (70)). The hypothesis `E > N` is not in the paper, which omits it: for `⟨k⟩ ≤ 2`, `F`
decreases on `(0, ∞)` and Eq. (70) has no positive solution. At `⟨k⟩ = 10`, `x ≈ 1.5719`
(a numerical value, not proved here).

The proof is the paper's maximization made rigorous: `F'(q) = G(q)/q` with
`G(q) = (E - N) - q² ln(1 + 2E/q²)`, strictly decreasing, with the limit `E - N > 0` at `0` and
negative at `q = √(2E)`, so that `G` has a unique positive zero `q*` (intermediate value
theorem), before which `F` increases and after which it decreases; and Eq. (70) at `x = q*/√N` is
`G(q*) = 0`. -/
theorem equation70 {N E : ℝ} (hN : 0 < N) (hNE : N < E) :
    ∃ q, 0 < q ∧ IsMaxOn (plantedLogJointApprox N E) (Set.Ioi 0) q ∧
      (∀ q', 0 < q' → IsMaxOn (plantedLogJointApprox N E) (Set.Ioi 0) q' → q' = q) ∧
      ∃ x, 0 < x ∧ q = x * Real.sqrt N ∧
        2 * E / N - 2 = 2 * x ^ 2 * deriv scaledBinEntropy (1 + x ^ 2 / (2 * E / N)) ∧
        ∀ y, 0 < y →
          2 * E / N - 2 = 2 * y ^ 2 * deriv scaledBinEntropy (1 + y ^ 2 / (2 * E / N)) → y = x := by
  have hE : 0 < E := hN.trans hNE
  set F := plantedLogJointApprox N E with hF
  obtain ⟨q, hq, hGq⟩ := exists_eq70Numerator_eq_zero hN hNE
  have hanti := eq70Numerator_strictAntiOn (N := N) hE
  have hderiv : ∀ x, 0 < x → HasDerivAt F (eq70Numerator N E x / x) x :=
    fun x hx => plantedLogJointApprox_hasDerivAt hE hx
  -- `F' = G/q` with `G` strictly decreasing and `G(q) = 0`: `F' > 0` on `(0, q)`, `F' < 0` on
  -- `(q, ∞)`
  have hmono : StrictMonoOn F (Set.Ioc 0 q) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 q)
      (fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [(hderiv x hx.1).deriv]
    exact div_pos (hGq ▸ hanti hx.1 hq hx.2) hx.1
  have hanti' : StrictAntiOn F (Set.Ici q) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici q)
      (fun x hx => (hderiv x (hq.trans_le hx)).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hq.trans hx
    rw [(hderiv x hx0).deriv]
    exact div_neg_of_neg_of_pos (hGq ▸ hanti hq hx0 hx) hx0
  have hmax : IsMaxOn F (Set.Ioi 0) q := by
    intro x hx
    have hx : (0 : ℝ) < x := hx
    rcases le_or_gt x q with h | h
    · exact hmono.monotoneOn ⟨hx, h⟩ ⟨hq, le_rfl⟩ h
    · exact hanti'.antitoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h.le
  refine ⟨q, hq, hmax, fun q' hq' hmax' => ?_, ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (hmax' (Set.mem_Ioi.2 hq)) (not_le.2 (hmono ⟨hq', h.le⟩ ⟨hq, le_rfl⟩ h))
    · exact absurd (hmax' (Set.mem_Ioi.2 hq)) (not_le.2 (hanti' (Set.mem_Ici.2 le_rfl)
        (Set.mem_Ici.2 h.le) h))
  -- `x = q/√N`: Eq. (70) at `y` says `G(y √N) = 0`, whose only positive solution is `q`
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hzero : ∀ y, 0 < y → (2 * E / N - 2 = 2 * y ^ 2 * deriv scaledBinEntropy
      (1 + y ^ 2 / (2 * E / N)) ↔ eq70Numerator N E (y * Real.sqrt N) = 0) := by
    intro y hy
    rw [eq70_rhs hN hE hy, eq70Numerator]
    generalize (y * Real.sqrt N) ^ 2 * Real.log (1 + 2 * E / (y * Real.sqrt N) ^ 2) = L
    constructor
    · intro h
      field_simp at h
      linarith
    · intro h
      field_simp
      linarith
  refine ⟨q / Real.sqrt N, div_pos hq hsN, by field_simp, ?_, fun y hy hy' => ?_⟩
  · refine (hzero _ (div_pos hq hsN)).2 ?_
    rwa [div_mul_cancel₀ _ hsN.ne']
  · have h1 := (hzero y hy).1 hy'
    have h2 : y * Real.sqrt N = q := hanti.injOn (mul_pos hy hsN) hq (h1.trans hGq.symm)
    rw [← h2, mul_div_cancel_right₀ _ hsN.ne']

/-- The uniform hierarchy of Sec. V above `σ^L` groups: each level merges the groups of the level
below in consecutive blocks of `σ`, `r ↦ ⌊r/σ⌋`, so that the paper's level `l` partitions the
`B_{l-1} = σ^{L-l+1}` groups into `B_l = σ^{L-l}` groups, down to `B_L = 1`. -/
def uniformHierarchy (σ : ℕ) (hσ : 2 ≤ σ) : (L : ℕ) → Hierarchy (σ ^ L)
  | 0 => .top
  | L + 1 => .step (le_trans hσ (Nat.le_self_pow L.succ_ne_zero σ))
      (fun r => ⟨r / σ, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact r.isLt)⟩)
      (uniformHierarchy σ hσ L)

/-- The factor of level `l` in Eq. (71), for `B = σ^L` planted groups. -/
private noncomputable def eq71Factor (σ E L l : ℕ) : ℝ :=
  ((Nat.multichoose (σ * (σ + 1) / 2) (E * σ ^ l / σ ^ L) : ℕ) : ℝ)⁻¹ ^ (σ ^ L / σ ^ l) *
    ((σ ! : ℝ) ^ (σ ^ L / σ ^ l) / ((σ ^ L / σ ^ (l - 1))! : ℝ) *
      ((σ ^ L / σ ^ (l - 1) - 1).choose (σ ^ L / σ ^ l - 1) : ℝ)⁻¹ *
      ((σ ^ L / σ ^ (l - 1) : ℕ) : ℝ)⁻¹)

/-- The factor of the level `l + 1` above `σ^{L+1}` groups is that of the level `l` above `σ^L`
groups. -/
private theorem eq71Factor_succ (σ E L l : ℕ) (hσ : 0 < σ) (hl : 1 ≤ l) :
    eq71Factor σ E (L + 1) (l + 1) = eq71Factor σ E L l := by
  have e1 : σ ^ (L + 1) / σ ^ (l + 1) = σ ^ L / σ ^ l := by
    rw [pow_succ, pow_succ, Nat.mul_div_mul_right _ _ hσ]
  have e2 : E * σ ^ (l + 1) / σ ^ (L + 1) = E * σ ^ l / σ ^ L := by
    rw [pow_succ, pow_succ, ← mul_assoc, Nat.mul_div_mul_right _ _ hσ]
  have e3 : σ ^ (L + 1) / σ ^ (l + 1 - 1) = σ ^ L / σ ^ (l - 1) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ, pow_succ, Nat.mul_div_mul_right _ _ hσ]
  simp only [eq71Factor, e1, e2, e3]

/-- The partition of the `σ^{L+1}` groups into `σ^L` blocks of `σ` consecutive groups, the
lowest level of `uniformHierarchy σ hσ (L + 1)`: its fibers have `σ` groups, it keeps the planted
edge counts, and its factor in the hierarchical prior is the factor of the level `l = 1` of
Eq. (71). -/
private theorem uniform_level (σ : ℕ) (hσ : 2 ≤ σ) (L E : ℕ) (hE : σ ^ (L + 1) ∣ E)
    (c : Fin (σ ^ (L + 1)) → Fin (σ ^ L)) (hc : ∀ r, (c r : ℕ) = r / σ) :
    blockEdges (plantedEdges (σ ^ (L + 1)) E) c = plantedEdges (σ ^ L) E ∧
      multigraphSBM (plantedEdges (σ ^ (L + 1)) E) c * partitionPrior c =
        eq71Factor σ E (L + 1) 1 := by
  have hσ0 : 0 < σ := by omega
  have hpow : 0 < σ ^ L := pow_pos hσ0 L
  have hfib : ∀ t, #{r | c r = t} = σ := by
    intro t
    refine Eq.trans ?_ (card_filter_div_eq (pow_succ σ L) t)
    congr 1
    ext r
    simp [Fin.ext_iff, hc]
  have hbe : blockEdges (plantedEdges (σ ^ (L + 1)) E) c = plantedEdges (σ ^ L) E :=
    blockEdges_plantedEdges (pow_succ σ L) hpow E (hE.trans (dvd_mul_left E 2)) c hfib
  have hsize : ∀ t, blockSize c t = σ := hfib
  have hsurj : Function.Surjective c := fun t => by
    obtain ⟨r, hr⟩ := card_pos.1 (by rw [hfib t]; exact hσ0)
    exact ⟨r, (mem_filter.1 hr).2⟩
  refine ⟨hbe, ?_⟩
  obtain ⟨k, rfl⟩ := hE
  -- the edge counts `e_rr/2 = E/σ^L = σ k` inside each merged group
  have hdiag : 2 * (σ ^ (L + 1) * k) / σ ^ L / 2 = σ ^ (L + 1) * k * σ / σ ^ (L + 1) := by
    have h1 : 2 * (σ ^ (L + 1) * k) / σ ^ L = σ * k * 2 :=
      Nat.div_eq_of_eq_mul_left hpow (by rw [pow_succ]; ring)
    have h2 : σ ^ (L + 1) * k * σ / σ ^ (L + 1) = σ * k :=
      Nat.div_eq_of_eq_mul_left (pow_pos hσ0 _) (by ring)
    rw [h1, h2, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
  have hdiv1 : σ ^ (L + 1) / σ = σ ^ L := by
    rw [pow_succ, Nat.mul_div_cancel _ hσ0]
  unfold multigraphSBM partitionPrior
  rw [ite_eq_left (isAdj_plantedEdges (dvd_mul_right _ _)), ite_eq_left hsurj, hbe]
  have hoff : ∀ t : Fin (σ ^ L), ∏ u ∈ Ioi t, ((Nat.multichoose (blockSize c t * blockSize c u)
      (plantedEdges (σ ^ L) (σ ^ (L + 1) * k) t u) : ℕ) : ℝ)⁻¹ = 1 := fun t =>
    prod_eq_one fun u hu => by
      rw [plantedEdges, ite_eq_right (ne_of_lt (mem_Ioi.1 hu))]
      simp
  simp only [hoff, prod_const_one, one_mul]
  simp only [plantedEdges, ite_true, hsize, prod_const, card_univ, Fintype.card_fin, eq71Factor,
    pow_one, hdiv1, Nat.sub_self, pow_zero, Nat.div_one, hdiag]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]

/-- The prior of the uniform hierarchy above `σ^{L+1}` planted groups is the factor of its lowest
level times the prior of the uniform hierarchy above `σ^L` groups. -/
private theorem hierarchyPrior_uniform_step (σ : ℕ) (hσ : 2 ≤ σ) (L E : ℕ)
    (hE : σ ^ (L + 1) ∣ E) (hn : 2 ≤ σ ^ (L + 1)) (c : Fin (σ ^ (L + 1)) → Fin (σ ^ L))
    (hc : ∀ r, (c r : ℕ) = r / σ) :
    hierarchyPrior E (plantedEdges (σ ^ (L + 1)) E) (.step hn c (uniformHierarchy σ hσ L)) =
      eq71Factor σ E (L + 1) 1 *
        hierarchyPrior E (plantedEdges (σ ^ L) E) (uniformHierarchy σ hσ L) := by
  obtain ⟨hbe, hfac⟩ := uniform_level σ hσ L E hE c hc
  rw [hierarchyPrior, hbe, hfac]

/-- Eq. (71) by induction on the depth: the lowest partition of the uniform hierarchy contributes
the factor of `l = 1` and keeps the planted edge counts, and the hierarchy above it is the uniform
hierarchy above `σ^L` groups. -/
private theorem equation71_aux (σ : ℕ) (hσ : 2 ≤ σ) (L : ℕ) : ∀ E, σ ^ L ∣ E →
    hierarchyPrior E (plantedEdges (σ ^ L) E) (uniformHierarchy σ hσ L) =
      ∏ l ∈ Icc 1 L, eq71Factor σ E L l := by
  have hσ0 : 0 < σ := by omega
  have hIcc : ∀ (n : ℕ) (g : ℕ → ℝ), ∏ l ∈ Icc 1 n, g l = ∏ k ∈ range n, g (1 + k) := by
    intro n g
    rw [← Finset.Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  induction L with
  | zero =>
    intro E _
    simp [uniformHierarchy, hierarchyPrior, plantedEdges]
  | succ L ih =>
    intro E hE
    have hE' : σ ^ L ∣ E := (pow_dvd_pow σ L.le_succ).trans hE
    rw [uniformHierarchy, hierarchyPrior_uniform_step σ hσ L E hE, ih E hE', hIcc, hIcc,
      prod_range_succ']
    swap
    · intro r
      rfl
    have h : ∀ k ∈ range L, eq71Factor σ E (L + 1) (1 + (k + 1)) = eq71Factor σ E L (1 + k) :=
      fun k _ => by
        rw [show 1 + (k + 1) = (1 + k) + 1 by ring, eq71Factor_succ σ E L (1 + k) hσ0 (by omega)]
    rw [prod_congr rfl h, add_zero]
    ring

/-- **Eq. (71)** (`peixoto2017:eq71`). The hierarchical edge prior (Eqs. (42)-(43)) of the planted
edge counts `e_rs = 2E δ_rs / B` with `B = σ^L` groups and the uniform hierarchy `B_l = B/σ^l`:
`∏_{l=1}^{log_σ B} ((σ(σ+1)/2  Eσ^l/B))^{-B/σ^l} ⋅ σ!^{B/σ^l} / (B/σ^{l-1})! ⋅
C(B/σ^{l-1} - 1, B/σ^l - 1)⁻¹ ⋅ (B/σ^{l-1})⁻¹`, where the paper's level `l` is the `l`-th partition
above the `B` planted groups, and `B` divides `E`. Correction of a misprint: the paper prints the
second argument `2Eσ^l/B` (the multigraph factor counts the `e_rr/2` edges inside a group) and
omits the factors `1/B_{l-1}` of Eq. (23). -/
theorem equation71 (σ : ℕ) (hσ : 2 ≤ σ) (L E : ℕ) (hE : σ ^ L ∣ E) :
    let B := σ ^ L
    hierarchyPrior E (plantedEdges B E) (uniformHierarchy σ hσ L) =
      ∏ l ∈ Icc 1 L,
        ((Nat.multichoose (σ * (σ + 1) / 2) (E * σ ^ l / B) : ℕ) : ℝ)⁻¹ ^ (B / σ ^ l) *
          ((σ ! : ℝ) ^ (B / σ ^ l) / ((B / σ ^ (l - 1))! : ℝ) *
            ((B / σ ^ (l - 1) - 1).choose (B / σ ^ l - 1) : ℝ)⁻¹ *
            ((B / σ ^ (l - 1) : ℕ) : ℝ)⁻¹) :=
  equation71_aux σ hσ L E hE

end Peixoto2017
