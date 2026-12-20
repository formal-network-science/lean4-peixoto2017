module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Filter.Extr
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Maximizers on a compact set

Maximizers on a compact set: a continuous function below `c` on a compact set is below `c - δ`
there, and the maximizers of functions that converge uniformly, on a compact set, to a function
with a strict maximum at `x` converge to `x`. -/

@[expose] public section

open Filter
open scoped Topology

/-- A function continuous on a compact set and below `c` there is below `c - δ` there, for some
`δ ∈ (0, 1]`. -/
theorem IsCompact.exists_forall_le_sub_of_lt {β : Type*} [TopologicalSpace β] {f : β → ℝ}
    {K : Set β}
    (hK : IsCompact K) (hf : ContinuousOn f K) {c : ℝ} (h : ∀ s ∈ K, f s < c) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ K, f s ≤ c - δ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, le_rfl, fun s hs => hs.elim⟩
  obtain ⟨s₀, hs₀, hmax⟩ := hK.exists_isMaxOn hne hf
  refine ⟨min 1 (c - f s₀), lt_min one_pos (sub_pos.2 (h s₀ hs₀)), min_le_left _ _,
    fun s hs => ?_⟩
  have := hmax hs
  have := min_le_right 1 (c - f s₀)
  simp only [Set.mem_ofPred_eq] at *
  linarith

/-- **Maximizers of functions that converge on a compact set.** Let `K` be a compact subset of a
metric space, `Φ` continuous on `K` with a strict maximum over `K` at `x ∈ K`, and, along a filter,
functions `f_i` on sets `s_i` with maps `g_i` into the metric space such that `f_i` is uniformly
within any `η > 0` of `Φ ∘ g_i` where `g_i ∈ K`, `f_i ≤ Φ(x) - δ₀` where `g_i ∉ K`, and `f_i` takes
a value at least `Φ(x) - η` on `s_i`. Then `g_i(z_i) → x` for every maximizer `z_i` of `f_i` over
`s_i`: at distance `≥ r` from `x`, `Φ ≤ Φ(x) - δ` on `K` (compactness), so that
`f_i(z_i) ≤ Φ(x) - (3/4) min(δ, δ₀)`, against `f_i(z_i) ≥ Φ(x) - (1/4) min(δ, δ₀)`. -/
theorem tendsto_of_isMaxOn_of_uniform_on_compact {ι α β : Type*} [MetricSpace β]
    {l : Filter ι} {f : ι → α → ℝ} {g : ι → α → β} {s : ι → Set α} {z : ι → α} {Φ : β → ℝ}
    {K : Set β} {x : β} (hK : IsCompact K) (hΦ : ContinuousOn Φ K)
    (hmaxΦ : ∀ t ∈ K, t ≠ x → Φ t < Φ x)
    (hz : ∀ᶠ i in l, z i ∈ s i ∧ IsMaxOn (f i) (s i) (z i)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hout : ∀ᶠ i in l, ∀ a ∈ s i, g i a ∉ K → f i a ≤ Φ x - δ₀)
    (hunif : ∀ η > 0, ∀ᶠ i in l, ∀ a ∈ s i, g i a ∈ K → |f i a - Φ (g i a)| ≤ η)
    (hcmp : ∀ η > 0, ∀ᶠ i in l, ∃ a ∈ s i, Φ x - η ≤ f i a) :
    Tendsto (fun i => g i (z i)) l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  have hK' : IsCompact (K ∩ {t | r ≤ dist t x}) :=
    hK.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  obtain ⟨δ, hδ, -, hδK⟩ := IsCompact.exists_forall_le_sub_of_lt hK' (hΦ.mono Set.inter_subset_left)
    fun t ht => hmaxΦ t ht.1 fun h => by
      have := ht.2
      simp only [Set.mem_ofPred_eq, h, dist_self] at this
      linarith
  set δ' := min δ δ₀ with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ hδ₀
  filter_upwards [hz, hout, hunif (δ' / 4) (by positivity), hcmp (δ' / 4) (by positivity)]
    with i ⟨hzs, hzmax⟩ hout hunif ⟨a, has, ha⟩
  have hfz : f i a ≤ f i (z i) := isMaxOn_iff.1 hzmax a has
  by_contra hfar
  have hfar : r ≤ dist (g i (z i)) x := not_lt.1 hfar
  by_cases hzK : g i (z i) ∈ K
  · have h1 := hδK _ ⟨hzK, hfar⟩
    have h2 := (abs_le.1 (hunif _ hzs hzK)).2
    have h3 : δ' ≤ δ := min_le_left _ _
    linarith
  · have h1 := hout _ hzs hzK
    have h3 : δ' ≤ δ₀ := min_le_right _ _
    linarith
