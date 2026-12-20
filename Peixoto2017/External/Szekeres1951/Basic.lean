module

public import IntegerPartitions.Szekeres.Basic

/-! # Szekeres's asymptotic formula for the partitions into at most `n` parts

G. Szekeres, *An asymptotic formula in the theory of partitions*, Quart. J. Math. Oxford (2) 2
(1951), 85-108, and *Some asymptotic formulae in the theory of partitions (II)*, Quart. J. Math.
Oxford (2) 4 (1953), 96-111, in the form of E. R. Canfield, *From recursions to asymptotics: on
Szekeres' formula for the number of partitions*, Electron. J. Combin. 4(2) (1997), R6, Theorem
(Szekeres).

Let `q(m, n)` be the number of partitions of `m` into at most `n` parts and `u = n/√m`. For every
`ε > 0`, uniformly for `n ≥ m^(1/6)`,

`q(m, n) = (f(u)/m) exp(√m g(u) + O(m^(-1/6+ε)))`,

where `v = v(u) > 0` is determined by `v = u √(-v²/2 - Li₂(1 - e^v))`, with the dilogarithm
`Li₂(z) = -∫₀^z log(1 - t)/t dt`, and

`f(u) = v/(2^(3/2) π u) ⋅ (1 - (1 + u²/2) e^{-v})^(-1/2)`, `g(u) = 2v/u - u log(1 - e^{-v})`.

The statements take `v` as any function that solves this equation for every `u > 0`; there is one
(`existsUnique_v`). Both are proved from the package IntegerPartitions:
`Nat.existsUnique_szekeresV` (Canfield, Comment 19) and `Nat.partitionNumberAtMost_szekeres`, the
formula by Canfield's argument (from the recurrence of `q(m, n)`, an induction on `m` that controls
the error of the formula), with the departures that the package records. The package's `v` solves
the equation in the form `v = u √(Li₂(1 - e^{-v}))`, equivalent to this one by Landen's identity
`Li₂(1 - e^v) + Li₂(1 - e^{-v}) = -v²/2` (`Real.dilog_one_sub_exp_add_dilog_one_sub_exp_neg`). -/

@[expose] public section

open Real

namespace External.Szekeres1951

/-- `-v²/2 - Li₂(1 - e^v) = Li₂(1 - e^{-v})`, by Landen's identity. -/
theorem neg_sq_div_two_sub_dilog (v : ℝ) :
    -v ^ 2 / 2 - dilog (1 - Real.exp v) = dilog (1 - Real.exp (-v)) := by
  linarith [dilog_one_sub_exp_add_dilog_one_sub_exp_neg v]

/-- For every `u > 0`, the equation `v = u √(-v²/2 - Li₂(1 - e^v))` has exactly one positive
solution `v`: this determines Szekeres's `v(u)`. Proved from the package's
`Nat.existsUnique_szekeresV`, by Canfield's argument (Comment 19), and Landen's identity. -/
theorem existsUnique_v {u : ℝ} (hu : 0 < u) :
    ∃! v : ℝ, 0 < v ∧ v = u * √(-v ^ 2 / 2 - dilog (1 - Real.exp v)) := by
  simpa only [neg_sq_div_two_sub_dilog] using Nat.existsUnique_szekeresV hu

/-- A function `V` that solves the equation of `v` for every `u > 0` is the package's
`Nat.szekeresV` on `(0, ∞)`. -/
theorem eq_szekeresV {V : ℝ → ℝ}
    (hV : ∀ u, 0 < u → 0 < V u ∧ V u = u * √(-V u ^ 2 / 2 - dilog (1 - Real.exp (V u))))
    {u : ℝ} (hu : 0 < u) : V u = Nat.szekeresV u :=
  (existsUnique_v hu).unique (hV u hu)
    ⟨Nat.szekeresV_pos hu, by
      rw [neg_sq_div_two_sub_dilog]
      exact Nat.szekeresV_eq hu⟩

/-- **Szekeres's formula** (Canfield 1997, Theorem (Szekeres)). Let `V u` be the positive solution
`v` of `v = u √(-v²/2 - Li₂(1 - e^v))` for every `u > 0`. For every `ε > 0` there are `C` and `M`
such that for all `m ≥ M` and `n ≥ m^(1/6)`, with `u = n/√m` and `v = V u`,
`q(m, n) = (f(u)/m) exp(√m g(u) + E)` for some `|E| ≤ C m^(-1/6+ε)`, where
`f(u) = v/(2^(3/2) π u) ⋅ (1 - (1 + u²/2) e^{-v})^(-1/2)` and `g(u) = 2v/u - u log(1 - e^{-v})`.

Proof: the package's `Nat.partitionNumberAtMost_szekeres`, proved by Canfield's argument (from the
recurrence of `q(m, n)`, an induction on `m` that controls the error of the formula), with the
departures that the package records; its `v` is this one (`eq_szekeresV`). -/
theorem szekeres {V : ℝ → ℝ}
    (hV : ∀ u, 0 < u → 0 < V u ∧ V u = u * √(-V u ^ 2 / 2 - dilog (1 - Real.exp (V u))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → (m : ℝ) ^ (1 / 6 : ℝ) ≤ n →
      ∃ E : ℝ, |E| ≤ C * (m : ℝ) ^ (-1 / 6 + ε) ∧
        (Nat.partitionNumberAtMost m n : ℝ) =
          V (n / √m) / (2 ^ (3 / 2 : ℝ) * π * (n / √m)) *
              (1 - (1 + (n / √m) ^ 2 / 2) * Real.exp (-V (n / √m))) ^ (-1 / 2 : ℝ) / m *
            Real.exp (√m * (2 * V (n / √m) / (n / √m) -
              (n / √m) * Real.log (1 - Real.exp (-V (n / √m)))) + E) := by
  obtain ⟨C, M, h⟩ := Nat.partitionNumberAtMost_szekeres hε
  refine ⟨C, max M 1, fun m n hm hn => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right M 1).trans hm
  have hn1 : (0 : ℝ) < n :=
    (Real.rpow_pos_of_pos (by linarith) _).trans_le hn
  have hu : 0 < (n : ℝ) / √m := div_pos hn1 (Real.sqrt_pos.2 (by linarith))
  obtain ⟨E, hE, hq⟩ := h m n ((le_max_left M 1).trans hm) hn
  refine ⟨E, hE, ?_⟩
  rw [hq, eq_szekeresV hV hu]
  rfl

end External.Szekeres1951
