module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Real.Lemmas
import MarkovChains.Convergence.Basic

/-! # Fréchet (1938): the convergence of regular finite Markov chains

M. Fréchet, *Méthodes des fonctions arbitraires. Théorie des événements en chaîne dans le cas d'un
nombre fini d'états possibles*, Paris, Gauthier-Villars, 1938 (Traité du calcul des probabilités
et de ses applications, tome I, fascicule III, second livre).

A finite chain whose transition matrix is regular (some power of it has all its entries positive)
has its `N`-step transition probabilities from any state converge to its stationary law.

The statement is the proposition `Convergence`, proved as `convergence` from
`MarkovChain.tendsto_pow_apply` of the package MarkovChains (lean4-markov-chains), by Doeblin's
contraction. -/

@[expose] public section

open Filter Topology

namespace External.Frechet1938

/-- **Fréchet's convergence theorem for regular finite chains** (Fréchet 1938): for a
row-stochastic matrix `P` on a finite nonempty set of states that is regular (primitive: some power
has all its entries positive; equivalently, irreducible with circuits of lengths of greatest common
divisor one) and a stationary law `π` of `P` (a probability vector with `π P = π`), the `N`-step
transition probabilities `(P ^ N) i j` tend to `π j`. Proved by `convergence`. -/
def Convergence : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ),
    P ∈ Matrix.rowStochastic ℝ S → P.IsPrimitive → ∀ {π : S → ℝ},
      ((∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1 ∧ Matrix.vecMul π P = π) →
        ∀ i j, Tendsto (fun N : ℕ ↦ (P ^ N) i j) atTop (𝓝 (π j))

/-- **Fréchet's convergence theorem for regular finite chains** (Fréchet 1938), the proposition
`Convergence`. It is `MarkovChain.tendsto_pow_apply` of the package MarkovChains, whose stationary
laws (`MarkovChain.IsStationary`) are the probability vectors `π` with `π P = π` of the statement.
It is used by `Peixoto2017.sec6_ergodic`, `Peixoto2017.sec6_ergodic_printedChain_tendsto` and
`Peixoto2017.sec6_ergodic_corrected`.

Proof, by Doeblin's contraction (`MarkovChain.tendsto_vecMul_pow_of_sum_eq_zero`): some power
`P ^ k` of the primitive matrix has all its entries at least some `δ > 0`, so it multiplies the sum
of the absolute values of a row vector of total mass zero by at most `1 - δ`. For the law `μ`
concentrated at `i`, the vector `μ - π` has total mass zero and `(μ - π) P ^ N = μ P ^ N - π`,
since `π` is stationary, so `(P ^ N) i j = (μ P ^ N) j` tends to `π j`. -/
theorem convergence : Convergence := by
  intro S _ _ _ P hP hprim π hπ i j
  exact MarkovChain.tendsto_pow_apply hP hprim hπ i j

end External.Frechet1938
