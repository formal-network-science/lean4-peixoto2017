module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Fréchet (1938): the convergence of regular finite Markov chains

M. Fréchet, *Méthodes des fonctions arbitraires. Théorie des événements en chaîne dans le cas d'un
nombre fini d'états possibles*, Paris, Gauthier-Villars, 1938 (Traité du calcul des probabilités
et de ses applications, tome I, fascicule III, second livre).

A finite chain whose transition matrix is regular (some power of it has all its entries positive)
has its `N`-step transition probabilities from any state converge to its stationary law.

The statement is the proposition `Convergence`, which the results that rest on it take as a
hypothesis: it is assumed, by the maintainer's decision, until a library that proves it can be
required. -/

@[expose] public section

open Filter Topology

namespace External.Frechet1938

/-- **Fréchet's convergence theorem for regular finite chains** (Fréchet 1938): for a
row-stochastic matrix `P` on a finite nonempty set of states that is regular (primitive: some power
has all its entries positive; equivalently, irreducible with circuits of lengths of greatest common
divisor one) and a stationary law `π` of `P` (a probability vector with `π P = π`), the `N`-step
transition probabilities `(P ^ N) i j` tend to `π j`. A proposition, taken as a hypothesis by
`Peixoto2017.sec6_ergodic`, `Peixoto2017.sec6_ergodic_printedChain_tendsto` and
`Peixoto2017.sec6_ergodic_corrected`. -/
def Convergence : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ),
    P ∈ Matrix.rowStochastic ℝ S → P.IsPrimitive → ∀ {π : S → ℝ},
      ((∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1 ∧ Matrix.vecMul π P = π) →
        ∀ i j, Tendsto (fun N : ℕ ↦ (P ^ N) i j) atTop (𝓝 (π j))

end External.Frechet1938
