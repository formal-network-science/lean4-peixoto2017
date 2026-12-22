# Fréchet: the convergence of regular finite Markov chains

## Source

M. Fréchet, *Méthodes des fonctions arbitraires. Théorie des événements en chaîne dans le cas d'un
nombre fini d'états possibles*, Paris, Gauthier-Villars, 1938 (Traité du calcul des probabilités
et de ses applications, tome I, fascicule III, second livre). It is cited for the statement; the
proof is Doeblin's contraction (below).

## Statement

A finite chain whose transition matrix `P` is regular (primitive: some power of `P` has all its
entries positive; equivalently, its states communicate and the lengths of the circuits of the
graph of its transitions of positive probability have greatest common divisor one) has its
`N`-step transition probabilities `(P^N)_{ij}` from any state `i` tend to `π_j`, where `π` is its
stationary law. [`External.Frechet1938.Convergence`](Basic.lean#L32) states this for every row-stochastic primitive
matrix on a finite nonempty set of states and every stationary law `π` of it, and
[`External.Frechet1938.convergence`](Basic.lean#L49) proves it.

## Use in Peixoto 2017

The paper states that proposals with nonzero probability for every target group, with the
Metropolis-Hastings acceptance, "guarantee that hierarchical partitions are eventually sampled from
the correct posterior distribution" (Sec. VI), and cites no convergence theorem for it. The
statements whose proofs use [`External.Frechet1938.convergence`](Basic.lean#L49) are:

- [`Peixoto2017.sec6_ergodic`](../../Asymptotics/Ergodicity.lean#L994): the Metropolis-Hastings chain on the labelled hierarchies whose
  proposal, on the labelled states with their own transition probabilities, is positive on every
  move converges to the posterior of Eq. (74);
- [`Peixoto2017.sec6_ergodic_printedChain_tendsto`](../../Asymptotics/Chain.lean#L909): the chain of Sec. VI as printed converges to
  the law proportional to the joint of one labelling, that is the posterior with the joint of a
  partition into `B` groups divided by `B!`;
- [`Peixoto2017.sec6_ergodic_corrected`](../../Asymptotics/Chain.lean#L2064): the corrected chain converges to the posterior at depth
  two.

In each, the chain's matrix is row-stochastic and primitive with the limit law as its stationary
law, and the convergence theorem gives that its `n`-step transition probabilities tend to that
law.

## Proof

From the package MarkovChains: [`MarkovChain.tendsto_pow_apply`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Convergence/Basic.lean#L44), whose stationary laws
([`MarkovChain.IsStationary`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Basic.lean#L33)) are the probability vectors `π` with `π P = π` of the statement. Its
proof is Doeblin's contraction ([`MarkovChain.tendsto_vecMul_pow_of_sum_eq_zero`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Convergence/Contraction.lean#L45)): some power `P^k`
of a primitive matrix has all its entries at least some `δ > 0`, so it multiplies the sum of the
absolute values of a row vector of total mass zero by at most `1 - δ`. For the law `μ`
concentrated at `i`, the vector `μ - π` has total mass zero and `(μ - π) P^N = μ P^N - π`, since `π`
is stationary, so `(P^N)_{ij} = (μ P^N)_j` tends to `π_j`.
