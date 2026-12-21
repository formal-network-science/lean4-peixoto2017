# Fréchet: the convergence of regular finite Markov chains

## Source

M. Fréchet, *Méthodes des fonctions arbitraires. Théorie des événements en chaîne dans le cas d'un
nombre fini d'états possibles*, Paris, Gauthier-Villars, 1938 (Traité du calcul des probabilités
et de ses applications, tome I, fascicule III, second livre).

## Statement

A finite chain whose transition matrix `P` is regular (primitive: some power of `P` has all its
entries positive; equivalently, its states communicate and the lengths of the circuits of the
graph of its transitions of positive probability have greatest common divisor one) has its
`N`-step transition probabilities `(P^N)_{ij}` from any state `i` tend to `π_j`, where `π` is its
stationary law. [`External.Frechet1938.Convergence`](Basic.lean#L33) states this for every row-stochastic primitive
matrix on a finite nonempty set of states and every stationary law `π` of it.

## Status

Assumed, by the maintainer's decision, until a library that proves it can be required:
[`External.Frechet1938.Convergence`](Basic.lean#L33) is a proposition, not a theorem, and each statement that rests
on it takes it as an explicit hypothesis.

## Use in Peixoto 2017

The paper states that proposals with nonzero probability for every target group, with the
Metropolis-Hastings acceptance, "guarantee that hierarchical partitions are eventually sampled from
the correct posterior distribution" (Sec. VI), and cites no convergence theorem for it. The
statements that take [`External.Frechet1938.Convergence`](Basic.lean#L33) as their hypothesis `hconv` are:

- [`Peixoto2017.sec6_ergodic`](../../Asymptotics/Ergodicity.lean#L993): the Metropolis-Hastings chain on the labelled hierarchies whose
  proposal, on the labelled states with their own transition probabilities, is positive on every
  move converges to the posterior of Eq. (74);
- [`Peixoto2017.sec6_ergodic_printedChain_tendsto`](../../Asymptotics/Chain.lean#L909): the chain of Sec. VI as printed converges to
  the law proportional to the joint of one labelling, that is the posterior with the joint of a
  partition into `B` groups divided by `B!`;
- [`Peixoto2017.sec6_ergodic_corrected`](../../Asymptotics/Chain.lean#L2066): the corrected chain converges to the posterior at depth
  two.

In each, the chain's matrix is row-stochastic and primitive with the limit law as its stationary
law, and the convergence theorem gives that its `n`-step transition probabilities tend to that
law.
