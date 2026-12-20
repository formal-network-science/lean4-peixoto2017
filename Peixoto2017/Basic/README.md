# General mathematics

The lemmas that the proofs of the paper's claims use and that say nothing about the paper or about
network science: inequalities, limits, sums and counts that Mathlib does not have. They are kept
apart from the paper's library so that it holds only the paper's mathematics, and so that they can
be contributed to Mathlib: each module extends one area of Mathlib and is filed under that area's
path, `Peixoto2017/Basic/<Area>/`, with its declarations in Mathlib's namespaces (`Real`, `Nat`,
`Finset`, `Fin`, `Stirling`, [`MeasureTheory`](MeasureTheory), `Matrix`, `ENNReal`) and named as Mathlib would name
them. They import only Mathlib and one another, never the paper's library or the libraries that
this repository requires.

- [`Algebra/`](Algebra): sums over the fibres of a map and over the pairs of `Fin B` (`BigOperators`),
  weighted geometric sums (`GeomSum`), and stars and bars for the functions to `ℕ` with a given
  sum (`Order/Antidiag`).
- [`Analysis/SpecialFunctions/`](Analysis/SpecialFunctions): inequalities for `e^x - 1` (`Exp`); inequalities for the
  logarithm and its limits at infinity (`Log`); the power `3/2` (`Pow`); bounds on `ln m!` and on
  the logarithm of a multiset coefficient from Stirling's formula (`Stirling`); and Stirling's
  formula at real arguments, through the log-convexity of `Γ` (`Gamma`).
- [`Data/`](Data): factorials, multinomial and multiset coefficients, with the bounds of the method of
  types (`Nat`); finite sets of natural numbers (`Finset`); a fixed point in `ℝ≥0∞` (`ENNReal`).
- `LinearAlgebra/Matrix`: an irreducible nonnegative matrix with a positive diagonal is primitive.
- `MeasureTheory/Integral`: an integral over `(0, ∞)` compared with a series, interval by interval,
  and a Gamma integral against an exponential density.
- [`Topology/`](Topology): sums of nonnegative real families over finite products, products and sigma types
  (`Algebra/InfiniteSum`); the maximizers of functions that converge uniformly on a compact set
  (`Compactness`).

Before adding a lemma, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`). A lemma that
a second repository of the collection needs moves to `NetworkScience/ForMathlib/` (lean4-netsci,
docs/CONVENTIONS.md, Section 4).
