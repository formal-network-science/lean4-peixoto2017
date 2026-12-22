# Szekeres: the number of partitions into at most `n` parts

## Source

G. Szekeres, *An asymptotic formula in the theory of partitions*, Quart. J. Math. Oxford (2) 2
(1951), 85-108, and *Some asymptotic formulae in the theory of partitions (II)*, Quart. J. Math.
Oxford (2) 4 (1953), 96-111. The statement is the one that E. R. Canfield proves in *From
recursions to asymptotics: on Szekeres' formula for the number of partitions*, Electron. J.
Combin. 4(2) (1997), R6, Theorem (Szekeres); Peixoto 2017 cites these papers together.

## Statement

Let `q(m, n)` be the number of partitions of `m` into at most `n` parts and `u = n/√m`. For every
`u > 0` the equation

`v = u √(-v²/2 - Li₂(1 - e^v))`, with `Li₂(z) = -∫₀^z log(1 - t)/t dt`,

has exactly one positive solution `v = v(u)` ([`External.Szekeres1951.existsUnique_v`](Basic.lean#L45)). With

`f(u) = v/(2^(3/2) π u) ⋅ (1 - (1 + u²/2) e^{-v})^(-1/2)`, `g(u) = 2v/u - u log(1 - e^{-v})`,

for every `ε > 0`, uniformly for `n ≥ m^(1/6)`,

`q(m, n) = (f(u)/m) exp(√m g(u) + O(m^(-1/6+ε)))` ([`External.Szekeres1951.szekeres`](Basic.lean#L68)).

The theorem takes `v` as any function that solves the equation for every `u > 0`
([`External.Szekeres1951.eq_szekeresV`](Basic.lean#L51): it is the package's [`Nat.szekeresV`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/Defs.lean#L85) on `(0, ∞)`).

## Use in Peixoto 2017

Eqs. (31)-(34) quote the formula, with the equation for `v` in this form, to compute `q(m, n)`
for large arguments in the prior of the degree counts (Eq. (29)); no derivation of the paper rests
on it. The paper's restatements are [`Peixoto2017.equation31`](../../Asymptotics/Equivalence.lean#L111) (the formula, with the error term of
the source), [`Peixoto2017.equation32`](../../Asymptotics/Equivalence.lean#L85) and [`Peixoto2017.equation33`](../../Asymptotics/Equivalence.lean#L94) (`f` and `g`) and
[`Peixoto2017.equation34`](../../Asymptotics/Equivalence.lean#L74) (the equation for `v`).

## Proof

From the package IntegerPartitions: [`Nat.existsUnique_szekeresV`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/Szekeres/Basic.lean#L81), by Canfield's Comment 19, and
[`Nat.partitionNumberAtMost_szekeres`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/Szekeres/Basic.lean#L159), by Canfield's argument (from the recurrence of `q(m, n)`, an
induction on `m` that controls the error of the formula), with the departures that the package
records: Comment 5 is applied at `M = m + C(n + 1, 2)`, which its count requires; the
error of the product expansion of Step 18 is `O(1/m)`, not the printed `O(u e^{-v}/m)`; part (iii)
of the Lemma of Step 21 is used additively, since dividing by `P(n, k₁)` makes the constants
circular; and Comments 17 to 20 treat `u ≥ ε₀`, where the text prints `u ≤ ε₀`. The package's `v`
solves the equation in the form `v = u √(Li₂(1 - e^{-v}))`, which is this one by Landen's identity
`Li₂(1 - e^v) + Li₂(1 - e^{-v}) = -v²/2` ([`Real.dilog_one_sub_exp_add_dilog_one_sub_exp_neg`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/Dilogarithm/Basic.lean#L203)).
