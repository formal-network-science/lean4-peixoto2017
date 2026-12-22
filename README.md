# Peixoto 2017, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-peixoto2017/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-peixoto2017/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Tiago P. Peixoto (2017), "Nonparametric Bayesian inference of the
microcanonical stochastic block model", Physical Review E 95, 012317,
<https://doi.org/10.1103/PhysRevE.95.012317> (arXiv:1610.02703). It belongs to the hub
[lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection)
(Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The paper builds a stochastic block model whose parameters are hard constraints: a network is a
uniformly random pairing of half-edges with given degrees and given numbers of edges between
groups. Priors on the partition, the degrees and the edge counts, the last one a hierarchy of block
models, make the model nonparametric, so that the number of groups is inferred. The paper shows
that a canonical (Poisson) model, its parameters integrated against suitable priors, is the same
model, finds how many groups can be resolved (`√N` with flat priors, `N/ln N` with the
hierarchy), and gives a Markov chain to sample the posterior.

Every mathematical claim of the paper is formalized and proved, the claims on running times in a
model of computation that counts steps. The approximate claims are proved in precise forms with
explicit errors or limits, the approximation of the evidence (Sec. VII) as identities under the
forms of the posterior that it assumes, and the claims that are false as printed in corrected
form, most of them with a theorem that refutes the printed form. The results from prior work that
its derivations use are proved too, except the convergence theorem for regular finite chains (Fréchet
1938): the statements that the Markov chains of Sec. VI converge, [`sec6_ergodic`](Peixoto2017/Asymptotics/Ergodicity.lean#L993) among them,
are conditional on it, as the named hypothesis [`External.Frechet1938.Convergence`](Peixoto2017/External/Frechet1938/Basic.lean#L33). The results on
data (Sec. VIII) are not formalized ([`REPORT.md`](docs/Peixoto2017/REPORT.md), Section 9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Sec. II: the microcanonical model, Eqs. (1)-(3) | proved; the claim on multiple edges in its per-edge form, the printed form refuted (E1-E3) |
| Sec. III A-B: inference, the partition prior, Eqs. (4)-(23) | proved; Eq. (18) with explicit bounds |
| Sec. III C: the degree priors and `q(m, n)`, Eqs. (24)-(39) | proved; Eqs. (30), (37) corrected (E5, E7); the cited asymptotics (31)-(38) proved, Eq. (36) at its source's range (E6) |
| Sec. III D-E: the hierarchical model, Eqs. (40)-(45) | proved, with the levels read as in Eq. (43) (E8); the change of the joint under a move in `O(k_i)` steps for the moves that keep the number of groups, the printed claim refuted for a move into a new group (E9) |
| Sec. IV: ensemble equivalence, Eqs. (46)-(62) | proved; the limit of `ln Λ` at the fully random network corrected (E10) |
| Sec. V: how many groups, Eqs. (63)-(73) | proved; Eqs. (69)-(70) with `⟨k⟩ > 2` (E12), the variants `∝ √N` (E14), Eqs. (71)-(73) corrected (E15, E16) |
| Sec. VI: the algorithm, Eqs. (74)-(80) | proved; the claim that the chain samples the posterior (74) refuted, the law it samples proved, and the chain with the factor `B'!/B!` in the acceptance, which samples Eq. (74), proved (E17); the second equality of Eq. (75) refuted (E18); sweeps in `O(N + E)` steps and the proposals (80) in `O(k_i)`, for the moves that keep the number of groups (E9); the convergence of the chains conditional on Fréchet's theorem |
| Sec. VII: model comparison, Eqs. (81)-(96) | proved; Eqs. (90)-(96) as identities under the assumed form of the posterior, the Bethe form (91) on forests |
| Sec. VIII: empirical networks | not formalized (results on data) |
| Sec. IX: discussion | restates the earlier claims |
| Appendix A: degree distributions | proved; Eqs. (A5), (A11), (A14)-(A15) corrected and the condensate at degree `0` proved (E21-E23, E25) |
| Appendix B: directed networks | proved; Eq. (B5) corrected (E24) |
| graph-tool, beyond the paper | its description lengths are minus the logarithms of the paper's joints |

## Main results

The theorems marked ★ are in the Challenge,
[`palomar/Peixoto2017/Challenge.lean`](palomar/Peixoto2017/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Eqs. (1)-(3) | [`equation1`](Peixoto2017/Model.lean#L70) ★, [`equation2`](Peixoto2017/Model.lean#L78) ★, [`equation3`](Peixoto2017/Model.lean#L240) ★, [`equation3_hasSum`](Peixoto2017/Model.lean#L271) ★ | the likelihood of a uniformly random pairing with block counts `e` is `Ξ(A)/Ω(e)` on the networks that meet the constraints, and is a probability distribution |
| Eqs. (7)-(10) | [`equation7`](Peixoto2017/Inference.lean#L54) ★ | summed over the degrees and the edge counts, the joint is its value at `k̂(A)`, `ê(A, b)` |
| Eqs. (19), (23) | [`equation19`](Peixoto2017/PartitionPrior.lean#L236) ★, [`equation23_sum`](Peixoto2017/PartitionPrior.lean#L597) ★ | the canonical partition prior integrates to the microcanonical one; the prior of partitions into nonempty groups sums to `1` |
| Eqs. (24)-(29) | [`degreePrior_hasSum`](Peixoto2017/DegreePrior.lean#L666) ★, [`equation29`](Peixoto2017/DegreePrior.lean#L366) ★ | the three degree priors are distributions; `q(m, n)` counts the degree counts of `n` nodes |
| Eqs. (30), (37) | [`equation30`](Peixoto2017/DegreePrior.lean#L439) ★, [`equation30_boundary`](Peixoto2017/DegreePrior.lean#L449) ★, [`equation37`](Peixoto2017/DegreePrior.lean#L482) ★ | the recurrence of `q(m, n)` with `q(0, n) = 1`; Euler's recurrence over all `k ≠ 0` |
| Eqs. (4), (40), (44) | [`equation4_hasSum`](Peixoto2017/Hierarchy.lean#L588) ★, [`equation40_hasSum`](Peixoto2017/Hierarchy.lean#L228) ★, [`equation44_hasSum`](Peixoto2017/Hierarchy.lean#L625) ★ | the edge prior (40) and the flat and hierarchical models are probability distributions |
| Sec. III D | [`sec3d_telescope`](Peixoto2017/Hierarchy.lean#L662) ★, [`sec3d_oneLevel`](Peixoto2017/Hierarchy.lean#L672) ★, [`sec3d_oneGroup`](Peixoto2017/Hierarchy.lean#L680) ★ | the configuration model at every level telescopes; one level above the groups gives the flat model times `1/B` |
| Eq. (18) | [`equation18`](Peixoto2017/Asymptotics/Model.lean#L1326) | `-N H(n) - (B - 1) ln(N + 1) ≤ ln P(b, n \| B) ≤ -N H(n)` |
| Eq. (39) | [`equation39_bigO`](Peixoto2017/Asymptotics/Model.lean#L2709), [`equation39`](Peixoto2017/Asymptotics/Model.lean#L2724) | for `e_r ≤ c n_r`, the logarithm of the conditioned degree prior is `-∑_r n_r H(η_r)` within `K ∑_r √n_r`, with `K` depending only on `c`, by the paper's route through Eq. (38); within `(π√(2c/3) + 1) ∑_r √n_r` by the elementary bound `p(m) ≤ e^{π√(2m/3)}` |
| Eqs. (51), (55), (56) | [`equation51`](Peixoto2017/Equivalence.lean#L550) ★, [`equation55`](Peixoto2017/Equivalence.lean#L624) ★, [`equation56`](Peixoto2017/Equivalence.lean#L725) ★ | the canonical marginal likelihoods; option 2 is the microcanonical model with a geometric prior on the edge counts |
| Eq. (68) | [`equation68`](Peixoto2017/Asymptotics/Resolution.lean#L1416), [`equation68_sharp`](Peixoto2017/Asymptotics/Resolution.lean#L1365) | the planted log-joint, with an explicit error, uniformly in the number of groups `q ≤ N/2` |
| Eqs. (69)-(70) | [`equation69`](Peixoto2017/Asymptotics/Resolution.lean#L1919), [`sec5_sqrtN`](Peixoto2017/Asymptotics/Resolution.lean#L2129) | every maximizer satisfies `q*/√N → x(⟨k⟩)`, and `B* = min(B, x(⟨k⟩)√N)` asymptotically |
| Sec. V, variants | [`sec5_variants_canonical51`](Peixoto2017/Asymptotics/Resolution.lean#L2978), [`sec5_variants_canonical55`](Peixoto2017/Asymptotics/Resolution.lean#L3010) | the canonical models also have `B_max ∝ √N` |
| Eq. (73) | [`equation73`](Peixoto2017/Asymptotics/Resolution.lean#L4801) | with the uniform hierarchy, `q* ln N/N → (σ - 1)(⟨k⟩ - 2)/(2σ)` |
| Eqs. (75)-(76) | [`equation75`](Peixoto2017/Sampling.lean#L101), [`sec6_levelConditional`](Peixoto2017/Sampling.lean#L568), [`sec6_bottomConditional`](Peixoto2017/Sampling.lean#L614) | the posterior factorizes by levels, and each level given the others is proportional to `P(e_{l-1} \| e_l, b_l) P(b_l)` |
| Sec. VI | [`sec6_detailedBalance`](Peixoto2017/Sampling.lean#L642) ★, [`equation80_sum`](Peixoto2017/Sampling.lean#L689) ★, [`equation80_pos`](Peixoto2017/Sampling.lean#L700) ★, [`sec6_steps`](Peixoto2017/Sampling.lean#L712) ★ | Metropolis-Hastings detailed balance; the proposal (80) and the procedure that samples it |
| Sec. VI | [`sec6_constraint`](Peixoto2017/Asymptotics/Ergodicity.lean#L604), [`sec6_ergodic`](Peixoto2017/Asymptotics/Ergodicity.lean#L993) | the constrained moves join any two hierarchies; the chain whose acceptance uses the probabilities of the labelled moves converges to the posterior (under Fréchet's theorem) |
| Sec. VI | [`sec6_ergodic_printedChain`](Peixoto2017/Asymptotics/Chain.lean#L749), [`oneLabellingLaw_eq`](Peixoto2017/Asymptotics/Chain.lean#L732), [`sec6_ergodic_corrected`](Peixoto2017/Asymptotics/Chain.lean#L2066) | the chain as printed is reversible with respect to Eq. (74) with the partition prior divided by `B!`; with the factor `B'!/B!` in the acceptance it converges to Eq. (74) (under Fréchet's theorem) |
| Secs. III E, VI, running times | [`sec3e_moveDelta_correct`](Peixoto2017/Costs.lean#L1487), [`sec3e_moveDelta_steps`](Peixoto2017/Costs.lean#L1516), [`sec6_sweep_steps`](Peixoto2017/Costs.lean#L3167), [`sec6_drawEq80_law`](Peixoto2017/Costs.lean#L3774) | for the moves that keep the number of groups, the change of the log-joint takes at most `8(k_i + 1)` steps and a sweep at most `21(N + E)`, whatever `B`; the proposal (80) is drawn in at most seven steps, with its law |
| Eqs. (84)-(86) | [`equation84`](Peixoto2017/Comparison.lean#L163) ★, [`equation84_tsum`](Peixoto2017/Comparison.lean#L141) | the log-evidence is the average log-joint plus the posterior entropy |
| Eqs. (91), (94)-(95) | [`equation91`](Peixoto2017/Evidence.lean#L710), [`equation95`](Peixoto2017/Evidence.lean#L744), [`equation94`](Peixoto2017/Evidence.lean#L974) | on a forest, the Bethe form of consistent marginals is a distribution with entropy `H_1`; Eq. (94) holds with equality when the posterior has the assumed form |
| Eqs. (A13), (A15) | [`equationA13`](Peixoto2017/Asymptotics/AppendixA.lean#L1410), [`equationA15`](Peixoto2017/Asymptotics/AppendixA.lean#L1601) | the Bose-Einstein profile, and `⟨k²⟩ ~ 2ζ(3)(⟨k⟩/ζ(2))^{3/2}√N` |
| Eqs. (B1), (B5) | [`equationB1`](Peixoto2017/AppendixB.lean#L375), [`equationB5_hasSum`](Peixoto2017/AppendixB.lean#L758) | the directed likelihood; the directed degree prior with separate in- and out-degree counts |
| graph-tool | `GraphTool.flatEntropy_eq_neg_log_flatJoint`, `GraphTool.nestedEntropy_eq_neg_log_nestedJoint` | graph-tool's description lengths are `-ln` of the joints of Eqs. (4) and (44) |

The claims in running text are named by the labels of
[`paper_routes.tsv`](docs/Peixoto2017/paper_routes.tsv), and every result with its dependencies is
in [`REPORT.md`](docs/Peixoto2017/REPORT.md), Section 8.

## The assumed convergence theorem

The paper states that positive proposals with the Metropolis-Hastings acceptance "guarantee that
hierarchical partitions are eventually sampled from the correct posterior distribution". The
formalization proves, for the chain on the labelled hierarchies whose acceptance uses the
probabilities of the labelled moves ([`sec6_ergodic`](Peixoto2017/Asymptotics/Ergodicity.lean#L993)), that its matrix is row-stochastic, irreducible
under the paper's constrained moves, aperiodic and in detailed balance with the posterior. With the
printed acceptance, which takes the probabilities of Eqs. (79)-(80), the chain is in detailed
balance with another law (E17). The convergence of the powers of these matrices is the classical
theorem for regular finite chains, which [`sec6_ergodic`](Peixoto2017/Asymptotics/Ergodicity.lean#L993) and the statements of convergence of E17
take as the hypothesis [`External.Frechet1938.Convergence`](Peixoto2017/External/Frechet1938/Basic.lean#L33), by the maintainer's decision. It is a hypothesis of
these statements, not an axiom, and is discharged once a library proves the theorem; a short route
for these reversible chains is in [`REPORT.md`](docs/Peixoto2017/REPORT.md), Section 11.

## What the audit found

| | Finding |
| --- | --- |
| E16 | The constant of `B_max = c N/ln N` for the hierarchical prior, Eq. (73), is `(σ - 1)(⟨k⟩ - 2)/(2σ)`, not `(σ - 1)(⟨k⟩ - 2)/(σ(σ + 1))`: at the maximizer the partition priors of the upper levels lead the cost of the hierarchy |
| E14 | The canonical variants have `B_max ∝ √N`, not `√(N/ln N)` |
| E17 | The Markov chain of Sec. VI, as printed, does not sample the posterior (74), a law on labelled partitions: it samples the unlabelled partitions with the law of Eq. (74) whose partition prior is divided by `B!` (for two nodes joined by one edge, without degree correction, the partition into two groups has probability `1/7`, against `1/4` under Eq. (74)); the factor `B'!/B!` in the acceptance makes it sample Eq. (74) |
| E18 | The second equality of Eq. (75), the posterior as a product of per-level posteriors, is false; the per-level conditionals the algorithm uses are right |
| E9 | A move into a new group, which the sampler proposes, changes at least `B_2 - 1` factors of the joint when the multigraph of level 2 is dense, whatever `k_i`: the `O(k_i)` cost of a move, and the `O(E)` sweep built on it, hold for the moves that keep the number of groups |
| E10 | At the fully random network `ln Λ ≈ -B (ln 2 - 1/2)`, not `-B ln 2`; option 1 is still favoured |
| E6 | Eq. (36) is stated "as long as `n ≫ √m`" and fails at `n = c√m`; it holds in the window of Erdős and Lehner's theorem |
| E5, E7 | The boundary conditions of the recurrence (30) give `q(2, 2) = 1`; Euler's recurrence (37) needs all `k ≠ 0` |
| E1 | The probability of a multiple edge does not vanish (about `0.865` for `3`-regular degrees); the expected number per edge does |
| E8 | The level indices of the hierarchy are inconsistent, and `L = 1` gives the flat joint times `1/B` |
| E21, E23 | In Appendix A the integrals miss the nodes of degree `0`, which carry almost all the nodes, and Eqs. (A14)-(A15) are off by a factor `4`; the results for degrees `k ≥ 1` stand |
| E24 | The directed conditioned prior (B4)-(B5) is not normalized |
| E2, E3, E12 | Missing hypotheses: bounded degrees and conditions on the groups for the rate of multiple edges, `⟨k⟩ > 2` for Eqs. (69)-(70) |

The full list is in [`REPORT.md`](docs/Peixoto2017/REPORT.md), Sections 3-5. The proofs follow the
paper's derivations, except where its step is wrong or unproved
([`REPORT.md`](docs/Peixoto2017/REPORT.md), Section 7). Among these is Eq. (39), which the paper
reads off Eqs. (36) and (38): the source of Eq. (36) proves it in a window that excludes groups
with `e_r ∝ n_r`, and the proof uses `q(m, n) ≤ p(m)`, the inequality that Eq. (36) refines, with
Eq. (38).

## Trust

- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of
  the libraries it requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that
  the paper's derivation cites; the differences, with their reasons, are in
  [`route_differences.tsv`](docs/Peixoto2017/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa.
- The statements, the proofs, the findings and the account of the literature were checked against
  the TeX source and the cited sources by AI reviews independent of their writing. No person has
  reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | Stirling's formula, the Gamma function, the pentagonal number theorem, measure theory and the integrals |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`) | the multigraphs and their block counts; the count of pairings of half-edges by class pairs (Eqs. (1)-(3)); the numbers of multigraphs and directed multigraphs with given block counts (Peixoto 2012, Eqs. (42), (B2)); the Dirichlet integral; the multinomial count of words |
| [lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection) (`NetSciCommunityDetection`) | the library of the hub, which every paper of the hub requires |
| [lean4-netsci-sbm](https://github.com/formal-network-science/lean4-netsci-sbm) (`NetSciSbm`) | the library of the family of the stochastic block model: the factorization of the Poisson likelihood (Eq. (46)), and the Dirichlet integral on the product of the simplices of the groups (Eqs. (50), (51), (54), (55)) |
| [lean4-integer-partitions](https://github.com/vltanh/lean4-integer-partitions) (`IntegerPartitions`) | the recurrence of `q(m, n)`, Euler's recurrence, the bound `p(m) ≤ e^{π√(2m/3)}`, the dilogarithm, Szekeres's formula (by Canfield's proof), the theorems of Erdős and Lehner (by their proofs) and the Hardy-Ramanujan formula (by Flajolet and Sedgewick's saddle-point method) |

## Palomar

The submission is in [`palomar/Peixoto2017/`](palomar/Peixoto2017):
[`Challenge.lean`](palomar/Peixoto2017/Challenge.lean) states the theorems of record in Mathlib's
vocabulary, [`Solution.lean`](palomar/Peixoto2017/Solution.lean) proves them from the library, and
[`comparator.json`](palomar/Peixoto2017/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Peixoto2017/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Peixoto2017/`](Peixoto2017) | the paper's library: `Defs` (the definitions of the Challenge), `Bridges`, `Model`, `Inference`, `PartitionPrior`, `DegreePrior`, [`Hierarchy`](palomar/Peixoto2017/Challenge.lean#L243), `Equivalence`, `Resolution`, `Sampling`, `Comparison`, `Evidence` (the approximation of the evidence), [`Costed`](Peixoto2017/Costed.lean#L19) and `Costs` (the running times), `AppendixA`, `AppendixB`, `GraphTool`, and the approximate claims in `Asymptotics/` |
| [`Peixoto2017/Basic/`](Peixoto2017/Basic) | general mathematics, in Mathlib's namespaces |
| [`Peixoto2017/External/`](Peixoto2017/External) | the cited results: Szekeres, Erdős and Lehner, Hardy and Ramanujan, and Fréchet's theorem as a hypothesis |
| [`palomar/Peixoto2017/`](palomar/Peixoto2017) | the Palomar submission |
| [`docs/Peixoto2017/`](docs/Peixoto2017) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- The paper in the literature: [`REPORT.md`](docs/Peixoto2017/REPORT.md), Section 10; what could
  come next: Section 11.
- Written by Claude Code (Claude Opus 5.5) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Peixoto2017/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
