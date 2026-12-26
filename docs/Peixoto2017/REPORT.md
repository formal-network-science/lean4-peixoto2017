# Audit of the paper and the formalization

Paper: T. P. Peixoto, *Nonparametric Bayesian inference of the microcanonical stochastic block
model*, Phys. Rev. E 95, 012317 (2017), arXiv:1610.02703v4. The audit was made against the arXiv
LaTeX source of that version; every finding below is also in the published article, against
which the formulas involved were checked. Section, result and equation numbers are the paper's,
(1)-(96), (A1)-(A16) and (B1)-(B7). The paper has no theorem environments: its claims are
equations and sentences of running text, named by the labels of
[`paper_routes.tsv`](paper_routes.tsv) (the TeX labels where the source has them). "l." refers to
the lines of the TeX source of v4.

Status of the formalization:

- Every mathematical claim of the paper is stated and proved: the microcanonical model and its
  pairing counts (Sec. II), the priors and their normalizations, the hierarchical model and its
  relation to the flat one (Sec. III), the canonical marginal likelihoods and their relation to the
  microcanonical model (Sec. IV), the resolution limits (Sec. V), the factorization of the
  posterior, the Metropolis-Hastings chain and its proposals (Sec. VI), the decomposition of the
  evidence and the exact content of its approximation (Sec. VII), the claims on running times
  (Secs. III C, III E, IV and VI), in a model of computation that counts steps, and the degree
  distributions and directed variants of the appendices. Each approximate claim ("≈",
  "approaches", "∼") is stated in a precise form, with explicit errors or as a limit, and the
  approximations of the evidence as identities under the forms of the posterior that they assume
  (Section 6). Section 9 lists what is not formalized: the empirical results and the statements
  without mathematical content.
- Every result from prior work that the proofs use is proved (Section 2):
  - the asymptotics of restricted partitions (Szekeres's formula by Canfield's proof, the theorems
    of Erdős and Lehner on few parts and on the number of parts by their own proofs, the
    Hardy-Ramanujan formula by Flajolet and Sedgewick's saddle-point method), in the package
    IntegerPartitions, restated in [`Peixoto2017/External/`](../../Peixoto2017/External);
  - Peixoto (2012)'s count of the multigraphs with given block counts, in the root library of the
    collection, `NetworkScience`;
  - the marginal likelihood that the paper takes from Newman and Reinert (2016), in this library;
  - the convergence theorem for regular finite Markov chains (Fréchet 1938), which the paper uses
    without citing it, in the package MarkovChains by Doeblin's contraction, restated as
    [`External.Frechet1938.convergence`](../../Peixoto2017/External/Frechet1938/Basic.lean#L49).
- The statements that a chain of Sec. VI converges rest on Fréchet's theorem, and nothing else
  uses it:
  - [`sec6_ergodic`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L949), for the chain on the labelled hierarchies whose acceptance uses the
    probabilities of the labelled moves, which converges to the posterior (74);
  - [`sec6_ergodic_printedChain_tendsto`](../../Peixoto2017/Asymptotics/Chain.lean#L907), for the chain as printed, which converges to another law
    (E17);
  - [`sec6_ergodic_corrected`](../../Peixoto2017/Asymptotics/Chain.lean#L2065), for the chain with the corrected acceptance of E17, which converges to
    the posterior.
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that
  every declaration of the library, and of the libraries it requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and writes the routes that
  [`scripts/route_check.py`](../../scripts/route_check.py) compares with the paper's derivations (Section 8).
- The Challenge, [`palomar/Peixoto2017/Challenge.lean`](../../palomar/Peixoto2017/Challenge.lean), restates in Mathlib's vocabulary the exact
  results of Secs. II-IV and VI-VII: the likelihood (1)-(3), the collapse of the joint (7)-(10),
  the normalizations of the priors and of the flat and hierarchical models, Eqs. (19), (29),
  (30), (37), the levels of Sec. III D, the canonical marginals (51), (55), (56), detailed balance,
  the proposal (80) and Eq. (84). Comparator accepts the Solution, with Lean's kernel and NanoDa.
- The statements of the paper that are false as printed are formalized in corrected form
  (Section 6, second list), most of them with a theorem that refutes the printed form; for E1, E2,
  E6, E8, E9, E10, E14, E16, E17, E18 and E24, the corrected form and the refutation are the
  maintainer's decision.
- The proofs follow the paper's derivations, with the departures of Section 7: each replaces a
  step of the paper that is wrong or unproved (E4, E5, E16, E18, E20, E21, E22) or, in Eq. (39), the
  paper's use of Eq. (36) at `n` proportional to `m`, outside the window where its source proves
  it (E6), by `q(m, n) ≤ p(m)`.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E1: "the probability of multiple edges will decrease with 1/N" is false read as a probability. E5: the boundary conditions of Eq. (30) give `q(2, 2) = 1`. E6: Eq. (36) is stated "as long as `n ≫ √m`", outside the window of the theorem it quotes, and fails at `n = c√m`. E7: Euler's recurrence (37) runs over `k > 0` only. E8: the indices of the levels of the hierarchy are inconsistent, and `L = 1` does not give the flat model. E9: the change of the joint under a move of one node involves `O(k_i)` terms, independently of `B_1`, only for the moves that keep the number of groups; a move into a new group, which the sampler of Sec. VI proposes, changes at least `B_2 - 1` factors of level 2 when the multigraph of level 2 is dense, whatever `k_i`, and the bound `O(E)` on a sweep of Sec. VI, derived from it, fails as a bound on every sweep. E10: at the fully random network `ln Λ` is `-B (ln 2 - 1/2) + O(1)`, not `-B ln 2`. E13: the cost `(B²/2) ln E` of the edge prior holds for `ln B = o(ln E)`, not "for `B² ≫ E`". E14: the canonical variants have `B_max ∝ √N`, not `√(N/ln N)`. E15: Eq. (71) has `2Eσ^l/B` for `Eσ^l/B` and omits the factors `1/B_{l-1}`. E16: the leading form of `ln P(e)` before Eq. (72) and the constant of Eq. (73) are wrong; the constant is `(σ - 1)(⟨k⟩ - 2)/(2σ)`. E17: the chain of Eqs. (77)-(80), as printed, does not sample the posterior (74) but the unlabelled partitions with the joint of one labelling, Eq. (74) with the partition prior divided by `B!`; with the factor `B'!/B!` in the acceptance it samples Eq. (74). E18: the second equality of Eq. (75) is false. E21: replacing the sums of Eqs. (A9)-(A10) by integrals drops the nodes of degree `0`, which carry almost all the nodes; the solution for `λ` is wrong, the results for degrees `k ≥ 1` stand. E22: Eq. (A11) is solved as `e^{-λ} = 1 - exp(-N/μ)` for `1 - exp(-Nμ)`. E23: Eqs. (A14)-(A15) are off by a factor `4`. E24: the directed conditioned prior (B4)-(B5) is not normalized |
| Gaps | E4: the approach of the degree law under Eq. (26) to the geometric law is asserted, not shown. E20: the saddle point of Eq. (A1) is not shown to be the maximum, and the Lagrangian has no multiplier for the normalization |
| Missing hypotheses | E2: the per-edge rate of multiple edges needs bounded degrees (or `∑ k_i(k_i - 1) = O(E)`), not only `E ∝ N`. E3: with more than one group it needs assumptions on the groups. E11: the rescaling of Sec. V needs `q` to divide `B`. E12: Eqs. (69)-(70) need `⟨k⟩ > 2`. E19: the proposal (80) needs `k_i > 0` |
| Redundant hypotheses | Section 5: `B ≫ 1` and `N ≫ B` in Sec. V, `B ≪ N` and large groups in Eq. (18), `n_r ≫ 1` in Eq. (39), `B ≫ 1` in the threshold of Sec. IV, `N ≫ B²` in Eq. (60) |
| Use of cited results | E1: the configuration model of Bollobás (1980) does not have the vanishing probability of multiple edges that the paper attributes to it. E6: Erdős and Lehner's limit law is stated outside its window. E17: the Metropolis-Hastings criterion of Metropolis et al. (1953) and Hastings (1970) is applied with the probabilities of moves between unlabelled partitions, for a target on labelled ones. E25: Erdős and Lehner's `n!` is misprinted `m!`. Every other citation is used correctly (Section 2) |
| Typos | E25 |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

The results of Szekeres, of Erdős and Lehner and of Hardy and Ramanujan are restated in
[`Peixoto2017/External/`](../../Peixoto2017/External) in their sources' terms and proved from the package IntegerPartitions,
each by the argument named in the last column; the package records where its proofs depart from
their sources. Fréchet's convergence theorem for regular finite chains is restated there too, and
proved from the package MarkovChains. The last rows are the results from prior work that the
libraries this repository requires prove, or that this library proves where the paper uses them.

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| Szekeres's formula for `q(m, n)`, uniformly for `n ≥ m^{1/6}`, and the uniqueness of `v(u)` | Eqs. (31)-(34), to compute `q(m, n)` for large arguments; no derivation rests on it | Szekeres (1951, 1953); Canfield (1996), Theorem | [`External.Szekeres1951.szekeres`](../../Peixoto2017/External/Szekeres1951/Basic.lean#L68), [`External.Szekeres1951.existsUnique_v`](../../Peixoto2017/External/Szekeres1951/Basic.lean#L45) | Canfield's proof ([`Nat.partitionNumberAtMost_szekeres`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/Szekeres/Basic.lean#L159), [`Nat.existsUnique_szekeresV`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/Szekeres/Basic.lean#L81)) |
| Partitions into few parts, `q(m, n) ~ C(m - 1, n - 1)/n!` for `n = o(m^{1/3})` | Eq. (35), to compute `q(m, n)` | Erdős and Lehner (1941), (1.5) and Theorem 4.1 | [`External.ErdosLehner1941.fewParts`](../../Peixoto2017/External/ErdosLehner1941/Basic.lean#L39) | the source's proof, Lemmas 4.2 to 4.5, with Canfield's count of compositions with a repeated part ([`Nat.erdosLehner_fewParts`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/ErdosLehner/FewParts.lean#L332)) |
| The limit law of the number of parts | Eq. (36), used in Eq. (39) | Erdős and Lehner (1941), Theorem 1.1 | [`External.ErdosLehner1941.limitLaw`](../../Peixoto2017/External/ErdosLehner1941/Basic.lean#L53) | the source's proof: a sieve over the parts larger than `n`, Bonferroni's inequalities, the Hardy-Ramanujan formula ([`Nat.tendsto_partitionNumberAtMost_div_partitionNumber`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/ErdosLehner/LimitLaw.lean#L89)) |
| The Hardy-Ramanujan formula `p(m) ~ e^{π√(2m/3)}/(4√3 m)` | Eq. (38), used in Eq. (39) | Hardy and Ramanujan (1918), (1.41) | [`External.HardyRamanujan1918.partitionNumber_isEquivalent`](../../Peixoto2017/External/HardyRamanujan1918/Basic.lean#L32) | Flajolet and Sedgewick's saddle-point method (2009, Section VIII.6), not Hardy and Ramanujan's ([`Nat.isEquivalent_partitionNumber`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/HardyRamanujan/Basic.lean#L160)) |
| A finite Markov chain with a primitive (regular) transition matrix `P` has `(P^n)_{ij} → π_j` for its stationary law `π` | Sec. VI, l.1295-1299: positive proposals and the Metropolis-Hastings acceptance "are sufficient to guarantee that hierarchical partitions are eventually sampled from the correct posterior distribution" (the paper cites only Metropolis et al. 1953 and Hastings 1970); the convergence of the chains of Sec. VI and of E17 | Fréchet (1938) | [`External.Frechet1938.convergence`](../../Peixoto2017/External/Frechet1938/Basic.lean#L49) | Doeblin's contraction ([`MarkovChain.tendsto_pow_apply`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Convergence/Basic.lean#L44)) |
| The numbers of multigraphs and of directed multigraphs with given block counts | Eq. (42) ("basic enumeration"), and Eq. (40) as its case of one group; Eq. (B2) | Peixoto (2012), Eqs. (22)-(23) and (27) | [`NetworkScience.Multigraph.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Count/Multigraphs.lean#L61), [`NetworkScience.Multigraph.Directed.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Count/Directed.lean#L73) (lean4-netsci-sbm), through [`equation42_card`](../../Peixoto2017/Hierarchy.lean#L93) | Peixoto (2012)'s enumeration, formalized in `NetSciSbm.Count` |
| The marginal likelihood of option 1 | Eq. (51), "as computed in" the source | Newman and Reinert (2016) | [`equation51`](../../Peixoto2017/Equivalence.lean#L555), in this library | Eq. (46), Gamma integrals in the `λ_rs` and Dirichlet integrals on the simplices of the groups; the paper performs "the same integral" for Eq. (55), [`equation55`](../../Peixoto2017/Equivalence.lean#L629) |

The paper uses each of these through its statement: Eq. (39) uses Eqs. (36) and (38) only to bound
`ln q(e_r, n_r)` by `O(√n_r)`, which the formalization obtains from `q(m, n) ≤ p(m)` and Eq. (38)
([`equation39_log_q_bigO`](../../Peixoto2017/Asymptotics/Model.lean#L2385)), without Eq. (36) (Section 7). The forms with explicit constants obtain
it from the elementary bound `p(m) ≤ e^{π√(2m/3)}` ([`Nat.partitionNumberAtMost_le_exp`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/UpperBound/Basic.lean#L207), in
[`equation39_log_q`](../../Peixoto2017/Asymptotics/Model.lean#L2464)).

[`External.Frechet1938.Convergence`](../../Peixoto2017/External/Frechet1938/Basic.lean#L32) states Fréchet's theorem for every row-stochastic primitive
matrix on a finite nonempty set of states and every stationary law of it: a primitive stochastic
matrix has a unique stationary law, and its powers converge to the matrix whose rows are that law.
The source itself could not be read; the statement was compared with the standard form of the
theorem (Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, 2nd ed., 2017, Theorem 4.9),
and Fréchet is cited for it. [`External.Frechet1938.convergence`](../../Peixoto2017/External/Frechet1938/Basic.lean#L49) proves it from
[`MarkovChain.tendsto_pow_apply`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Convergence/Basic.lean#L44) of MarkovChains, whose stationary laws are the same probability
vectors. That proof is Doeblin's contraction ([`MarkovChain.tendsto_vecMul_pow_of_sum_eq_zero`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Convergence/Contraction.lean#L45)):
some power of a primitive stochastic matrix has all its entries at least some `δ > 0`, so it
multiplies the sum of the absolute values of a vector of total mass zero by at most `1 - δ`, and
the law after `n` steps minus the stationary law is such a vector times `P^n`. The chains of
Sec. VI meet its hypotheses. For the chain of [`sec6_ergodic`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L949), on the labelled
hierarchies with the acceptance that uses the probabilities of the labelled moves, the matrix is
row-stochastic, irreducible ([`sec6_constraint`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L607)), with a positive diagonal, hence primitive
([`sec6_ergodic_primitive`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L906)), and the posterior is a stationary law by detailed balance
([`sec6_ergodic_stationary`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L914)). For the chain as printed and the corrected chain of E17 the same steps
give their own stationary laws ([`sec6_ergodic_printedChain`](../../Peixoto2017/Asymptotics/Chain.lean#L747), [`sec6_ergodic_correctedChain`](../../Peixoto2017/Asymptotics/Chain.lean#L2033)), and
for the chain as printed this law is not the posterior.

The model of Sec. II is the configuration model (the paper cites Bollobás 1980 and Fosdick et al.
2016) with the pairings constrained by the block counts, and Eq. (46) is the canonical DC-SBM of
Karrer and Newman (2011). The paper restates both, and the formalization defines them as printed
([`likelihood`](../../palomar/Peixoto2017/Challenge.lean#L156), the law of the multigraph of a uniformly random pairing; [`canonicalLikelihood`](../../palomar/Peixoto2017/Challenge.lean#L290)) and
proves the second line of Eq. (46) by the factorization of the Poisson likelihood in NetSciSbm,
the library of the family of the stochastic block model ([`NetSciSbm.poissonLikelihood_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Likelihood/Poisson.lean#L150), through
[`canonicalLikelihood_eq_poissonLikelihood`](../../Peixoto2017/Bridges.lean#L193)); no theorem of these sources is used. The limit of the probability that a configuration is simple,
which bears on E1, is cited in the docstring of [`sec2_multiedge_cubic`](../../Peixoto2017/Asymptotics/Model.lean#L871) and not used by any proof.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The pairings of half-edges with given numbers of pairs between classes number `∏_x d_x! / (∏_{x<y} M_xy! ∏_x M_xx!!)` | Eqs. (1)-(3) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) (lean4-netsci) |
| The words with given letter counts number the multinomial coefficient | Eqs. (16), (24), (28) | [`ProbabilityTheory.card_countVec_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/PoissonSplitting.lean#L38) and [`Fintype.natCard_card_fiber_eq_multinomial`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/ClassCount.lean#L242) (lean4-netsci), `Nat.multinomial_spec` |
| Stars and bars: `((n m))` multisets | Eqs. (17), (22), (26), (40) | `Sym.card_sym_eq_multichoose`, [`Finset.card_piAntidiag_nat_eq_multichoose`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/ForMathlib/Combinatorics/MethodOfTypes.lean#L29) (lean4-netsci-sbm) |
| The uniform law has the largest entropy on a finite set | Eq. (16), "a maximum entropy distribution" | [`entropy_le_partitionGivenSizes`](../../Peixoto2017/PartitionPrior.lean#L116), from `Real.concaveOn_negMulLog` |
| The recurrence `q(m, n) = q(m, n - 1) + q(m - n, n)` | Eq. (30) | [`Nat.partitionNumberAtMost_eq_add`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/Recurrence/Basic.lean#L167) (IntegerPartitions, by Canfield's Comment 1) |
| Euler's pentagonal recurrence for `p(m)` | Eq. (37) | [`Nat.partitionNumber_eq_sum_pentagonal`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/EulerRecurrence/Basic.lean#L150) (IntegerPartitions, from Mathlib's pentagonal number theorem) |
| The dilogarithm: its series and Landen's identity | Eq. (34) | [`Real.hasSum_dilog`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/Dilogarithm/Basic.lean#L47), [`Real.dilog_one_sub_exp_add_dilog_one_sub_exp_neg`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/Dilogarithm/Basic.lean#L203) (IntegerPartitions) |
| The Dirichlet integral | Eqs. (19), (50), (51), (54), (55) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) (lean4-netsci); on the product of the simplices of the groups, for Eqs. (50), (51), (54), (55), [`NetSciSbm.IsFree.integral_simplexCoords_prod_pow`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Prior/Simplex.lean#L247) (lean4-netsci-sbm), from it |
| The Gamma integral | Eqs. (51), (55), (A11)-(A14) | `integral_rpow_mul_exp_neg_mul_Ioi` (Mathlib), [`Real.integral_pow_mul_exp_neg_mul_mul_exp_neg_div_Ioi`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/ForMathlib/MeasureTheory/ExpDensity.lean#L27) (lean4-netsci-sbm) |
| Stirling's formula, with bounds | Eqs. (18), (39), (68), (72), Sec. IV | `Stirling.le_log_factorial_stirling`, `Stirling.log_stirlingSeq_sdiff_le`; [`Stirling.log_factorial_le_stirling`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/ForMathlib/Analysis/LogFactorial.lean#L19) (lean4-netsci-sbm); at real arguments, [`Real.log_Gamma_bounds`](../../Peixoto2017/Basic/Analysis/SpecialFunctions/Gamma.lean#L21) (`Basic/`) and [`abs_log_Gamma_add_one_sub_le`](../../Peixoto2017/Asymptotics/Resolution.lean#L640) |
| The polylogarithm as the integral `Γ(s)⁻¹ ∫_0^∞ t^{s-1}/(e^t/z - 1) dt`, and `ζ(2) = π²/6` | Eqs. (A11)-(A14) | [`polylog_eq_integral`](../../Peixoto2017/AppendixA.lean#L107), [`polylog_one`](../../Peixoto2017/AppendixA.lean#L155); `hasSum_zeta_two` |
| Detailed balance of the Metropolis-Hastings step (cited to Metropolis et al. 1953 and Hastings 1970) | Eq. (77) | [`sec6_detailedBalance`](../../Peixoto2017/Sampling.lean#L643), from [`ProbabilityTheory.MetropolisHastings.mul_mul_acceptance_comm`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/ForMathlib/Probability/MetropolisHastings.lean#L55) (NetSciSbm) |
| An irreducible nonnegative matrix with a positive diagonal is primitive | Sec. VI | [`isPrimitive_of_isIrreducible_of_diag_pos`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L783), from [`Matrix.isPrimitive_iff_isIrreducible_and_isCircuitGcd_one`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Period/Basic.lean#L102) (MarkovChains) |
| The entropy of a product of independent distributions is the sum of their entropies | Eqs. (90), (94), (96) | [`equation96`](../../Peixoto2017/Evidence.lean#L170), [`equation90`](../../Peixoto2017/Evidence.lean#L189), from `Real.negMulLog` (a local proof) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Bollobás (1980), Fosdick et al. (2016): the configuration model | Sec. II, l.196-232 | The model is used correctly. The sentence on multiple edges attributes to "the traditional configuration model" a vanishing probability of multiple edges, which the configuration model does not have (E1); the per-edge statement holds for bounded degrees (E2) |
| Karrer and Newman (2011): the canonical DC-SBM | Eq. (46) | Correct, up to the misprint `A_ij/2` for `A_ii/2` (E25) |
| Newman and Reinert (2016): the marginal likelihood | Eq. (51) | Correct, up to the misprint `e_rs/2 + 1` for `e_rr/2 + 1` (E25); the formalization computes the integral ([`equation51`](../../Peixoto2017/Equivalence.lean#L555)) |
| Andrews (1984): restricted partitions | Eqs. (29)-(30) | Correct as a definition; the boundary conditions printed with the recurrence are wrong (E5) |
| Szekeres (1951, 1953), Canfield (1996): Eqs. (31)-(34) | Sec. III C | Correct, with the source's range `n ≥ m^{1/6}`; used for computation only |
| Erdős and Lehner (1941), Theorem 4.1 | Eq. (35) | Applied correctly, misprinted (`m!` for `n!`, E25) |
| Erdős and Lehner (1941), Theorem 1.1 | Eq. (36), used in Eq. (39) | Stated wrongly: the paper gives the range "`n ≫ √m`", while the theorem holds at `n = (√(6m)/(2π)) ln m + x√m`, and the approximation fails at `n = c√m` (E6). The use in Eq. (39), with `n` proportional to `m`, is outside that window too; what Eq. (39) needs is `q(m, n) ≤ p(m)`, the inequality that Eq. (36) refines, and its conclusion is correct (Section 7) |
| Hardy and Ramanujan (1917, 1918) | Eq. (38), used in Eq. (39) | Correct |
| Peixoto (2012): the uniform multigraph SBM | Eq. (42) | Correct |
| Metropolis et al. (1953), Hastings (1970) | Eqs. (77)-(78), Sec. VI | Applied wrongly: Eq. (77) takes the probabilities of Eqs. (79)-(80), moves between unlabelled partitions, while the target (74) is a law on labelled ones, so the chain is in detailed balance with the joint of one labelling, not with Eq. (74); the factor `B'!/B!` in the acceptance corrects it (E17). The convergence needs aperiodicity beyond the "ergodicity" the paper names; the paper's proposals give it, since they include the current group (Section 6) |
| Peixoto (2014, efficient MCMC): the proposal | Eq. (80) | Correct for nodes with neighbours; undefined for `k_i = 0` (E19). The procedure of steps 1-3 draws it, in a bounded number of steps ([`sec6_drawEq80_law`](../../Peixoto2017/Costs.lean#L3691), [`sec6_drawEq80_steps`](../../Peixoto2017/Costs.lean#L3479)) |
| Mézard and Montanari (2009): the Bethe approximation | Eqs. (91), (95) | Used as an approximation, as the paper writes it (`≈`). The source's identities, the Bethe form of consistent marginals being the distribution with entropy `H_1`, hold on trees, and the formalization proves them on forests ([`equation91`](../../Peixoto2017/Evidence.lean#L710), [`equation95`](../../Peixoto2017/Evidence.lean#L744)); on a network with a cycle, a double edge or a self-loop, the form as printed need not be a distribution ([`equation91_not_forest`](../../Peixoto2017/Evidence.lean#L888)) |

The other citations give context and are not used in proofs: the surveys and the work on
modularity (Fortunato 2010, 2016; Guimerà et al. 2004; Fortunato and Barthélemy 2007; Good et al.
2010; Hric et al. 2014; Newman 2006), the SBM and its Bayesian treatments (Holland et al. 1983;
Guimerà and Sales-Pardo 2009; Yan et al. 2010; Côme and Latouche 2015; Latouche et al. 2009;
Hofman and Wiggins 2008; Yan 2016; Yan et al. 2014; Peixoto 2015; Gopalan and Blei 2013), MDL
(Rissanen 1978; Grünwald 2007; Rosvall and Bergstrom 2007), the earlier resolution limits
(Peixoto 2013, 2014), ensemble nonequivalence (Bianconi 2009; Squartini et al. 2015; Garlaschelli
et al. 2016), detectability (Decelle et al. 2011, both papers; Condon and Karp 2001), the methods
for the evidence (Jeffreys; Frenkel and Smit; Neal; Wang and Landau),
Clauset et al. (2009) on degree distributions, graph-tool, and the sources of the data of
Sec. VIII.

## 3. Errors and gaps in the paper

### E1. Sec. II, l.229-232: the probability of multiple edges

```tex
However --- as is true with the traditional
configuration model --- the probability of multiple edges will decrease
with $1/N$ for sparse networks with $E \propto N$ edges, and hence their
occurrence can be neglected as $N$ becomes large.
```

Read as a probability, the claim is false already for the configuration model (one group). For
`3`-regular degrees on `N` nodes, the probability that the multigraph of a uniformly random
pairing has a self-loop or a pair of parallel edges is at least `1/2` for every `N`
([`sec2_multiedge_cubic`](../../Peixoto2017/Asymptotics/Model.lean#L871)), and tends to `1 - e^{-2} ≈ 0.865`, by the classical limit
`e^{-(r² - 1)/4}` of the probability that a random configuration of an `r`-regular sequence is
simple (Bender and Canfield 1978; Bollobás 1980, the paper's reference for the configuration
model). A simulation of 4000 pairings at each size
gives `0.87` at `N = 10², 10³, 10⁴`.

What holds is the per-edge statement: in the configuration model with all degrees at most `d` and
`E ≥ cN` edges, the expected number of self-loops and pairs of parallel edges is at most
`d(d - 1)`, so at most `d(d - 1)/(cN)` per edge ([`sec2_multiedge`](../../Peixoto2017/Asymptotics/Model.lean#L656), [`sec2_multiedge_perEdge`](../../Peixoto2017/Asymptotics/Model.lean#L782)). The
paper's conclusion, that multiple edges can be neglected for large `N`, holds in this sense (the
fraction of the edges involved vanishes), under the conditions of E2 and E3. By the maintainer's
decision the printed reading is refuted by a theorem and the per-edge reading is the formal one.

### E2. Sec. II, l.229-232: the per-edge rate needs a condition on the degrees

The per-edge reading of E1 fails under the paper's condition alone, sparse networks with
`E ∝ N`. A hub of degree `h` joined to `h` leaves has `N = h + 1` nodes and `E = h` edges, and its
expected number of self-loops in the configuration model is `C(h, 2)/(2h - 1) ≥ (h - 1)/4`, so
about `1/4` per edge (`0.237`, `0.249`, `0.250` at `h = 10, 100, 1000`; [`sec2_multiedge_star`](../../Peixoto2017/Asymptotics/Model.lean#L973)).
With `S = ∑_i k_i(k_i - 1)`, the expected numbers of self-loops and of pairs of parallel edges per
edge are of the orders `S/E²` and `S²/E³`; the condition that makes them `O(1/N)` is
`S = O(E)`, for instance bounded degrees, which [`sec2_multiedge_perEdge`](../../Peixoto2017/Asymptotics/Model.lean#L782) assumes. It is the
condition under which Janson (2009) shows that the probability of a simple configuration stays
away from `0`. Missing hypothesis (Section 4).

### E3. Sec. II, l.229-232: the per-edge rate with more than one group

The sentence is about the model of Eq. (3), whose pairings respect the block counts `e_rs`; with
more than one group the constraints can force parallel edges. Put the `N = 2m` nodes in `N` groups
of one node and join the groups `2t` and `2t + 1` by `e_rs = 2`: every degree is `2`, `E = N`, and
the likelihood gives probability one to the multigraph with a double edge between the nodes `2t`
and `2t + 1`, half a pair of parallel edges per edge at every `N`
([`sec2_multiedge_pairedSingletons`](../../Peixoto2017/Asymptotics/Model.lean#L1038); with two groups of one node and `e_12 = E`, all `E` edges are
parallel, [`sec2_multiedge_twoSingletons`](../../Peixoto2017/Asymptotics/Model.lean#L1014)). The claim needs assumptions on the sizes of the groups
against the edge counts between them, which the paper does not state; the formalization proves it
for the configuration model, the paper's comparison. Missing hypothesis (Section 4).

### E4. Sec. III C, l.603-607, and Appendix A, l.1938-1941: the geometric degree law

```tex
Indeed, if the number of nodes is
sufficiently large, it can be shown that the expected degree
distribution inside each group with the above prior will approach an
exponential $p_k = p(1-p)^k$, with an average $\avg{k}=(1-p)/p$ (see
Appendix~\ref{sec:deg_dist}).
```

```tex
This canonical ensemble is not
identical to the microcanonical one used in the main text, but will
approach it asymptotically in the the thermodynamic limit, i.e. when the
number of nodes and edges become sufficiently large.
```

Appendix A derives the geometric law in the canonical ensemble, where the total degree fluctuates
(Eqs. (A1)-(A5)), and asserts that the microcanonical prior of Eq. (26) approaches it; this step
is the content of the claim and is not argued. It holds: under Eq. (26), the degree of a node of a
group of `n ≥ 2` nodes and `e` half-edges is `d` with probability
`C(e - d + n - 2, n - 2)/C(e + n - 1, n - 1)` ([`sec3c_geometric_exact`](../../Peixoto2017/Asymptotics/Model.lean#L1930)), which tends to
`p(1 - p)^d` with `p = 1/(1 + c)` as `n → ∞` and `e/n → c` ([`sec3c_geometric`](../../Peixoto2017/Asymptotics/Model.lean#L1994)), the marginal of
Eq. (A4) at `λ = ln(1 + N/E)` ([`sec3c_geometric_canonical`](../../Peixoto2017/Asymptotics/Model.lean#L2072)); the moments are those the paper
states ([`sec3c_geometric_moments`](../../Peixoto2017/Asymptotics/Model.lean#L2103), [`sec3c_geometric_sd`](../../Peixoto2017/Asymptotics/Model.lean#L2145)). The law is geometric (discrete), as
Appendix A calls it. The formal proof supplies the missing step (Section 7).

### E5. Eq. (30): the boundary conditions

```tex
and the boundary conditions $q(m, 1) = 1$ for $m>0$, and $q(m, n) = 0$
for $m\le 0$ or $n\le 0$.
```

The recurrence is right, but `q(m, n) = 0` at `m = 0` is wrong: with the printed rules,
`q(2, 2) = q(2, 1) + q(0, 2) = 1 + 0 = 1`, while `2` has two partitions into at most two parts,
`2` and `1 + 1` ([`equation30_printed`](../../Peixoto2017/DegreePrior.lean#L458)). The printed rules give `1, 1, 2, 3, 5, 7, 11` for
`q(m, m)`, `m = 1, …, 7`, where `p(m)` is `1, 2, 3, 5, 7, 11, 15`. Correct boundary values:
`q(0, n) = 1` for every `n ≥ 0` (the empty partition), `q(m, 0) = 0` for `m > 0`, and
`q(m - n, n) = 0` when `m < n` ([`equation30`](../../Peixoto2017/DegreePrior.lean#L424), for `1 ≤ n ≤ m`, and [`equation30_boundary`](../../Peixoto2017/DegreePrior.lean#L434), with
`q(m, n) = q(m, m)` for `n ≥ m`). Every value that the printed recurrence reaches through
`q(0, n)` is too small; the reference implementation, graph-tool, sets `q(0, 0) = 1` and computes
the right values, and so does the table of l.639-640 in the formalization ([`sec3c_table_correct`](../../Peixoto2017/Costs.lean#L330),
Section 7). Yen and Larremore (2020) repeat the printed boundary conditions (Section 10).

### E6. Eq. (36): the range of the approximation

```tex
\begin{equation}
  q(m, n) \approx p(m) \exp\left(-\frac{\sqrt{6m}}{\pi}e^{-\pi n/\sqrt{6m}}\right),
\end{equation}
as long as $n \gg \sqrt{m}$
```

The paper quotes Erdős and Lehner's Theorem 1.1, which proves the limit
`q(m, n)/p(m) → exp(-(√6/π) e^{-πx/√6})` at `n = (√(6m)/(2π)) ln m + x√m` (with
`C = π√(2/3)`, their `C⁻¹√m log m + x√m`); in that window the two sides of Eq. (36) have the same
limit ([`equation36`](../../Peixoto2017/Asymptotics/Equivalence.lean#L164)). The range "`n ≫ √m`" is too wide, and no fixed multiple of `√m` suffices.
At `n = c√m`, Szekeres's formula (31) and Eq. (38) give the logarithm of the ratio of `q(m, n)` to
the right-hand side as `√m D(c) + O(1)`, with `D(c) = g(c) - π√(2/3) + (√6/π) e^{-πc/√6}`, and
numerically `D(c) < 0`: `D(0.5) ≈ -0.431`, `D(1) ≈ -0.135`, `D(2) ≈ -0.0143`,
`D(3) ≈ -0.0016`. The exact log-ratios at `n = ⌊√m⌋` are `-4.363`, `-8.505`, `-13.382` at
`m = 10³, 4 ⋅ 10³, 10⁴`, about `-0.134√m`, and the ratio tends to `0` ([`equation36_printed`](../../Peixoto2017/Asymptotics/Equivalence.lean#L454)).
Read as `n/√m → ∞`, the range is still too wide: numerically `|D(u)|` decays like
`u² e^{-2πu/√6}` (the ratio is `0.31`, `0.24`, `0.22` at `u = 4, 8, 12`), so the ratio also tends
to `0` when `n/√m` grows more slowly than `(√6/(4π)) ln m`. The approximation needs `n` above
about `(√(6m)/(4π)) ln m`, of the order of the window of the theorem. The result that the paper draws
from Eq. (36) stands: in Eq. (39) `n` is proportional to `m`, and `q(m, n) ≤ p(m)` with Eq. (38)
suffices ([`equation39_log_q_bigO`](../../Peixoto2017/Asymptotics/Model.lean#L2385)).
By the maintainer's decision the printed range is refuted by a theorem.

### E7. Eq. (37): Euler's recurrence

```tex
\begin{equation}
  p(m)=\sum_{k > 0} (-1)^{k-1}p\left(m- k(3k -1)/2\right)
\end{equation}
```

With `k > 0` only, the right-hand side at `m = 2` is `p(1) = 1`, while `p(2) = 2`
([`equation37_printed`](../../Peixoto2017/DegreePrior.lean#L498)); the printed sums are `1, 1, 2, 3, 4, 6, 9` at `m = 1, …, 7`. The recurrence
runs over all nonzero integers `k`, the generalized pentagonal numbers `k(3k - 1)/2` ([`equation37`](../../Peixoto2017/DegreePrior.lean#L467),
from the pentagonal number theorem). No result of the paper rests on Eq. (37).

### E8. Secs. III D-E and VI: the indices of the levels of the hierarchy

```tex
\begin{equation}\label{eq:upper}
  P(\{\bm{e}_l\}|\{\bm{b}_l\}) = \prod_{l=1}^LP(\bm{e}_l|\bm{e}_{l+1},\bm{b}_l),
\end{equation}
where $\bm{b}_l$ is the partition of the groups in level $l$, $\bm{e}_l$
is the (weighted) adjacency matrix at level $l$, and we enforce always
that $B_L=1$.
```

```tex
Note that if we make $L=1$, we recover the uniform prior of
Eq.~\ref{eq:uniform_edge_prior}, making it a special case.
```

```tex
where for each level we use again Eq.~\ref{eq:partition_prior}, but
replacing $B\to B_l$ and $N\to B_{l-1}$, with the boundary condition
$B_0=N$.
```

In Eqs. (41)-(42), `b_l` partitions the groups of level `l` (of sizes `n^l`) and generates `e_l`
from `e_{l+1}`; in Eq. (43), `b_l` partitions the `B_{l-1}` groups of level `l - 1` into `B_l`
groups. Eq. (45) pairs the multigraph factor of the first reading with the partition prior of the
second; Eq. (44) and Eq. (75) (`P(e_{l-1}, b_l | e_l)`, `e_0 = A`) follow the second, Eq. (76)
(`P(e_l | e_{l+1}, b_l)`) the first, and l.880 calls the bottom partition `b_0` where Eq. (44)
calls it `b_1`. With `B_L = 1` and the reading of Eq. (43), `L = 1` puts every node in one group;
the hierarchy that gives the prior (40) has one level above the bottom partition, and its joint is
the flat joint times `1/B`, the prior (23) of the top partition into one group ([`sec3d_oneLevel`](../../Peixoto2017/Hierarchy.lean#L672)).
So "the non-hierarchical version of each model can be recovered by simply enforcing a hierarchy
with just one level" (l.882-885) holds for the edge prior but not for the joint: for two nodes
joined by one edge, each in its own group, the hierarchical joint is half the flat joint
([`sec3d_oneLevel_ne`](../../Peixoto2017/Hierarchy.lean#L694)). The factor depends on `B`, so it matters when models with different
numbers of groups are compared. The formalization takes the reading of Eq. (43), which is
graph-tool's, and proves the claims in it. Peixoto's later chapter (2017; 2019) numbers the levels
`0, …, L` with `B_L = 1` and `P(b_L) = 1`, with which `L = 1` gives the flat model exactly
(Section 10). By the maintainer's decision this is recorded as an error, with the counterexample.

### E9. Sec. III E, l.862-869, and Sec. VI: the terms of the joint that a move changes

```tex
It is important to emphasize that this likelihood has the following
useful property: When considering the difference in the log-likelihood
after moving a single node $i$ from a group to another, it is necessary
only to consider a number of terms that is proportional to the number of
groups that are involved in the change, i.e. those of the node that is
being moved and its neighbors. Therefore, in the worse case, we need to
update $O(k_i)$ terms, a number which is \emph{independent} of the total
number of groups in the bottom of the hierarchy, $B_1$.
```

The claim is made for every move of one node, and the sampler of Sec. VI moves nodes into a new
group: Eq. (79) accounts for "the occupation of a new group, which if the move is accepted, will
increase `B_l` by one" (l.1307-1309), and step 2 of the procedure for Eq. (80) samples "a fully
random group `s` (which can be a new group)" (l.1338). For these moves the claim fails in the
hierarchical model. The new group of level 1 joins the group `R` of level 2 that holds the old
group of `i`, since Sec. VI forbids moves between groups in different groups of the next level
(l.1256-1260). The edge counts of level 2 do not change, but the number `n_R` of groups of level 1
in `R` grows by one, and with it every factor `((n_R n_S  e_RS))⁻¹` of Eq. (42) at level 2 with `e_RS ≠ 0`, whatever `k_i`. The move
changes at least as many factors as there are groups `S ≠ R` of level 2 that share an edge with `R`
([`sec3e_locality_newGroup`](../../Peixoto2017/Costs.lean#L1536), for every bottom partition), all the `B_2 - 1` other groups when the
multigraph of level 2 is dense, as the paper expects of the upper levels (l.808-811); the reverse
move, which empties a group, changes the same factors. The number is not bounded in terms of `k_i`:
for every `M ≥ 1`, a network of `2M + 1` nodes in `B_1 = 2M` groups, under `B_2 = M` groups of
level 2 with two groups each, has a node `i` of degree `1`, not alone in its group, whose move into
a new group changes at least `M - 1 = B_1/2 - 1` factors ([`sec3e_locality_newGroup_unbounded`](../../Peixoto2017/Costs.lean#L1615); the
group of `i` holds a hub joined to `i` and to one node in each other group of level 1).

The claim holds for the moves that keep the number of groups and the partition of the level above,
the sampler's moves between existing groups (l.1256-1260): the change of the log-joint is computed
from the arrays of the partition in at most `8(k_i + 1)` steps, for each of the three priors of the
degrees ([`sec3e_moveDelta_correct`](../../Peixoto2017/Costs.lean#L1419), [`sec3e_moveDelta_steps`](../../Peixoto2017/Costs.lean#L1448)), from the entries of the edge counts
of [`sec3e_locality_edges`](../../Peixoto2017/Hierarchy.lean#L841), [`sec3e_locality_card`](../../Peixoto2017/Hierarchy.lean#L899) and [`sec3e_locality_groups`](../../Peixoto2017/Hierarchy.lean#L944). In the flat model a
move into a new group changes `O(k_i)` factors too, since the edge prior (40) and the partition
prior (23) depend on `B` through a bounded number of factors (by inspection of the factors, not
stated in Lean).

The claims on sweeps rest on this one. A sweep "can be completed in time `O(E)`, independent on
the total number of groups", because the terms needed are "proportional only to the degree `k_i`"
(l.1286-1292), and drawing the proposals of Eq. (80) "does not affect the overall `O(E)` time
complexity" (l.1343-1346). The formal sweeps make only the moves that keep the number of groups
(a proposal of the new group, or a move of a node alone in its group, is rejected), and for these
moves both claims are proved ([`sec6_sweep_steps`](../../Peixoto2017/Costs.lean#L3083), [`sec6_sweepEq80_steps`](../../Peixoto2017/Costs.lean#L3409), [`sec6_sweepDraw_steps`](../../Peixoto2017/Costs.lean#L3939);
Section 6). The paper's sweep also creates and empties groups. The edge counts of level 2 stay the
same through a sweep of the bottom level, and each attempt that offers the new group to a node not
alone in its group changes the factors of level 2 between `R` and the groups that share an edge
with it, `B_2 - 1` of them when the multigraph of level 2 is dense; so the bound `O(E)`, which the
paper derives from the bound on one move, fails as a bound on every sweep. In expectation the moves
into a new group add `O(1)` steps to an attempt, since Eqs. (79)-(80) offer the new group with
probability at most `1/(B_1 + 1)`; whether the moves that empty a group keep the expected cost of a
sweep `O(E)` is open (Section 11). These consequences for the sweep are argued on paper. By the
maintainer's decision this is recorded as an error, with the counterexample.

### E10. Sec. IV, l.1043-1046: `ln Λ` at the fully random network

```tex
From this, and if we further assume groups of equal sizes $n_r=N/B$ as
well as $B\gg 1$, we see that as the network approaches a fully random
structure with $e_{rs} = pn_rn_s$, we have $\ln\Lambda \to -B\ln 2$ and
hence a situation that favors option 1.
```

At `n_r = N/B` and `e_rs = p n_r n_s`, each of the `B(B + 1)/2` terms of Eq. (60) is
`-ln((1 + δ_rs)B/(B + 1))`, and the right-hand side of Eq. (60) is
`-B ln 2 + (B(B + 1)/2) ln(1 + 1/B) = -B(ln 2 - 1/2) + O(1)` ([`sec4_random`](../../Peixoto2017/Equivalence.lean#L1345),
[`sec4_random_limit`](../../Peixoto2017/Equivalence.lean#L1394); [`sec4_random_printed_false`](../../Peixoto2017/Equivalence.lean#L1378) refutes the printed limit). The terms
`ln(1 + 1/B) ≈ 1/B`, small one by one, add up to about `B/2`. Values: `-1.689` at `B = 10`,
`-19.07` at `B = 100`, `-192.9` at `B = 1000`, against `-B ln 2 = -6.93`, `-69.3`, `-693.1`. The
paper's own Eq. (62) at `c = 1/B`, which l.1062 identifies with the fully random network, gives the
same `-1.689` at `B = 10`; the exact log-ratio of Eqs. (55) and (51) ([`equation60_exact`](../../Peixoto2017/Equivalence.lean#L1046)) at
`N = 10⁶`, `⟨k⟩ = 10` is `-1.689` at `B = 10` and `-19.04` at `B = 100`. The conclusion stands:
`ln 2 > 1/2`, so `ln Λ < 0` and option 1 is favoured at the fully random network. By the
maintainer's decision the corrected limit is formalized with the refutation.

### E11. Sec. V, Eq. (67): the rescaled partition

```tex
where $\bm{b}(q) = \{\ceil{b_i q / B}\}$ is the re-scaled partition
according to parameter $q\in [1,B]$. Because of point 2 above, and as
long as $B^*\le B$, this amounts to maximizing the joint likelihood
given by Eqs.~\ref{eq:pp_l} to~\ref{eq:pp_k} with respect to the number
of groups $B$ replaced by $q$.
```

The merged partition is the planted model with `q` groups only when `q` divides `B`: for `B = 3`
and `q = 2`, `⌈b_i q/B⌉` sends the planted groups `1, 2, 3` to `1, 2, 2`, groups of unequal
sizes, whose joint is not Eqs. (63)-(66) with `B → q`. With `q ∣ B` (and `B ∣ E`, so that the
counts are integers) the rescaling is exact ([`sec5_rescale`](../../Peixoto2017/Resolution.lean#L192), [`sec5_rescale_log`](../../Peixoto2017/Asymptotics/Resolution.lean#L440)). The paper then
treats `q` as a real variable, and the formalization maximizes the same expression, the planted
log-joint at real `q` with `x! = Γ(x + 1)`; the asymptotic results of Sec. V are about its
maximizers and are unaffected. Missing hypothesis (Section 4).

### E12. Eqs. (69)-(70): the condition `⟨k⟩ > 2`

```tex
\begin{equation}
  B_{\text{max}} = x(\avg{k})\sqrt{N},
\end{equation}
with $x(\avg{k})$ being the solution of
\begin{equation}
  \avg{k} - 2 = 2x^2f'(1+x^2/\avg{k})
\end{equation}
```

The right-hand side `F` of Eq. (68) has `q F'(q) = (E - N) - q² ln(1 + 2E/q²)`, since
`f'(y) = ln(y/(y - 1))` gives `2x² f'(1 + x²/⟨k⟩) = 2x² ln(1 + ⟨k⟩/x²)`. For `⟨k⟩ ≤ 2`
(`E ≤ N`), `F' < 0` on `(0, ∞)`, `F` decreases, and Eq. (70) has no positive solution, its
left-hand side being `≤ 0` and its right-hand side positive. For `⟨k⟩ > 2`, `F` has a unique
maximizer `x√N` ([`equation70`](../../Peixoto2017/Resolution.lean#L383)), and every maximizer of the exact log-joint satisfies
`q*/√N → x(⟨k⟩)` ([`equation69`](../../Peixoto2017/Asymptotics/Resolution.lean#L1949)): `x(3) = 0.4139`, `x(10) = 1.5719`, `x(20) = 2.5091`. The paper
states the condition nowhere. Peixoto (2014) observes the same threshold `⟨k⟩ = 2` for its
benchmark, and Zhang and Peixoto (2020) state `⟨k⟩ > 2` for their planted partition model
(Section 10). Missing hypothesis (Section 4).

### E13. Sec. V, l.1180-1183: the cost of the edge prior

```tex
A lack of prior
information on the large-scale structure incurs a cost in the
description length that scales roughly as $-\ln P(\bm{e}) \sim
(B^2/2)\ln E$ (for $B^2\gg E$).
```

`-ln P(e) = ln((B(B+1)/2, E))`. For `B² ≫ E` it is `E ln(m/E) (1 + o(1))`, `m = B(B + 1)/2`
([`sec5_costPe_manyGroups`](../../Peixoto2017/Asymptotics/Equivalence.lean#L1089)), and its ratio to `(B²/2) ln E` tends to `0` ([`sec5_costPe_printed`](../../Peixoto2017/Asymptotics/Equivalence.lean#L1158); at
`B = 1000`, `E = 10⁴`: `4.92 ⋅ 10⁴` against `4.61 ⋅ 10⁶`). The law holds when `ln B = o(ln E)`
([`sec5_costPe_largeB`](../../Peixoto2017/Asymptotics/Equivalence.lean#L991)), in particular for fixed `B` ([`sec5_costPe`](../../Peixoto2017/Asymptotics/Equivalence.lean#L932): at `B = 5` the ratio of
`-ln P(e)` to `(m - 1) ln E` is `0.741`, `0.870`, `0.935`, `0.967` at `E = 10³, 10⁶, 10¹², 10²⁴`).
`B² ≪ E` alone is not enough: at `B² = E/ln E` the ratio tends to `0`. At the maximizer of
Eq. (69), `B ~ √E`, where `-ln P(e)` is of order `B²` without the factor `ln E`. Peixoto (2013)
gives the same law in the limit `E ≫ B²` (Section 10). The sentence is an explanation; Eqs.
(68)-(70) and the `√N` law do not rest on it.

### E14. Sec. V, l.1185-1193: the variants of the model

```tex
In particular, using either Eq.~\ref{eq:canonical} or
\ref{eq:canonical_alt} we obtain asymptotic expressions for the joint
distribution that are very similar to Eq.~\ref{eq:asymp_l}, and yield
only a slightly worse scaling for the maximum number of groups,
$B_{\text{max}}\propto \sqrt{N/\ln N}$, with the $\sqrt{\ln N}$ difference due to
the priors of Eqs.~\ref{eq:lambda_prior_1} and ~\ref{eq:lambda_prior_2},
that allow the total number of edges to fluctuate.
```

The paper gives no derivation, and the claim is false: both variants have `B_max ∝ √N`. With the
partition prior (64), every maximizer of the planted log-joint of Eq. (51) satisfies
`q*/√N → x₁(⟨k⟩)`, the positive solution of
`⟨k⟩ - 2 = 2x² ln(1 + ⟨k⟩/x²) + 2⟨k⟩²x²/((⟨k⟩ + x²)(⟨k⟩ + 2x²))` ([`sec5_variants_canonical51`](../../Peixoto2017/Asymptotics/Resolution.lean#L3008),
[`sec5_variants_equation51`](../../Peixoto2017/Asymptotics/Resolution.lean#L2771); `x₁(10) = 1.2098`), and for Eq. (55) `q*/√N → x(⟨k⟩)`, the constant
of the microcanonical model ([`sec5_variants_canonical55`](../../Peixoto2017/Asymptotics/Resolution.lean#L3040)); `q*/√(N/ln N) → ∞` for both
([`sec5_variants_printed51`](../../Peixoto2017/Asymptotics/Resolution.lean#L3061), [`sec5_variants_printed55`](../../Peixoto2017/Asymptotics/Resolution.lean#L3076)). The maximizers of the exact log-joints at
`⟨k⟩ = 10` give `q*/√(N/ln N) = 4.82, 5.85, 6.75` for Eq. (55) and `3.70, 4.50, 5.19` for
Eq. (51) at `N = 10⁴, 10⁶, 10⁸`. At `q ~ √N` each pair of groups costs `ln(1 + 2E/q²) = O(1)`,
not `O(ln N)`; for Eq. (55), the factor `P(E | q)` that lets the number of edges fluctuate is
`O(ln(E + q²))` in logarithm and nearly independent of `q` ([`sec5_variants_expansion55`](../../Peixoto2017/Asymptotics/Resolution.lean#L2662)). The next
sentence, that the uniform hyperprior of the degrees "also has no effect", is formalized for
regular degree sequences, with the same constant `x(k̄)` ([`sec5_variants_regular`](../../Peixoto2017/Asymptotics/Resolution.lean#L3362)). The paper's
explanation of the limit, the noninformative edge prior, is unaffected. By the maintainer's
decision the corrected laws are formalized with the refutations.

### E15. Eq. (71): the hierarchical edge prior of the planted partition

```tex
\begin{multline}
  P(\bm{e}) = \prod_{l=1}^{\log_\sigma B}\multiset{\sigma(\sigma+1)/2}{2E\sigma^l/B}^{-B/\sigma^l}\times\\
  \frac{\sigma!^{B/\sigma^l}}{(B/\sigma^{l-1})!}{B/\sigma^{l-1} - 1\choose B/\sigma^l - 1}^{-1}.
\end{multline}
```

At level `l` each of the `B/σ^l` groups contains `Eσ^l/B` edges, and the multiset coefficient of
Eq. (42) counts `e_rr/2` edges inside a group: the second argument is `Eσ^l/B`, not `2Eσ^l/B`. The
partition prior (23) of each level also has the factor `1/B_{l-1}` (`P(B) = 1/N` with
`N → B_{l-1}`), which is omitted. The corrected Eq. (71) is [`equation71`](../../Peixoto2017/Resolution.lean#L565), and
[`log_nestedJoint_planted`](../../Peixoto2017/Asymptotics/Resolution.lean#L455) identifies it with the joint of the library. Both changes move
`ln P(e)` by lower-order terms (`O(B)` and `O(ln² B)`); the leading order is the subject of E16.

### E16. Eqs. (72)-(73): the cost of the hierarchy and the constant of `B_max`

```tex
Assuming $B \gg \sigma$, and keeping only the leading terms, we have
$\ln P(\bm{e}) \approx -[B\sigma(\sigma+1) \ln E]/[2(\sigma-1)]$, and
hence
\begin{equation}
  \ln P(\bm{A},\bm{k},\bm{e},\bm{b}(q)) \approx (E - N)\ln q - \frac{\sigma(\sigma+1)}{2(\sigma-1)} q\ln E,
\end{equation}
from which we obtain the upper bound
\begin{equation}
  B_{\text{max}} = \frac{(\sigma-1)(\avg{k}-2)}{\sigma(\sigma+1)}\times \frac{N}{\ln N}.
\end{equation}
```

Two steps fail. (a) `ln((m' x)) = (m' - 1) ln x + O(1)` as `x → ∞`, the multiset coefficient
being a polynomial of degree `m' - 1` in `x`, with `m' = σ(σ + 1)/2`; where the multigraph factors
lead, that is when `ln B = o(ln E)`, `ln P(e) ~ -((m' - 1)/(σ - 1)) B ln E = -((σ + 2)/2) B ln E`
([`equation72`](../../Peixoto2017/Asymptotics/Resolution.lean#L3787), [`equation72_printed`](../../Peixoto2017/Asymptotics/Resolution.lean#L3851)), not `-(σ(σ + 1)/(2(σ - 1))) B ln E` (`2` against `3` at
`σ = 2`, `2.5` against `3` at `σ = 3`). (b) The maximizer is at `q ~ N/ln N`, where
`ln q/ln E → 1` and the partition priors of the upper levels, dropped as lower order, cost
`(σ/(σ - 1)) q ln q`, the same order as the kept terms, while the multigraph factors cost only
`O(q ln ln N)`, since `E/q ~ ln N` ([`equation72_real`](../../Peixoto2017/Asymptotics/Resolution.lean#L4205), [`equation72_expansion`](../../Peixoto2017/Asymptotics/Resolution.lean#L3609)). Maximizing the
corrected joint gives `q* ln N/N → (σ - 1)(⟨k⟩ - 2)/(2σ)` ([`equation73`](../../Peixoto2017/Asymptotics/Resolution.lean#L4831)), not
`(σ - 1)(⟨k⟩ - 2)/(σ(σ + 1))` ([`equation73_printed`](../../Peixoto2017/Asymptotics/Resolution.lean#L4926)). At `⟨k⟩ = 10` the constants are `2`,
`2.667`, `3` for `σ = 2, 3, 4`, against the printed `1.333`, `1.333`, `1.2`. The maximizers of the
exact planted log-joint approach them slowly: at `σ = 2`, `⟨k⟩ = 10`, `q* ln N/N` is `2.029`,
`2.019`, `2.014` at `N = 10⁶, 10⁸, 10¹⁰`; at `σ = 2`, `⟨k⟩ = 20`, `4.493, 4.480, 4.477` against
`4.5`; at `σ = 3`, `⟨k⟩ = 10`, `2.519, 2.526, 2.536` against `2.667`, through terms in `ln ln N`. The
`N/ln N` scaling stands; the constant is wrong. By the maintainer's decision the corrected
constant is formalized with the refutation.

### E17. Sec. VI, l.1230-1236, l.1251-1255 and l.1295-1299: the law that the chain samples

```tex
The approach we will take is based on a Markov chain Monte Carlo
importance sampling for the partitions at all hierarchy levels. The
algorithm will revolve around moving the membership of nodes in
different hierarchical levels at random, and accepting or rejecting
those moves, so that after a sufficiently long equilibration time, the
hierarchical partitions are sampled according to
Eq.~\ref{eq:mcmc_posterior}.
```

```tex
If we
sample from each level in this manner we can guarantee ergodicity, and
if the moves at the individual levels are reversible, the overall
distribution will correspond to the desired full posterior of
Eq.~\ref{eq:mcmc_posterior}.
```

```tex
Any choice with nonzero probability for all
values of $s$ will preserve ergodicity, and --- coupled with the
Metropolis-Hastings criterion --- also detailed balance. These two
ingredients are sufficient to guarantee that hierarchical partitions are
eventually sampled from the correct posterior distribution.
```

Sec. VII takes the chain's samples for the posterior: the `q` of Eq. (87) is "precisely the
posterior distribution of for the hierarchical partition that we obtain from with the MCMC
algorithm used above" (l.1482-1483).

Eq. (74) is a law on labelled partitions. The prior (23) sums to one over the numbers `B` from `1`
to `N` and the maps of the nodes onto `B` labels, each labelling of a partition counted apart, and
Eq. (74) is the joint normalized over these labelled partitions
([`hierarchyPosterior_eq_labelledLaw`](../../Peixoto2017/Asymptotics/Chain.lean#L1465)). The joint does not depend on the labels
([`depthTwoJoint_relabelInvariant`](../../Peixoto2017/Asymptotics/Chain.lean#L1379)), and a partition into `B` groups has `B!` labellings
([`UnlabelledPartition.card_labellings`](../../Peixoto2017/Asymptotics/Chain.lean#L226)), so Eq. (74) gives an unlabelled partition into `B`
groups `B!` times the joint of one labelling, over `P(A)` ([`labelledLawImage_eq`](../../Peixoto2017/Asymptotics/Chain.lean#L719),
[`depthTwoPosterior_eq`](../../Peixoto2017/Asymptotics/Chain.lean#L1478)).

The chain of Eqs. (77)-(80) offers node `i` the `B` groups and one new group, and accepts the move
with the ratio of the joints at the current labelling (Eq. (78)) times the ratio of the
probabilities that Eqs. (79)-(80) give to the reverse move and to the move. For every proposal that
is a distribution over the `B` groups and the new one, the move of each node, and the chain that
moves a node chosen at random, are in detailed balance with the law on the unlabelled partitions
proportional to the joint of one labelling ([`sec6_ergodic_printedChain`](../../Peixoto2017/Asymptotics/Chain.lean#L747)). For a positive
proposal, such as Eq. (79), or Eq. (80) on a network without isolated nodes
([`MoveProposal.uniform_pos_sum`](../../Peixoto2017/Asymptotics/Chain.lean#L344), [`MoveProposal.smart_pos_sum`](../../Peixoto2017/Asymptotics/Chain.lean#L354)), the chain converges to that law
([`sec6_ergodic_printedChain_tendsto`](../../Peixoto2017/Asymptotics/Chain.lean#L907), by Fréchet's theorem, as [`sec6_ergodic`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L949)). That law is
Eq. (74) with the joint of a partition into `B` groups divided by `B!`, that is with the partition
prior (23) divided by `B!` ([`oneLabellingLaw_eq`](../../Peixoto2017/Asymptotics/Chain.lean#L730)). The paper does not say which label the new
group takes, nor how the labels change when a group empties. For every deterministic rule for the
labels ([`LabelRule`](../../Peixoto2017/Asymptotics/Chain.lean#L925)), the chain on the labelled partitions lumps onto the chain on the
unlabelled ones: the joint and the proposals of Eqs. (79)-(80) do not depend on the labels
([`MoveProposal.uniform_equivariant`](../../Peixoto2017/Asymptotics/Chain.lean#L290), [`MoveProposal.smart_equivariant`](../../Peixoto2017/Asymptotics/Chain.lean#L334)), so the probability that a move leads
from a labelled partition to the labellings of an unlabelled one depends only on the two unlabelled
partitions, for the move of each node and for the chain that moves a node at random
([`printedLabelledKernel_lump`](../../Peixoto2017/Asymptotics/Chain.lean#L1014), [`printedLabelledChain_lump`](../../Peixoto2017/Asymptotics/Chain.lean#L1036)).

The claim fails for two nodes joined by one edge, at depth two (the bottom partition, and above it
the top level with one group). The partition into one group has the joint `d/2`, where `d` is the
prior of the degrees `(1, 1)` in one group of two nodes: `1/2` without degree correction and with
the prior conditioned on the degree counts, `1/3` with the uniform prior. Each of the two
labellings of the partition into two groups has the joint `1/24`: likelihood `1`, prior of the
degrees `1`, partition prior `1/4`, prior of the edge counts between the two groups `1/3` (Eq. (42)
under the top group) and partition prior of the top level `1/2`. The odds of the partition into two
groups are `1/(12d)` under the law of the chain and `1/(6d)` under Eq. (74), which counts both
labellings: its probability is `1/7` against `1/4`, and `1/5` against `1/3` with the uniform prior
of the degrees. Eq. (74) is a stationary law neither of the move of either node nor of the chain
that moves a node at random, on the unlabelled partitions for every positive proposal
([`sec6_ergodic_printed_false`](../../Peixoto2017/Asymptotics/Chain.lean#L1687)), and on the labelled ones for every deterministic rule for the
labels and every positive proposal that does not depend on the labels
([`sec6_ergodic_printed_false_labelled`](../../Peixoto2017/Asymptotics/Chain.lean#L1793)). The paper's sweeps, which attempt the moves of the nodes in
turn, are covered at two nodes only: for every positive proposal that is a distribution, no
composition of the moves of the nodes, in any order, has Eq. (74) as a stationary law, on the
unlabelled partitions and, for a proposal that does not depend on the labels, on the labelled ones
for every deterministic rule for the labels ([`sec6_ergodic_printed_false_sweep`](../../Peixoto2017/Asymptotics/Chain.lean#L1899)).

The chain is a correct sampler of another law; the claim of which law it samples is wrong.
Multiplying the ratio of Eq. (77) by `B'!/B!`, where `B` and `B'` are the numbers of groups before
and after the move (the factor `B + 1` for a move into the new group that creates a group, `1/B`
for a move that empties a group, `1` otherwise), gives a chain in detailed balance with Eq. (74) on
the unlabelled partitions ([`correctedKernel_apply_of_ne`](../../Peixoto2017/Asymptotics/Chain.lean#L2013), [`sec6_ergodic_correctedChain`](../../Peixoto2017/Asymptotics/Chain.lean#L2033)), which
converges to it ([`sec6_ergodic_corrected`](../../Peixoto2017/Asymptotics/Chain.lean#L2065)).

[`sec6_ergodic`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L949) states another reading: a Metropolis-Hastings chain on the labelled hierarchies,
in which the new group takes the last label and the labels above an emptied group decrease, and
whose acceptance uses the probabilities of these labelled moves. Its stationary law is Eq. (74),
but its acceptance is not that of Eq. (77) with the probabilities of Eqs. (79)-(80): a move that
empties a group other than the last is in general undone by no single labelled move, and a
proposal of moves only gives it the acceptance `0`, where Eq. (79) gives the reverse move, into the
new group, a positive probability. At depth two its moves are those of this rule for the labels
([`LabelRule.library_move_iff`](../../Peixoto2017/Asymptotics/Chain.lean#L1251)), and with the printed acceptance the same moves do not sample Eq. (74)
([`sec6_ergodic_printed_false_labelled`](../../Peixoto2017/Asymptotics/Chain.lean#L1793)).

The statements cover a level whose moves are not constrained, every group and the new one being a
possible target, with the other levels fixed and a joint that does not depend on the labels of that
level: for the model, the bottom level at depth two, under a top level with one group. A level
below a level with several groups is not covered, since its moves are constrained and relabelling
it relabels the level above. The chain picks a node uniformly at random. At any depth an
unlabelled hierarchy has `∏_l B_l!` labellings, and the same argument at each level gives as the
law of the chain Eq. (74) with the partition prior of each level divided by `B_l!`, and as the
correction the factor `B_l'!/B_l!` at the level that moves (argued on paper, not stated in Lean).

Consequences, not stated in Lean:

- The maximization of the posterior, and the description lengths that Sec. VII compares through
  `Λ_1`, concern the joint of one labelled partition and are unaffected.
- Averages over the chain's samples are averages under its law, whose weights are those of
  Eq. (74) divided by `B_l!` at each level, up to normalization, and not under Eq. (74). This bears
  on the average log-joint that Sec. VII takes from "the partitions we obtain with the MCMC above"
  (l.1485-1487), and on Table I's `⟨B_1⟩` and `σ_{B_1}`, "averaged from the posterior distribution"
  (l.1741-1746), as far as they come from the chain of Sec. VI, the paper's sampling algorithm.
  Eq. (84) is the identity for the posterior `q` of Eq. (74) ([`equation84`](../../Peixoto2017/Comparison.lean#L163)), and the chain's samples
  are not draws from it. The size of the difference on the paper's networks is not examined here.
- graph-tool, the reference implementation that the paper names (l.1391-1394), treats the new
  group as Eq. (79) does, as one target without a label, in the version 2.98 read here. In its
  single-node sweep, `sample_block` proposes a new group with probability `d` and takes its label
  among the empty groups; `get_move_prob` gives this move, and the reverse of a move that empties a
  group, the probability `d` whatever the label; and the acceptance (`metropolis_accept`) is
  `min{1, e^{-βΔS} p_b/p_f}`, where `ΔS` is the change of the description length, whose partition
  term (`get_partition_dl`) is `ln C(N - 1, B - 1) + ln N! - ∑_r ln n_r! + ln N`, minus the
  logarithm of Eq. (23), with no term in `B!`. The formal statements do not cover graph-tool's
  code.

By the maintainer's decision this is recorded as an error, with the counterexample and the
corrected chain.

### E18. Eq. (75): the posterior as a product of per-level posteriors

```tex
\begin{align}
  P(\{\bm{b}_l\}|\bm{A}) &= \frac{\prod_lP(\bm{e}_{l-1},\bm{b}_l|\bm{e}_l)}{P(\bm{A})}\nonumber\\
  &=\prod_lP(\bm{b}_l|\bm{e}_{l-1},\bm{e}_l)
\end{align}
```

The first equality holds ([`equation75`](../../Peixoto2017/Sampling.lean#L102)). The second does not: the per-level posteriors are
normalized by `P(e_{l-1} | e_l)`, which depend on the partitions, and their product is not `P(A)`.
For two nodes joined by one edge, the nested states whose upper levels have fewer groups are the
bottom partition `00`, and `01` or `10` under `00`; the products of their per-level posteriors are
`1`, `1/2`, `1/2`, which add up to `2`, while a posterior adds up to at most `1` over any set of
states ([`equation75_counterexample`](../../Peixoto2017/Sampling.lean#L306)). With levels that keep the number of groups, which Eq. (23)
allows, the products are not even summable over the nested states ([`equation75_not_summable`](../../Peixoto2017/Sampling.lean#L441)).
What the algorithm of Sec. VI needs is true: the conditional distribution of one level given the
others, over the partitions that keep the level above, is proportional to
`P(e_{l-1} | e_l, b_l) P(b_l)` ([`sec6_levelConditional`](../../Peixoto2017/Sampling.lean#L569), [`sec6_bottomConditional`](../../Peixoto2017/Sampling.lean#L615); Section 7).
The conditionals that the algorithm uses are right; the product formula is not (the law that the
chain samples is E17). Peixoto's merge-split paper (2020) samples each
level from its full conditional without Eq. (75) (Section 10). By the maintainer's decision this
is recorded as an error, with the counterexamples.

### E19. Eq. (80): nodes without neighbours

```tex
where $P(t|i,l) = \sum_jA_{ij}^{(l)}\delta({b_j^{(l)},t})/k_i^{(l)}$ is the
fraction of neighbors of node $i$ in level $l$ that belong to group $t$,
```

For a node with `k_i = 0`, `P(t | i, l)` is `0/0`; read as `0`, the expression of Eq. (80) adds up
to `0` over the groups and is not a proposal ([`equation80_noNeighbours`](../../Peixoto2017/Sampling.lean#L745), [`equation80_zeroWeights`](../../Peixoto2017/Sampling.lean#L738)),
and step 1 of the sampling procedure, "sampling a random neighbor", is impossible. Eq. (80) is a
probability distribution, positive on every group, when the weights `P(t | i, l)` add up to `1`,
that is when `k_i ≥ 1` ([`equation80_sum`](../../Peixoto2017/Sampling.lean#L679), [`equation80_pos`](../../Peixoto2017/Sampling.lean#L690), [`sec6_steps`](../../Peixoto2017/Sampling.lean#L702)). A node without
neighbours needs another proposal, such as Eq. (79), for the chain to reach every state. Missing
hypothesis (Section 4).

### E20. Eqs. (A1)-(A3): the saddle point

```tex
\begin{equation}
  \mathcal{F} = -\sum_{\bm{k}}P(\bm{k})\ln P(\bm{k}) -\lambda\left(\sum_{\bm{k}}P(\bm{k})\sum_ik_i - E\right),
\end{equation}
where $\lambda$ is a Lagrange multiplier that enforces the
constraint. Obtaining the saddle point $\{\partial \mathcal{F}/\partial
P(\bm{k})=0, \partial \mathcal{F}/\partial\lambda=0\}$ yields the usual
canonical ensemble
```

The Lagrangian has no multiplier for the normalization `∑_k P(k) = 1`, so its stationary point is
`e^{-1-λ∑_i k_i}`, normalized only afterwards; and a stationary point is not shown to be the
maximum of the entropy that the text says it is. The constraint of Eq. (A3) is also written
`E = ∑_i k_i` where its mean is meant. The result holds: by the Gibbs inequality
`-x ln x ≤ -x ln y + y - x`, summed at `x = P(k)`, `y = P_λ(k)` with the constraints, every law
with mean `E` has entropy at most `λE + ln Z`, the entropy of the canonical law at
`λ = ln(1 + N/E)` ([`equationA1_maxEntropy`](../../Peixoto2017/AppendixA.lean#L414)), with equality only at that law
([`equationA1_maxEntropy_unique`](../../Peixoto2017/AppendixA.lean#L431)). This is the concavity argument that makes the stationary point
the maximum (Section 7).

### E21. Eqs. (A9)-(A12): the nodes of degree `0`

```tex
For sufficiently large $E$ and $N$, the sums may be approximated by
integrals, and using the polylogarithm function, $\operatorname{Li}_s(z)
= \Gamma(s)^{-1} \int_0^\infty [t^{s-1}/(e^t/z-1)]\dd t$, we
have
```

Replacing the sum of Eq. (A9) by the integral (A11) drops the term `k = 0`,
`⟨n_0⟩ = 1/(e^λ - 1)`, which dominates as `λ → 0`. The exact constraints have one solution
([`appA_constraints_existsUnique`](../../Peixoto2017/Asymptotics/AppendixA.lean#L944)); at `N = 10⁴`, `E = 10⁵` it is `λ = 1.175 ⋅ 10⁻⁴` (`λN = 1.175`)
and `μ = 0.004052`, with `⟨n_0⟩ = 8509.5`: most nodes have degree `0`. The integral
`Li_1(e^{-λ})/μ` is `2233` there, not `N = 10⁴`, and the `λ` that Eq. (A11) gives at this `μ`,
`-ln(1 - e^{-Nμ})`, is `2.5 ⋅ 10⁻¹⁸`. In the thermodynamic limit `⟨n_0⟩/N → 1` and `λN → 1`
([`appA_condensation`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1280), [`appA_lam_mul_tendsto`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1291)), the solution of Eq. (A11) is smaller than the `λ` of
the constraints by a factor that tends to infinity ([`appA_integral_route_false`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1304)), and the integral
of Eq. (A11) is a vanishing fraction of `N` ([`appA_integral_count_false`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1379)). The number of nodes with
a nonzero degree, `N - ⟨n_0⟩ = 1490.5`, is of the order of the number of parts of a uniformly
random partition of `E`, `(√(6E)/(2π)) ln E ≈ 1419` (Erdős and Lehner's Theorem 1.1). The results
for degrees `k ≥ 1` stand: `μ√E → √ζ(2)` (`μ = 0.004052` against `√(ζ(2)/E) = 0.004056`;
[`appA_mu_sqrt_tendsto`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1266)), Eq. (A13) ([`equationA13`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1411)), Eq. (A15) with the factor of E23
([`equationA15`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1602)) and Eq. (A16) ([`equationA16_occupation_small`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1726), [`equationA16_occupation_large`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1757)).
The derivation of `λ → 0` is wrong; the conclusion `λ → 0` holds, for another reason (Section 7).

### E22. Appendix A, l.1978-1981: the solution of Eq. (A11)

```tex
Eq.~\ref{eq:lambda} can be solved for $\lambda$ as
$e^{-\lambda}=1-\exp(-N/\mu)$, but the same cannot be done for
Eq.~\ref{eq:mu} in closed form. However, for $N \gg \mu$, we have
$\lambda \to 0$,
```

`Li_1(z) = -ln(1 - z)`, so Eq. (A11) holds exactly when `e^{-λ} = 1 - e^{-Nμ}` ([`appA_solve`](../../Peixoto2017/AppendixA.lean#L888)), and
the condition for `λ → 0` is `Nμ ≫ 1`, not `N ≫ μ`. At `μ = 2` and `N = 1`, the value
`e^{-λ} = 1 - e^{-2} = 0.865` satisfies Eq. (A11), while `1 - e^{-N/μ} = 0.393`
([`appA_solve_printed_false`](../../Peixoto2017/AppendixA.lean#L908)). By E21 the solution of Eq. (A11) is not the `λ` of the constraints
in any case.

### E23. Eqs. (A14)-(A15): the second moment

```tex
\begin{equation}
  N\avg{k^2} = \int_0^\infty \frac{k^2\,\dd k}{\exp(\lambda + \mu k) - 1} = \frac{\operatorname{Li}_3(e^{-\lambda})}{2\mu^3},
\end{equation}
which leads to
\begin{equation}
  \avg{k^2} = \frac{\zeta(3)}{2}\left(\frac{\avg{k}}{\zeta(2)}\right)^{3/2}\sqrt{N},
\end{equation}
```

With the paper's own definition of `Li_s`, the integral is `Γ(3) Li_3(e^{-λ})/μ³ = 2 Li_3/μ³`:
`Γ(3) = 2` multiplies ([`equationA14`](../../Peixoto2017/AppendixA.lean#L845), [`equationA14_printed_false`](../../Peixoto2017/AppendixA.lean#L873); at `λ = 0.3`, `μ = 0.7`,
quadrature gives `4.8541`, `2 Li_3/μ³ = 4.8541`, the printed form `1.2135`). The second moment is
`⟨k²⟩ ~ 2ζ(3)(⟨k⟩/ζ(2))^{3/2}√N` ([`appA_secondMoment_isEquivalent`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1534), [`equationA15`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1602)), four times the
printed value ([`equationA15_printed_false`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1651)). The divergence `∝ √N` stands
([`equationA15_tendsto_atTop`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1634)).

### E24. Eqs. (B4)-(B5): the directed conditioned prior

```tex
Analogously for the conditioned degree prior we need to account for the
joint (in, out)-degree distribution,
\begin{equation}
  P(\bm{k}|\bm{\eta}) = \prod_r \frac{\prod_{k^+,k^-}\eta_{k^+,k^-}^r!}{n_r!}
\end{equation}
and an uniform hyperprior
\begin{equation}
  P(\bm{\eta}|\bm{e},\bm{b}) = \prod_r q(e_r^+, n_r)^{-1}q(e_r^-, n_r)^{-1}.
\end{equation}
```

The hyperprior (B5) counts the in- and out-degree counts separately, while (B4) conditions on the
joint counts, so the product is not normalized. One group of `n = 2` nodes with `e⁺ = e⁻ = 1`:
the four pairs of in- and out-degree sequences fall into two joint count tables, each table shared
by two of them, so each has `P(k | η) = 1/2`, and `q(1, 2)⁻² = 1`: the total is `2`
([`equationB5_printed_sum`](../../Peixoto2017/AppendixB.lean#L796)). Two corrections are normalized: (B4) with the hyperprior the inverse
number of joint count tables of each group ([`equationB5_jointCorrected_hasSum`](../../Peixoto2017/AppendixB.lean#L977)), or the separate in-
and out-degree counts with the hyperprior (B5), which is graph-tool's form and the product of two
undirected priors ([`equationB5_hasSum`](../../Peixoto2017/AppendixB.lean#L758)). By the maintainer's decision this is recorded as an
error, with the counterexample.

### E25. Typos

- l.628-632, Eq. (29): `q(m, n)` is "the number of different degree counts with the sum of degrees
  being exactly `m` and that have at most `n` non-zero counts". Read literally this counts too
  much: at `m = 3`, `n = 1` it admits `η_3 = 1` and `η_1 = 3`, two, while `q(3, 1) = 1`. Meant: the
  degree counts of `n` nodes, `∑_d η_d = n` ([`equation29`](../../Peixoto2017/DegreePrior.lean#L351)).
- Eq. (35): `C(m - 1, n - 1)/m!` for `C(m - 1, n - 1)/n!`, the number of orders of `n` distinct
  parts; Erdős and Lehner's (1.5) has `k!`, and graph-tool divides by `n!`. As printed the ratio at
  `n = 1` is `m!` ([`equation35`](../../Peixoto2017/Asymptotics/Equivalence.lean#L126), [`equation35_printed`](../../Peixoto2017/Asymptotics/Equivalence.lean#L134)).
- Eq. (46): the exponent `A_ij/2` in the self-loop factor for `A_ii/2` ([`equation46`](../../Peixoto2017/Equivalence.lean#L95)).
- Eq. (51): the exponent `e_rs/2 + 1` in the diagonal factor for `e_rr/2 + 1` ([`equation51`](../../Peixoto2017/Equivalence.lean#L555)).
- l.997-1000, Eqs. (57)-(58): "the probability of the degree counts as `B(B+1)/2` independent
  exponential variables": they are the edge counts, geometric (discrete) with mean `λ̄`
  ([`equation57_mean`](../../Peixoto2017/Equivalence.lean#L868)). The main text calls the geometric law of Sec. III C "exponential" too
  (l.606, l.712).
- Eq. (65): the exponent `-1` is missing, `P(e | b) = ((B(B+1)/2, E))⁻¹` ([`equation65`](../../Peixoto2017/Resolution.lean#L106)).
- Eq. (90), l.1517: the factor of the first level is printed `q_i^1(b_1)`, with a stray node index,
  for `q^1(b_1)`, the distribution of the whole partition `b_1` that Eq. (91) approximates
  ([`equation90`](../../Peixoto2017/Evidence.lean#L189)).
- Eq. (A5): "with an average `⟨k⟩ = (1-p)/p = E/N`": the mean of `(1 - p)p^k` is `p/(1 - p)`
  ([`equationA5_mean`](../../Peixoto2017/AppendixA.lean#L475); at `p = 1/3` it is `1/2`, not `2`, [`equationA5_printed_false`](../../Peixoto2017/AppendixA.lean#L500)); the value
  `E/N` is right ([`equationA5`](../../Peixoto2017/AppendixA.lean#L486)). The formula `(1 - p)/p` is the mean of `p(1 - p)^k`, the
  parametrization of l.606.

## 4. Missing hypotheses

Conditions without which a statement of the paper is false. The last column says where the
formalization states them.

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Sec. II, l.229-232 (E2) | bounded degrees, or `∑_i k_i(k_i - 1) = O(E)`, for multiple edges to be `O(1/N)` per edge | a hub with `h` leaves: about `1/4` self-loop per edge ([`sec2_multiedge_star`](../../Peixoto2017/Asymptotics/Model.lean#L973)) | [`sec2_multiedge_perEdge`](../../Peixoto2017/Asymptotics/Model.lean#L782) assumes degrees at most `d` |
| Sec. II, l.229-232 (E3) | assumptions on the groups, for the model of Eq. (3) with `B > 1` | `N` groups of one node, paired by `e_rs = 2`: half a pair of parallel edges per edge ([`sec2_multiedge_pairedSingletons`](../../Peixoto2017/Asymptotics/Model.lean#L1038)) | the per-edge statement is proved for the configuration model (`B = 1`) |
| Eq. (67), Sec. V (E11) | `q` divides `B` (and `B` divides `E`), for the merged partition to be the planted model with `q` groups | `B = 3`, `q = 2`: merged groups of one and two planted groups | [`sec5_rescale`](../../Peixoto2017/Resolution.lean#L192), [`sec5_rescale_log`](../../Peixoto2017/Asymptotics/Resolution.lean#L440) assume `q ∣ B` |
| Eqs. (69)-(70) (E12) | `⟨k⟩ > 2` | `⟨k⟩ ≤ 2`: the right-hand side of Eq. (68) decreases in `q`, and Eq. (70) has no positive solution | [`equation70`](../../Peixoto2017/Resolution.lean#L383) assumes `E > N`; [`equation69`](../../Peixoto2017/Asymptotics/Resolution.lean#L1949), [`sec5_sqrtN`](../../Peixoto2017/Asymptotics/Resolution.lean#L2159) and the variants assume `⟨k⟩ > 2` |
| Eq. (80) (E19) | `k_i > 0` | a node without neighbours: `P(t \| i, l)` is `0/0`, and Eq. (80) adds up to `0` ([`equation80_noNeighbours`](../../Peixoto2017/Sampling.lean#L745)) | [`equation80_sum`](../../Peixoto2017/Sampling.lean#L679), [`equation80_pos`](../../Peixoto2017/Sampling.lean#L690), [`sec6_steps`](../../Peixoto2017/Sampling.lean#L702) take weights that add up to `1` |

## 5. Redundant hypotheses

Hypotheses that the paper states for an approximate claim and that its precise form does not need.
The Lean statements leave them out.

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Eq. (18) | `B ≪ N`, and groups large enough for Stirling's approximation | [`equation18`](../../Peixoto2017/Asymptotics/Model.lean#L1275) holds for every `N` and `B`: `-N H(n) - (B - 1) ln(N + 1) ≤ ln P(b, n \| B) ≤ -N H(n)` |
| Eq. (39) | `n_r ≫ 1` (and `e_r ∝ n_r` is needed only as `e_r ≤ c n_r`) | [`equation39_bigO`](../../Peixoto2017/Asymptotics/Model.lean#L2653) holds for every group size, with one constant `K` for each `c`; [`equation39`](../../Peixoto2017/Asymptotics/Model.lean#L2668) with `K = π√(2c/3) + 1` |
| Sec. IV, l.1060-1061 | `B ≫ 1`, for `c > (2 ln 2)/B` to make `ln Λ > 0` | [`sec4_threshold_printed`](../../Peixoto2017/Equivalence.lean#L1317) holds for every `B ≥ 1` |
| Eq. (60) | `N ≫ B²` | [`equation60`](../../Peixoto2017/Asymptotics/Equivalence.lean#L733) bounds the error for every multigraph and partition into nonempty groups; `N ≫ B²` is what makes the bound small |
| Eq. (68) | `N ≫ 1`, `E ∝ N`, `B ≫ 1`, `N ≫ B` | [`equation68`](../../Peixoto2017/Asymptotics/Resolution.lean#L1446) and [`equation68_sharp`](../../Peixoto2017/Asymptotics/Resolution.lean#L1395) hold for `N ≥ 2`, `E ≥ 0` and `1 ≤ q ≤ N/2`, with an explicit error |
| `B* = min(B, B_max)`, Sec. V | `B ≫ 1` | [`sec5_sqrtN_small`](../../Peixoto2017/Asymptotics/Resolution.lean#L2229) covers `B/√N → 0`, bounded `B` included: the error of Eq. (68), `O(B ln N)`, is `o(N)` there |

Among the other statements, [`plantedFlatLogJoint_exists_isMaxOn`](../../Peixoto2017/Asymptotics/Resolution.lean#L1178) (Eq. (67)) assumes of `N` only
that the range `[1, b]` of `q` lies in `[1, N/2]`, and [`sec6_ergodic_stay`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L899) (Sec. VI) assumes no
positivity of the target. [`equation96`](../../Peixoto2017/Evidence.lean#L170) (Eq. (96)) assumes only that the label distributions
`q_i^l` of the nodes sum to `1`: the entropy of their product is `H_l` without their nonnegativity.
The count of [`sec3e_locality_newGroup`](../../Peixoto2017/Costs.lean#L1536) (E9) holds for every bottom partition, with empty groups or
with `i` alone in its group; the partition onto its groups and the node not alone in its group,
which make the move one of the sampler's into a new nonempty group, are hypotheses of
[`sec3e_locality_newGroup_unbounded`](../../Peixoto2017/Costs.lean#L1615) only. The positivity
hypotheses of the statements on description lengths ([`equation11`](../../Peixoto2017/Inference.lean#L79), [`equation12`](../../Peixoto2017/Inference.lean#L88),
[`posterior_isMax_iff`](../../Peixoto2017/Inference.lean#L104)) and of [`sec3b_marginal`](../../Peixoto2017/Asymptotics/Model.lean#L1487) replace the paper's infinite description length of
a zero probability, since Lean's `Real.log 0` is `0`.

## 6. How the formalization reads the paper

Representation:

- A multigraph on the nodes `Fin N` is its matrix of adjacency counts `A` with `IsAdj A`: symmetric,
  with `A_ii` twice the number of self-loops at `i`, as in the paper. A partition is a map
  `b : Fin N → Fin B` (labelled groups); the groups are nonempty when `b` is surjective, and the
  prior (23) is zero otherwise. Bridges in [`Peixoto2017/Bridges.lean`](../../Peixoto2017/Bridges.lean) identify these with the
  multigraphs, block counts and pairings of `NetworkScience`. The unlabelled partitions of E17 are
  Mathlib's partitions of the finite set of nodes ([`UnlabelledPartition`](../../Peixoto2017/Asymptotics/Chain.lean#L110), a `Finpartition`), and
  [`forgetLabels`](../../Peixoto2017/Asymptotics/Chain.lean#L116) maps a labelled partition to its groups.
- Probabilities are real numbers, and a distribution is a family with `HasSum … 1`. The likelihood
  (3) is defined as the law of the multigraph of a uniformly random pairing of the half-edges
  among the pairings with the given block counts, and Eqs. (1)-(3) are theorems about it. The
  joints are taken at `k = k̂(A)` and `e = ê(A, b)`, the only values of positive probability
  (Eqs. (7)-(10), [`equation7`](../../Peixoto2017/Inference.lean#L54)).
- The levels of the hierarchy follow Eq. (43), graph-tool's reading (E8): the bottom partition `b`
  is the paper's `b_1`, and a `Hierarchy B` holds `b_2, …, b_L`, each partitioning the groups of
  the level below, with `B_L = 1`. The hierarchical model sums over hierarchies of every depth with
  no prior on the depth ([`equation44_hasSum`](../../Peixoto2017/Hierarchy.lean#L625)); the prior `P(L) = 1/L_max` changes the posterior by
  a constant factor ([`sec3d_depthPrior`](../../Peixoto2017/Hierarchy.lean#L738)).
- Eq. (19)'s density with `δ(1 - ∑_r p_r)` is an integral over the coordinates of all groups but
  the last; the canonical marginals (51), (55) integrate `θ` over the free coordinates of the
  simplices of the groups ([`canonicalMarginal`](../../palomar/Peixoto2017/Challenge.lean#L332)), those of NetSciSbm with the last node of each group as
  its base ([`freeSimplex_eq_simplexCoords`](../../Peixoto2017/Bridges.lean#L209), [`thetaOfFree_eq_completeSimplex`](../../Peixoto2017/Bridges.lean#L215)).
- The running times are counts of steps (module docstring of [`Peixoto2017/Costs.lean`](../../Peixoto2017/Costs.lean)). An
  algorithm is a program in the state monad [`Costed`](../../Peixoto2017/Costed.lean#L19) ([`Peixoto2017/Costed.lean`](../../Peixoto2017/Costed.lean)), whose state
  counts the steps. A step evaluates a bounded number of arithmetic operations, comparisons,
  integer parts and logarithms, each of unit cost, as on a random-access machine whose words hold
  the numbers, and reads or writes a bounded number of array entries. The cost of arithmetic on
  large numbers is not counted, as in the paper's statements.
- The arrays are inputs, created once before the algorithms run ([`GroupStats`](../../Peixoto2017/Costs.lean#L362)): the statistics
  `e_rs`, `e_r`, `n_r` and `η_d^r` of the partition, the half-edges of each group with the position
  of each half-edge, the partition itself, and a scratch array of counters indexed by the groups,
  which each use clears entry by entry ([`clearScratch`](../../Peixoto2017/Costs.lean#L506)), so that no move creates an array of size
  `B`. The adjacency list of a node holds its neighbours with multiplicity. The tables of `ln m!`,
  `ln m!!` and `ln q(m, n)` are inputs computed once before the inference, holding exact values at
  every argument, each read in one step ([`LogTables`](../../Peixoto2017/Costs.lean#L462)); the table of `q` itself is built by [`qTable`](../../Peixoto2017/Costs.lean#L251).
  The bounds on running times assume such tables. The paper's table of `q` is exact for `m < 10^4`
  only (l.676-678): for larger arguments the paper computes `q(m, n)` by the approximations
  (31)-(35), which these bounds do not cover (Section 9). The random
  inputs of a sweep (the proposed groups or the draws that give them, and the thresholds of
  acceptance) are inputs too, with laws that do not depend on the state. A threshold `θ = ln u`,
  with `u` uniform on `(0, 1)`, accepts a move with the probability `min{1, e^Δ ρ}` of Eq. (77)
  ([`sec6_threshold_accept`](../../Peixoto2017/Costs.lean#L2651)).
- The mean-field form of Sec. VII presupposes hierarchical partitions of a fixed shape: a depth, and
  numbers of labels `B_1, …, B_L` of the levels, each level labelling the labels of the level below,
  with groups allowed to be empty ([`NestedConfig`](../../Peixoto2017/Evidence.lean#L149)), as when the chain of Sec. VI runs at a fixed
  depth. The joint of the model on them ([`shapeJoint`](../../Peixoto2017/Evidence.lean#L1043)) is the joint of the library's hierarchy that
  the configuration forms ([`upperHierarchy`](../../Peixoto2017/Evidence.lean#L1030)), and is zero on a configuration with an empty group.
  Its sum over the configurations of one shape is the sum of the joint over the hierarchical
  partitions of that shape, at most the evidence `P(A)` ([`modelEvidence`](../../Peixoto2017/Comparison.lean#L31),
  [`equation94_nestedJoint`](../../Peixoto2017/Evidence.lean#L1081)); the paper's `ln P(A)` sums over all the shapes, on which no product
  form is defined.

Readings of the approximate claims:

- Eq. (18): explicit bounds, `-N H(n) - (B - 1) ln(N + 1) ≤ ln P(b, n | B) ≤ -N H(n)`
  ([`equation18`](../../Peixoto2017/Asymptotics/Model.lean#L1275)), which is how the paper uses it, `-N H(n) + O(B ln N)`. The term `-B ln N` is not
  the second-order term: for fixed `B` and sizes proportional to `N` it is `-((B - 1)/2) ln N`, by
  Stirling's formula with its `√(2πn)` factors (stated in the docstring, not proved). "A deeper
  hierarchy gains at most `O(ln N)` per group" is [`sec3b_marginal`](../../Peixoto2017/Asymptotics/Model.lean#L1487).
- Sec. II, multiple edges: per edge, for the configuration model with bounded degrees (E1-E3).
- Sec. III C: "approaches a Poisson" and "approaches" the geometric law are pointwise limits of the
  law of the degree of one node as `n_r → ∞` with `e_r/n_r → c` ([`sec3c_poisson`](../../Peixoto2017/Asymptotics/Model.lean#L1768),
  [`sec3c_geometric`](../../Peixoto2017/Asymptotics/Model.lean#L1994)), with the moments of the limits.
- Eq. (39): `O(√n_r)` as one constant `K` for each `c`, so that
  `|ln P(k | e, b) + ∑_r n_r H(η_r)| ≤ K ∑_r √n_r` for every group size with `e_r ≤ c n_r`
  ([`equation39_bigO`](../../Peixoto2017/Asymptotics/Model.lean#L2653)); [`equation39`](../../Peixoto2017/Asymptotics/Model.lean#L2668) gives the explicit `K = π√(2c/3) + 1`.
- Sec. IV, l.908-915: replacing `ln m!` by `m ln m - m` in the factorials of the block counts and
  degrees turns the logarithm of Eq. (3) into that of Eq. (46) exactly ([`sec4_stirling`](../../Peixoto2017/Equivalence.lean#L174)); the true
  difference is the signed sum of the remainders of Stirling's formula ([`sec4_stirling_remainder`](../../Peixoto2017/Asymptotics/Equivalence.lean#L568)),
  of the order of the sum of the logarithms of the counts, negligible against the log-likelihoods
  only when the counts are large.
- Sec. IV, l.1006-1015: option 2 is the microcanonical model with the priors (26) and (40) times
  the probability `P(E | B)` of the number of edges ([`sec4_same`](../../Peixoto2017/Equivalence.lean#L942)). This factor depends on `B`, so
  the two models assign proportional probabilities to partitions with the same number of groups,
  and "not distinguishable from data" holds among those.
- Eq. (60): an explicit error bound ([`equation60`](../../Peixoto2017/Asymptotics/Equivalence.lean#L733)) from the exact identity [`equation60_exact`](../../Peixoto2017/Equivalence.lean#L1046).
  "`ln Λ = O(B²)`" is the bound `ln Λ ≤ B²` on the right-hand side of Eq. (62) for `c ≤ 1`, with the
  exact order `cB²/2` ([`sec4_orderB2`](../../Peixoto2017/Equivalence.lean#L1300), [`sec4_orderB2_limit`](../../Peixoto2017/Asymptotics/Equivalence.lean#L885)).
- Sec. IV, l.1074-1080: the "terms" of Eqs. (51) and (55) are the factors of the pairs of groups
  and of the groups into which these marginal likelihoods split ([`sec4_cost_option1_factors`](../../Peixoto2017/Costs.lean#L1775),
  [`sec4_cost_option2_factors`](../../Peixoto2017/Costs.lean#L1805)). A move changes at least `B - k_i - 2` and at most `2B + 2` factors
  of Eq. (51) ([`sec4_cost_option1`](../../Peixoto2017/Costs.lean#L1836)), `Θ(B)` for nodes of bounded degree, and at most
  `4(k_i + 2) + 2` factors of Eq. (55), whatever `B` ([`sec4_cost_option2`](../../Peixoto2017/Costs.lean#L1990)).
- Sec. V: the planted log-joints are functions of real `N`, `E` and `q`, with `x! = Γ(x + 1)`, and
  equal the logarithm of the library's joints at integer `q` dividing `N` and `E`, less `ln Ξ(A)`.
  Eq. (68) is an expansion with an explicit error, uniformly for `1 ≤ q ≤ N/2` (two nodes per
  group). `B_max = x(⟨k⟩)√N` and `B* = min(B, B_max)` are limits of every maximizer as `N → ∞`
  with `E/N → ⟨k⟩/2`, in each regime of `B/√N` ([`equation69`](../../Peixoto2017/Asymptotics/Resolution.lean#L1949), [`sec5_sqrtN`](../../Peixoto2017/Asymptotics/Resolution.lean#L2159), [`sec5_sqrtN_atTop`](../../Peixoto2017/Asymptotics/Resolution.lean#L2201),
  [`sec5_sqrtN_small`](../../Peixoto2017/Asymptotics/Resolution.lean#L2229)). The range `q ≤ N/2` is wider than the paper's `q ≤ B ≪ N`; for `q` of order
  `N` the proofs use the sharp error of Eq. (68), [`equation68_sharp`](../../Peixoto2017/Asymptotics/Resolution.lean#L1395). The uniform hyperprior of the
  degrees is read for regular degree sequences ([`sec5_variants_regular`](../../Peixoto2017/Asymptotics/Resolution.lean#L3362)), since its value at the
  merged groups depends on degree counts that the planted model leaves free.
- Sec. VI: [`sec6_ergodic`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L949) reads the chain on the labelled hierarchies of a fixed depth `L` (with
  levels of one group below the top allowed), as one Metropolis-Hastings kernel whose proposal
  ranges over all levels, objects and target groups, and whose acceptance uses the probabilities of
  the labelled moves, in which the new group takes the last label. Its stationary law is the
  posterior (74), but its acceptance is not the printed one, which takes the probabilities that
  Eqs. (79)-(80) give to a move and to its reverse; with the printed acceptance the chain samples
  another law (E17). The chain as printed, and the chain with the factor `B'!/B!` that samples
  Eq. (74), are stated on the unlabelled partitions of a level whose moves are not constrained,
  with the other levels fixed
  ([`sec6_ergodic_printedChain`](../../Peixoto2017/Asymptotics/Chain.lean#L747), [`sec6_ergodic_correctedChain`](../../Peixoto2017/Asymptotics/Chain.lean#L2033)), and for the model at depth two
  ([`sec6_ergodic_corrected`](../../Peixoto2017/Asymptotics/Chain.lean#L2065)); the chain as printed on the labelled
  partitions is stated for every deterministic rule for the labels after a move, which the paper
  does not fix ([`LabelRule`](../../Peixoto2017/Asymptotics/Chain.lean#L925), [`printedLabelledKernel_lump`](../../Peixoto2017/Asymptotics/Chain.lean#L1014)). The paper's sweeps, level by level,
  compose such kernels. Their convergence is not covered; at two nodes no sweep of the chain as
  printed has Eq. (74) as a stationary law (E17, [`sec6_ergodic_printed_false_sweep`](../../Peixoto2017/Asymptotics/Chain.lean#L1899)), and their
  cost at the bottom level is covered by the running times, below. The paper's "ergodicity" is
  irreducibility; the convergence needs aperiodicity too, which the proposal of the current group
  (`s = r`) gives
  ([`sec6_ergodic_stay`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L899)). "The proposals do not bias the partitions" is detailed balance for any
  positive proposal ([`sec6_detailedBalance`](../../Peixoto2017/Sampling.lean#L643)). The greedy limit `β → ∞` is the Metropolis-Hastings
  chain of `π^β`, whose law concentrates on the maximizers ([`sec6_beta_detailedBalance`](../../Peixoto2017/Sampling.lean#L790),
  [`sec6_beta_concentration`](../../Peixoto2017/Sampling.lean#L811)).
- Running times (Secs. III C, III E and VI): an `O(·)` is an explicit bound on the number of steps,
  the same for every `B`:
  - the table of `q(m, n)` for `n ≤ m ≤ M`, filled by the recurrence (30) from `q(0, 0) = 1`, the
    boundary value of E5 (Section 7), in at most `(M + 1)²` steps ([`sec3c_table_correct`](../../Peixoto2017/Costs.lean#L330), [`sec3c_table_steps`](../../Peixoto2017/Costs.lean#L343));
  - the change of the log-joint under a move of node `i`, in at most `8(k_i + 1)` steps, equal to
    the change of the joint of Eq. (44) for each of the three priors of the degrees
    ([`sec3e_moveDelta_correct`](../../Peixoto2017/Costs.lean#L1419), [`sec3e_moveDelta_steps`](../../Peixoto2017/Costs.lean#L1448));
  - the forward and reverse probabilities of Eq. (80), in at most `3(k_i + 1)` steps
    ([`sec6_moveProposals_correct`](../../Peixoto2017/Costs.lean#L3294), [`sec6_moveProposals_steps`](../../Peixoto2017/Costs.lean#L3321)), and a draw of Eq. (80) by the steps
    1-3 of Sec. VI, in at most seven steps from uniform random inputs, with the law of Eq. (80)
    ([`sec6_drawEq80_steps`](../../Peixoto2017/Costs.lean#L3479), [`sec6_drawEq80_law`](../../Peixoto2017/Costs.lean#L3691));
  - a sweep of the bottom level, in at most `21(N + E)` steps, `23(N + E)` with the proposal ratio
    of Eq. (80) in the acceptance and `31(N + E)` with drawn proposals ([`sec6_sweep_steps`](../../Peixoto2017/Costs.lean#L3083),
    [`sec6_sweepEq80_steps`](../../Peixoto2017/Costs.lean#L3409), [`sec6_sweepDraw_steps`](../../Peixoto2017/Costs.lean#L3939)), and in at most `58E`, `64E` and `80E` steps
    when no node is isolated ([`sec6_sweep_steps_of_degree_pos`](../../Peixoto2017/Costs.lean#L3106),
    [`sec6_sweepEq80_steps_of_degree_pos`](../../Peixoto2017/Costs.lean#L3431), [`sec6_sweepDraw_steps_of_degree_pos`](../../Peixoto2017/Costs.lean#L3960)). The paper's `O(E)`
    needs the nodes to have neighbours, since a sweep visits every node.

  The moves are the sampler's moves that keep the number of groups: node `i`, not alone in its
  group, moves to another existing group in the same group of level 2. A proposal of the new group
  of Eqs. (79)-(80), and a move of a node alone in its group, are rejected; the cost of the paper's
  sweep, which also creates and empties groups, is the subject of E9. A sweep attempts one move for
  each node, in a fixed order, and reaches the partition that the Metropolis-Hastings decisions on
  the joint give, with arrays that hold it ([`sec6_sweep_correct`](../../Peixoto2017/Costs.lean#L3059), [`sec6_sweepEq80_correct`](../../Peixoto2017/Costs.lean#L3380); with drawn proposals, attempt by
  attempt, [`sec6_sweepDrawStep_correct`](../../Peixoto2017/Costs.lean#L3885)).
- Sec. VII: Eq. (84) is stated for countable families with a posterior of finite entropy
  ([`equation84_tsum`](../../Peixoto2017/Comparison.lean#L141)), since the nested states are infinitely many; [`equation84`](../../Peixoto2017/Comparison.lean#L163) is its finite
  case.
- Sec. VII, l.1501-1503: "a model class with a larger entropy will be preferred over another with
  less variance, even if their posterior probabilities are on average the same" is read with equal
  prior probabilities of the two classes and equal posterior averages of their log-joints. Then
  `ln Λ_2 = H - H'`, and `Λ_2 > 1` exactly when the first class has the larger posterior entropy
  ([`sec7_entropyMeaning`](../../Peixoto2017/Comparison.lean#L284)).
- Sec. VII, Eqs. (90)-(96): the forms of the posterior that Eqs. (90)-(91) assume are hypotheses,
  and Eq. (94), printed with `≈`, is the identity that holds under them. A distribution that
  factorizes over the levels and over the nodes of the upper levels has as its entropy that of its
  first level plus the `H_l` ([`equation90`](../../Peixoto2017/Evidence.lean#L189), [`equation96`](../../Peixoto2017/Evidence.lean#L170)). The Bethe form (91) is read as printed
  on a multigraph: the pair factor `q_ij` to the power `A_ij` for `i < j`, the node factor `q_i` to
  the power `1 - k_i`, a self-loop counted twice in `k_i` with no pair factor of its own, and a
  negative power of zero read as zero. A double edge and a self-loop are then cycles, and Eqs. (91)
  and (95) are stated on simple forests: there the Bethe form built from consistent node and pair
  marginals is a distribution with these marginals and entropy `H_1` ([`equation91`](../../Peixoto2017/Evidence.lean#L710),
  [`equation95`](../../Peixoto2017/Evidence.lean#L744)). On a triangle, a double edge and a self-loop it is not, for the marginals of the
  uniform law on the two constant labellings ([`equation91_not_forest`](../../Peixoto2017/Evidence.lean#L888)). Eq. (94) holds with
  equality when the posterior is the Bethe form of its first-level marginals on a forest times the
  product of its marginals at the upper levels ([`equation94`](../../Peixoto2017/Evidence.lean#L974)); the error of the approximation for a
  posterior of another form is not bounded.
- Appendix A: the thermodynamic limit is a limit along any filter with `N → ∞` and `E/N → c`, at
  the exact solution of the constraints (A9)-(A10) ([`BoseLimit`](../../Peixoto2017/Asymptotics/AppendixA.lean#L73)). Eq. (A13) is the ratio of the two
  sides tending to `1`, uniformly in the degrees `1 ≤ k = o(E)`; Eq. (A16) the two limit forms of
  the profile, and of the occupations along sequences of degrees.
- Sec. III B, footnote: "the most likely partition will never contain empty groups" holds when
  the number of groups is maximized together with the partition ([`sec3b_footnote_surjective`](../../Peixoto2017/PartitionPrior.lean#L569)); at
  a fixed `B > N` every partition has an empty group.
- Appendix B: the directed priors are products of two undirected ones, as the paper says; the
  conditioned prior is read with separate in- and out-degree counts, and the joint-count version
  with its corrected hyperprior (E24).
- Beyond the paper: graph-tool's description lengths (`BlockState.entropy()`,
  `NestedBlockState.entropy()`, version 2.98) are minus the logarithms of the flat and hierarchical
  joints (`GraphTool.flatEntropy_eq_neg_log_flatJoint`, `GraphTool.nestedEntropy_eq_neg_log_nestedJoint`),
  for hierarchies whose top level has one group.

Corrected statements (Section 3):

- Sec. II (E1-E3): the per-edge reading, for the configuration model with bounded degrees; the
  printed reading refuted ([`sec2_multiedge_cubic`](../../Peixoto2017/Asymptotics/Model.lean#L871), [`sec2_multiedge_star`](../../Peixoto2017/Asymptotics/Model.lean#L973),
  [`sec2_multiedge_pairedSingletons`](../../Peixoto2017/Asymptotics/Model.lean#L1038)).
- Eq. (29) (E25): the degree counts of `n` nodes ([`equation29`](../../Peixoto2017/DegreePrior.lean#L351)).
- Eq. (30) (E5): `q(0, n) = 1` ([`equation30_boundary`](../../Peixoto2017/DegreePrior.lean#L434)).
- Eq. (35) (E25): `n!` ([`equation35`](../../Peixoto2017/Asymptotics/Equivalence.lean#L126)).
- Eq. (36) (E6): at the window of Erdős and Lehner's theorem ([`equation36`](../../Peixoto2017/Asymptotics/Equivalence.lean#L164)); the printed range
  refuted ([`equation36_printed`](../../Peixoto2017/Asymptotics/Equivalence.lean#L454)).
- Eq. (37) (E7): the sum over all nonzero `k` ([`equation37`](../../Peixoto2017/DegreePrior.lean#L467)).
- Secs. III D-E (E8): the levels of Eq. (43); `L = 1` gives the flat joint times `1/B`
  ([`sec3d_oneLevel`](../../Peixoto2017/Hierarchy.lean#L672), [`sec3d_oneLevel_ne`](../../Peixoto2017/Hierarchy.lean#L694)).
- Sec. III E, the terms that a move changes (E9): `O(k_i)` for the moves that keep the number of
  groups ([`sec3e_moveDelta_correct`](../../Peixoto2017/Costs.lean#L1419), [`sec3e_moveDelta_steps`](../../Peixoto2017/Costs.lean#L1448)); the printed claim refuted for a move
  into a new group ([`sec3e_locality_newGroup`](../../Peixoto2017/Costs.lean#L1536), [`sec3e_locality_newGroup_unbounded`](../../Peixoto2017/Costs.lean#L1615)).
- Eqs. (46), (51), (57) (E25): `A_ii/2`, `e_rr/2 + 1`, edge counts with geometric laws.
- Sec. IV (E10): `ln Λ = -B ln 2 + (B(B+1)/2) ln(1 + 1/B)` at the fully random network
  ([`sec4_random`](../../Peixoto2017/Equivalence.lean#L1345)).
- Eq. (65) (E25): the exponent `-1` ([`equation65`](../../Peixoto2017/Resolution.lean#L106)).
- Eq. (67) (E11): `q ∣ B` ([`sec5_rescale`](../../Peixoto2017/Resolution.lean#L192)).
- Eqs. (69)-(70) (E12): `⟨k⟩ > 2` ([`equation70`](../../Peixoto2017/Resolution.lean#L383)).
- Sec. V, cost of `P(e)` (E13): the regime `ln B = o(ln E)` ([`sec5_costPe_largeB`](../../Peixoto2017/Asymptotics/Equivalence.lean#L991)).
- Sec. V, variants (E14): `B_max = x₁(⟨k⟩)√N` and `x(⟨k⟩)√N` ([`sec5_variants_canonical51`](../../Peixoto2017/Asymptotics/Resolution.lean#L3008),
  [`sec5_variants_canonical55`](../../Peixoto2017/Asymptotics/Resolution.lean#L3040)).
- Eq. (71) (E15): the argument `Eσ^l/B` and the factors `1/B_{l-1}` ([`equation71`](../../Peixoto2017/Resolution.lean#L565)).
- Eqs. (72)-(73) (E16): the coefficient `(σ + 2)/2` and the constant `(σ - 1)(⟨k⟩ - 2)/(2σ)`
  ([`equation72`](../../Peixoto2017/Asymptotics/Resolution.lean#L3787), [`equation73`](../../Peixoto2017/Asymptotics/Resolution.lean#L4831)).
- Sec. VI, the law of the chain (E17): the law that the chain as printed samples, Eq. (74) with the
  partition prior divided by `B!` ([`sec6_ergodic_printedChain_tendsto`](../../Peixoto2017/Asymptotics/Chain.lean#L907), [`oneLabellingLaw_eq`](../../Peixoto2017/Asymptotics/Chain.lean#L730)), and
  the chain with the factor `B'!/B!` in the acceptance, which samples Eq. (74)
  ([`sec6_ergodic_corrected`](../../Peixoto2017/Asymptotics/Chain.lean#L2065)); the printed claim refuted ([`sec6_ergodic_printed_false`](../../Peixoto2017/Asymptotics/Chain.lean#L1687),
  [`sec6_ergodic_printed_false_labelled`](../../Peixoto2017/Asymptotics/Chain.lean#L1793), [`sec6_ergodic_printed_false_sweep`](../../Peixoto2017/Asymptotics/Chain.lean#L1899)).
- Eq. (75) (E18): the first equality only ([`equation75`](../../Peixoto2017/Sampling.lean#L102)); the conditionals of the levels
  ([`sec6_levelConditional`](../../Peixoto2017/Sampling.lean#L569), [`sec6_bottomConditional`](../../Peixoto2017/Sampling.lean#L615)).
- Eq. (80) (E19): for `k_i > 0` ([`equation80_sum`](../../Peixoto2017/Sampling.lean#L679)).
- Eq. (90) (E25): `q^1(b_1)` for the first level ([`equation90`](../../Peixoto2017/Evidence.lean#L189)).
- Appendix A (E21-E23, E25): the mean `p/(1 - p)`, `e^{-λ} = 1 - e^{-Nμ}`, the factor `2ζ(3)`, and
  the limits at the exact constraints with the condensate at degree `0` ([`equationA5_mean`](../../Peixoto2017/AppendixA.lean#L475),
  [`appA_solve`](../../Peixoto2017/AppendixA.lean#L888), [`equationA15`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1602), [`appA_condensation`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1280)).
- Eqs. (B4)-(B5) (E24): separate in- and out-degree counts, or the joint counts with their own
  hyperprior ([`equationB5_hasSum`](../../Peixoto2017/AppendixB.lean#L758), [`equationB5_jointCorrected_hasSum`](../../Peixoto2017/AppendixB.lean#L977)).

## 7. Departures from the paper's proofs

Every other proof makes the paper's argument, or, where the paper states a result without
derivation, the standard one. Where a proof follows the paper's argument and corrects a wrong step
of it (E10, E15, E16 for Eq. (72), E17, E23), or makes it for the cases where the claim holds (E9, the
moves that keep the number of groups), the correction is the finding of Section 3. The
docstrings of the proofs below state each departure ("Departure from the paper"), and
[`route_differences.tsv`](route_differences.tsv) records the routes that differ.

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Sec. III C, the geometric law ([`sec3c_geometric`](../../Peixoto2017/Asymptotics/Model.lean#L1994)) | Appendix A: the geometric law in the canonical ensemble (Eqs. (A1)-(A5)), then the asserted approach of the microcanonical prior to it | the exact law of the degree under Eq. (26) and its limit, by the ratio of consecutive terms; Eq. (A4) identifies the limit ([`sec3c_geometric_canonical`](../../Peixoto2017/Asymptotics/Model.lean#L2072)) | the asserted step is the content of the claim and has no argument to follow | E4 |
| Sec. III C, the table of `q(m, n)` ([`sec3c_table_correct`](../../Peixoto2017/Costs.lean#L330), [`sec3c_table_steps`](../../Peixoto2017/Costs.lean#L343)) | the recurrence (30) with its printed boundary conditions, `q(m, 1) = 1` for `m > 0` and `q(m, n) = 0` for `m ≤ 0` or `n ≤ 0` | the recurrence (30) from `q(0, 0) = 1` and `q(m, 0) = 0` for `m ≥ 1`, with `q(m - n, n)` read at `q(m - n, min(n, m - n))`, inside the table | the printed boundary conditions give wrong values, `q(2, 2) = 1` | E5 |
| Eq. (39) ([`equation39_log_q_bigO`](../../Peixoto2017/Asymptotics/Model.lean#L2385), [`equation39_bigO`](../../Peixoto2017/Asymptotics/Model.lean#L2653), [`equation39_trueCounts_bigO`](../../Peixoto2017/Asymptotics/Model.lean#L2722)) | `ln q(e_r, n_r) = O(√n_r)` read off Eqs. (36) and (38) | `q(m, n) ≤ q(m, m) = p(m)` and Eq. (38), without Eq. (36); the constant is not explicit. The forms with explicit constants ([`equation39_log_q`](../../Peixoto2017/Asymptotics/Model.lean#L2464), [`equation39`](../../Peixoto2017/Asymptotics/Model.lean#L2668), [`equation39_trueCounts`](../../Peixoto2017/Asymptotics/Model.lean#L2738)) use the elementary generating-function bound `p(m) ≤ e^{π√(2m/3)}` ([`Nat.partitionNumberAtMost_le_exp`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/UpperBound/Basic.lean#L207)) in place of Eq. (38), an alternative to the paper's route that no proof of a result of the paper uses | the formal reading of Eq. (36) ([`equation36`](../../Peixoto2017/Asymptotics/Equivalence.lean#L164)) is a limit in Erdős and Lehner's window `n ≈ (√(6m)/(2π)) ln m`, which excludes `n ∝ m`; `q(m, n) ≤ p(m)` is the inequality that Eq. (36) refines | E6 |
| Eq. (73) ([`equation73`](../../Peixoto2017/Asymptotics/Resolution.lean#L4831)) | the maximum of `(E - N) ln q - c q ln E`, with the leading form of `ln P(e)` before Eq. (72) | the maximum of the joint with the sharp form of Eq. (68) ([`equation68_sharp`](../../Peixoto2017/Asymptotics/Resolution.lean#L1395)) and the expansion of `ln P(e)` at real `q`, whose leading term is the partition priors of the upper levels ([`equation72_real`](../../Peixoto2017/Asymptotics/Resolution.lean#L4205)) | the paper's leading form fails at the maximizer `q ~ N/ln N`, and the coarse error of Eq. (68) is of the order of the terms that fix the maximizer | E16 |
| Eq. (76) ([`sec6_levelConditional`](../../Peixoto2017/Sampling.lean#L569), [`sec6_bottomConditional`](../../Peixoto2017/Sampling.lean#L615)) | the per-level posteriors read off the second equality of Eq. (75) | the conditional of one level computed from the factorization of the joint by levels, the numerator of the first equality of Eq. (75) | the second equality of Eq. (75) is false | E18 |
| Eqs. (A1)-(A2), maximum entropy ([`equationA1_maxEntropy`](../../Peixoto2017/AppendixA.lean#L414), [`equationA1_maxEntropy_unique`](../../Peixoto2017/AppendixA.lean#L431)) | the saddle point of the Lagrangian (A1) | the Gibbs inequality summed with the constraints | a stationary point is not shown to be the maximum | E20 |
| Appendix A, `μ ≈ √(ζ(2)/E)` ([`appA_mu_sqrt_tendsto`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1266), and through it Eqs. (A13), (A15)) | `λ → 0` from the solution of Eq. (A11), then Eq. (A12) | `λ → 0` from the term `k = 0` of the exact count constraint (the condensate), with Eqs. (A11)-(A12) and explicit errors between the sums and the integrals | the solution of Eq. (A11) is not the `λ` of the constraints | E21, E22 |

## 8. What each result depends on

Generated from the output of [`scripts/Audit.lean`](../../scripts/Audit.lean), in the order of the paper. Every result listed
depends only on the axioms [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound); the last column lists
the results from prior work (Section 2) that its proof reaches.

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Eq. (1) | [`equation1`](../../Peixoto2017/Model.lean#L70) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (1) | [`omega_eq_xi`](../../Peixoto2017/Model.lean#L316) | none |
| Eq. (1) | [`card_isPairing`](../../Peixoto2017/Model.lean#L324) | none |
| Eq. (2) | [`equation2`](../../Peixoto2017/Model.lean#L78) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (3) | [`logLikelihoodWith_logFactorial`](../../Peixoto2017/Equivalence.lean#L147) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (3) | [`equation3`](../../Peixoto2017/Model.lean#L240) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (3) | [`equation3_hasSum`](../../Peixoto2017/Model.lean#L271) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (3) | [`isAdj_pairingAdj`](../../Peixoto2017/Model.lean#L302) | none |
| Eq. (3) | [`degree_pairingAdj`](../../Peixoto2017/Model.lean#L309) | none |
| Sec. II, multiple edges | [`sec2_multiedge_selfLoops`](../../Peixoto2017/Asymptotics/Model.lean#L560) | none |
| Sec. II, multiple edges | [`sec2_multiedge_parallelPairs`](../../Peixoto2017/Asymptotics/Model.lean#L576) | none |
| Sec. II, multiple edges | [`sec2_multiedge`](../../Peixoto2017/Asymptotics/Model.lean#L656) | none |
| Sec. II, multiple edges | [`sec2_multiedge_perEdge`](../../Peixoto2017/Asymptotics/Model.lean#L782) | none |
| Sec. II, multiple edges | [`sec2_multiedge_cubic`](../../Peixoto2017/Asymptotics/Model.lean#L871) | none |
| Sec. II, multiple edges | [`sec2_multiedge_star`](../../Peixoto2017/Asymptotics/Model.lean#L973) | none |
| Sec. II, multiple edges | [`sec2_multiedge_twoSingletons`](../../Peixoto2017/Asymptotics/Model.lean#L1014) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. II, multiple edges | [`sec2_multiedge_pairedSingletons`](../../Peixoto2017/Asymptotics/Model.lean#L1038) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (4) | [`equation4_hasSum`](../../Peixoto2017/Hierarchy.lean#L588) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454), [`NetworkScience.Multigraph.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Count/Multigraphs.lean#L61), [`ProbabilityTheory.card_countVec_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/PoissonSplitting.lean#L38), [`Fintype.natCard_card_fiber_eq_multinomial`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/ClassCount.lean#L242) |
| Eq. (6) | [`sum_posterior`](../../Peixoto2017/Inference.lean#L45) | none |
| Eq. (7) | [`equation7`](../../Peixoto2017/Inference.lean#L54) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (11) | [`equation11`](../../Peixoto2017/Inference.lean#L79) | none |
| Eq. (12) | [`equation12`](../../Peixoto2017/Inference.lean#L88) | none |
| Sec. III A, posterior and description length | [`posterior_isMax_iff`](../../Peixoto2017/Inference.lean#L104) | none |
| Eq. (15) | [`equation15`](../../Peixoto2017/PartitionPrior.lean#L54) | none |
| Eq. (16) | [`card_blockSize_eq`](../../Peixoto2017/PartitionPrior.lean#L77) | [`ProbabilityTheory.card_countVec_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/PoissonSplitting.lean#L38) |
| Eq. (16) | [`partitionGivenSizes_eq_inv_card`](../../Peixoto2017/PartitionPrior.lean#L90) | [`ProbabilityTheory.card_countVec_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/PoissonSplitting.lean#L38) |
| Eq. (16) | [`sum_partitionGivenSizes`](../../Peixoto2017/PartitionPrior.lean#L98) | [`ProbabilityTheory.card_countVec_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/PoissonSplitting.lean#L38) |
| Eq. (16) | [`entropy_le_partitionGivenSizes`](../../Peixoto2017/PartitionPrior.lean#L116) | [`ProbabilityTheory.card_countVec_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/PoissonSplitting.lean#L38) |
| Eq. (17) | [`equation17`](../../Peixoto2017/PartitionPrior.lean#L158) | none |
| Eq. (18) | [`equation18`](../../Peixoto2017/Asymptotics/Model.lean#L1275) | none |
| Eq. (18) | [`equation18_methodOfTypes`](../../Peixoto2017/Asymptotics/Model.lean#L1450) | none |
| Sec. III B, deeper hyperpriors | [`sec3b_marginal`](../../Peixoto2017/Asymptotics/Model.lean#L1487) | none |
| Eq. (19) | [`equation19`](../../Peixoto2017/PartitionPrior.lean#L236) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Eq. (20) | [`equation20`](../../Peixoto2017/PartitionPrior.lean#L259) | none |
| Sec. III B, empty groups | [`sec3b_empty`](../../Peixoto2017/PartitionPrior.lean#L291) | none |
| Sec. III B, footnote | [`sec3b_footnote`](../../Peixoto2017/PartitionPrior.lean#L513) | none |
| Sec. III B, footnote | [`sec3b_footnote_surjective`](../../Peixoto2017/PartitionPrior.lean#L569) | none |
| Eq. (22) | [`equation22`](../../Peixoto2017/PartitionPrior.lean#L179) | none |
| Sec. III B, empty groups (canonical) | [`sec3b_canon_empty`](../../Peixoto2017/PartitionPrior.lean#L268) | none |
| Eq. (23) | [`equation23_sum`](../../Peixoto2017/PartitionPrior.lean#L597) | [`ProbabilityTheory.card_countVec_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/PoissonSplitting.lean#L38) |
| Eq. (24) | [`card_placements`](../../Peixoto2017/DegreePrior.lean#L42) | none |
| Eq. (24) | [`card_placements_degree`](../../Peixoto2017/DegreePrior.lean#L50) | [`ProbabilityTheory.card_countVec_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/PoissonSplitting.lean#L38) |
| Eq. (24) | [`equation24`](../../Peixoto2017/DegreePrior.lean#L77) | [`ProbabilityTheory.card_countVec_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/PoissonSplitting.lean#L38) |
| Eq. (24) | [`equation24_hasSum`](../../Peixoto2017/DegreePrior.lean#L203) | none |
| Eq. (25) | [`equation25`](../../Peixoto2017/DegreePrior.lean#L220) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454), [`ProbabilityTheory.card_countVec_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/PoissonSplitting.lean#L38) |
| Sec. III C, Poisson degrees | [`sec3c_poisson_exact`](../../Peixoto2017/Asymptotics/Model.lean#L1722) | none |
| Sec. III C, Poisson degrees | [`sec3c_poisson`](../../Peixoto2017/Asymptotics/Model.lean#L1768) | none |
| Sec. III C, Poisson degrees | [`sec3c_poisson_moments`](../../Peixoto2017/Asymptotics/Model.lean#L1825) | none |
| Eq. (26) | [`equation26`](../../Peixoto2017/DegreePrior.lean#L256) | none |
| Eq. (26) | [`equation26_hasSum`](../../Peixoto2017/DegreePrior.lean#L522) | none |
| Sec. III C, geometric degrees | [`sec3c_geometric_exact`](../../Peixoto2017/Asymptotics/Model.lean#L1930) | none |
| Sec. III C, geometric degrees | [`sec3c_geometric`](../../Peixoto2017/Asymptotics/Model.lean#L1994) | none |
| Sec. III C, geometric degrees | [`sec3c_geometric_moments`](../../Peixoto2017/Asymptotics/Model.lean#L2103) | none |
| Sec. III C, geometric degrees | [`sec3c_geometric_sd`](../../Peixoto2017/Asymptotics/Model.lean#L2145) | none |
| Sec. III C, geometric degrees | [`sec3c_geometric_canonical`](../../Peixoto2017/Asymptotics/Model.lean#L2072) | none |
| Eq. (28) | [`equation28`](../../Peixoto2017/DegreePrior.lean#L267) | [`Fintype.natCard_card_fiber_eq_multinomial`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/ClassCount.lean#L242) |
| Eq. (29) | [`equation29`](../../Peixoto2017/DegreePrior.lean#L351) | none |
| Eq. (29) | [`degreePrior_hasSum`](../../Peixoto2017/DegreePrior.lean#L651) | [`Fintype.natCard_card_fiber_eq_multinomial`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/ClassCount.lean#L242) |
| Eq. (30) | [`equation30`](../../Peixoto2017/DegreePrior.lean#L424) | [`Nat.partitionNumberAtMost_eq_add`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/Recurrence/Basic.lean#L167) |
| Eq. (30) | [`equation30_boundary`](../../Peixoto2017/DegreePrior.lean#L434) | none |
| Eq. (30) | [`equation30_printed`](../../Peixoto2017/DegreePrior.lean#L458) | none |
| Sec. III C, table of q(m, n) | [`sec3c_table_correct`](../../Peixoto2017/Costs.lean#L330) | [`Nat.partitionNumberAtMost_eq_add`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/Recurrence/Basic.lean#L167) |
| Sec. III C, table of q(m, n) | [`sec3c_table_steps`](../../Peixoto2017/Costs.lean#L343) | none |
| Eq. (31) | [`equation31`](../../Peixoto2017/Asymptotics/Equivalence.lean#L111) | [`External.Szekeres1951.szekeres`](../../Peixoto2017/External/Szekeres1951/Basic.lean#L68) |
| Eq. (32) | [`equation32`](../../Peixoto2017/Asymptotics/Equivalence.lean#L85) | none |
| Eq. (33) | [`equation33`](../../Peixoto2017/Asymptotics/Equivalence.lean#L94) | none |
| Eq. (34) | [`equation34`](../../Peixoto2017/Asymptotics/Equivalence.lean#L74) | none |
| Eq. (35) | [`equation35`](../../Peixoto2017/Asymptotics/Equivalence.lean#L126) | [`External.ErdosLehner1941.fewParts`](../../Peixoto2017/External/ErdosLehner1941/Basic.lean#L39) |
| Eq. (35) | [`equation35_printed`](../../Peixoto2017/Asymptotics/Equivalence.lean#L134) | none |
| Eq. (36) | [`equation36`](../../Peixoto2017/Asymptotics/Equivalence.lean#L164) | [`External.ErdosLehner1941.limitLaw`](../../Peixoto2017/External/ErdosLehner1941/Basic.lean#L53) |
| Eq. (36) | [`equation36_printed`](../../Peixoto2017/Asymptotics/Equivalence.lean#L454) | [`External.HardyRamanujan1918.partitionNumber_isEquivalent`](../../Peixoto2017/External/HardyRamanujan1918/Basic.lean#L32) |
| Eq. (37) | [`equation37`](../../Peixoto2017/DegreePrior.lean#L467) | [`Nat.partitionNumber_eq_sum_pentagonal`](https://github.com/vltanh/lean4-integer-partitions/blob/9b89f6faea7d8b9a3f90796396a93f8319edfe2f/IntegerPartitions/EulerRecurrence/Basic.lean#L150) |
| Eq. (37) | [`equation37_printed`](../../Peixoto2017/DegreePrior.lean#L498) | none |
| Eq. (38) | [`equation38`](../../Peixoto2017/Asymptotics/Equivalence.lean#L537) | [`External.HardyRamanujan1918.partitionNumber_isEquivalent`](../../Peixoto2017/External/HardyRamanujan1918/Basic.lean#L32) |
| Eq. (39) | [`equation39_log_q_bigO`](../../Peixoto2017/Asymptotics/Model.lean#L2385) | [`External.HardyRamanujan1918.partitionNumber_isEquivalent`](../../Peixoto2017/External/HardyRamanujan1918/Basic.lean#L32) |
| Eq. (39) | [`equation39_bigO`](../../Peixoto2017/Asymptotics/Model.lean#L2653) | [`External.HardyRamanujan1918.partitionNumber_isEquivalent`](../../Peixoto2017/External/HardyRamanujan1918/Basic.lean#L32) |
| Eq. (39) | [`equation39_trueCounts_bigO`](../../Peixoto2017/Asymptotics/Model.lean#L2722) | [`External.HardyRamanujan1918.partitionNumber_isEquivalent`](../../Peixoto2017/External/HardyRamanujan1918/Basic.lean#L32) |
| Eq. (40) | [`equation40_card`](../../Peixoto2017/Hierarchy.lean#L204) | [`NetworkScience.Multigraph.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Count/Multigraphs.lean#L61) |
| Eq. (40) | [`equation40_hasSum`](../../Peixoto2017/Hierarchy.lean#L228) | [`NetworkScience.Multigraph.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Count/Multigraphs.lean#L61) |
| Sec. III D, configurations not uniform | [`sec3d_nonuniform`](../../Peixoto2017/Model.lean#L335) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. III D, levels cancel | [`sec3d_telescope`](../../Peixoto2017/Hierarchy.lean#L662) | none |
| Eq. (42) | [`equation42_card`](../../Peixoto2017/Hierarchy.lean#L93) | [`NetworkScience.Multigraph.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Count/Multigraphs.lean#L61) |
| Eq. (42) | [`equation42_hasSum`](../../Peixoto2017/Hierarchy.lean#L114) | [`NetworkScience.Multigraph.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Count/Multigraphs.lean#L61) |
| Sec. III D, L = 1 | [`sec3d_oneLevel`](../../Peixoto2017/Hierarchy.lean#L672) | none |
| Sec. III D, L = 1 | [`sec3d_oneGroup`](../../Peixoto2017/Hierarchy.lean#L680) | none |
| Sec. III D, prior of the depth | [`sec3d_depthPrior`](../../Peixoto2017/Hierarchy.lean#L738) | none |
| Eq. (44) | [`equation44_hasSum`](../../Peixoto2017/Hierarchy.lean#L625) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454), [`NetworkScience.Multigraph.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Count/Multigraphs.lean#L61), [`ProbabilityTheory.card_countVec_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/PoissonSplitting.lean#L38), [`Fintype.natCard_card_fiber_eq_multinomial`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/ClassCount.lean#L242) |
| Eq. (45) | [`equation45`](../../Peixoto2017/Hierarchy.lean#L805) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. III E, locality of a move | [`sec3e_locality_edges`](../../Peixoto2017/Hierarchy.lean#L841) | none |
| Sec. III E, locality of a move | [`sec3e_locality_card`](../../Peixoto2017/Hierarchy.lean#L899) | none |
| Sec. III E, locality of a move | [`sec3e_locality_groups`](../../Peixoto2017/Hierarchy.lean#L944) | none |
| Sec. III E, locality of a move | [`sec3e_moveDelta_correct`](../../Peixoto2017/Costs.lean#L1419) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. III E, locality of a move | [`sec3e_moveDelta_steps`](../../Peixoto2017/Costs.lean#L1448) | none |
| Sec. III E, locality of a move | [`sec3e_sbmFactors`](../../Peixoto2017/Costs.lean#L1508) | none |
| Sec. III E, locality of a move | [`sec3e_locality_newGroup`](../../Peixoto2017/Costs.lean#L1536) | none |
| Sec. III E, locality of a move | [`sec3e_locality_newGroup_unbounded`](../../Peixoto2017/Costs.lean#L1615) | none |
| Sec. III E, the flat model | [`sec3d_oneLevel_ne`](../../Peixoto2017/Hierarchy.lean#L694) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (46) | [`equation46`](../../Peixoto2017/Equivalence.lean#L95) | none |
| Sec. IV, Stirling approach | [`sec4_stirling`](../../Peixoto2017/Equivalence.lean#L174) | none |
| Sec. IV, Stirling approach | [`sec4_stirling_remainder`](../../Peixoto2017/Asymptotics/Equivalence.lean#L568) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. IV, Stirling approach | [`stirlingRemainder_bounds`](../../Peixoto2017/Asymptotics/Equivalence.lean#L584) | none |
| Sec. IV, Stirling approach | [`stirlingRemainder_isLittleO`](../../Peixoto2017/Asymptotics/Equivalence.lean#L634) | none |
| Sec. IV, scale of the parameters | [`sec4_scale`](../../Peixoto2017/Equivalence.lean#L289) | none |
| Eq. (49) | [`equation49_density`](../../Peixoto2017/Equivalence.lean#L306) | none |
| Eq. (50) | [`equation50_integral`](../../Peixoto2017/Equivalence.lean#L338) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Eq. (51) | [`equation51`](../../Peixoto2017/Equivalence.lean#L555) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Sec. IV, option 1 not microcanonical | [`sec4_P1noneq`](../../Peixoto2017/Equivalence.lean#L956) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Eq. (53) | [`equation53_density`](../../Peixoto2017/Equivalence.lean#L375) | none |
| Eq. (54) | [`equation54_integral`](../../Peixoto2017/Equivalence.lean#L389) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Eq. (55) | [`equation55`](../../Peixoto2017/Equivalence.lean#L629) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Eq. (56) | [`equation56`](../../Peixoto2017/Equivalence.lean#L730) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454), [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Eq. (57) | [`equation57_hasSum`](../../Peixoto2017/Equivalence.lean#L844) | none |
| Eq. (57) | [`equation57_mean`](../../Peixoto2017/Equivalence.lean#L868) | none |
| Eq. (58) | [`equation58`](../../Peixoto2017/Equivalence.lean#L703) | none |
| Sec. IV, option 2 is microcanonical | [`sec4_same_total`](../../Peixoto2017/Equivalence.lean#L893) | none |
| Sec. IV, option 2 is microcanonical | [`sec4_same_conditional`](../../Peixoto2017/Equivalence.lean#L921) | none |
| Sec. IV, option 2 is microcanonical | [`sec4_same`](../../Peixoto2017/Equivalence.lean#L942) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454), [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Eq. (60) | [`equation60_exact`](../../Peixoto2017/Equivalence.lean#L1046) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Eq. (60) | [`equation60`](../../Peixoto2017/Asymptotics/Equivalence.lean#L733) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Sec. IV, fully random network | [`sec4_random`](../../Peixoto2017/Equivalence.lean#L1345) | none |
| Sec. IV, fully random network | [`sec4_random_printed_false`](../../Peixoto2017/Equivalence.lean#L1378) | none |
| Sec. IV, fully random network | [`sec4_random_limit`](../../Peixoto2017/Equivalence.lean#L1394) | none |
| Eq. (62) | [`equation62`](../../Peixoto2017/Equivalence.lean#L1230) | none |
| Sec. IV, threshold in c | [`sec4_threshold`](../../Peixoto2017/Equivalence.lean#L1279) | none |
| Sec. IV, threshold in c | [`sec4_threshold_printed`](../../Peixoto2017/Equivalence.lean#L1317) | none |
| Sec. IV, threshold in c | [`sec4_threshold_limit`](../../Peixoto2017/Asymptotics/Equivalence.lean#L855) | none |
| Sec. IV, c = 1/B | [`sec4_randomc`](../../Peixoto2017/Equivalence.lean#L1420) | none |
| Sec. IV, ln Λ = O(B²) | [`sec4_orderB2`](../../Peixoto2017/Equivalence.lean#L1300) | none |
| Sec. IV, ln Λ = O(B²) | [`sec4_orderB2_lower`](../../Peixoto2017/Equivalence.lean#L1331) | none |
| Sec. IV, ln Λ = O(B²) | [`sec4_orderB2_limit`](../../Peixoto2017/Asymptotics/Equivalence.lean#L885) | none |
| Sec. IV, cost of a move | [`sec4_cost_option1_factors`](../../Peixoto2017/Costs.lean#L1775) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Sec. IV, cost of a move | [`sec4_cost_option2_factors`](../../Peixoto2017/Costs.lean#L1805) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Sec. IV, cost of a move | [`sec4_cost_option1`](../../Peixoto2017/Costs.lean#L1836) | none |
| Sec. IV, cost of a move | [`sec4_cost_option2`](../../Peixoto2017/Costs.lean#L1990) | none |
| Eq. (63) | [`equation63`](../../Peixoto2017/Resolution.lean#L58) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (64) | [`equation64`](../../Peixoto2017/Resolution.lean#L81) | none |
| Eq. (65) | [`equation65`](../../Peixoto2017/Resolution.lean#L106) | none |
| Eq. (66) | [`equation66`](../../Peixoto2017/Resolution.lean#L122) | none |
| Sec. V, merged partition suffices | [`sec5_sufficient`](../../Peixoto2017/Resolution.lean#L222) | none |
| Sec. V, rescaling | [`sec5_rescale`](../../Peixoto2017/Resolution.lean#L192) | none |
| Sec. V, rescaling | [`log_flatJoint_planted`](../../Peixoto2017/Asymptotics/Resolution.lean#L380) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. V, rescaling | [`sec5_rescale_log`](../../Peixoto2017/Asymptotics/Resolution.lean#L440) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (67) | [`plantedFlatLogJoint_exists_isMaxOn`](../../Peixoto2017/Asymptotics/Resolution.lean#L1178) | none |
| Eq. (67) | [`plantedNestedLogJoint_exists_isMaxOn`](../../Peixoto2017/Asymptotics/Resolution.lean#L1186) | none |
| Eq. (67) | [`plantedCanonical1LogJoint_exists_isMaxOn`](../../Peixoto2017/Asymptotics/Resolution.lean#L1218) | none |
| Eq. (67) | [`plantedCanonical2LogJoint_exists_isMaxOn`](../../Peixoto2017/Asymptotics/Resolution.lean#L1262) | none |
| Eq. (68) | [`equation68`](../../Peixoto2017/Asymptotics/Resolution.lean#L1446) | none |
| Eq. (68) | [`equation68_sharp`](../../Peixoto2017/Asymptotics/Resolution.lean#L1395) | none |
| Eq. (69) | [`equation69`](../../Peixoto2017/Asymptotics/Resolution.lean#L1949) | none |
| Eq. (70) | [`equation70`](../../Peixoto2017/Resolution.lean#L383) | none |
| Sec. V, B* = min(B, B_max) | [`sec5_sqrtN`](../../Peixoto2017/Asymptotics/Resolution.lean#L2159) | none |
| Sec. V, B* = min(B, B_max) | [`sec5_sqrtN_atTop`](../../Peixoto2017/Asymptotics/Resolution.lean#L2201) | none |
| Sec. V, B* = min(B, B_max) | [`sec5_sqrtN_small`](../../Peixoto2017/Asymptotics/Resolution.lean#L2229) | none |
| Sec. V, cost of P(e) | [`neg_log_edgePriorUniform`](../../Peixoto2017/Asymptotics/Equivalence.lean#L912) | none |
| Sec. V, cost of P(e) | [`sec5_costPe`](../../Peixoto2017/Asymptotics/Equivalence.lean#L932) | none |
| Sec. V, cost of P(e) | [`sec5_costPe_largeB`](../../Peixoto2017/Asymptotics/Equivalence.lean#L991) | none |
| Sec. V, cost of P(e) | [`sec5_costPe_manyGroups`](../../Peixoto2017/Asymptotics/Equivalence.lean#L1089) | none |
| Sec. V, cost of P(e) | [`sec5_costPe_printed`](../../Peixoto2017/Asymptotics/Equivalence.lean#L1158) | none |
| Sec. V, model variants | [`log_marginalOption1_planted`](../../Peixoto2017/Asymptotics/Resolution.lean#L493) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Sec. V, model variants | [`log_marginalOption2_planted`](../../Peixoto2017/Asymptotics/Resolution.lean#L560) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| Sec. V, model variants | [`sec5_variants_expansion51`](../../Peixoto2017/Asymptotics/Resolution.lean#L2566) | none |
| Sec. V, model variants | [`sec5_variants_expansion55`](../../Peixoto2017/Asymptotics/Resolution.lean#L2662) | none |
| Sec. V, model variants | [`sec5_variants_equation51`](../../Peixoto2017/Asymptotics/Resolution.lean#L2771) | none |
| Sec. V, model variants | [`sec5_variants_canonical51`](../../Peixoto2017/Asymptotics/Resolution.lean#L3008) | none |
| Sec. V, model variants | [`sec5_variants_canonical55`](../../Peixoto2017/Asymptotics/Resolution.lean#L3040) | none |
| Sec. V, model variants | [`sec5_variants_printed51`](../../Peixoto2017/Asymptotics/Resolution.lean#L3061) | none |
| Sec. V, model variants | [`sec5_variants_printed55`](../../Peixoto2017/Asymptotics/Resolution.lean#L3076) | none |
| Sec. V, model variants | [`sec5_variants_regular`](../../Peixoto2017/Asymptotics/Resolution.lean#L3362) | none |
| Eq. (71) | [`equation71`](../../Peixoto2017/Resolution.lean#L565) | none |
| Eq. (71) | [`log_nestedJoint_planted`](../../Peixoto2017/Asymptotics/Resolution.lean#L455) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (72) | [`equation72_expansion`](../../Peixoto2017/Asymptotics/Resolution.lean#L3609) | none |
| Eq. (72) | [`equation72`](../../Peixoto2017/Asymptotics/Resolution.lean#L3787) | none |
| Eq. (72) | [`equation72_real`](../../Peixoto2017/Asymptotics/Resolution.lean#L4205) | none |
| Eq. (72) | [`equation72_printed`](../../Peixoto2017/Asymptotics/Resolution.lean#L3851) | none |
| Eq. (73) | [`equation73`](../../Peixoto2017/Asymptotics/Resolution.lean#L4831) | none |
| Eq. (73) | [`equation73_printed`](../../Peixoto2017/Asymptotics/Resolution.lean#L4926) | none |
| Eq. (75) | [`equation75`](../../Peixoto2017/Sampling.lean#L102) | none |
| Eq. (75) | [`equation75_counterexample`](../../Peixoto2017/Sampling.lean#L306) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (75) | [`equation75_not_summable`](../../Peixoto2017/Sampling.lean#L441) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (76) | [`sec6_levelConditional`](../../Peixoto2017/Sampling.lean#L569) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Eq. (76) | [`sec6_bottomConditional`](../../Peixoto2017/Sampling.lean#L615) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. VI, constrained moves | [`sec6_constraint`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L607) | none |
| Sec. VI, cost of a sweep | [`sec6_threshold_accept`](../../Peixoto2017/Costs.lean#L2651) | none |
| Sec. VI, cost of a sweep | [`sec6_sweepWith_correct`](../../Peixoto2017/Costs.lean#L2998) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. VI, cost of a sweep | [`sec6_sweepWith_steps`](../../Peixoto2017/Costs.lean#L2792) | none |
| Sec. VI, cost of a sweep | [`sec6_sweep_correct`](../../Peixoto2017/Costs.lean#L3059) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. VI, cost of a sweep | [`sec6_sweep_steps`](../../Peixoto2017/Costs.lean#L3083) | none |
| Sec. VI, cost of a sweep | [`sec6_sweep_steps_of_degree_pos`](../../Peixoto2017/Costs.lean#L3106) | none |
| Sec. VI, detailed balance and convergence | [`sec6_detailedBalance`](../../Peixoto2017/Sampling.lean#L643) | none |
| Sec. VI, detailed balance and convergence | [`mhMatrix_isReversible`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L827) | none |
| Sec. VI, detailed balance and convergence | [`sec6_ergodic_irreducible`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L871) | none |
| Sec. VI, detailed balance and convergence | [`sec6_ergodic_stay`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L899) | none |
| Sec. VI, detailed balance and convergence | [`sec6_ergodic_primitive`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L906) | none |
| Sec. VI, detailed balance and convergence | [`sec6_ergodic_stationary`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L914) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. VI, detailed balance and convergence | [`sec6_ergodic`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L949) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454), [`External.Frechet1938.convergence`](../../Peixoto2017/External/Frechet1938/Basic.lean#L49) |
| Sec. VI, detailed balance and convergence | [`sec6_ergodic_printedChain`](../../Peixoto2017/Asymptotics/Chain.lean#L747) | none |
| Sec. VI, detailed balance and convergence | [`sec6_ergodic_printedChain_tendsto`](../../Peixoto2017/Asymptotics/Chain.lean#L907) | [`External.Frechet1938.convergence`](../../Peixoto2017/External/Frechet1938/Basic.lean#L49) |
| Sec. VI, detailed balance and convergence | [`printedLabelledKernel_lump`](../../Peixoto2017/Asymptotics/Chain.lean#L1014) | none |
| Sec. VI, detailed balance and convergence | [`printedLabelledChain_lump`](../../Peixoto2017/Asymptotics/Chain.lean#L1036) | none |
| Sec. VI, detailed balance and convergence | [`sec6_ergodic_printed_false`](../../Peixoto2017/Asymptotics/Chain.lean#L1687) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. VI, detailed balance and convergence | [`sec6_ergodic_printed_false_labelled`](../../Peixoto2017/Asymptotics/Chain.lean#L1793) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. VI, detailed balance and convergence | [`sec6_ergodic_printed_false_sweep`](../../Peixoto2017/Asymptotics/Chain.lean#L1899) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. VI, detailed balance and convergence | [`sec6_ergodic_correctedChain`](../../Peixoto2017/Asymptotics/Chain.lean#L2033) | none |
| Sec. VI, detailed balance and convergence | [`sec6_ergodic_corrected`](../../Peixoto2017/Asymptotics/Chain.lean#L2065) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454), [`External.Frechet1938.convergence`](../../Peixoto2017/External/Frechet1938/Basic.lean#L49) |
| Eq. (79) | [`equation79_sum`](../../Peixoto2017/Sampling.lean#L657) | none |
| Eq. (79) | [`equation79_pos`](../../Peixoto2017/Sampling.lean#L664) | none |
| Eq. (79) | [`MoveProposal.uniform_equivariant`](../../Peixoto2017/Asymptotics/Chain.lean#L290) | none |
| Eq. (79) | [`MoveProposal.uniform_pos_sum`](../../Peixoto2017/Asymptotics/Chain.lean#L344) | none |
| Eq. (80) | [`equation80_sum`](../../Peixoto2017/Sampling.lean#L679) | none |
| Eq. (80) | [`equation80_pos`](../../Peixoto2017/Sampling.lean#L690) | none |
| Eq. (80) | [`equation80_zeroWeights`](../../Peixoto2017/Sampling.lean#L738) | none |
| Eq. (80) | [`equation80_noNeighbours`](../../Peixoto2017/Sampling.lean#L745) | none |
| Eq. (80) | [`MoveProposal.smart_equivariant`](../../Peixoto2017/Asymptotics/Chain.lean#L334) | none |
| Eq. (80) | [`MoveProposal.smart_pos_sum`](../../Peixoto2017/Asymptotics/Chain.lean#L354) | none |
| Sec. VI, sampling Eq. (80) | [`sec6_steps`](../../Peixoto2017/Sampling.lean#L702) | none |
| Sec. VI, cost of the proposals | [`sec6_moveProposals_correct`](../../Peixoto2017/Costs.lean#L3294) | none |
| Sec. VI, cost of the proposals | [`sec6_moveProposals_steps`](../../Peixoto2017/Costs.lean#L3321) | none |
| Sec. VI, cost of the proposals | [`sec6_sweepEq80_correct`](../../Peixoto2017/Costs.lean#L3380) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. VI, cost of the proposals | [`sec6_sweepEq80_steps`](../../Peixoto2017/Costs.lean#L3409) | none |
| Sec. VI, cost of the proposals | [`sec6_sweepEq80_steps_of_degree_pos`](../../Peixoto2017/Costs.lean#L3431) | none |
| Sec. VI, cost of the proposals | [`sec6_drawEq80_steps`](../../Peixoto2017/Costs.lean#L3479) | none |
| Sec. VI, cost of the proposals | [`sec6_drawEq80_law`](../../Peixoto2017/Costs.lean#L3691) | none |
| Sec. VI, cost of the proposals | [`sec6_sweepDrawStep_correct`](../../Peixoto2017/Costs.lean#L3885) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| Sec. VI, cost of the proposals | [`sec6_sweepDraw_steps`](../../Peixoto2017/Costs.lean#L3939) | none |
| Sec. VI, cost of the proposals | [`sec6_sweepDraw_steps_of_degree_pos`](../../Peixoto2017/Costs.lean#L3960) | none |
| Sec. VI, inverse temperature | [`sec6_beta_increase`](../../Peixoto2017/Sampling.lean#L765) | none |
| Sec. VI, inverse temperature | [`sec6_beta_decrease`](../../Peixoto2017/Sampling.lean#L775) | none |
| Sec. VI, inverse temperature | [`sec6_beta_detailedBalance`](../../Peixoto2017/Sampling.lean#L790) | none |
| Sec. VI, inverse temperature | [`sec6_beta_concentration`](../../Peixoto2017/Sampling.lean#L811) | none |
| Eq. (81) | [`equation81`](../../Peixoto2017/Comparison.lean#L62) | none |
| Eq. (81) | [`equation81_descriptionLength`](../../Peixoto2017/Comparison.lean#L75) | none |
| Eq. (83) | [`equation83`](../../Peixoto2017/Comparison.lean#L107) | none |
| Eq. (84) | [`equation84_hasSum`](../../Peixoto2017/Comparison.lean#L121) | none |
| Eq. (84) | [`equation84_tsum`](../../Peixoto2017/Comparison.lean#L141) | none |
| Eq. (84) | [`equation84`](../../Peixoto2017/Comparison.lean#L163) | none |
| Sec. VII, one partition | [`sec7_onePartition`](../../Peixoto2017/Comparison.lean#L265) | none |
| Sec. VII, meaning of the entropy | [`sec7_entropyMeaning`](../../Peixoto2017/Comparison.lean#L284) | none |
| Eq. (90) | [`equation90`](../../Peixoto2017/Evidence.lean#L189) | none |
| Eq. (91) | [`equation91`](../../Peixoto2017/Evidence.lean#L710) | none |
| Eq. (91) | [`equation91_not_forest`](../../Peixoto2017/Evidence.lean#L888) | none |
| Eq. (94) | [`equation94`](../../Peixoto2017/Evidence.lean#L974) | none |
| Eq. (94) | [`equation94_nestedJoint`](../../Peixoto2017/Evidence.lean#L1081) | [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454), [`NetworkScience.Multigraph.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Count/Multigraphs.lean#L61), [`ProbabilityTheory.card_countVec_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/PoissonSplitting.lean#L38), [`Fintype.natCard_card_fiber_eq_multinomial`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/ClassCount.lean#L242) |
| Eq. (95) | [`equation95`](../../Peixoto2017/Evidence.lean#L744) | none |
| Eq. (95) | [`equation91_not_forest`](../../Peixoto2017/Evidence.lean#L888) | none |
| Eq. (96) | [`equation96`](../../Peixoto2017/Evidence.lean#L170) | none |
| Eq. (A1) | [`equationA1_maxEntropy`](../../Peixoto2017/AppendixA.lean#L414) | none |
| Eq. (A1) | [`equationA1_maxEntropy_unique`](../../Peixoto2017/AppendixA.lean#L431) | none |
| Eq. (A2) | [`equationA2`](../../Peixoto2017/AppendixA.lean#L340) | none |
| Eq. (A3) | [`equationA3`](../../Peixoto2017/AppendixA.lean#L234) | none |
| Eq. (A3) | [`equationA3_lambda`](../../Peixoto2017/AppendixA.lean#L247) | none |
| Eq. (A4) | [`equationA4`](../../Peixoto2017/AppendixA.lean#L453) | none |
| Eq. (A5) | [`equationA5_mean`](../../Peixoto2017/AppendixA.lean#L475) | none |
| Eq. (A5) | [`equationA5`](../../Peixoto2017/AppendixA.lean#L486) | none |
| Eq. (A5) | [`equationA5_printed_false`](../../Peixoto2017/AppendixA.lean#L500) | none |
| Eq. (A6) | [`equationA6`](../../Peixoto2017/AppendixA.lean#L664) | none |
| Eq. (A7) | [`equationA7`](../../Peixoto2017/AppendixA.lean#L606) | none |
| Eq. (A8) | [`equationA8_marginal`](../../Peixoto2017/AppendixA.lean#L674) | none |
| Eq. (A8) | [`equationA8`](../../Peixoto2017/AppendixA.lean#L749) | none |
| Eq. (A9) | [`appA_constraints_existsUnique`](../../Peixoto2017/Asymptotics/AppendixA.lean#L944) | none |
| App. A, polylogarithm | [`polylog_eq_integral`](../../Peixoto2017/AppendixA.lean#L107) | none |
| Eq. (A11) | [`polylog_one`](../../Peixoto2017/AppendixA.lean#L155) | none |
| Eq. (A11) | [`equationA11`](../../Peixoto2017/AppendixA.lean#L822) | none |
| Eq. (A11) | [`appA_integral_count_false`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1379) | none |
| Eq. (A12) | [`equationA12`](../../Peixoto2017/AppendixA.lean#L831) | none |
| App. A, solving the constraints | [`appA_solve`](../../Peixoto2017/AppendixA.lean#L888) | none |
| App. A, solving the constraints | [`appA_solve_printed_false`](../../Peixoto2017/AppendixA.lean#L908) | none |
| App. A, solving the constraints | [`appA_mu_sqrt_tendsto`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1266) | none |
| App. A, solving the constraints | [`appA_condensation`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1280) | none |
| App. A, solving the constraints | [`appA_lam_mul_tendsto`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1291) | none |
| App. A, solving the constraints | [`appA_integral_route_false`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1304) | none |
| Eq. (A13) | [`equationA13`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1411) | none |
| Eq. (A14) | [`equationA14`](../../Peixoto2017/AppendixA.lean#L845) | none |
| Eq. (A14) | [`equationA14_printed_false`](../../Peixoto2017/AppendixA.lean#L873) | none |
| Eq. (A14) | [`appA_secondMoment_isEquivalent`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1534) | none |
| Eq. (A15) | [`equationA15`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1602) | none |
| Eq. (A15) | [`equationA15_tendsto_atTop`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1634) | none |
| Eq. (A15) | [`equationA15_printed_false`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1651) | none |
| Eq. (A16) | [`equationA16_small`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1679) | none |
| Eq. (A16) | [`equationA16_large`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1698) | none |
| Eq. (A16) | [`equationA16_occupation_small`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1726) | none |
| Eq. (A16) | [`equationA16_occupation_large`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1757) | none |
| Eq. (B1) | [`equationB1`](../../Peixoto2017/AppendixB.lean#L375) | none |
| Eq. (B1) | [`equationB1_hasSum`](../../Peixoto2017/AppendixB.lean#L424) | none |
| Eq. (B2) | [`equationB2_hasSum`](../../Peixoto2017/AppendixB.lean#L491) | [`NetworkScience.Multigraph.Directed.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Count/Directed.lean#L73) |
| Eq. (B3) | [`equationB3_hasSum`](../../Peixoto2017/AppendixB.lean#L688) | none |
| Eq. (B5) | [`equationB5_hasSum`](../../Peixoto2017/AppendixB.lean#L758) | [`Fintype.natCard_card_fiber_eq_multinomial`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/ClassCount.lean#L242) |
| Eq. (B5) | [`equationB5_printed_sum`](../../Peixoto2017/AppendixB.lean#L796) | none |
| Eq. (B5) | [`equationB5_jointCorrected_hasSum`](../../Peixoto2017/AppendixB.lean#L977) | none |
| Eq. (B6) | [`equationB6_hasSum`](../../Peixoto2017/AppendixB.lean#L702) | none |
| Eq. (B7) | [`equationB7`](../../Peixoto2017/AppendixB.lean#L713) | none |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py), run in CI against [`paper_routes.tsv`](paper_routes.tsv)) finds that every
proof uses the numbered results that the paper's derivation cites, except the differences recorded
in [`route_differences.tsv`](route_differences.tsv), each with its reason:

- the departures of Section 7;
- the results that the paper leaves implicit and the proofs make explicit:
  - the priors of the planted joint;
  - the existence of the maximizers of Eq. (67);
  - the solution of the constraints of Appendix A;
  - the closed form of Eq. (3), on whose factors the change of the joint under a move is computed
    and which keeps the joint positive along a sweep;
  - the locality of a move (Sec. III E), to which Sec. IV refers as "already mentioned";
  - the summability of the joint, from Eq. (44);
- the statements that cover several claims at once;
- Eq. (80), which enters the claims on the proposals as the definition of the law that the
  algorithms compute and sample.

## 9. Not formalized

What the paper says that is not a mathematical claim:

- Sec. VIII, the results for empirical networks: Table I, Figs. 6-10, the fits of the networks of
  political blogs and of network scientists, the comparisons of the model variants on data.
- Sec. IX, the discussion, which restates the claims of the earlier sections.
- Numerical observations: the accuracy of the approximations of `q(m, n)` in Fig. 2 (l.670-676),
  the degree distributions sampled in Fig. 3, and the equilibration times of the proposals
  (l.1299-1302, l.1310-1314 and l.1346-1350, the last reported from Peixoto 2014).
- Interpretations and heuristics:
  - that more groups decrease `S` and increase `L` (l.365-369);
  - that uniform partitions have groups of about equal sizes (l.441-446);
  - that the multigraphs of the upper levels become denser, with parallel edges predominant
    (l.808-811);
  - that no closed form of `q(m, n)` is known (l.643-644);
  - that the approximations (31)-(35) give `q(m, n)` in time `O(1)` for large arguments
    (l.678-681), a cost that depends on a numerical method that the paper does not bound (the
    formalization reads the tables as inputs, Section 6);
  - that the numbers of groups of the upper levels typically decrease exponentially, so that the
    bottom level dominates the cost of the algorithm (l.1284-1286; Section 11);
  - the scale of confidence of `Λ_1` (l.1423-1428);
  - the frequentist likelihood ratio coinciding asymptotically with the Bayesian criterion, cited
    to Yan (2016) (l.1430-1443);
  - the entropy of the posterior as a measure of how many partitions contribute (l.1499-1501),
    whose consequence in l.1501-1503 is formalized (Section 6);
  - that "most discrete distributions with a fixed average" have the form of Eq. (A16)
    (l.2007-2013).
- The complexity of other algorithms (l.869-873 and l.1380-1389), which gives context; the one
  that the paper analyses itself, the marginal likelihood (51), is formalized ([`sec4_cost_option1`](../../Peixoto2017/Costs.lean#L1836)).
- The citations that give context only (Section 2).

## 10. The paper in the literature

The search was made on 2026-12-19 in arXiv (the abstract pages and version histories), Crossref,
PubMed, the Semantic Scholar list of the works citing arXiv:1610.02703, general web search, the
Isabelle Archive of Formal Proofs, Mathlib and GitHub, and each work kept below was checked on
2026-12-20 against its text (its abstract where so marked). Kept are the works that prove or state
something about the paper's results, about the E-items or about the results it cites; applications
of the method to data, and works on neighbouring questions that bear on none of these, are left
out. The citing works come from Semantic Scholar's list, which may be incomplete.

The paper's arXiv versions are dated 9 October 2016 (v1), 23 January 2017 (v2), 19 January 2018
(v3) and 22 August 2018 (v4), the last with the comment "Minor typos fixed in most recent
version"; it was published as
[Phys. Rev. E 95, 012317](https://doi.org/10.1103/PhysRevE.95.012317) on 17 January 2017, and the
published article is marked "corrected 20 January 2017". The Publisher's Note
[Phys. Rev. E 95, 019904](https://doi.org/10.1103/PhysRevE.95.019904) (26 January 2017) records that
correction: the first line of the abstract was wrong in the article published online, and was
corrected on 20 January 2017. No erratum by the author, later correction or counterexample was
found.

### Before the paper

- **The model.** Holland, Laskey and Leinhardt introduced stochastic blockmodels
  ([Social Networks 5, 109 (1983)](https://doi.org/10.1016/0378-8733(83)90021-7)), and Karrer and
  Newman their degree-corrected Poisson form, the canonical model of Eq. (46)
  ([Phys. Rev. E 83, 016107 (2011)](https://doi.org/10.1103/PhysRevE.83.016107)). The likelihood (3)
  is the configuration model with pairings constrained by the block counts.
- **Multiple edges.** For an `r`-regular degree sequence, a uniformly random configuration is simple
  with probability tending to `e^{-(r² - 1)/4}` (Bender and Canfield 1978; Bollobás
  [1980](https://doi.org/10.1016/S0195-6698(80)80030-8), the paper's reference for the
  configuration model), so the probability of a multiple edge does not vanish (E1). Janson
  ([Combin. Probab. Comput. 18, 205 (2009)](https://doi.org/10.1017/S0963548308009644)), not cited
  by the paper, proved that this probability stays away from `0` if and only if
  `∑_i d_i² = O(∑_i d_i)`, the condition of E2.
- **Ensembles.** Peixoto ([Phys. Rev. E 85, 056122 (2012)](https://doi.org/10.1103/PhysRevE.85.056122))
  counted the networks of SBM ensembles, among them the multigraphs with given block counts that
  Eq. (42) uses (Section 2). The paper cites Bianconi (2009), Peixoto (2012), Squartini et al.
  (2015) and Garlaschelli et al. (2016) for the nonequivalence of the microcanonical and canonical ensembles
  in sparse networks; the equivalence of its Sec. IV is of another kind, an identity between the
  microcanonical joint and a canonical marginal likelihood whose parameters are integrated against
  particular priors.
- **Bayesian SBMs with integrated parameters.** Newman and Reinert
  ([Phys. Rev. Lett. 117, 078301 (2016)](https://doi.org/10.1103/PhysRevLett.117.078301), arXiv
  May 2016) integrated the parameters of the SBM and of its degree-corrected form against
  maximum-entropy priors, with `P(k) = 1/n` on the number of groups and groups allowed to be empty
  ("it is crucial to allow for the possibility of empty groups for our calculations to be
  correct"), and sampled with heat-bath moves of single nodes and moves of `k`. Eq. (51) is their integral; the paper's prior (22)
  removes the empty groups and the moves of the number of groups.
- **Resolution limits.**
  - Peixoto ([Phys. Rev. Lett. 110, 148701 (2013)](https://doi.org/10.1103/PhysRevLett.110.148701))
    found `B_max ≅ μ(⟨k⟩)√E` for the SBM with and without degree correction, from the description
    length of its Eq. (8), `Σ'_b = E h(B(B + 1)/2E) - (E - N) ln B` with
    `h(x) = (1 + x) ln(1 + x) - x ln x`. To leading order this is minus the right-hand side of the
    paper's Eq. (68), so that the paper's `x(⟨k⟩)` is that of Peixoto (2013), as the paper's "the
    same result" says. The arXiv version (v4) of Peixoto (2013) prints the equation for `μ` as
    `μ ln(2/μ² + 1) - (1 - 1/⟨k⟩)/μ = 0`, where the derivative of its Eq. (8) gives `2/⟨k⟩` for
    `1/⟨k⟩` (with `⟨k⟩ = 2E/N`, as there): as printed it gives `B_max/√N ≈ 1.77` at `⟨k⟩ = 10`,
    and the minimum of Eq. (8) is at `B/√N → 1.572 = x(10)`.
  - The same letter counts the matrices `e_rs` as the multigraphs on the `B` groups,
    `((B(B + 1)/2  E))` of them, the count of Eq. (40) by stars and bars (checked in Lean as
    [`equation40_card_of_sym2`](../../Peixoto2017/Hierarchy.lean#L163); [`equation40_card`](../../Peixoto2017/Hierarchy.lean#L204) follows the paper's remark that Eq. (40) is the
    case `L = 1` of Eq. (42)), and gives the leading form `(B(B + 1)/2) ln E` of its logarithm in
    the limit `E ≫ B²` (E13).
  - Peixoto ([Phys. Rev. X 4, 011047 (2014)](https://doi.org/10.1103/PhysRevX.4.011047)) introduced
    the nested SBM and found `B* ∝ N/ln N` "for sufficiently large N", with no constant; the
    constant of Eq. (73), which E16 corrects, appears first in the paper. The same article finds
    that "both MDL and dense BMS fail to detect anything for `⟨k⟩ < 2`" in its benchmark, the
    threshold `E = N` of E12.
  - In statistics, Choi, Wolfe and Airoldi
    ([Biometrika 99, 273 (2012)](https://doi.org/10.1093/biomet/asr053)), not cited, showed that
    maximum-likelihood fitting misclassifies a vanishing fraction of the nodes when the number of
    classes grows as the square root of the size and the average degree at least
    polylogarithmically.
- **Restricted partitions.** Hardy and Ramanujan
  ([Proc. London Math. Soc. (2) 17, 75 (1918)](https://doi.org/10.1112/plms/s2-17.1.75)) proved
  Eq. (38). Erdős and Lehner ([Duke Math. J. 8, 335 (1941)](https://doi.org/10.1215/S0012-7094-41-00826-8))
  proved the asymptotics for few parts, their (1.5) with `k!` in the denominator (E25), and the
  limit law of the number of parts at `k = C⁻¹√n log n + x√n` (E6). Szekeres
  ([1951](https://doi.org/10.1093/qmath/2.1.85), [1953](https://doi.org/10.1093/qmath/4.1.96))
  proved the formula (31)-(34), and Canfield
  ([Electron. J. Combin. 4(2), R6](https://doi.org/10.37236/1321), published online in November
  1996 in the volume of 1997) reproved it from the recurrence of `q(m, n)`. The formalization proves each (Section 2).
- **Sampling.** The acceptance rule (77) is that of Metropolis et al.
  ([1953](https://doi.org/10.1063/1.1699114)) and Hastings
  ([1970](https://doi.org/10.1093/biomet/57.1.97)). The proposal (80) and the agglomerative
  initialization are from Peixoto ([Phys. Rev. E 89, 012804 (2014)](https://doi.org/10.1103/PhysRevE.89.012804)),
  whose agglomerative heuristic runs in time `O(N ln² N)` on sparse networks, independently of the
  number of blocks.

### Concurrent work

These works estimate the number of groups by other methods and appeared within a year of the
paper's first version; none cites the paper, nor the paper them:

- Geng, Bhattacharya and Pati ([arXiv:1602.08062](https://arxiv.org/abs/1602.08062), February
  2016; [J. Amer. Statist. Assoc. 114, 893 (2019)](https://doi.org/10.1080/01621459.2018.1458618))
  estimate the number of communities and the partition together, with Bayesian nonparametric
  priors and an MCMC that avoids reversible jumps on the number of clusters, and give
  non-asymptotic bounds on the Bayes risk (from the abstract).
- Hu, Qin, Yan and Zhao ([arXiv:1611.01238](https://arxiv.org/abs/1611.01238), November 2016;
  [J. Amer. Statist. Assoc. 115, 1771 (2020)](https://doi.org/10.1080/01621459.2019.1637744))
  propose a corrected Bayesian information criterion for the number of communities, consistent as
  the size of the network and the number of communities grow (from the abstract).

They address the question of Sec. V, how many groups can be inferred, for other models and
criteria, and do not compare with the microcanonical model.

### Since the paper

- **The author's review chapter.** Peixoto, "Bayesian stochastic blockmodeling"
  ([arXiv:1705.10225](https://arxiv.org/abs/1705.10225), 2017; chapter 11 of *Advances in Network
  Clustering and Blockmodeling*, Wiley, 2019, [doi](https://doi.org/10.1002/9781119483298.ch11)),
  restates the model with the levels numbered `0, …, L`, `B_L = 1` and `P(b_L) = 1`, so that `L = 1`
  gives the uninformative prior exactly, the consistent indexing that E8 asks for. It states
  `B_max ∝ √N` for uninformative priors and, in a footnote, that "this same problem occurs for slight
  variations of the SBM and corresponding priors, provided they are uninformative", citing Newman
  and Reinert's model among them; the `√(N/ln N)` of the paper's Sec. V is not repeated (E14). It
  gives `B_max ∝ N/log N` for the nested model, without a constant (E16). Its prior of the edge
  counts and its multigraph SBM of the upper levels write `e_rs` for `e_rr` in their diagonal
  factors, the slip of Eq. (51) (E25).
- **The number of groups.** Riolo, Cantwell, Reinert and Newman
  ([Phys. Rev. E 96, 032310 (2017)](https://doi.org/10.1103/PhysRevE.96.032310), arXiv June 2017)
  derive the paper's prior for nonempty groups, `P(g | k) = C(n - 1, k - 1)⁻¹ ∏_r n_r!/n!`, and cite
  the paper for the point that uniform assignments are unlikely to give good results. They find that
  the flat prior `P(k) = 1/n`, which the paper uses and they attribute to Côme and Latouche, gives
  poor results, overestimating the number of groups in test cases, and replace it with a binomial
  prior on `k`.
- **Assortative structure.** Zhang and Peixoto
  ([Phys. Rev. Research 2, 043271 (2020)](https://doi.org/10.1103/PhysRevResearch.2.043271)) find,
  with their planted partition model, for a network of `B` equal groups with no edges between them
  but a ring of `B` edges that connects the groups (after Fortunato and Barthélemy),
  `B* = ((⟨k⟩ - 2)/2) N/ln N` for `⟨k⟩ > 2` and `B* = 1` for `⟨k⟩ < 2` (their Eq. (52)), and cite the paper for `O(√N)` and
  `O(N/ln N)` in the SBM. Their condition is the counterpart of E12, and their constant is the limit
  as `σ → ∞` of the corrected constant `(σ - 1)(⟨k⟩ - 2)/(2σ)` of E16, an observation of this report;
  the two set-ups differ.
- **Sampling.** Peixoto ([Phys. Rev. E 102, 012305 (2020)](https://doi.org/10.1103/PhysRevE.102.012305))
  shows that chains of single-node moves, as in Sec. VI, "systematically fail at correctly sampling
  from the posterior distribution even on small networks", and proposes merge-split moves. For the
  nested SBM it samples, at a level chosen uniformly at random, from the conditional posterior of
  that level, the joint posterior divided by its sum over the partitions of the level (its
  Eq. (44)): the conditional that the formalization proves in place of Eq. (75)'s second equality
  (E18), obtained from the joint as the first equality of Eq. (75) allows, without reference to
  Eq. (75).
- **Multigraphs and sparsity.** Peixoto ([Phys. Rev. E 102, 012309 (2020)](https://doi.org/10.1103/PhysRevE.102.012309))
  notes that in networks with `E ∼ O(N)` multiple edges stop being rare when some expected degrees
  approach or exceed the structural cutoff `√(2E)`, which bears on E2.
- **Bipartite networks.** Yen and Larremore
  ([Phys. Rev. E 102, 032309 (2020)](https://doi.org/10.1103/PhysRevE.102.032309)) build a
  bipartite version of the model with its priors. They restate the recurrence of `q(m, n)` with the
  paper's boundary conditions, "`q(m, 1) = 1` for `m > 0`, and `q(m, n) = 0` for `m ≤ 0` or
  `n ≤ 0`" (E5). They find the same `√N` scaling of the resolution limit, with the transitions that
  the SBM has at `N` occurring at `2N`, and regimes where a flat prior on the edge counts gives a
  shorter description than a hierarchy.
- **Reuse of the degree prior.** Peixoto and Kirkley
  ([Phys. Rev. E 108, 024309 (2023)](https://doi.org/10.1103/PhysRevE.108.024309)) reuse the prior
  conditioned on the degree counts, with `q(m, n)` "calculated exactly via a recursion, or
  approximated accurately for large arguments", referring to the paper.
- **Resolution limits of conjugate block models.** Papamichalis and Ruane
  ([arXiv:2601.02828](https://arxiv.org/abs/2601.02828), preprint, January 2026) claim, for the
  Bernoulli block model with Beta priors on the probabilities of the blocks integrated out, a
  resolution limit of order `√(n/ln n)` (their Theorem 4.5 and Corollary 4.6), each block costing a
  multiple of the logarithm of the size of the groups. Their model is not that of Eqs. (51) and
  (55), where a block between two groups costs `O(1)` at `q ~ √N` (E14); in their experiments the
  paper's microcanonical prior resolves more groups than that limit.
- **The reference implementation.** graph-tool (version 2.98) computes `q(m, n)` with `q(0, 0) = 1`
  (E5), divides by `n!` in the approximation for few parts (E25), and uses separate in- and
  out-degree counts for directed networks (E24). Its single-node sweep proposes the new group as one
  target and accepts with no factor `B'!/B!`, as Eqs. (77)-(79) print (E17).

### Formalizations

No formalization of the paper, of the microcanonical SBM or of the resolution limits of Bayesian
SBMs was found outside the collection that this formalization belongs to. In that collection,
Peixoto (2012), Karrer and Newman (2011) and Peixoto (2014, the nested SBM) are formalized in
[lean4-peixoto2012](https://github.com/formal-network-science/lean4-peixoto2012),
[lean4-karrer2011](https://github.com/formal-network-science/lean4-karrer2011) and
[lean4-peixoto2014-hierarchical](https://github.com/formal-network-science/lean4-peixoto2014-hierarchical),
and Zhang and Peixoto (2020), which builds on the paper, is in progress in
[lean4-zhang2020](https://github.com/formal-network-science/lean4-zhang2020). This formalization
uses Peixoto (2012)'s counts through the root library `NetworkScience`, and none of the others.

For the cited results on partitions:

- Mathlib (`v4.37.0-rc1`) has integer partitions, their generating functions with the product
  formula, Glaisher's theorem and the pentagonal number theorem; the identification of the
  generating function of `p(n)` is a TODO of its file, and it has no asymptotics of partitions.
  The package IntegerPartitions, which this formalization requires, proves Euler's recurrence from
  the pentagonal number theorem, and the theorems of Section 2.
- The Isabelle Archive of Formal Proofs has Eberl's
  [The Partition Function and the Pentagonal Number Theorem](https://www.isa-afp.org/entries/Pentagonal_Number_Theorem.html)
  (2025), with the recurrence of `p(n)` over the generalized pentagonal numbers, an upper bound on
  `p(n)`, and a verified algorithm for `p(0), …, p(n)`, and Eberl and Paulson's
  [Rademacher's Series for the Partition Function](https://www.isa-afp.org/entries/Rademacher_Series.html)
  (2026), with Rademacher's convergent series for `p(n)` and, from it, the Hardy-Ramanujan formula
  of Eq. (38). Neither was used.
- A Lean 4 project on an OEIS sequence,
  [shubhamphal/oeis-a403226](https://github.com/shubhamphal/oeis-a403226), states in its README a
  theorem `hardy_ramanujan_partition_asymptotic`, with the asymptotic `p(n) ~ e^{π√(2n/3)}/(4√3 n)`
  and the bound `p(n) ≤ e^{π√(2n/3)}`, and claims no `sorry` and no axiom beyond the standard
  ones. It was not built, checked or used here.
- No formalization of Szekeres's formula or of the theorems of Erdős and Lehner was found besides
  IntegerPartitions.

For the convergence theorem for regular finite chains, Mathlib (`v4.37.0-rc1`) has stochastic,
irreducible and primitive matrices (`Matrix.rowStochastic`, `Matrix.IsIrreducible`,
`Matrix.IsPrimitive`) and no theorem on the limits of their powers. The package MarkovChains, which
this formalization requires, proves it (Section 2).

## 11. What's next

The paper poses no open question. The directions below come from its remarks, from the audit and
from the formalization.

### Open directions

- **The sweeps of Sec. VI.** The paper's algorithm samples one level at a time from its conditional
  given the others (Eq. (76)) and attempts the moves in sweeps. Each such kernel, with the
  acceptance of [`sec6_ergodic`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L949) or with the factor `B'!/B!` of E17, keeps the posterior stationary
  ([`sec6_levelConditional`](../../Peixoto2017/Sampling.lean#L569), [`sec6_bottomConditional`](../../Peixoto2017/Sampling.lean#L615), [`sec6_detailedBalance`](../../Peixoto2017/Sampling.lean#L643)); the
  composed kernel need not be reversible, and its convergence needs the composition to be primitive, a
  statement about which states the composed moves join.
- **Moves that change the number of groups.** The claim of l.862-869 holds for the moves that keep
  the number of groups (E9). A move into a new group, or out of a group where the node is alone,
  changes besides the factors of such a move a bounded number of factors of the partition priors
  and the factors of level 2 between the group `R` of level 2 involved and the groups `S` with
  `e_RS ≠ 0`: `O(k_i + d_R)` factors, `d_R < B_2` being the number of these groups `S` (a count on
  paper; [`sec3e_locality_newGroup`](../../Peixoto2017/Costs.lean#L1536) proves the lower bound `d_R`). The proposals of Eqs. (79)-(80)
  offer the new group with probability at most `1/(B_1 + 1)`: exactly that for Eq. (79), and
  `∑_t P(t | i) ε/(e_t + ε(B_1 + 1))` for Eq. (80), with `e_t ≥ 1` for the group of every
  neighbour. Since `d_R < B_1`, the moves into a new group add `O(1)` expected steps to an attempt.
  A node alone in its group empties it whenever another group of the same group of level 2 is
  proposed, and a bound on the cost of these moves needs a bound on `d_R` for these nodes, which
  the paper does not give. The statement to aim for is the expected cost of a sweep that makes these
  moves, in a cost model whose arrays grow and shrink with the groups.
- **The upper levels.** A move at an upper level `l ≥ 2`, in the numbering of Eq. (43) (a group of
  level `l - 1` moving between two groups of `b_l` in the same group of level `l + 1`),
  changes the numbers of groups of level `l - 1` in these two groups, and with them every factor
  `((n_r n_u  e_ru))⁻¹` of Eq. (42) at level `l` of the two groups with `e_ru ≠ 0`, by the argument
  of [`sec3e_locality_newGroup`](../../Peixoto2017/Costs.lean#L1536): up to `2B_l` factors, whatever the degree (`O(B_{l+1})` for the
  partition `b_l` in the numbering of Sec. VI, which starts from `b_0`). A sweep of level `l` then
  changes `O(B_{l-1} B_l)` such factors, and the remark that the bottom level dominates the cost of
  the algorithm (l.1284-1286, Section 9) needs `∑_{l≥2} B_{l-1} B_l = O(E)`. With
  `B_l = B_{l-1}/σ` this is `B_1² = O(σE)`, which holds at the scale `√N` of the flat model but not
  when `B_1` is of the order of `N/ln N`, the largest number of groups that Eq. (73) allows. The
  extension of [`sec6_sweep_steps`](../../Peixoto2017/Costs.lean#L3083) is the cost of a sweep of every level.
- **The directed prior on joint degree counts.** The normalized form that keeps Eq. (B4) divides by
  the number of joint (in, out)-degree count tables of each group
  ([`equationB5_jointCorrected_hasSum`](../../Peixoto2017/AppendixB.lean#L977)). The analogue of Eq. (39) for it, that the hyperprior costs
  `o(n_r)`, needs the asymptotics of that number, the partitions of the pair `(e⁺_r, e⁻_r)` into at
  most `n_r` pairs, which neither the paper nor the formalization has.
- **The constants of the variants, and resolution limits beyond the planted partition of Sec. V.**
  The paper gives no constant for the canonical variants; the formalization finds and proves them,
  `x₁(⟨k⟩)` for Eq. (51) and `x(⟨k⟩)` for Eq. (55), next to `x(⟨k⟩)` for the flat model and
  `(σ - 1)(⟨k⟩ - 2)/(2σ)` for the uniform hierarchy, all for `B` equal groups with no edges between
  them.
  The paper's explanation, that the limit comes from the noninformative prior of the edge counts,
  suggests the same `√N` law for planted structures with unequal groups or edges between groups;
  the planted log-joint then depends on more than `N`, `E` and `q`. The same obstacle stands in the
  way of the uniform hyperprior of the degrees for sequences that are not regular
  ([`sec5_variants_regular`](../../Peixoto2017/Asymptotics/Resolution.lean#L3362)).
- **The nested model with an optimized hierarchy.** For the uniform hierarchy the constant
  `(σ - 1)(⟨k⟩ - 2)/(2σ)` increases with `σ` towards `(⟨k⟩ - 2)/2`. Whether the maximizers reach
  `((⟨k⟩ - 2)/2) N/ln N` when the hierarchy is optimized together with the number of groups, the
  constant that Zhang and Peixoto (2020) find for their planted partition model, is open; it needs
  the maximum of the hierarchical prior over hierarchies that are not uniform.
- **The range of Eq. (36).** The ratio of `q(m, n)` to the right-hand side of Eq. (36) should tend
  to `1` exactly when `√m D(n/√m) → 0` (E6), that is for `n` above about `(√(6m)/(4π)) ln m`.
  Szekeres's formula, uniform for `n ≥ m^{1/6}`, is proved; what is missing is the expansion of
  `D(u)` for large `u`, numerically `D(u) ≈ -c u² e^{-2πu/√6}` with `c` near `0.2`.
- **The second-order term of Eq. (18).** For fixed `B` and group sizes proportional to `N`,
  `ln P(b, n | B) = -N H(n) - ((B - 1)/2) ln N + O(1)`, from Stirling's formula with its
  `√(2πn)` factor (`Stirling.tendsto_stirlingSeq_sqrt_pi`); stated in the docstring of
  [`equation18`](../../Peixoto2017/Asymptotics/Model.lean#L1275), not proved.
- **Appendix A and the number of parts.** At the exact constraints almost all the nodes have degree
  `0` (E21), and the number of nodes of positive degree is
  `∑_{k ≥ 1} ⟨n_k⟩ ≈ μ⁻¹ ln(1/μ) ≈ (√(6E)/(2π)) ln E`, the number of parts of a typical partition
  of `E` in Erdős and Lehner's Theorem 1.1. A theorem relating the canonical ensemble of
  Appendix A to the limit law would need the expansion of the sum to second order, which also gives
  the constant `-1/4` of `(μ - √(ζ(2)/E)) E` observed numerically (docstring of [`equationA13`](../../Peixoto2017/Asymptotics/AppendixA.lean#L1411)).
- **Multiple edges with several groups.** E3 shows that the model of Eq. (3) needs a condition on
  the groups for multiple edges to be rare. The expected numbers of self-loops and of parallel
  pairs are sums over the pairs of groups of terms of the kind of [`sec2_multiedge_selfLoops`](../../Peixoto2017/Asymptotics/Model.lean#L560) and
  [`sec2_multiedge_parallelPairs`](../../Peixoto2017/Asymptotics/Model.lean#L576); a condition relating the block counts `e_rs` to the sizes
  `n_r n_s` that makes them `O(1/N)` per edge is to be found.

### Simpler proofs

- **Eq. (18) by the method of types.** The term of the multinomial expansion of
  `N^N = (∑_r n_r)^N` at the sizes `n` is the largest of at most `(N + 1)^{B - 1}` terms, so
  `e^{N H(n)}/((B N)) ≤ N!/∏_r n_r! ≤ e^{N H(n)}`, the bounds on the size of a type class of the
  method of types (Csiszár, IEEE Trans. Inform. Theory 44, 2505 (1998), Lemma II.2). This is
  shorter than Stirling's formula and gives the exact upper bound `-N H(n)`. Checked in Lean as the
  alternative theorem [`equation18_methodOfTypes`](../../Peixoto2017/Asymptotics/Model.lean#L1450); [`equation18`](../../Peixoto2017/Asymptotics/Model.lean#L1275) follows the paper's derivation by
  Stirling's formula.
- **The gain of a deeper hyperprior (Sec. III B).** It is at most `ln ((B N)) ≤ (B - 1) ln(N + 1)`,
  the cost of the hyperprior, without Eq. (18). On paper; [`sec3b_marginal`](../../Peixoto2017/Asymptotics/Model.lean#L1487) goes through Eq. (18)
  at the partition into one group, as the paper's reasoning does.
- **The cited asymptotics of partitions.** The paper's derivations use Eqs. (36) and (38) only
  through `ln q(m, n) = O(√m)`, which follows from `q(m, n) ≤ p(m)` and
  `p(m) x^m ≤ ∏_k (1 - x^k)⁻¹ ≤ e^{π²x/(6(1 - x))}` at `x = e^{-π/√(6m)}`, the classical bound
  `p(m) ≤ e^{π√(2m/3)}` (Erdős, Ann. of Math. 43, 437 (1942), by another argument) in the form of
  Flajolet and Sedgewick's saddle-point bound (*Analytic Combinatorics*, 2009, Section VIII.6);
  Szekeres's formula and the theorem on few parts serve only for computation. Checked in Lean as
  the alternative theorems [`equation39_log_q`](../../Peixoto2017/Asymptotics/Model.lean#L2464), [`equation39`](../../Peixoto2017/Asymptotics/Model.lean#L2668) and [`equation39_trueCounts`](../../Peixoto2017/Asymptotics/Model.lean#L2738), with
  explicit constants; [`equation39_log_q_bigO`](../../Peixoto2017/Asymptotics/Model.lean#L2385) follows the paper's route through Eq. (38). The
  formalization proves the full theorems because the paper states them.
  The counterexample to the printed range of Eq. (36) needs Hardy and Ramanujan's formula, but in
  place of Szekeres's formula only the bound `q(m, n) x^m ≤ ∏_{k ≤ n} (1 - x^k)⁻¹` at
  `x = e^{-1/√m}` (checked in Lean, [`equation36_printed`](../../Peixoto2017/Asymptotics/Equivalence.lean#L454)).
- **The geometric law of Sec. III C.** The ratio of consecutive terms of the exact law of a degree
  under Eq. (26), `(e - d)/(e - d + n - 2) → c/(1 + c)`, gives the limit without the canonical
  ensemble of Appendix A. Checked in Lean ([`sec3c_geometric`](../../Peixoto2017/Asymptotics/Model.lean#L1994)).

### The formalization

- **[`Peixoto2017/Basic/`](../../Peixoto2017/Basic)** holds the general mathematics, in Mathlib's namespaces and importing only
  Mathlib: sums over fibres and pairs, weighted geometric sums, the functions to `ℕ` with a given
  sum (`Algebra/`); inequalities for `e^x - 1` and the logarithm, bounds on `ln m!` and on multiset
  coefficients, and `ln Γ` between consecutive factorials through the log-convexity of `Γ`
  (`Analysis/SpecialFunctions/`); facts about factorials and
  multiset coefficients (`Data/Nat`); integrals over `(0, ∞)` against series, interval by interval
  (`MeasureTheory/`); sums of nonnegative families over products and sigma types, and the
  convergence of the maximizers of functions that converge uniformly on compact sets (`Topology/`).
  The general mathematics that the papers of the stochastic block model share (Stirling's upper
  bound on `ln n!`, the method of types, multiset coefficients, sums over finite products of types,
  the Gamma integrals against the exponential density) is in the `ForMathlib/` of NetSciSbm, and Stirling's formula at real arguments, which uses that
  upper bound, is in `Asymptotics/Resolution.lean` ([`abs_log_Gamma_add_one_sub_le`](../../Peixoto2017/Asymptotics/Resolution.lean#L640)). Each part of
  `Basic/` goes to `NetworkScience/ForMathlib/`, or to that of NetSciSbm, once a second repository
  of the collection uses it, and is a candidate for Mathlib, the bounds at real arguments and the
  maximizers first.
- **General mathematics in the files of Sec. VII and of the running times.** These parts belong in
  `Basic/`, and then in Mathlib or a library of the collection:
  - a forest with an edge has a node with exactly one neighbour (`exists_leaf`, private in
    [`Peixoto2017/Evidence.lean`](../../Peixoto2017/Evidence.lean)); Mathlib has it for trees
    (`SimpleGraph.IsTree.exists_vert_degree_one_of_nontrivial`), and the form for acyclic graphs
    belongs next to it;
  - the entropy of a product of normalized factors is the sum of their entropies
    (`sum_negMulLog_prod`, private in `Evidence.lean`; [`equation96`](../../Peixoto2017/Evidence.lean#L170) is its form for one level), next
    to `Real.negMulLog` in Mathlib;
  - the Bethe form of consistent marginals on a forest is a distribution with these marginals and
    with entropy `H_1` ([`equation91`](../../Peixoto2017/Evidence.lean#L710), [`equation95`](../../Peixoto2017/Evidence.lean#L744)), a statement on the labellings of the nodes of
    any forest, for a library of graphical models;
  - the step-counting calculus: the monad [`Costed`](../../Peixoto2017/Costed.lean#L19) ([`Peixoto2017/Costed.lean`](../../Peixoto2017/Costed.lean)), and
    [`Costed.Gives`](../../Peixoto2017/Costs.lean#L103), [`Costed.Within`](../../Peixoto2017/Costs.lean#L108) and [`Costed.Runs`](../../Peixoto2017/Costs.lean#L174) with their rules for `pure`, `bind`, `ite`
    and `List.foldlM` ([`Peixoto2017/Costs.lean`](../../Peixoto2017/Costs.lean)), which any analysis of running times can use. It is
    in the paper's namespace, and goes to `NetworkScience/ForMathlib/` once a second repository of
    the collection uses it.
- **[`Peixoto2017/External/`](../../Peixoto2017/External)** holds Szekeres's formula, the theorems of Erdős and Lehner on few
  parts and on the number of parts, and the Hardy-Ramanujan formula in their sources' terms, proved from IntegerPartitions, and Fréchet's
  convergence theorem, proved from MarkovChains. Other formalizations that cite these sources can
  reuse the restatements.
- **The model.** NetSciSbm, the library of the family of the stochastic block model, holds what
  the papers of the family share. The formalization takes from it the factorization of the
  canonical DC-SBM (46) and the Dirichlet integral on the product of the simplices of the groups,
  through the bridges of [`Peixoto2017/Bridges.lean`](../../Peixoto2017/Bridges.lean); the microcanonical likelihood (1)-(3) and the
  partition prior (23), which NetSciSbm also has, are the paper's results and are proved here. The
  priors (24)-(29), (40) and (42), the hierarchical joint and graph-tool's description lengths are
  definitions that later papers of the family can reuse; Zhang and Peixoto (2020), formalized in
  the collection, builds on this paper. Once a second repository uses them they belong in
  NetSciSbm, with [`Peixoto2017/Defs.lean`](../../Peixoto2017/Defs.lean) bridged to them.
- **Markov chains.** The Metropolis-Hastings kernel of a proposal whose rows sum to at most `1`,
  its row-stochasticity and its detailed balance are in NetSciSbm
  (`NetSciSbm/ForMathlib/Probability/MetropolisHastings.lean`), shared with the other papers of the
  family that sample partitions, and [`mhMatrix`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L801) is that kernel. The primitivity of an irreducible
  matrix with a positive diagonal ([`isPrimitive_of_isIrreducible_of_diag_pos`](../../Peixoto2017/Asymptotics/Ergodicity.lean#L783)) is general and
  belongs in MarkovChains, next to [`Matrix.isPrimitive_iff_isIrreducible_and_isCircuitGcd_one`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Period/Basic.lean#L102).
- **Eq. (72).** The expansion of `ln P(e)` of the uniform hierarchy at a real number of groups with
  the multigraph factors kept, `-(σ/(σ - 1)) q ln q - ((m' - 1)/(σ - 1)) q ln(E/q) + O(q + ln E)`,
  checked numerically but not proved, would give both [`equation72_expansion`](../../Peixoto2017/Asymptotics/Resolution.lean#L3609) and [`equation72_real`](../../Peixoto2017/Asymptotics/Resolution.lean#L4205)
  from one sum, and the corrected joint at real `q` as a statement of its own, so that [`equation73`](../../Peixoto2017/Asymptotics/Resolution.lean#L4831)
  maximizes Eq. (72) as the paper does.
- **graph-tool.** The theorems cover the nested states whose top level has one group; a state with
  `B_top > 1` groups differs by `ln B_top` from the hierarchy with one more level. The directed
  models and the other options of `entropy()` are not covered.
- **The canonical model.** [`canonicalLikelihood`](../../palomar/Peixoto2017/Challenge.lean#L290) is Eq. (46) as the paper prints it, and the Poisson
  likelihood of NetSciSbm ([`canonicalLikelihood_eq_poissonLikelihood`](../../Peixoto2017/Bridges.lean#L193)); a bridge from the
  canonical DC-SBM of the collection's formalization of Karrer and Newman (2011) to the library's
  would connect the two.
