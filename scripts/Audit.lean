module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Peixoto2017/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, but no
-- Challenge, which holds a copy of the paper's definitions under the library's names, and every
-- module of the libraries that this repository requires. Generate the lines with
--   { find Peixoto2017 -name '*.lean'; (cd palomar && find . -name Solution.lean)
--     for p in IntegerPartitions MarkovChains NetworkScience NetSciCommunityDetection NetSciSbm; do
--       (cd .lake/packages/$p && find $p -name '*.lean' && ls $p.lean); done; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort -u
-- With several papers (references/multi-paper.md), `find ProjectName` in place of `find Peixoto2017`
-- lists every paper's modules and `Common/`, and the second `find` every paper's Solution.
import all IntegerPartitions
import all IntegerPartitions.Analysis.Gamma
import all IntegerPartitions.Analysis.MellinBound
import all IntegerPartitions.Analysis.Rectangle
import all IntegerPartitions.Basic
import all IntegerPartitions.Conjugation.Basic
import all IntegerPartitions.Defs
import all IntegerPartitions.Dilogarithm.Basic
import all IntegerPartitions.ErdosLehner.Bonferroni
import all IntegerPartitions.ErdosLehner.Compositions
import all IntegerPartitions.ErdosLehner.FewParts
import all IntegerPartitions.ErdosLehner.LimitLaw
import all IntegerPartitions.ErdosLehner.MergeParts
import all IntegerPartitions.ErdosLehner.Ratio
import all IntegerPartitions.ErdosLehner.Sieve
import all IntegerPartitions.ErdosLehner.SieveSums
import all IntegerPartitions.ErdosLehner.SplitParts
import all IntegerPartitions.EulerRecurrence.Basic
import all IntegerPartitions.HardyRamanujan.Basic
import all IntegerPartitions.HardyRamanujan.Central
import all IntegerPartitions.HardyRamanujan.Circle
import all IntegerPartitions.HardyRamanujan.Concentration
import all IntegerPartitions.HardyRamanujan.GenFun
import all IntegerPartitions.HardyRamanujan.LogGenFun
import all IntegerPartitions.HardyRamanujan.LogVariable
import all IntegerPartitions.HardyRamanujan.MellinExpansion
import all IntegerPartitions.HardyRamanujan.Modular
import all IntegerPartitions.HardyRamanujan.ModularCentral
import all IntegerPartitions.HardyRamanujan.ModularProof
import all IntegerPartitions.HardyRamanujan.Parameters
import all IntegerPartitions.HardyRamanujan.Tails
import all IntegerPartitions.Recurrence.Basic
import all IntegerPartitions.Szekeres.BaseCase
import all IntegerPartitions.Szekeres.Basic
import all IntegerPartitions.Szekeres.Comments
import all IntegerPartitions.Szekeres.Compositions
import all IntegerPartitions.Szekeres.Derivatives
import all IntegerPartitions.Szekeres.Equation
import all IntegerPartitions.Szekeres.Estimates
import all IntegerPartitions.Szekeres.Formula
import all IntegerPartitions.Szekeres.Induction
import all IntegerPartitions.Szekeres.LargeParts
import all IntegerPartitions.Szekeres.Reversion
import all IntegerPartitions.Szekeres.Taylor
import all IntegerPartitions.UpperBound.Basic
import all MarkovChains
import all MarkovChains.Basic
import all MarkovChains.Convergence.Basic
import all MarkovChains.Convergence.Contraction
import all MarkovChains.LargeNumbers.SecondMoment
import all MarkovChains.LargeNumbers.TransitionCount
import all MarkovChains.Period.Basic
import all MarkovChains.PerronFrobenius.Basic
import all MarkovChains.Reversible.Basic
import all MarkovChains.Stationary.Basic
import all NetSciCommunityDetection
import all NetSciSbm
import all NetSciSbm.Blocks.Move
import all NetSciSbm.Count.Basic
import all NetSciSbm.Count.Configurations
import all NetSciSbm.Count.Directed
import all NetSciSbm.Count.Multigraphs
import all NetSciSbm.Count.SimpleGraphs
import all NetSciSbm.ForMathlib.Algebra.OrderedPairs
import all NetSciSbm.ForMathlib.Analysis.LogFactorial
import all NetSciSbm.ForMathlib.Combinatorics.BinaryEntropy
import all NetSciSbm.ForMathlib.Combinatorics.Compositions
import all NetSciSbm.ForMathlib.Combinatorics.MethodOfTypes
import all NetSciSbm.ForMathlib.Combinatorics.Multichoose
import all NetSciSbm.ForMathlib.MeasureTheory.DirichletFintype
import all NetSciSbm.ForMathlib.MeasureTheory.ExpDensity
import all NetSciSbm.ForMathlib.Probability.MetropolisHastings
import all NetSciSbm.ForMathlib.Topology.HasSumPi
import all NetSciSbm.Likelihood.Microcanonical
import all NetSciSbm.Likelihood.Poisson
import all NetSciSbm.Prior.Partition
import all NetSciSbm.Prior.Simplex
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all Peixoto2017.AppendixA
import all Peixoto2017.AppendixB
import all Peixoto2017.Asymptotics.AppendixA
import all Peixoto2017.Asymptotics.Chain
import all Peixoto2017.Asymptotics.Equivalence
import all Peixoto2017.Asymptotics.Ergodicity
import all Peixoto2017.Asymptotics.Model
import all Peixoto2017.Asymptotics.Resolution
import all Peixoto2017.Basic.Algebra.BigOperators
import all Peixoto2017.Basic.Algebra.GeomSum
import all Peixoto2017.Basic.Algebra.Order.Antidiag
import all Peixoto2017.Basic.Analysis.SpecialFunctions.Exp
import all Peixoto2017.Basic.Analysis.SpecialFunctions.Gamma
import all Peixoto2017.Basic.Analysis.SpecialFunctions.Log
import all Peixoto2017.Basic.Analysis.SpecialFunctions.Pow
import all Peixoto2017.Basic.Analysis.SpecialFunctions.Stirling
import all Peixoto2017.Basic.Data.ENNReal
import all Peixoto2017.Basic.Data.Finset
import all Peixoto2017.Basic.Data.Nat
import all Peixoto2017.Basic.MeasureTheory.Integral
import all Peixoto2017.Basic.Topology.Algebra.InfiniteSum
import all Peixoto2017.Basic.Topology.Compactness
import all Peixoto2017.Bridges
import all Peixoto2017.Comparison
import all Peixoto2017.Costed
import all Peixoto2017.Costs
import all Peixoto2017.Defs
import all Peixoto2017.DegreePrior
import all Peixoto2017.Equivalence
import all Peixoto2017.Evidence
import all Peixoto2017.External.ErdosLehner1941.Basic
import all Peixoto2017.External.Frechet1938.Basic
import all Peixoto2017.External.HardyRamanujan1918.Basic
import all Peixoto2017.External.Szekeres1951.Basic
import all Peixoto2017.GraphTool
import all Peixoto2017.Hierarchy
import all Peixoto2017.Inference
import all Peixoto2017.Model
import all Peixoto2017.PartitionPrior
import all Peixoto2017.Resolution
import all Peixoto2017.Sampling
import all Peixoto2017.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

To adapt: generate the `import all` lines, fill in the lists, and set `isLibraryModule`: with
one paper, every module under the root `Peixoto2017` but the Challenge; with several, the root
`ProjectName` and each paper's Solution module.
Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Pairing count (NetworkScience)", ``Equiv.Perm.card_isPairing_classPairCount_mul),
   ("Multigraphs with block counts (Peixoto 2012, NetSciSbm.Count)", ``NetworkScience.Multigraph.card_blockEdges_eq),
   ("Directed multigraphs with block counts (Peixoto 2012, NetSciSbm.Count)", ``NetworkScience.Multigraph.Directed.card_blockEdges_eq),
   ("Dirichlet integral (NetworkScience)", ``MeasureTheory.integral_lowerSimplex_pow),
   ("Words with given letter counts (NetworkScience)", ``ProbabilityTheory.card_countVec_eq),
   ("Maps with given fibre sizes (NetworkScience)", ``Fintype.natCard_card_fiber_eq_multinomial),
   ("Recurrence of q(m, n) (IntegerPartitions)", ``Nat.partitionNumberAtMost_eq_add),
   ("Euler's recurrence (IntegerPartitions)", ``Nat.partitionNumber_eq_sum_pentagonal),
   ("Real dilogarithm series (IntegerPartitions)", ``Real.hasSum_dilog),
   ("Szekeres 1951, asymptotic formula for q(m, n)", ``External.Szekeres1951.szekeres),
   ("Erdős and Lehner 1941, partitions into few parts", ``External.ErdosLehner1941.fewParts),
   ("Erdős and Lehner 1941, limit law of the largest part", ``External.ErdosLehner1941.limitLaw),
   ("Hardy and Ramanujan 1918, asymptotic formula for p(m)", ``External.HardyRamanujan1918.partitionNumber_isEquivalent),
   ("Fréchet 1938, convergence of regular finite chains", ``External.Frechet1938.convergence)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("peixoto2017:appA:polylog", ``Peixoto2017.polylog_eq_integral),
   ("peixoto2017:eq:lambda", ``Peixoto2017.polylog_one),
   ("peixoto2017:eqA3", ``Peixoto2017.equationA3),
   ("peixoto2017:eqA3", ``Peixoto2017.equationA3_lambda),
   ("peixoto2017:eqA2", ``Peixoto2017.equationA2),
   ("peixoto2017:eqA1", ``Peixoto2017.equationA1_maxEntropy),
   ("peixoto2017:eqA1", ``Peixoto2017.equationA1_maxEntropy_unique),
   ("peixoto2017:eqA4", ``Peixoto2017.equationA4),
   ("peixoto2017:eqA5", ``Peixoto2017.equationA5_mean),
   ("peixoto2017:eqA5", ``Peixoto2017.equationA5),
   ("peixoto2017:eqA5", ``Peixoto2017.equationA5_printed_false),
   ("peixoto2017:eqA7", ``Peixoto2017.equationA7),
   ("peixoto2017:eqA6", ``Peixoto2017.equationA6),
   ("peixoto2017:eqA8", ``Peixoto2017.equationA8_marginal),
   ("peixoto2017:eqA8", ``Peixoto2017.equationA8),
   ("peixoto2017:eq:lambda", ``Peixoto2017.equationA11),
   ("peixoto2017:eq:mu", ``Peixoto2017.equationA12),
   ("peixoto2017:eqA14", ``Peixoto2017.equationA14),
   ("peixoto2017:eqA14", ``Peixoto2017.equationA14_printed_false),
   ("peixoto2017:appA:solve", ``Peixoto2017.appA_solve),
   ("peixoto2017:appA:solve", ``Peixoto2017.appA_solve_printed_false),
   ("peixoto2017:eqB1", ``Peixoto2017.equationB1),
   ("peixoto2017:eqB1", ``Peixoto2017.equationB1_hasSum),
   ("peixoto2017:eqB2", ``Peixoto2017.equationB2_hasSum),
   ("peixoto2017:eqB3", ``Peixoto2017.equationB3_hasSum),
   ("peixoto2017:eqB6", ``Peixoto2017.equationB6_hasSum),
   ("peixoto2017:eqB7", ``Peixoto2017.equationB7),
   ("peixoto2017:eqB5", ``Peixoto2017.equationB5_hasSum),
   ("peixoto2017:eqB5", ``Peixoto2017.equationB5_printed_sum),
   ("peixoto2017:eqB5", ``Peixoto2017.equationB5_jointCorrected_hasSum),
   ("peixoto2017:eq:lambda1", ``Peixoto2017.equation81),
   ("peixoto2017:eq:lambda1", ``Peixoto2017.equation81_descriptionLength),
   ("peixoto2017:eq:lambda2", ``Peixoto2017.equation83),
   ("peixoto2017:eq:free-energy", ``Peixoto2017.equation84_hasSum),
   ("peixoto2017:eq:free-energy", ``Peixoto2017.equation84_tsum),
   ("peixoto2017:eq:free-energy", ``Peixoto2017.equation84),
   ("peixoto2017:sec7:onepartition", ``Peixoto2017.sec7_onePartition),
   ("peixoto2017:sec7:entropy-meaning", ``Peixoto2017.sec7_entropyMeaning),
   ("peixoto2017:eq96", ``Peixoto2017.equation96),
   ("peixoto2017:eq:mf", ``Peixoto2017.equation90),
   ("peixoto2017:eq91", ``Peixoto2017.equation91),
   ("peixoto2017:eq91", ``Peixoto2017.equation91_not_forest),
   ("peixoto2017:eq95", ``Peixoto2017.equation95),
   ("peixoto2017:eq95", ``Peixoto2017.equation91_not_forest),
   ("peixoto2017:eq:free-energy-approx", ``Peixoto2017.equation94),
   ("peixoto2017:eq:free-energy-approx", ``Peixoto2017.equation94_nestedJoint),
   ("peixoto2017:eq24", ``Peixoto2017.card_placements),
   ("peixoto2017:eq24", ``Peixoto2017.card_placements_degree),
   ("peixoto2017:eq24", ``Peixoto2017.equation24),
   ("peixoto2017:eq24", ``Peixoto2017.equation24_hasSum),
   ("peixoto2017:eq25", ``Peixoto2017.equation25),
   ("peixoto2017:eq:k_uniform_prior", ``Peixoto2017.equation26),
   ("peixoto2017:eq:k_uniform_prior", ``Peixoto2017.equation26_hasSum),
   ("peixoto2017:eq28", ``Peixoto2017.equation28),
   ("peixoto2017:eq:k_dist_prior", ``Peixoto2017.equation29),
   ("peixoto2017:eq:q-exact", ``Peixoto2017.equation30),
   ("peixoto2017:eq:q-exact", ``Peixoto2017.equation30_boundary),
   ("peixoto2017:eq:q-exact", ``Peixoto2017.equation30_printed),
   ("peixoto2017:sec3c:table", ``Peixoto2017.sec3c_table_correct),
   ("peixoto2017:sec3c:table", ``Peixoto2017.sec3c_table_steps),
   ("peixoto2017:eq37", ``Peixoto2017.equation37),
   ("peixoto2017:eq37", ``Peixoto2017.equation37_printed),
   ("peixoto2017:eq:k_dist_prior", ``Peixoto2017.degreePrior_hasSum),
   ("peixoto2017:eq:canonical_dcsbm", ``Peixoto2017.equation46),
   ("peixoto2017:eq:model_dc", ``Peixoto2017.logLikelihoodWith_logFactorial),
   ("peixoto2017:sec4:stirling", ``Peixoto2017.sec4_stirling),
   ("peixoto2017:sec4:scale", ``Peixoto2017.sec4_scale),
   ("peixoto2017:eq:lambda_prior_1", ``Peixoto2017.equation49_density),
   ("peixoto2017:eq50", ``Peixoto2017.equation50_integral),
   ("peixoto2017:eq:lambda_prior_2", ``Peixoto2017.equation53_density),
   ("peixoto2017:eq54", ``Peixoto2017.equation54_integral),
   ("peixoto2017:eq:canonical", ``Peixoto2017.equation51),
   ("peixoto2017:eq:canonical_alt", ``Peixoto2017.equation55),
   ("peixoto2017:eq56", ``Peixoto2017.equation56),
   ("peixoto2017:eq58", ``Peixoto2017.equation58),
   ("peixoto2017:eq57", ``Peixoto2017.equation57_hasSum),
   ("peixoto2017:eq57", ``Peixoto2017.equation57_mean),
   ("peixoto2017:sec4:same", ``Peixoto2017.sec4_same_total),
   ("peixoto2017:sec4:same", ``Peixoto2017.sec4_same_conditional),
   ("peixoto2017:sec4:same", ``Peixoto2017.sec4_same),
   ("peixoto2017:sec4:P1noneq", ``Peixoto2017.sec4_P1noneq),
   ("peixoto2017:sec4:cost", ``Peixoto2017.sec4_cost_option1_factors),
   ("peixoto2017:sec4:cost", ``Peixoto2017.sec4_cost_option2_factors),
   ("peixoto2017:sec4:cost", ``Peixoto2017.sec4_cost_option1),
   ("peixoto2017:sec4:cost", ``Peixoto2017.sec4_cost_option2),
   ("peixoto2017:eq60", ``Peixoto2017.equation60_exact),
   ("peixoto2017:eq62", ``Peixoto2017.equation62),
   ("peixoto2017:sec4:threshold", ``Peixoto2017.sec4_threshold),
   ("peixoto2017:sec4:orderB2", ``Peixoto2017.sec4_orderB2),
   ("peixoto2017:sec4:threshold", ``Peixoto2017.sec4_threshold_printed),
   ("peixoto2017:sec4:orderB2", ``Peixoto2017.sec4_orderB2_lower),
   ("peixoto2017:sec4:random", ``Peixoto2017.sec4_random),
   ("peixoto2017:sec4:random", ``Peixoto2017.sec4_random_printed_false),
   ("peixoto2017:sec4:random", ``Peixoto2017.sec4_random_limit),
   ("peixoto2017:sec4:randomc", ``Peixoto2017.sec4_randomc),
   ("peixoto2017:eq:uniform_edge_prior", ``Peixoto2017.equation40_card),
   ("peixoto2017:eq:uniform_edge_prior", ``Peixoto2017.equation40_hasSum),
   ("peixoto2017:eq:multi_sbm", ``Peixoto2017.equation42_card),
   ("peixoto2017:eq:multi_sbm", ``Peixoto2017.equation42_hasSum),
   ("peixoto2017:eq:joint", ``Peixoto2017.equation4_hasSum),
   ("peixoto2017:eq:full_joint", ``Peixoto2017.equation44_hasSum),
   ("peixoto2017:sec3d:telescope", ``Peixoto2017.sec3d_telescope),
   ("peixoto2017:sec3d:L1", ``Peixoto2017.sec3d_oneLevel),
   ("peixoto2017:sec3d:L1", ``Peixoto2017.sec3d_oneGroup),
   ("peixoto2017:sec3e:flat", ``Peixoto2017.sec3d_oneLevel_ne),
   ("peixoto2017:sec3d:depthprior", ``Peixoto2017.sec3d_depthPrior),
   ("peixoto2017:eq:full_joint_big", ``Peixoto2017.equation45),
   ("peixoto2017:sec3e:locality", ``Peixoto2017.sec3e_locality_edges),
   ("peixoto2017:sec3e:locality", ``Peixoto2017.sec3e_locality_card),
   ("peixoto2017:sec3e:locality", ``Peixoto2017.sec3e_locality_groups),
   ("peixoto2017:sec3e:locality", ``Peixoto2017.sec3e_moveDelta_correct),
   ("peixoto2017:sec3e:locality", ``Peixoto2017.sec3e_moveDelta_steps),
   ("peixoto2017:sec3e:locality", ``Peixoto2017.sec3e_sbmFactors),
   ("peixoto2017:sec3e:locality", ``Peixoto2017.sec3e_locality_newGroup),
   ("peixoto2017:sec3e:locality", ``Peixoto2017.sec3e_locality_newGroup_unbounded),
   ("peixoto2017:eq:evidence", ``Peixoto2017.sum_posterior),
   ("peixoto2017:eq:joint-marginal", ``Peixoto2017.equation7),
   ("peixoto2017:eq11", ``Peixoto2017.equation11),
   ("peixoto2017:eq12", ``Peixoto2017.equation12),
   ("peixoto2017:sec3a:mdl", ``Peixoto2017.posterior_isMax_iff),
   ("peixoto2017:eq:omega", ``Peixoto2017.equation1),
   ("peixoto2017:eq:xi", ``Peixoto2017.equation2),
   ("peixoto2017:eq:model_dc", ``Peixoto2017.equation3),
   ("peixoto2017:eq:model_dc", ``Peixoto2017.equation3_hasSum),
   ("peixoto2017:eq:model_dc", ``Peixoto2017.isAdj_pairingAdj),
   ("peixoto2017:eq:model_dc", ``Peixoto2017.degree_pairingAdj),
   ("peixoto2017:eq:omega", ``Peixoto2017.omega_eq_xi),
   ("peixoto2017:eq:omega", ``Peixoto2017.card_isPairing),
   ("peixoto2017:sec3d:nonuniform", ``Peixoto2017.sec3d_nonuniform),
   ("peixoto2017:eq15", ``Peixoto2017.equation15),
   ("peixoto2017:eq:micro_b", ``Peixoto2017.card_blockSize_eq),
   ("peixoto2017:eq:micro_b", ``Peixoto2017.partitionGivenSizes_eq_inv_card),
   ("peixoto2017:eq:micro_b", ``Peixoto2017.sum_partitionGivenSizes),
   ("peixoto2017:eq:micro_b", ``Peixoto2017.entropy_le_partitionGivenSizes),
   ("peixoto2017:eq:hyper_n", ``Peixoto2017.equation17),
   ("peixoto2017:eq:hyper_nonempty", ``Peixoto2017.equation22),
   ("peixoto2017:eq:canonical_b", ``Peixoto2017.equation19),
   ("peixoto2017:eq20", ``Peixoto2017.equation20),
   ("peixoto2017:sec3b:canon_empty", ``Peixoto2017.sec3b_canon_empty),
   ("peixoto2017:sec3b:empty", ``Peixoto2017.sec3b_empty),
   ("peixoto2017:sec3b:footnote", ``Peixoto2017.sec3b_footnote),
   ("peixoto2017:sec3b:footnote", ``Peixoto2017.sec3b_footnote_surjective),
   ("peixoto2017:eq:partition_prior", ``Peixoto2017.equation23_sum),
   ("peixoto2017:eq:pp_l", ``Peixoto2017.equation63),
   ("peixoto2017:eq:pp_b", ``Peixoto2017.equation64),
   ("peixoto2017:eq:pp_e", ``Peixoto2017.equation65),
   ("peixoto2017:eq:pp_k", ``Peixoto2017.equation66),
   ("peixoto2017:sec5:rescale", ``Peixoto2017.sec5_rescale),
   ("peixoto2017:sec5:sufficient", ``Peixoto2017.sec5_sufficient),
   ("peixoto2017:eq70", ``Peixoto2017.equation70),
   ("peixoto2017:eq71", ``Peixoto2017.equation71),
   ("peixoto2017:eq75", ``Peixoto2017.equation75),
   ("peixoto2017:eq75", ``Peixoto2017.equation75_counterexample),
   ("peixoto2017:eq75", ``Peixoto2017.equation75_not_summable),
   ("peixoto2017:eq:l_posterior", ``Peixoto2017.sec6_levelConditional),
   ("peixoto2017:eq:l_posterior", ``Peixoto2017.sec6_bottomConditional),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.sec6_detailedBalance),
   ("peixoto2017:eq79", ``Peixoto2017.equation79_sum),
   ("peixoto2017:eq79", ``Peixoto2017.equation79_pos),
   ("peixoto2017:eq80", ``Peixoto2017.equation80_sum),
   ("peixoto2017:eq80", ``Peixoto2017.equation80_pos),
   ("peixoto2017:sec6:steps", ``Peixoto2017.sec6_steps),
   ("peixoto2017:eq80", ``Peixoto2017.equation80_zeroWeights),
   ("peixoto2017:eq80", ``Peixoto2017.equation80_noNeighbours),
   ("peixoto2017:sec6:beta", ``Peixoto2017.sec6_beta_increase),
   ("peixoto2017:sec6:beta", ``Peixoto2017.sec6_beta_decrease),
   ("peixoto2017:sec6:beta", ``Peixoto2017.sec6_beta_detailedBalance),
   ("peixoto2017:sec6:beta", ``Peixoto2017.sec6_beta_concentration),
   ("peixoto2017:sec6:sweep", ``Peixoto2017.sec6_threshold_accept),
   ("peixoto2017:sec6:sweep", ``Peixoto2017.sec6_sweepWith_correct),
   ("peixoto2017:sec6:sweep", ``Peixoto2017.sec6_sweepWith_steps),
   ("peixoto2017:sec6:sweep", ``Peixoto2017.sec6_sweep_correct),
   ("peixoto2017:sec6:sweep", ``Peixoto2017.sec6_sweep_steps),
   ("peixoto2017:sec6:sweep", ``Peixoto2017.sec6_sweep_steps_of_degree_pos),
   ("peixoto2017:sec6:proposalcost", ``Peixoto2017.sec6_moveProposals_correct),
   ("peixoto2017:sec6:proposalcost", ``Peixoto2017.sec6_moveProposals_steps),
   ("peixoto2017:sec6:proposalcost", ``Peixoto2017.sec6_sweepEq80_correct),
   ("peixoto2017:sec6:proposalcost", ``Peixoto2017.sec6_sweepEq80_steps),
   ("peixoto2017:sec6:proposalcost", ``Peixoto2017.sec6_sweepEq80_steps_of_degree_pos),
   ("peixoto2017:sec6:proposalcost", ``Peixoto2017.sec6_drawEq80_steps),
   ("peixoto2017:sec6:proposalcost", ``Peixoto2017.sec6_drawEq80_law),
   ("peixoto2017:sec6:proposalcost", ``Peixoto2017.sec6_sweepDrawStep_correct),
   ("peixoto2017:sec6:proposalcost", ``Peixoto2017.sec6_sweepDraw_steps),
   ("peixoto2017:sec6:proposalcost", ``Peixoto2017.sec6_sweepDraw_steps_of_degree_pos),
   ("peixoto2017:sec2:multiedge", ``Peixoto2017.sec2_multiedge_selfLoops),
   ("peixoto2017:sec2:multiedge", ``Peixoto2017.sec2_multiedge_parallelPairs),
   ("peixoto2017:sec2:multiedge", ``Peixoto2017.sec2_multiedge),
   ("peixoto2017:sec2:multiedge", ``Peixoto2017.sec2_multiedge_perEdge),
   ("peixoto2017:sec2:multiedge", ``Peixoto2017.sec2_multiedge_cubic),
   ("peixoto2017:sec2:multiedge", ``Peixoto2017.sec2_multiedge_star),
   ("peixoto2017:sec2:multiedge", ``Peixoto2017.sec2_multiedge_twoSingletons),
   ("peixoto2017:sec2:multiedge", ``Peixoto2017.sec2_multiedge_pairedSingletons),
   ("peixoto2017:eq18", ``Peixoto2017.equation18),
   ("peixoto2017:eq18", ``Peixoto2017.equation18_methodOfTypes),
   ("peixoto2017:sec3b:marginal", ``Peixoto2017.sec3b_marginal),
   ("peixoto2017:sec3c:poisson", ``Peixoto2017.sec3c_poisson_exact),
   ("peixoto2017:sec3c:poisson", ``Peixoto2017.sec3c_poisson),
   ("peixoto2017:sec3c:poisson", ``Peixoto2017.sec3c_poisson_moments),
   ("peixoto2017:sec3c:geometric", ``Peixoto2017.sec3c_geometric_exact),
   ("peixoto2017:sec3c:geometric", ``Peixoto2017.sec3c_geometric),
   ("peixoto2017:sec3c:geometric", ``Peixoto2017.sec3c_geometric_moments),
   ("peixoto2017:sec3c:geometric", ``Peixoto2017.sec3c_geometric_sd),
   ("peixoto2017:sec3c:geometric", ``Peixoto2017.sec3c_geometric_canonical),
   ("peixoto2017:eq:k_dist_asym", ``Peixoto2017.equation39_log_q_bigO),
   ("peixoto2017:eq:k_dist_asym", ``Peixoto2017.equation39_bigO),
   ("peixoto2017:eq:k_dist_asym", ``Peixoto2017.equation39_trueCounts_bigO),
   ("peixoto2017:eq:v", ``Peixoto2017.equation34),
   ("peixoto2017:eq32", ``Peixoto2017.equation32),
   ("peixoto2017:eq33", ``Peixoto2017.equation33),
   ("peixoto2017:eq:q-approx", ``Peixoto2017.equation31),
   ("peixoto2017:eq:erdos-lehner", ``Peixoto2017.equation35),
   ("peixoto2017:eq:erdos-lehner", ``Peixoto2017.equation35_printed),
   ("peixoto2017:eq36", ``Peixoto2017.equation36),
   ("peixoto2017:eq36", ``Peixoto2017.equation36_printed),
   ("peixoto2017:eq:hardy-ramanujan", ``Peixoto2017.equation38),
   ("peixoto2017:sec4:stirling", ``Peixoto2017.sec4_stirling_remainder),
   ("peixoto2017:sec4:stirling", ``Peixoto2017.stirlingRemainder_bounds),
   ("peixoto2017:sec4:stirling", ``Peixoto2017.stirlingRemainder_isLittleO),
   ("peixoto2017:eq60", ``Peixoto2017.equation60),
   ("peixoto2017:sec4:threshold", ``Peixoto2017.sec4_threshold_limit),
   ("peixoto2017:sec4:orderB2", ``Peixoto2017.sec4_orderB2_limit),
   ("peixoto2017:sec5:costPe", ``Peixoto2017.neg_log_edgePriorUniform),
   ("peixoto2017:sec5:costPe", ``Peixoto2017.sec5_costPe),
   ("peixoto2017:sec5:costPe", ``Peixoto2017.sec5_costPe_largeB),
   ("peixoto2017:sec5:costPe", ``Peixoto2017.sec5_costPe_manyGroups),
   ("peixoto2017:sec5:costPe", ``Peixoto2017.sec5_costPe_printed),
   ("peixoto2017:sec5:rescale", ``Peixoto2017.log_flatJoint_planted),
   ("peixoto2017:sec5:rescale", ``Peixoto2017.sec5_rescale_log),
   ("peixoto2017:eq71", ``Peixoto2017.log_nestedJoint_planted),
   ("peixoto2017:sec5:variants", ``Peixoto2017.log_marginalOption1_planted),
   ("peixoto2017:sec5:variants", ``Peixoto2017.log_marginalOption2_planted),
   ("peixoto2017:eq67", ``Peixoto2017.plantedFlatLogJoint_exists_isMaxOn),
   ("peixoto2017:eq67", ``Peixoto2017.plantedNestedLogJoint_exists_isMaxOn),
   ("peixoto2017:eq67", ``Peixoto2017.plantedCanonical1LogJoint_exists_isMaxOn),
   ("peixoto2017:eq67", ``Peixoto2017.plantedCanonical2LogJoint_exists_isMaxOn),
   ("peixoto2017:eq:asymp_l", ``Peixoto2017.equation68),
   ("peixoto2017:eq:asymp_l", ``Peixoto2017.equation68_sharp),
   ("peixoto2017:sec5:sqrtN", ``Peixoto2017.sec5_sqrtN),
   ("peixoto2017:sec5:sqrtN", ``Peixoto2017.sec5_sqrtN_atTop),
   ("peixoto2017:sec5:sqrtN", ``Peixoto2017.sec5_sqrtN_small),
   ("peixoto2017:eq69", ``Peixoto2017.equation69),
   ("peixoto2017:sec5:variants", ``Peixoto2017.sec5_variants_expansion51),
   ("peixoto2017:sec5:variants", ``Peixoto2017.sec5_variants_expansion55),
   ("peixoto2017:sec5:variants", ``Peixoto2017.sec5_variants_equation51),
   ("peixoto2017:sec5:variants", ``Peixoto2017.sec5_variants_canonical51),
   ("peixoto2017:sec5:variants", ``Peixoto2017.sec5_variants_canonical55),
   ("peixoto2017:sec5:variants", ``Peixoto2017.sec5_variants_printed51),
   ("peixoto2017:sec5:variants", ``Peixoto2017.sec5_variants_printed55),
   ("peixoto2017:sec5:variants", ``Peixoto2017.sec5_variants_regular),
   ("peixoto2017:eq72", ``Peixoto2017.equation72_expansion),
   ("peixoto2017:eq72", ``Peixoto2017.equation72),
   ("peixoto2017:eq72", ``Peixoto2017.equation72_real),
   ("peixoto2017:eq72", ``Peixoto2017.equation72_printed),
   ("peixoto2017:eq73", ``Peixoto2017.equation73),
   ("peixoto2017:eq73", ``Peixoto2017.equation73_printed),
   ("peixoto2017:sec6:constraint", ``Peixoto2017.sec6_constraint),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.mhMatrix_isReversible),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.sec6_ergodic_irreducible),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.sec6_ergodic_stay),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.sec6_ergodic_primitive),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.sec6_ergodic_stationary),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.sec6_ergodic),
   ("peixoto2017:eq79", ``Peixoto2017.MoveProposal.uniform_equivariant),
   ("peixoto2017:eq79", ``Peixoto2017.MoveProposal.uniform_pos_sum),
   ("peixoto2017:eq80", ``Peixoto2017.MoveProposal.smart_equivariant),
   ("peixoto2017:eq80", ``Peixoto2017.MoveProposal.smart_pos_sum),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.sec6_ergodic_printedChain),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.sec6_ergodic_printedChain_tendsto),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.printedLabelledKernel_lump),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.printedLabelledChain_lump),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.sec6_ergodic_printed_false),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.sec6_ergodic_printed_false_labelled),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.sec6_ergodic_printed_false_sweep),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.sec6_ergodic_correctedChain),
   ("peixoto2017:sec6:ergodic", ``Peixoto2017.sec6_ergodic_corrected),
   ("peixoto2017:eqA9", ``Peixoto2017.appA_constraints_existsUnique),
   ("peixoto2017:appA:solve", ``Peixoto2017.appA_mu_sqrt_tendsto),
   ("peixoto2017:appA:solve", ``Peixoto2017.appA_condensation),
   ("peixoto2017:appA:solve", ``Peixoto2017.appA_lam_mul_tendsto),
   ("peixoto2017:appA:solve", ``Peixoto2017.appA_integral_route_false),
   ("peixoto2017:eq:lambda", ``Peixoto2017.appA_integral_count_false),
   ("peixoto2017:eq:bose-einstein", ``Peixoto2017.equationA13),
   ("peixoto2017:eqA14", ``Peixoto2017.appA_secondMoment_isEquivalent),
   ("peixoto2017:eqA15", ``Peixoto2017.equationA15),
   ("peixoto2017:eqA15", ``Peixoto2017.equationA15_tendsto_atTop),
   ("peixoto2017:eqA15", ``Peixoto2017.equationA15_printed_false),
   ("peixoto2017:eqA16", ``Peixoto2017.equationA16_small),
   ("peixoto2017:eqA16", ``Peixoto2017.equationA16_large),
   ("peixoto2017:eqA16", ``Peixoto2017.equationA16_occupation_small),
   ("peixoto2017:eqA16", ``Peixoto2017.equationA16_occupation_large)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Peixoto2017/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Peixoto2017Challenge.equation1,
   ``Peixoto2017Challenge.equation2,
   ``Peixoto2017Challenge.equation3,
   ``Peixoto2017Challenge.equation3_hasSum,
   ``Peixoto2017Challenge.equation7,
   ``Peixoto2017Challenge.equation19,
   ``Peixoto2017Challenge.equation23_sum,
   ``Peixoto2017Challenge.degreePrior_hasSum,
   ``Peixoto2017Challenge.equation29,
   ``Peixoto2017Challenge.equation30,
   ``Peixoto2017Challenge.equation30_boundary,
   ``Peixoto2017Challenge.equation37,
   ``Peixoto2017Challenge.equation40_hasSum,
   ``Peixoto2017Challenge.equation4_hasSum,
   ``Peixoto2017Challenge.equation44_hasSum,
   ``Peixoto2017Challenge.sec3d_telescope,
   ``Peixoto2017Challenge.sec3d_oneLevel,
   ``Peixoto2017Challenge.sec3d_oneGroup,
   ``Peixoto2017Challenge.equation51,
   ``Peixoto2017Challenge.equation55,
   ``Peixoto2017Challenge.equation56,
   ``Peixoto2017Challenge.sec6_detailedBalance,
   ``Peixoto2017Challenge.equation80_sum,
   ``Peixoto2017Challenge.equation80_pos,
   ``Peixoto2017Challenge.sec6_steps,
   ``Peixoto2017Challenge.equation84,
   ``Peixoto2017Challenge.restrictedPartitionCount_six_three,
   ``Peixoto2017Challenge.card_partition_five,
   ``Peixoto2017Challenge.likelihood_doubleEdge]

/-- The declarations that the documents and the module docstrings cite besides the paper's
numbered results and the Challenge's theorems: graph-tool's description lengths as the joints of
the model, the proofs of Eqs. (39) and (40) by other arguments, the bridges to the definitions of
the libraries this repository requires, the posterior on the labelled hierarchies as that of the
model, the planted joint of the regular networks at an integer number of groups, the labels of the
chain of Sec. VI, and the arrays that hold a partition for the running times. -/
meta def documentedResults : List Name :=
  [``Peixoto2017.flatEntropy_eq_neg_log_flatJoint,
   ``Peixoto2017.nestedEntropy_eq_neg_log_nestedJoint,
   ``Peixoto2017.equation39_log_q,
   ``Peixoto2017.equation39,
   ``Peixoto2017.equation39_trueCounts,
   ``Peixoto2017.equation40_card_of_sym2,
   ``Peixoto2017.isAdj_adj,
   ``Peixoto2017.adj_ofAdj,
   ``Peixoto2017.degree_eq_ofAdj,
   ``Peixoto2017.numEdges_eq_ofAdj,
   ``Peixoto2017.blockEdges_eq_ofAdj,
   ``Peixoto2017.edgeTotal_blockEdges_eq_ofAdj,
   ``Peixoto2017.ofAdj_blockEdges,
   ``Peixoto2017.blockSize_eq_networkScience,
   ``Peixoto2017.isPairing_iff,
   ``Peixoto2017.pairingAdj_eq_classPairCount,
   ``Peixoto2017.pairingAdj_eq,
   ``Peixoto2017.numPairings_eq_card,
   ``Peixoto2017.numPairingsOf_eq_card,
   ``Peixoto2017.card_multigraph_eq_networkScience,
   ``Peixoto2017.restrictedPartitionCount_eq,
   ``Peixoto2017.polylog_two_eq_dilog,
   ``Peixoto2017.canonicalLikelihood_eq_poissonLikelihood,
   ``Peixoto2017.isFree_freeNode,
   ``Peixoto2017.freeSimplex_eq_simplexCoords,
   ``Peixoto2017.thetaOfFree_eq_completeSimplex,
   ``Peixoto2017.inDegree_eq_directed,
   ``Peixoto2017.degree_eq_directed_outDegree,
   ``Peixoto2017.blockEdges_eq_directed,
   ``Peixoto2017.hierarchyPosterior_eq,
   ``Peixoto2017.log_flatJoint_regular_planted,
   ``Peixoto2017.LabelRule.library_move_iff,
   ``Peixoto2017.printedKernel_apply_of_ne,
   ``Peixoto2017.oneLabellingLaw_eq,
   ``Peixoto2017.correctedKernel_apply_of_ne,
   ``Peixoto2017.GroupStats.exists_represents]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Peixoto2017` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. With several papers, under the root
`ProjectName` or a paper's Solution:
`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Peixoto2017).isPrefixOf m && m != `Peixoto2017.Challenge) ||
    (`NetworkScience).isPrefixOf m || (`NetSciCommunityDetection).isPrefixOf m ||
    (`NetSciSbm).isPrefixOf m || (`IntegerPartitions).isPrefixOf m ||
    (`MarkovChains).isPrefixOf m

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) ++ documentedResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
