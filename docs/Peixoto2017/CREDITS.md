# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper, placed it
  first in lean4-sbm with the other papers on the stochastic block model and then in a repository
  of its own, and decided:
  - to build the shared core of multigraphs, partitions and pairing counts in the collection's
    root library, `NetworkScience`, before the paper's library;
  - to prove the asymptotics of restricted partitions that the paper cites (Hardy and Ramanujan,
    Szekeres, Erdős and Lehner) in a package of their own, IntegerPartitions, and to follow
    Flajolet and Sedgewick's Mellin expansion in the central step of the Hardy-Ramanujan formula;
  - to formalize every claim of the paper, the exact ones first, then each approximate claim in a
    precise form, including the exact content of the approximation of the evidence (Sec. VII) and
    the claims on running times;
  - to formalize the corrected form of each claim that is false as printed, with a theorem that
    refutes the printed form;
  - to keep the convergence theorem for regular finite chains (Fréchet 1938) as a named hypothesis
    of the one statement that uses it, while a library that proves it cannot be required;
  - then, once the package MarkovChains (lean4-markov-chains) proved that theorem by Doeblin's
    contraction, to make the formalization unconditional: the repository requires the package,
    and proves Fréchet's theorem from it.
- Formalization: Claude Code 2.1.353, in the VS Code extension, with the model Claude Opus 5.5
  (`claude-opus-5-5`) for the main session and for every sub-agent, in one session. Another session
  of the same system, which maintains the collection, built the shared core in `NetworkScience`
  and checked the package IntegerPartitions against Mathlib for duplicates.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1.
- Review: no person has reviewed the proofs. Sub-agents independent of the writers (Claude Opus
  5.5) checked the statements of both layers against the TeX source before the proofs, compared
  every proof with the paper's derivation after them, compared the package's proofs with their
  sources, and checked the report's findings (recomputed by script) and its account of the
  literature against the TeX source, the published article and the sources.

## First formalization (2026-12-19 to 2026-12-21)

How it was made:

- The main session read the paper's TeX source (arXiv 1610.02703v4), wrote
  the inventory of its claims and of the results it cites, checked the suspected errors
  numerically, and asked the maintainer the questions above.
- The exact claims first. Sub-agents wrote the statements of the paper's library by sections, and
  the Challenge; an independent sub-agent checked them against the TeX source, and its findings,
  one false statement among them, were applied before the baseline. Sub-agents proved the library
  in parallel, by sections, and the package's theorems (the elementary bound, the dilogarithm,
  Hardy and Ramanujan's formula, Szekeres's formula by Canfield's proof, the two theorems of Erdős
  and Lehner), each in a worktree of its own.
- The approximate claims next. A sub-agent wrote their precise statements, an independent
  sub-agent checked them, numerically and against the TeX source, and another applied the
  findings; five provers worked in parallel on the five parts (Sec. II-III, the ensembles and the
  partition asymptotics, the resolution limits, the Markov chain, Appendix A).
- Five independent sub-agents compared the proofs with the paper's derivations (two for the exact
  claims, two for the approximate ones) and the package's proofs with their sources. Their
  findings were applied: Eqs. (18), (39), (84) and the normalizations of Appendix B by the paper's
  arguments, the departures that remain reported with their reasons, and, in the package, the
  steps of Flajolet and Sedgewick, Canfield, and Erdős and Lehner that the first proofs had
  replaced.
- A sub-agent cleaned up the library: duplicates merged, general lemmas moved to
  [`Peixoto2017/Basic/`](../../Peixoto2017/Basic). The main session ran the audit of the axioms, the route check and
  Comparator after each round.
- A sub-agent wrote the statements of Sec. VII's approximation of the evidence and of the claims
  on running times, with their step-counting model; an independent sub-agent checked them twice
  against the TeX source (one statement it found false was corrected, with a Lean counterexample);
  two sub-agents proved them in parallel, and an independent one compared the proofs with the
  paper.
- A sub-agent checked the package's analytic lemmas against Mathlib, one declaration at a time.
- A sub-agent searched the literature; others wrote the report and the README, and independent
  ones checked them against the TeX source and the sources.
- With the maintainer away, who asked for the recommended choices and the closest fidelity to
  the sources: a sub-agent made the central step of the Hardy-Ramanujan formula use Flajolet and
  Sedgewick's expansion (68) in their own variable; the main session proved that the threshold of
  the sweeps accepts with the probability of Eq. (77).
- An independent check found that the chain of Sec. VI as printed does not sample the posterior of
  Eq. (74) (E17). A sub-agent wrote its statements, an independent one reviewed them, the writer
  proved them, another compared the proofs with the paper, and the report was updated and checked
  independently.

Figures, from 2026-12-19 16:18 PST (2026-12-20 00:18 UTC) to the commit that completes the report,
2026-12-21 15:43 PST (23:43 UTC), from the session transcript:

- elapsed time: 47.4 h;
- sub-agents: 72, at most 11 running at once, 171.4 h of work in total;
- tool calls: 6,908 by the sub-agents, 659 by the main session;
- tokens, sub-agents: 12.27M output, 31.62M input, 1,949M cache reads; main session: 0.85M output,
  3.29M input, 376M cache reads;
- model calls: Claude Opus 5.5, 6,585 by the sub-agents and 693 by the main session.

The figures leave out the session that maintains the collection (its work on the shared core and
the check of the package against Mathlib). The elapsed time includes the hours in which the work
waited for the maintainer's answers and for the account's weekly usage limit to reset, and the
sub-agents' working time includes the time a stopped sub-agent waited for that reset.
