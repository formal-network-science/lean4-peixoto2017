# The results from prior work

The results of other works that the paper cites, or that the proofs of its claims rest on. One
directory per source, `Peixoto2017/External/<Source>/`, with modules
`Peixoto2017.External.<Source>.…`, declarations in the namespace `External.<Source>`, and a
[`README.md`](README.md) giving the source, the statement, the argument that proves it, and how the paper uses
it. Each result is stated in its source's terms and proved (formalize-math-paper, Phase 5). These
modules import Mathlib, [`Peixoto2017/Basic/`](../Basic) and the libraries this repository requires, never the
paper's library.

A source that another repository of the collection already formalizes (lean4-netsci, a hub's
library, or the repository of a paper) is not formalized again: its statement here is proved from
that repository's theorem (lean4-netsci, docs/CONVENTIONS.md, Sections 4 and 6). Likewise, a source
that a package this repository requires proves is proved here from the package's theorem: the
asymptotics of partitions (Szekeres, Erdős and Lehner, Hardy and Ramanujan) from IntegerPartitions,
and Fréchet's convergence theorem for regular finite chains, on which the convergence of the chains
of Sec. VI rests ([`Frechet1938/`](Frechet1938)), from MarkovChains.
