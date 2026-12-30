# Algebra behind the strip estimate

**Website** <https://vasja34.github.io/preprints/math-pure/common-factors/>

[CommonFactors](CommonFactors.lean) collects the research arguments. [CommonFactors.All](CommonFactors/All.lean) adds the [eleven checks of worked statements](CommonFactors/Examples.lean). The [index](results.csv) records 79 declarations, including 51 theorems in the research part and 11 in the reader part. The [toolchain](lean-toolchain) and [dependencies](lake-manifest.json) are pinned. A lattice interface from the first preprint is included with its [ledger](Foundations/upstream.tsv), [notice](Foundations/NOTICE) and [licence](Foundations/LICENSE).

* [Rank](CommonFactors/Rank.lean) uses an arbitrary complete rank lattice. It proves contraction, an exact diagonal test and an iterated loss inequality. `transfer` assumes the three rank-nullity equations. `midpoint_exact` takes the integrated two-step bound.
* [Strips](CommonFactors/Strips.lean) compares a common test with a moving test. In `right_strip` the last joint cut is assumed below a specified intersection T. Its loss in the first moving direction and the right endpoint errors suffice. `priced_strip` retains the weaker comparison with both endpoints.
* [Budget](CommonFactors/Budget.lean) proves that the loss of the core is charged once. In `strip_budget` supply one measured monotone axis, per-strip bounds and the aggregate bound from the scalar chart. The letter Y can stand for the first moving axis. `packing` and `weighted_count` perform the scalar cancellations before the covering or limit argument.
* [Graphs](CommonFactors/Graphs.lean) checks the two-sector rank implications, additivity given splitting, and strictness of the diluted upper envelope. The width identities only add the supplied counts.
* [Prices](CommonFactors/Prices.lean) combines the interval moments into a total guarantee. `ordinary_gap` simplifies the intermediate covariance inequality from the paper. [Examples](CommonFactors/Examples.lean) checks the lower bounds, two budgets and the envelope deficit.

The existence of the marked graphs, simultaneous copies, normal law estimates, passage to the completion, exact classification and information bounds are proved in the research text. No full formalization of either main theorem is claimed.

The [main inspection](../../tests/lean/Inspect.lean) and [reader inspection](../../tests/lean/InspectReader.lean) print statements and axiom dependencies. [Negative controls](../../tests/lean/negative_tests.py) change the budget, ceiling and mismatch statements in scratch space. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
