# Did the same loop survive?

**Website** <https://vasja34.github.io/preprints/math-pure/cycle-births/>

[CycleBirths](CycleBirths.lean) collects the research arguments. [CycleBirths.All](CycleBirths/All.lean) adds the [worked statements](CycleBirths/Examples.lean). The [index](results.csv) links each statement to the article and its source. The [toolchain](lean-toolchain) and [dependencies](lake-manifest.json) are pinned. A lattice interface from the first preprint is included with its [ledger](Foundations/upstream.tsv), [notice](Foundations/NOTICE) and [licence](Foundations/LICENSE).

The project assumes a complete rank lattice and proves the image formula from a cycle condition and the supplied projection and kernel lengths. The order argument assumes the lateral sequence decreases. It derives the finite telescoping estimate, the column variation inequality and the weighted summation. For supplied finite plans it proves the endpoint price and the optimal overlap equivalence. A separate calculation minimizes every flow on the four-state graph. Interpreting that graph as the two-stage transport problem is explained in the paper.

For the sampling problem the development proves the variance arithmetic, propagation of tolerances, isolation at a single depth, a bound for one binary comparison and the response at the median. It also proves finite inversion with a boundary remainder and the weighted identity for supplied exact-depth masses. The statistical chain rule, simultaneous construction of marks, the full transport argument, infinite limits and the geometric realizations are paper proofs. Graph and schedule files verify individual estimates with their hypotheses stated. No claim of full formalization is made.

## Reading the special cases

The addresses in [results.csv](results.csv) identify the formulas being evaluated. The twenty entries in [Examples](CycleBirths/Examples.lean) specialize these formulas to small numbers. For instance, the comparison in §8 uses durations five and two. In the square flow, the first short bar sends t to the long one at unit price v. The second sends x − t at unit price u.

In §14, `isolation`, `second` and `selected` check the coefficient of the signal. A unit in this identity means division by its amplitude. The geometric construction of the theorem uses amplitude at most one half. The minimum sums in `rearrangement` give the calculation of §§15–16 at depth two. At the end of §21, `closed_choice` sums the separate maxima, which no single order can attain, while `split_late` evaluates a feasible choice.
