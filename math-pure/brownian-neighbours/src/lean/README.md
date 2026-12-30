# One past, many observations

**Website** <https://vasja34.github.io/preprints/math-pure/brownian-neighbours/>

[BrownianNeighbours](BrownianNeighbours.lean) collects the research arguments. [BrownianNeighbours.All](BrownianNeighbours/All.lean) adds the [worked statements](BrownianNeighbours/Examples.lean). The [index](results.csv) links each statement to the article and its source. The [toolchain](lean-toolchain) and [dependencies](lake-manifest.json) are pinned. A lattice interface from the first preprint is included with its [ledger](Foundations/upstream.tsv), [notice](Foundations/NOTICE) and [licence](Foundations/LICENSE).

Heat proves the one-step identity inside a pair of slices and equality under splitting. Profile proves the rank bounds and the equivalent section inequalities. Walk treats the shared floor, its increments, endpoints, edge counts and propagation of a variance estimate. Budget uses Bessel's inequality with explicit orthonormality and moment hypotheses. Prediction proves the slope and multiplier derivatives given the transform equation. Cards proves row-wise sign and distance inequalities and the passage from specified margins to repair bounds.

The inputs on measured filtrations, the selected transpositions, disintegration, the simultaneous approximation, convergence and analytic transform arguments are in the paper. The rational examples in the reader use rounded frequencies. The numerical bounds use a separate integer enclosure in the calculation tests.
