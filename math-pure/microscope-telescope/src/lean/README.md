# What is proved here?

**Website** <https://vasja34.github.io/preprints/math-pure/microscope-telescope/>

The paper studies the range of an instrument. This library verifies particular mathematical steps in its demonstrations. The formal statements fix their own hypotheses. [The proof index](results.csv) leads from a printed location to a declaration, source line and inspection root.

## The two-way experiment

* [Rank](FieldView/Rank.lean) assumes a bounded lattice with an order-preserving modular size. It derives the missing mass, increment and survival formulas, and the finite common-mark inequalities.
* [Repair](FieldView/Repair.lean) turns nested cuts and disjoint half-size sectors into cumulative reports. On a finite grid the cost charged is the sum of the gap length times the absolute change in the cumulative mass. The identification of this expression with optimal transport on the real line is proved in the paper. The library constructs feasible corrected reports and proves optimality among all report splits on the grid.
* [Signs](FieldView/Signs.lean) constructs two positive sign columns. It proves summation by parts, equality of the perturbed means and the two-variance contrast. The positive column comes from the average of two intersections. The other column is the remainder.
* [Junction](FieldView/Junction.lean) uses explicit pre-subtraction graph readings with one common choice of input size and spares. The paper derives these readings by kernel and quotient calculations. Given them, the library proves the two branches, the link to the selected upper mass, the cost identity and its fluctuation version. The score list is descending. The identity with a quantile requires that interpretation of the ordering.
* [Inverse](FieldView/Inverse.lean) proves the rectangle identity, inverses at nonzero calibration, translation invariance, the scale ambiguity in costs, finite equal-grid inversion and error bound.
* [Windows](FieldView/Windows.lean) starts with the finite list of delays of the nonzero Smith entries. It recovers the histogram, including repeated delays, and proves the exact stopping criterion. The homology statement assumes both rank-nullity formulas and the four calibrated variance formulas. It does not construct a chain complex.

## Other junctions

* [Six](FieldView/Six.lean) defines the two cyclic actions and verifies agreement counts, cut identity, finite nonnegative combinations, necessary expansion and nine tests for the six-point example. The article establishes bijectivity, connects the actions to binary ranks, integrates the cuts and treats the full family of matrices separately.
* [Affine](FieldView/Affine.lean) proves the coordinate change over a field including slope zero. [Bundle](FieldView/Bundle.lean) uses the one shared word and its stated Gaussian regressions to bound a sum. The three explicit comparisons on the normal tail in the 101 case are inputs, checked independently by rational enclosures in the numerical companion. The scalar comparison starts with the finite success-count moments.
* [Normal](FieldView/Normal.lean) specifies the analytic input, then bounds the Gaussian integrals. [Rate](FieldView/Rate.lean) proves the limit under matching tail estimates and the one-sided constraint from the witness lower estimate. The construction of the witnesses and independent grids, interpretation as a complex, and identification of the path pairings are in the paper.
* [Checks](FieldView/Checks.lean) instantiates the four-score experiment, including both the sector formulas and feasibility. It verifies the ordered gaps, optimum and shape, and several hand calculations.

The construction and recognition of an absolute shtuka, the realization of the marks including local purity, general real-law analysis, the signed incidence and sphere theorems, and claims about future research are outside these formal conclusions. Do not infer full formalization of the article from a successful run.

Run `bash src/verify_results.sh --lean` from the article directory. The verifier checks the source inventory, builds in a clean workspace, inspects the elaborated declarations and their dependencies, tests rejection of invalid changes and runs a fresh kernel replay for each root. The [reader guide](../../README.md) explains the environment and full command.
