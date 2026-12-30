# Proof scope

**Website** <https://vasja34.github.io/preprints/math-pure/hidden-boxes/>

[HiddenBoxes](HiddenBoxes.lean) imports the research part. [HiddenBoxes.All](HiddenBoxes/All.lean) adds the [reader examples](HiddenBoxes/Examples.lean). The [index](results.csv) links 86 declarations, including 55 theorems, to their printed locations. The research and reader checks inspect 73 and 13 declarations respectively. The nine project modules include one upstream lattice file. See its [ledger](Foundations/upstream.tsv), [notice](Foundations/NOTICE) and [Apache 2.0 licence](Foundations/LICENSE). Mathlib is installed separately.

* [Rank](HiddenBoxes/Rank.lean) assumes a complete rank lattice. The contraction, reference loss inequality and half-rank sector identity use its order and valuation. The existence of the marked configuration and the independent coordinates is proved in the paper.
* [Boxes](HiddenBoxes/Boxes.lean) works on the closed cube from 0 to 16. The error lower bound takes nonnegative mixed increments and agreement on all upper faces. The grid step uses endpoint and oscillation bounds. No optimization solver is formalized.
* [Costs](HiddenBoxes/Costs.lean) works in units of 1/4096. `nonnegative` holds for all real boxes of the cube. `pair_product` and `grounded` verify the boundary tables. `attained` and `optimal` give the exact uniform price. The Borel law follows from the piecewise constant densities in the text.
* [Noise](HiddenBoxes/Noise.lean) contains sign bounds, algebraic brackets, a cutoff inequality and the necessary product estimate given a bound on its remainder. It does not derive the normal integrals.
* [Limits](HiddenBoxes/Limits.lean) proves consequences of explicit two-sided estimates for real T and log error. Use inverse scale w equal to √λ or λ^α. The estimates themselves, infinite endpoints, analytic heat arguments and examples realizing the prescribed powers are on paper.

Read [the article](../../hidden-boxes.pdf#page=11) before interpreting the replay. Run `bash src/verify_results.sh --lean` at the article root. Results and stage evidence go to the printed cache directory. The permitted logical foundations are propositional extensionality, classical choice and the quotient principle.
