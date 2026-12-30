# Two different lines, one list of readings

**Website** <https://vasja34.github.io/preprints/math-pure/three-marks/>

[ThreeMarks](ThreeMarks.lean) collects the research arguments. [ThreeMarks.All](ThreeMarks/All.lean) adds the [worked statements](ThreeMarks/Examples.lean). The [index](results.csv) links each statement to the article and its source. The [toolchain](lean-toolchain) and [dependencies](lake-manifest.json) are pinned. A lattice interface from the first preprint is included with its [ledger](Foundations/upstream.tsv), [notice](Foundations/NOTICE) and [licence](Foundations/LICENSE).

[Rank](ThreeMarks/Rank.lean) works in two complete rank lattices with a monotone map scaling the rank of each individual input. [Recovery](ThreeMarks/Recovery.lean) sums the distance identity under a supplied budget and derives implications for approximants. [Reserves](ThreeMarks/Reserves.lean) proves the modular identity, capacity inequality and finite threshold sections. It assumes the separate bounds on the pair reserves.

[Depth](ThreeMarks/Depth.lean) treats individual lifetimes, finite shifts, cutoff implications and the exponent sets. [Motion](ThreeMarks/Motion.lean) checks the integral inverse, congruences, last coordinates, determinant inequality and scalar elimination. Examples include the exact window and capacity calculations. The example rows are grouped under §13. For §13's original and changed rulers see [the worked check](../../three-marks.pdf#page=12). For the entries `ratio` and `cross_cap` see the [transversality inequality](../../three-marks.pdf#page=12). The entry `ball_congruence` takes l = 5 in the symmetric two-direction example in §8.3, calculated on [page two of the companion](../../three-marks-companion.pdf#page=2).

The files do not construct an arithmetic object or establish that its marks satisfy the inputs of these statements. The charge estimate from (A5), the flag transfers, purity and cubature arguments, the Smith basis analysis, infinite assembly and natural boundary proof remain in the article. The two full replays check the indexed declarations only.
