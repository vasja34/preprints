# Reading the formal statements

**Website** <https://vasja34.github.io/preprints/math-pure/flag-resolution/>

Start with [results.csv](results.csv). Its rows give the printed result, page, mathematical role, declaration, kind, source, line and audit root. Use the file path relative to the article directory. The names below omit the namespace `FlagResolution`.

The [research import](FlagResolution.lean) covers 140 project modules. The [extended import](FlagResolution/All.lean) adds the [variable exercise](FlagResolution/Reader.lean) and the extended root itself. The index assigns 1,144 declarations including 811 theorems to the first inspection, 15 further declarations including 14 theorems to the second. Both imports receive their own kernel replay. Generated declarations in a module inventory are a different count from the 1,159 named entries in the index.

## What is quantified

[Queries](FlagResolution/Queries.lean) defines `Flag`, `Draw` and `Law`. Each draw has one field, one finite space of positive dimension and three flags. `Draw.scalars` pairs the carrier with its field structure. The dimension is measurable and each query has an integrable reading. The law comes first. `Law.matchesOn` requires equality for all queries in the specified set, including mixed choices of cuts. A tie survives. In a triple, arguments are C, A, B. A cap holds almost surely.

The target `flat Q` uses the strict three-pair test. The function `clipped` describes minimal possible intersection ranks at given fractions. They are different operations. The [polynomial ranks](FlagResolution/Polynomials.lean), their [realization as flags](FlagResolution/Spectrum.lean) and [radius mixture](FlagResolution/IntegralTable.lean) connect them. The necessity arguments allow competing draws of any permitted form.

## Routes through the proof

* **A grid.** [GridLaw](FlagResolution/GridLaw.lean) realizes the table. [Chains](FlagResolution/Chains.lean) keeps a whole rank unit alive on each draw. [GridTest](FlagResolution/GridTest.lean) and [Binary](FlagResolution/Binary.lean) turn that into a test on observed means. [Tail](FlagResolution/Tail.lean) proves `tail_limit` for the infimum, `witness_limit` for the constructed law and `unbounded` for every exact law.
* **Which sets of cuts?** [Discretize](FlagResolution/Discretize.lean) supplies the finite model. [FiniteCost](FlagResolution/FiniteCost.lean) bounds the worst cap for finite sets. [Adaptive](FlagResolution/Adaptive.lean) constructs an exact law under a countability hypothesis. [Dense](FlagResolution/Dense.lean) and [Subgroups](FlagResolution/Subgroups.lean) separate the union of two incommensurable grids from the group they generate.
* **Three cuts.** [Region](FlagResolution/Region.lean) proves inequalities for actual tails and realizes the joint range over a prescribed field. [Reveal](FlagResolution/Reveal.lean) identifies the exceptional rank pattern's total frequency on the efficient segment. [Rigid](FlagResolution/Rigid.lean) addresses the equality case. [Critical](FlagResolution/Critical.lean) includes the transition point in the four-dimensional regime.
* **A cap.** [UniformLimit](FlagResolution/UniformLimit.lean) is an exact limit for a particular law. [CommonScale](FlagResolution/CommonScale.lean) aligns different radii, and [Lottery](FlagResolution/Lottery.lean) makes one random choice for all queries. In [Improvement](FlagResolution/Improvement.lean), `price_limit` is the limit of an upper bound. `strict_gain` compares this bound with the actual uniform error of the fixed rule for all sufficiently large caps. `improved` controls the lower and upper limits of the minimax problem. It leaves equality open.
* **Placement.** The short list from [Ladder](FlagResolution/Ladder.lean) has an [attained optimum](FlagResolution/Attain.lean). The index k of a formal list counts gaps between consecutive finite levels. Paper n is k + 1, including the initial level at zero. [Optimal](FlagResolution/Optimal.lean) proves the limit and stability criterion. [Failure](FlagResolution/Failure.lean) supplies a sequence with vanishing total variation and diverging scaled cost.

## Reproduction

In the article directory, run `python3 -IB tests/lean/verify.py --sources` for the inventory and import checks. Run `bash src/verify_results.sh --lean` for the clean proof build, controls, inspected statements, axiom census and two fresh kernel replays. The [reproduction guide](../../tests/README.md) explains offline dependencies, logs and failure status. The [inspector](../../tests/lean/Audit.lean) checks the project declarations. The two lists [Inspect](../../tests/lean/Inspect.lean) and [InspectReader](../../tests/lean/InspectReader.lean) print the indexed statements and their axiom dependencies.

Only `propext`, `Classical.choice` and `Quot.sound` are allowed foundations. The project uses [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4) at the versions in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The dependencies remain under their upstream licences. Build products and dependencies are external to this reader package.

The formalization concerns the explicit comparison table. It makes no assertion that an arithmetic object exists, that the same conclusions hold for other triple readings or that a numerical implementation correctly evaluates an arbitrary real input.
