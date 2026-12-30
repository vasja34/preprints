# The formal statements

**Website** <https://vasja34.github.io/preprints/math-physics/noisy-tomography/>

The [index](results.csv) gives one address for each of 308 declarations. Read the column `kind` before counting theorems. There are 232 theorems. The remaining 76 entries specify objects, hypotheses and intermediate definitions. See the [formal scope](../../noisy-tomography.pdf#page=15).

| Import | Closure | Additional material indexed |
|---|---:|---|
| [NoisyTomography](NoisyTomography.lean) | 1,168 modules | 202 theorems and 64 other declarations |
| [NoisyTomography.All](NoisyTomography/All.lean) | 1,174 modules, including the first closure | 30 theorems and 12 other declarations |

Use the [test instructions](../../tests/README.md) and run `bash src/verify_results.sh --lean` from the article directory for formal checks alone. The toolchain is Lean 4.37.1 with [pinned dependencies](lake-manifest.json). The two closures overlap. Do not add their module counts. The [inspection commands](../../tests/lean/Inspect.lean) and [additional commands](../../tests/lean/InspectReader.lean) print the indexed types. The [audit](../../tests/lean/Audit.lean) checks the project declarations and their dependencies against `propext`, `Classical.choice` and `Quot.sound` before independent fresh kernel replay.

## Reading order

1. [Problem](NoisyTomography/Problem.lean) defines the real positive cone and loss. [Design](NoisyTomography/Design.lean) supplies the critical certificate from the strict hypotheses. Invertibility alone does not suffice. [Lists](NoisyTomography/Lists.lean) applies this to the fixed lists.
2. [Gains](NoisyTomography/Gains.lean) separates the pure endpoint from an arbitrary pair. [Sharpness](NoisyTomography/Sharpness.lean) rules out every proposed smaller two-record constant above the threshold. [Boundary](NoisyTomography/Boundary.lean) and [Consequences](NoisyTomography/Consequences.lean) give positive counterexamples at the threshold, including after correction.
3. [Iteration](NoisyTomography/Iteration.lean) and [Certificate](NoisyTomography/Certificate.lean) bound squared errors. The trial must be positive definite. [Bisect](NoisyTomography/Bisect.lean) handles the raw triple. A rejected diagonal guess leaves the other fits available.
4. [Marked](NoisyTomography/Marked.lean) uses the same constructed numerical witness for the arithmetic data and the first-layer rank experiment. [ScaleSearch](NoisyTomography/ScaleSearch.lean) gives a finite successful block. [RationalAnswers](NoisyTomography/RationalAnswers.lean) supplies adversarial answers for every rational history. [Budget](NoisyTomography/Budget.lean) treats a recursive finite decision depth. [Reconstruction](NoisyTomography/Reconstruction.lean) combines calibrated readings with a fit.

The finite-certificate theorem, rational-history obstruction and recursive depth theorem have distinct quantifiers. The text passes to a running deterministic protocol and derives an asymptotic order from the finite inequalities. The formal files make no assertion about floating-point instructions, experimental timing or physical realizability of the marking.

## Dependencies

The article retains the [foundational notices](Foundations/NOTICE), [Apache licence](Foundations/LICENSE) and [upstream path and digest table](Foundations/upstream.tsv) for the [Alpöge–Anonymous–Claude distribution](https://math.mit.edu/~drew/alpoge-anon-claude/). The 1,138 inherited project modules include the arithmetic and tensor developments, the [numerical construction](AbsoluteShtuka/Results/Construction.lean) and the [marked rank experiment](SymplecticTomography/ShtukaExperiment.lean). The [source list](../../tests/lean/sources.tsv) and printed bibliography identify the boundaries. Mathlib and its packages are external.
