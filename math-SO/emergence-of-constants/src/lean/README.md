# What the kernel checks

**Website** <https://vasja34.github.io/preprints/math-SO/emergence-of-constants/>

The [index](results.csv) gives the printed address, role, file, line, kind and audit root of each statement. Run `bash src/verify_results.sh --lean --offline` at the article root with [the pinned dependencies](../../tests/README.md). For the elaborated types read `lean/core/statements.log` and `lean/reader/statements.log` in the reported run. The latter lists the additional declarations. Its replay imports the core as well.

## Reading the statements

* [Prefix](Observables/Prefix.lean) uses integral coordinates. `firstExcess` is the promised description of a function after subtracting the axis counts. It is assumed from the third paper. `recover_window` says two admissible extensions agree on membership and the price of each member. `endpoint` gives the separating point and the common support restriction at lower costs. Converting the point statements to totals and deriving the premise for an actual order are separate steps.
* [Lists](Observables/Lists.lean) expands every word of prices with repeats, so two equal prices still have separate occurrences. [Bins](Observables/Bins.lean) proves the equality with the histogram recurrence. `last_bin` assumes a single free choice and gives the effect of adding full-price tickets. The proof does not analyze the fast coefficient algorithm.
* [Windows](Observables/Windows.lean) uses the disk, square and corner bounds as hypotheses. The strict deficit takes the strict trapezoid inequality as an input. [Scale](Observables/Scale.lean) derives the count comparison from inner and outer row bounds. Use `v = R/h`, `a = A/R` and `q = √k` for the growth test. In `worst_depth` the numerator is the squared radius.
* [Resolution](Observables/Resolution.lean) proves the conditional squeeze and the finite interval, divergence of the coarse comparison with `q = √k`, and a strict pointwise gap given a multiplier above one. The analytic construction of the multiplier, attainment of the minimum, product volumes, factorial estimate and necessity proof use the paper.
* [Turns](Observables/Turns.lean) checks integer identities, the two coefficient solutions and both directions of the depth criterion. The action restrictions are input congruences. Equality of the sets of separate replies is proved in the paper.
* [Names](Observables/Names.lean) uses ordered distinct indices for the children. Sorting them preserves the sum. It proves the exact reachability threshold, bounds by powers and convergence of the ratios. The inverse logarithmic inequalities follow in the text.

The index covers 32 core theorems and 12 definitions, then 11 further theorems and five definitions. It does not formalize the earlier sheets, the completion or the two appendix arguments. It also does not establish that the executable programs implement the definitions.

## Replay boundary

The [inspection list](../../tests/lean/Inspect.lean) and [additional list](../../tests/lean/InspectReader.lean) ask Lean for every type and its axioms. The [audit](../../tests/lean/Audit.lean) checks dependencies, including imported definitions. The permitted foundations are `propext`, `Quot.sound` and `Classical.choice`. The driver checks for every article object after a clean build, compares source and configuration digests, audits the locked dependency revisions and runs `leanchecker --fresh` on each closure. [Deliberate mistakes](../../tests/lean/negative_tests.py) test the safeguards in separate temporary modules. A type mismatch catches the particular attempted substitution. An independent reading is still needed to compare the statement with the text.
