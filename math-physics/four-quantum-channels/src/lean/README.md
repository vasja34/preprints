# Formal statements for four quantum channels

**Website** <https://vasja34.github.io/preprints/math-physics/four-quantum-channels/>

The [index](results.csv) connects 48 numbered claims to 559 distinct declarations, including 368 theorem entries. Each line gives a label and page in the [paper](../../four-quantum-channels.pdf), a role, a fully qualified name, its kind, a source path relative to the article root, a one-based line and an audit target. A definition can carry essential data. In particular [Marked.actionIso](FourChannels/Marked.lean) constructs the supported action.

## Reading paths

- [Entries](FourChannels/Entries.lean), [Choi](FourChannels/Choi.lean), [Families](FourChannels/Families.lean) and [Classification](FourChannels/Classification.lean) connect complex-linear maps, positivity under every finite amplification, the product law on arbitrary factor matrices and the specified shift. The formal theorem `cyclic_iff_four` uses the zero-error case of the estimate.
- [Carry](FourChannels/Carry.lean), [Grid](FourChannels/Grid.lean) and [Bits](FourChannels/Bits.lean) separate two digits over an alphabet of size at least three from the three-bit case. [Thresholds](FourChannels/Thresholds.lean) treats the weaker hypotheses. [Continuous](FourChannels/Continuous.lean) states the connected-family result.
- [Transport](FourChannels/Transport.lean) uses the numerical realization on the ordered block of coordinates. [Joint](FourChannels/Joint.lean), [Cells](FourChannels/Cells.lean), [Features](FourChannels/Features.lean) and [RankTest](FourChannels/RankTest.lean) give the joint-question and factorization tests. The marked alphabet has size r + 2. A positive threshold and three or more words are needed to use the lower reading for equality. The applied test has at least eight words.
- [Readout](FourChannels/Readout.lean), [Decision](FourChannels/Decision.lean) and [Coverage](FourChannels/Coverage.lean) separate identification, verification on an exact entry oracle, and coverage for a finite list containing mixed. The fixed-list procedure assumes every candidate is a channel. [Scan](FourChannels/Scan.lean) treats the direct comparison.
- [FourChannels](FourChannels.lean) reaches 1,127 project modules. [FourChannels.All](FourChannels/All.lean) includes them and reaches 1,130. Index entries are allocated once, 536 under the former and 23 additional under the latter. The two closures overlap. The article-specific part consists of 45 modules plus two import roots.

## Dependencies and credits

Use [Lean 4.37.1](lean-toolchain). [Lake](lakefile.toml) and the [lockfile](lake-manifest.json) pin mathlib to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and record all nine package revisions. The external packages are separate downloads. Keep the lock unchanged.

The same [earlier construction](AbsoluteShtuka/Results/Construction.lean) used for [symplectic tomography](https://github.com/vasja34/preprints/tree/dd2d3d87cd04c056c924a025050191f1856f12f0/math-pure/symplectic-tomography/src/lean) supplies the numerical witness. Its project closure includes 13 `AbsoluteShtuka` modules and 1,070 foundation modules. These are earlier work. Credit for the original foundation development belongs to Alpöge–Anonymous–Claude and the [readable distribution](https://math.mit.edu/~drew/alpoge-anon-claude/) to Andrew V. Sutherland. Preserve the [upstream inventory](Foundations/upstream.tsv), [Apache licence](Foundations/LICENSE) and [notice](Foundations/NOTICE). The [local inventory](../../tests/lean/sources.tsv) records exact shipped bytes and the original hashes where applicable.

## Recheck

From the folder with the PDFs run

```bash
bash src/verify_results.sh --lean
```

The [guide](../../tests/README.md) covers offline use. [Inspect](../../tests/lean/Inspect.lean) and [InspectReader](../../tests/lean/InspectReader.lean) expose types and axiom dependencies. The [audit](../../tests/lean/Audit.lean) checks the declaration inventory and reachable constants. The driver requires a clean build and two successful `leanchecker --fresh` runs. Only `propext`, `Classical.choice` and `Quot.sound` are allowed as logical axioms. A source scan or a quick check cannot establish formal verification.

Compare the exact hypotheses in the logs to the printed claims, including the order of the marked coordinates, the simultaneous shift and the positivity assumptions. The formal development concerns mathematical functions. Browser behaviour, source attribution, computational timings, decimal rendering and physical feasibility lie outside its scope.
