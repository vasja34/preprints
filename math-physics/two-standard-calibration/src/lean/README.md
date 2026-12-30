# Proof guide

**Website** <https://vasja34.github.io/preprints/math-physics/two-standard-calibration/>

Start with [the observation model](Calibration/Core.lean). The optional next query, including stopping, is determined by the earlier endpoint replies. There is no free observation at zero. [The budget proof](Calibration/Gap.lean) forces the first sampled time zero to occur somewhere on the identity trace, then counts untouched open intervals. [The wave](Calibration/Ripple.lean) passes every permitted query without requiring identical replies.

[The schedule](Calibration/Schedule.lean), [bracketing lemma](Calibration/Mesh.lean) and [Pell cutoff](Calibration/Scale.lean) give a concrete witness for the upper bound. [The minimax theorem](Calibration/Rate.lean) uses an infimum of uniform certificates. [Infimum and order](Calibration/Infimum.lean) transfers the arithmetic criterion to that value. [The binary ray](Calibration/Binary.lean) begins at the entropy profile of a two-symbol mark. The identification of its integral with the distance in a numerical absolute shtuka is a [cited input](../../two-standard-calibration.pdf#page=3). [The return equations](Calibration/Returns.lean) use a prescribed motion and travel rule.

The [main root](Calibration.lean) has 63 indexed theorems and 27 definitions. [The reader root](Calibration/All.lean) includes it and adds 12 theorems. [The ten-query proof](Calibration/Worked.lean) has the refined bound at actual cost ten. The [index](results.csv) gives printed pages, source lines and audit targets. The [scope discussion](../../two-standard-calibration.pdf#page=10) distinguishes arithmetic inputs, algebraic checks and independently computed grid data.

## Reproduce the proof

From the extracted root run `bash src/verify_results.sh --lean`. The driver uses Elan, Lake and Lean 4.37.1, [Mathlib](lakefile.toml) at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and all [locked dependencies](lake-manifest.json). For offline replay set `SHTUKA_PACKAGES` to the clean package directory containing the exact checkouts with built libraries, or use the matching dependency cache as described in the [test guide](../../tests/README.md). The command `python3 -IB tests/lean/verify.py --sources` only verifies source inventory and imports.

The driver builds the 17 local modules in a temporary project. It enumerates the declarations in both import closures, compares the indexed types and axiom reports, audits transitive dependencies, and invokes `leanchecker --fresh` separately for each root. The permitted foundations are `propext`, `Classical.choice` and `Quot.sound`. Deliberately invalid controls are generated in temporary directories. A successful replay checks proof terms under these foundations. Evaluating whether a statement models the question requires a separate reading.
