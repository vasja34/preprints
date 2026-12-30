# Replaying the paper

**Website** <https://vasja34.github.io/preprints/math-SO/growth-and-matching/>

From the extracted article root use a Linux shell with Bash, Git, coreutils, Python 3.11 or later with venv, Chromium, Rust with the 2024 edition, rustfmt and Clippy, and Lean through elan. The Python versions are in [requirements.txt](requirements.txt). The [Lean toolchain](../src/lean/lean-toolchain) pins 4.37.1 and the [lockfile](../src/lean/lake-manifest.json) pins nine Git revisions. The large dependency is mathlib. Keep the two PDFs beside one another.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh --lean
bash src/verify_results.sh
```

The default run includes both parts. Add `--offline` to require installed tools, the exact Python environment, a local browser and cached dependencies. Set `SHTUKA_PYTHON` to an absolute interpreter path and `CHROMIUM` to a browser executable if needed. Point `SHTUKA_PACKAGES` at a directory containing the nine clean, locked package checkouts with dependency objects. Otherwise the driver looks under `src/lean/.lake/packages` and the dependency cache keyed by the lockfile digest. Without offline mode it can install missing tools for the test environment and fetch locked dependencies. Use `SHTUKA_PARALLEL=1` for concurrent replay when memory permits.

## What to look for

Start with the [three-row example](../growth-and-matching-companion.pdf#page=2) and compare [the six marked rows](fixtures/triple_toy.csv). Find one agreement in the first group and three in the second. The [Rust instructions](../src/rust/README.md) reproduce the four retained tables. An independent Python grouping checks 4,356 two-row pairs, 726,000 three-row pairs, 280 collisions and 11,880 multiplier records. A separate comparison uses an exact binomial formula for the 1,885 ordered purchase counts.

The browser tests exercise reconstruction, a fresh input, impossible data, history, reset, responsive layout, print and the static page. Run `python -IBm pytest -q -p no:cacheprovider tests/test_dashboard.py tests/test_matching.py` with the installed environment for these targeted tests. This skips the native comparison, formal build and replay.

## How to read a result

Each command through the driver prints a fresh run directory. Read `formal-verification.txt` beside `stages.tsv`. Each PASS links to evidence of that operation. A FAIL records a cause and a log, with a nonzero exit and a partial report. A SKIP identifies the mode or an unmet prerequisite. A successful quick run explicitly skips formal verification. Only a successful full or Lean-only run with validated evidence confirms the indexed declarations.

Use [the index](../src/lean/results.csv) and [scope notes](../src/lean/README.md) to compare a type with its printed statement. Review the saved formal diagnostics and source hashes, then the module, declaration, type and axiom records under both `lean/core` and `lean/reader`. Both import closures must be freshly kernel-checked. The accompanying negative controls reject the wrong product order, a sign error and disallowed proof mechanisms. Neither the counts nor the formal checks assert a complete mechanization of the infinite construction.

