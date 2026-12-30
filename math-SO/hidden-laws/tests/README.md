# Replaying the paper

**Website** <https://vasja34.github.io/preprints/math-SO/hidden-laws/>

From the extracted article root use a Linux shell with Bash, Git, coreutils, Python 3.11 or later with venv, Chromium, Rust with the 2024 edition, rustfmt and Clippy, and Lean through elan. The Python versions are in [requirements.txt](requirements.txt). The [Lean toolchain](../src/lean/lean-toolchain) pins 4.37.1 and the [lockfile](../src/lean/lake-manifest.json) pins nine Git revisions. The large dependency is mathlib. Keep the two PDFs beside one another.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh --lean
bash src/verify_results.sh
```

The default run includes both parts. Add `--offline` to require installed tools, the exact Python environment, a local browser and cached dependencies. Set `SHTUKA_PYTHON` to an absolute interpreter path and `CHROMIUM` to a browser executable if needed. Point `SHTUKA_PACKAGES` at a directory containing the nine clean, locked package checkouts with dependency objects. Otherwise the driver looks under `src/lean/.lake/packages` and the dependency cache keyed by the lockfile digest. Without offline mode it can install missing tools for the test environment and fetch locked dependencies. Use `SHTUKA_PARALLEL=1` for concurrent replay when memory permits.

## Inputs and outputs

Use [the hand exercise](../hidden-laws-companion.pdf#page=1) before opening the [Lab](../dashboard.html). The controls accept free integer arrows within the displayed bounds. All modular calculations are exact. Browser checks exercise all sixteen card pairs, extra inputs, negative values, both boundary cases at zero, all eight line counts and verdicts, static access, failed initialization, history, keyboard navigation, screen widths and print.

From the root, `python3 -IB src/python/reference.py` needs only the standard library and the three small CSV fixtures. The [orbit list](fixtures/orbits.csv) records an independent labelled scan. The [marker list](fixtures/markers.csv) includes elementary divisors for all 34 orbits. The [local grid](fixtures/spectrum.csv) records 3,243 ring instances, including 1,815 positive ones. The local grid is a regression fixture for the Rust calculation. Within that calculation the direct residue test is independent of the decision by line counts. The Python script also checks graph identities and sign ranks 1, 8, 45 and 214. The driver supplies the path to the freshly built Rust executables via `--native` and compares both outputs in a temporary directory.

## Build a splitting table

Use [the constructor](../src/python/trees.py) from the article root. It takes the two Smith periods in divisibility order. Supply one option per weighted direction in Section 7.3. The entries are the prime, the positive length and the three coordinates of the direction in the paper's fixed basis. The directions for each prime must be independent modulo that prime. The sum of their lengths cannot exceed the exponent of that prime in the smaller period. With no directions the target is the whole preserving ring.

    python3 -IB src/python/trees.py 5 25 --axis 5 1 0 1 1 --emit > table.csv
    python3 -IB src/python/trees.py 4 4 --axis 2 1 1 0 0 --axis 2 1 0 1 0
    python3 -IB src/python/trees.py 6 6 --axis 2 1 -3 -1 1 --axis 3 1 -3 -1 1
    python3 -IB src/python/trees.py 1 7

The counts are 2,082, 466, 1,010 and 13. The first example writes a CSV row for each parent with both child labels. Parents 0 through 3 are the two returning pairs. The summary and the switch counts go to standard error. The cap of 250,000 types applies to this implementation. It gives no lower bound on a realization. Invalid directions are rejected before construction.

The [independent check](test_trees.py) reconstructs both packet polynomials from the output children, checks graph connectivity and leaf counts, recovers the primed multiplicities, divides by the common polynomial by long division and checks the coefficients against the input directions. It includes both arms of the construction, twelve specifications, a damaged table and invalid prescriptions. This finite check does not prove the lifting argument for arbitrary rings.

## Audit trail

Read `formal-verification.txt` beside `stages.tsv` in the printed run directory. PASS requires the command or check and its evidence. A FAIL identifies the reason and log. A SKIP records an omitted operation and its reason. The default and formal-only runs require a clean build, negative controls, inspections, dependency audits and fresh kernel replays under lean/core and lean/reader. Check [each indexed type](../src/lean/results.csv) against its [scope](../src/lean/README.md). Browser, Rust and Python successes cannot certify a Lean statement or its meaning.
