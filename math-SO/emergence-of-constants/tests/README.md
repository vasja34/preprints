# Replaying the paper

**Website** <https://vasja34.github.io/preprints/math-SO/emergence-of-constants/>

From the extracted article root use a Linux shell with Bash, Git, coreutils, Python 3.11 or later with venv, Chromium, Rust with the 2024 edition, rustfmt and Clippy, and Lean through elan. The Python versions are in [requirements.txt](requirements.txt). The [Lean toolchain](../src/lean/lean-toolchain) pins 4.37.1 and the [lockfile](../src/lean/lake-manifest.json) pins nine Git revisions. The large dependency is mathlib. Keep the two PDFs beside one another.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh --lean
bash src/verify_results.sh
```

The default run includes both parts. Add `--offline` to require installed tools, the exact Python environment, a local browser and cached dependencies. Set `SHTUKA_PYTHON` to an absolute interpreter path and `CHROMIUM` to a browser executable if needed. Point `SHTUKA_PACKAGES` at a directory containing the nine clean, locked package checkouts with dependency objects. Otherwise the driver looks under `src/lean/.lake/packages` and the dependency cache keyed by the lockfile digest. Without offline mode it can install missing tools for the test environment and fetch locked dependencies. Use `SHTUKA_PARALLEL=1` for concurrent replay when memory permits.

## Read one result before running everything

```bash
python3 -IB src/python/reference.py 2 2 1,2,0,2,6
python3 -IB src/python/reference.py --opening
python3 -IB visualizations/dashboard.py
```

The first answer has 11 choices, 15 square positions, diagonal 2 and 33 pairs. The second command brackets the two 512-place readings by consecutive multiples of ten to the power minus ten. Its lower numerators are 27066305293 and 26981760854. The third compares the generated offline page with its inputs. These commands omit kernel replay. Open [the Lab](../dashboard.html) to change an input, or see the [native controls](../src/rust/README.md) for the compiled experiment.

## Check the two shops

Run `python3 -IB src/python/birth.py` to compare the stored [shop counts](../visualizations/counts.js) with regenerated values. Group sizes are 1 through 10, then 12, 16, 24, 32, 48, 64, 96 and 128. At size $k$ the shared purse holds $k^2$ credits. For the absolute difference of squares, count the origin once and use positive factors of like parity with four sign choices for each nonzero product.

The [chapter tests](test_birth.py) enumerate both price histograms in the original coordinates. They compare exact counts by remaining allowance through size 12 and check each six-place interval by integer powers. They also keep the purse at four credits while increasing the group from two to three. The first shop then wins by 485 lists to 353. The browser tests visit every stop and check the illustrated fallback.

## Data and independent comparisons

* [Windows](fixtures/windows.csv) contains 518 rows covering 418 distinct inputs with an optional maximum price. Each gives two radii for comparison. The [list data](fixtures/lists.csv) contains 110 rows covering 80 distinct inputs with exact counts and scaled lower endpoints. These author calculations use normalized coordinates. The final column is the floor of the finite reading times ten billion.
* The [Python reference](../src/python/reference.py) compares every stored window and list. A second method uses a logarithmic derivative to generate coefficients by total degree. For the two opening cases a second expansion uses the one-dimensional square polynomial with twice the exponent. The resulting full count, one-place total and scaled endpoint must match the stored record. A test changes a single count to check rejection. Rational endpoints are checked by integer powers. Integer tolerances are zero.
* [Independent tests](test_readings.py) include 1,036 native window comparisons plus 700 cases on both traces, coefficients 1 through 10, radii 1 through 7 and lengths 1 through 5. Smaller tests enumerate 120 literal products. The [image masks](fixtures/images.csv) give all 729 inputs modulo 27. Five matrix worlds give 3,645 comparisons. Residue exclusions and explicit witnesses test the scalar square rule. These are finite checks.
* [Browser controls](test_dashboard.py) include fresh boards, erroneous data, history, print, keyboard and narrow layouts. [Report controls](test_formal_report.py) simulate damaged and missing evidence. The [formal guide](../src/lean/README.md) explains the actual theorem boundary.

## Follow the evidence

Look in the printed run directory under `$XDG_CACHE_HOME/absolute-shtuka/emergence-of-constants/runs`, defaulting to `~/.cache` for its base. In the standard report, “Final object and dependency integrity” covers the presence of all article objects, source and configuration digests and clean locked dependency revisions. It does not attest binary digests of compiled objects. Each command records its exit and log digest in `stages.tsv`. The matching `formal-verification.txt` prints every PASS, FAIL and SKIP. Inspect the corresponding stage log and named operation in `checks`. A failed run exits nonzero and retains partial evidence. Quick mode always skips the clean build and both replays. A full or formal-only success requires build reports, rejection controls, a dependency audit, individual axiom records and fresh kernel replays. The allowed foundations are propext, Classical.choice and Quot.sound. Check the actual hypotheses in both statement logs before attributing a result to Lean.
