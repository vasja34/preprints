# Reproducing the checks

**Website** <https://vasja34.github.io/preprints/math-pure/flag-resolution/>

Start in the unzipped **flag-resolution** directory. Use Bash and GNU tools on Linux with a writable cache outside the article. No server is required. Keep Python assertions enabled. Allow enough space for new build products. The programs create a distinct run directory and leave the reader files untouched.

| Goal | Command | Successful result |
|---|---|---|
| Recalculate the examples with Python | `python3 -IB src/python/reference.py` | `rows 42756 sha256` |
| Rebuild the page in memory and compare bytes | `python3 -IB visualizations/dashboard.py` | `Verified dashboard.html` with a digest |
| Check proof source hashes and both closures | `python3 -IB tests/lean/verify.py --sources` | All indexed files present, imports closed |
| Check the Python, Rust, browser and reporting controls | `bash src/verify_results.sh --quick` | Stages pass, formal verification explicitly skipped |
| Clean build and both fresh Lean replays | `bash src/verify_results.sh --lean` | `FORMAL VERIFICATION PASSED` for indexed statements |
| Run both groups | `bash src/verify_results.sh` | All stages pass, two replay logs and saved report |

Add `--offline` to a driver command to require local packages. A missing dependency is an error. The native comparison is exact. The lab also displays rounded decimals. See the finite targets below for precision and ranges.

## Tools

* Use Python 3.11 or later with `venv` and pip. The reference program uses the standard library. The browser checks use the exact versions in [requirements.txt](requirements.txt), including Playwright and pytest. A regular run creates its test environment if needed. For a reusable environment set `SHTUKA_PYTHON` to its absolute interpreter path. Install Chromium or set `CHROMIUM` to the executable. Without a system browser the regular driver can install Playwright Chromium. Browser tests run offline.
* Use a Rust toolchain supporting edition 2024 with Cargo, rustfmt and Clippy. [Native commands and limits](../src/rust/README.md) describe the calculations. The driver uses an isolated target directory. No third-party crates are required.
* For the full and Lean modes, install Lean 4.37.1 via Elan, including Lake and leanchecker. Use Git and the exact revisions in [the manifest](../src/lean/lake-manifest.json). The lock pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Allow network access on an initial setup or supply the dependency checkouts in advance. No previously compiled article objects are used.

To prepare an isolated reusable Python setup on a machine with Chromium, run the following once. Choose an unused environment path.

```bash
python3 -m venv "$HOME/.local/share/absolute-shtuka/flag-resolution-tests"
export SHTUKA_PYTHON="$HOME/.local/share/absolute-shtuka/flag-resolution-tests/bin/python"
"$SHTUKA_PYTHON" -m pip install -r tests/requirements.txt
bash src/verify_results.sh --quick --offline
```

For a fully offline proof run, `SHTUKA_PACKAGES` can name a directory containing one clean Git checkout per package, with its package name as subdirectory and HEAD equal to the locked revision. Also prepare dependency build objects in those checkouts for fast reuse. With no override the driver checks `src/lean/.lake/packages` and then `$XDG_CACHE_HOME/absolute-shtuka/lean-deps/<sha256 of lake-manifest.json>`. The cache base defaults to `$HOME/.cache`. The Lean toolchain must already be available.

## Reading one receipt

Open the **Run directory** printed on the first line. Its `stages.tsv` records the exit, elapsed time and log checksum of each executed stage. `formal-verification.txt` contains the terminal report. Each PASS relies on a completed, evidenced check. For a FAIL start with the named diagnostic and the matching stage log. The exit is nonzero and evidence up to the failure is retained. A SKIP gives the reason, including quick mode and incomplete prerequisites. Missing evidence never counts as a pass.

1. `sources.log` and `checks/` cover source hashes and prohibited constructs. This step cannot check proof terms.
2. In a full run inspect `proofs.log` and `lean/build.log`. `lean/controls.log` includes an accepted control and rejection of necessity in place of equivalence, a minimum cap of six in place of four on the unit three-cut window, an unclosed goal, missing declarations, hidden assumptions and untrusted evaluation. Intentionally invalid snippets are confined to temporary test modules.
3. In each of `lean/core` and `lean/reader`, compare `modules.txt`, `declarations.tsv`, `audit.log`, `statements.log`, `axioms.tsv` and `replay.log` with the [proof index](../src/lean/results.csv). The only allowed foundations are `propext`, `Classical.choice` and `Quot.sound`. Type and origin are checked. Each root is freshly replayed. The reader root imports the mathematical core and adds separate exercises.
4. For the remaining stages see `dashboard.log`, `rust.log`, `reference.log`, `tests.log` and `tests.xml`. [Reader Lab checks](../visualizations/README.md) and [formal scope](../src/lean/README.md) explain the distinction between examples, general results and the boundary of the replay.


## Finite targets

Run `python3 -IB src/python/reference.py` to obtain the following lines.

```text
m=3  triples=6545  positive=211  positive equalities=8
m=6  triples=32509  positive=904  positive equalities=17
rows 42756 sha256 d5de9e92e2dd83491aa34bd3c71d391f3f2956e4694411ba82af046984da5d64
```

The last line includes the 2,379 grid records and the 1,323 finite-field records in addition to the 39,054 phase records. The [native guide](../src/rust/README.md) explains the scales, order and independent algorithms. With `--compare` the reference requires byte equality of all records, including the zero cases.

* [Mathematical tests](test_resolution.py) check the directed Gaussian comparisons, binary plans through 1,024, complete short exercises, every entry of selected three-cut laws and the exceptional equation system by counting points. They also check shared phases, a one-cell failure, dimension budgets through 1,200, the record digest and rejection of broken native streams.
* [Browser tests](test_dashboard.py) check the static state, simulated history failure, back and forward, reloading, keyboard controls, the fixed index and missing or invalid data. All 343 ordered triples in the input range are checked at four ticket fractions. The grid tests check 60 combinations of spacing, tolerance and N. The tail intervals used for outward rounding are verified in integer billionths by rational Taylor bounds through x = 7 and monotonicity thereafter.
* The three-cut panel is checked at 22 points, the shared phase calculation at 40 inputs and the dimension comparison at 18 caps. A printed PDF from the browser must retain a changed set of quarter-cell inputs and a 37% transfer in a 13-cell design. For six-decimal displays in the window and cap tables, the allowed absolute error is 5.01 × 10⁻⁷. The finite choice between bounds uses integer comparisons.
* For nine placements the browser integrates after a square-root substitution. The test independently inverts the integrated power series, using the gamma function to normalize it and the complementary error function to evaluate the objective. Tolerances are 6 × 10⁻⁶ for the levels and scaled cost and 6 × 10⁻⁷ for cell costs and their sum. They describe these tests, without bounding every possible floating-point calculation.
* [Report tests](test_formal_report.py) exercise successful, incomplete and inconsistent evidence on fixtures. The driver checks the recorded package versions and the digest and contents of `tests.xml`. The executed cases must agree one for one with the [complete list](cases.tsv). The full driver rejects filtering, skips, failures and errors. Two failure controls substitute executables that exit successfully without running Python. Only the clean run builds and replays the actual imports.

For one exercise, run `"$SHTUKA_PYTHON" -IB -m pytest -p no:cacheprovider -q tests/test_resolution.py -k grid_exercise` in the prepared test environment. Five parameter choices should pass. This omits native, browser, reporting and proof checks.

The general results require the [proof statements](../src/lean/results.csv). In particular, finite sampling cannot establish a positive tail above every cap.
