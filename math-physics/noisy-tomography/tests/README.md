# Reproducing the results

**Website** <https://vasja34.github.io/preprints/math-physics/noisy-tomography/>

Extract the complete article, including the two PDFs. Use a terminal in the article folder, one level above this guide. The [Reader Lab](../dashboard.html) works locally in a browser without software installation.

## Choose a run

| Command | Scope |
|---|---|
| `bash src/verify_results.sh --quick` | Source safeguards, Python environment, dashboard regeneration check, release Rust controls, exact midpoint grid and numerical comparisons, mathematical and reader tests. Formal verification is skipped |
| `bash src/verify_results.sh --lean` | Source safeguards, clean article build, controls, independent audits of the two import roots and fresh kernel replay for each |
| `bash src/verify_results.sh` | Combined run |
| Append `--offline` | Require a prepared local environment. Missing dependencies cause a failure |

The [driver](../src/verify_results.sh) prints its run directory under `$XDG_CACHE_HOME/absolute-shtuka/noisy-tomography/runs/`, using `$HOME/.cache` by default. Files stay outside the article. The final terminal receipt is saved as `formal-verification.txt` beside `stages.tsv`. Each operation has a reason, status and log. Inspect the first failure and any completed checks, including a parallel job that finished independently. SKIP gives no successful evidence for the omitted step. The full and formal-only modes require the final line `FORMAL VERIFICATION PASSED` for formal confirmation. The quick path must finish with `FORMAL VERIFICATION SKIPPED (--quick)` on success. Incomplete or inconsistent evidence fails.

## Environment

Use GNU/Linux with Bash, GNU core utilities, Git and Python 3.12. Quick and full runs need Cargo, rustfmt and Clippy, tested with Rust 1.96.1, plus a Chromium browser. Without a prepared Python environment the online path uses a new virtual environment and the exact versions in [requirements.txt](requirements.txt). The driver can install Playwright Chromium for that run if no system Chromium is found. The [Rust crate](../src/rust/README.md) has no external dependencies.

For a prepared workstation set `SHTUKA_PYTHON` to the absolute path of a Python executable with the pinned packages. Use `CHROMIUM` for a specific executable, otherwise the system Chromium or a prepared Playwright installation. The following example prepares the Python side before an offline check. The first two setup commands need a working pip installation with package access or local wheels.

```bash
envdir=$(mktemp -d)
python3 -m venv "$envdir"
"$envdir/bin/python" -m pip install -r tests/requirements.txt
export SHTUKA_PYTHON="$envdir/bin/python"
bash src/verify_results.sh --quick --offline
```

The proof path additionally requires elan, the pinned [Lean toolchain](../src/lean/lean-toolchain), Lake and the package revisions of [lake-manifest.json](../src/lean/lake-manifest.json). An online build can fetch the locked dependencies. For offline work set `SHTUKA_PACKAGES` to the directory containing all locked package checkouts, including `mathlib`, at the specified commits with clean Git status. The driver also recognizes the local Lake packages directory or a cache keyed by the SHA-256 of the manifest under `absolute-shtuka/lean-deps/`. It builds the article in a fresh copy with no project build directory. The default is five Lean threads and serial root inspections. Set `SHTUKA_PARALLEL=1` to allow simultaneous inspections if memory permits.

## What the checks compare

- [Finite calculations](../src/python/README.md) reproduce the reciprocal test, eight threshold intervals, nonmonotone ranks, the 13-report example, the solver and six 80-step rational checks. The independent [Rust controls](../src/rust/README.md) validate the ordered 729-row grid byte for byte, then compare threshold, fit and rank values by separate algorithms. Inspect `rust.log` and `reference.log`.
- [Mathematical tests](test_science.py) include invalid trials, failure to certify within a budget, a closed upper endpoint at equality, a nonzero off-diagonal fit, a changed report and bounded and unbounded scale searches. [Browser tests](test_dashboard.py) cover the hand examples, history, reset, wrong inputs, the interval table, failed initialization, keyboard use, static and print views and 22 display sizes with and without scripts. Inspect `tests.log` and `tests.xml`.
- [Report tests](test_formal_report.py) use isolated fixtures including interruption, malformed evidence and simultaneous failures. A fixture does not certify a proof. The saved receipt applies only to the actual stages in its own run.
- [Proof checks](../src/lean/README.md) inspect source attribution, imported modules, forbidden declarations, build diagnostics and the [statement index](../src/lean/results.csv). Read `checks/`, `lean/proof-inputs.sha256`, `lean/controls.log` and the `core` and `reader` subdirectories of `lean/`. Compare statements, axiom tables, audit logs and the two replay exits. The [negative controls](lean/negative_tests.py) change six statements and require Lean to reject the mismatched proofs. They test direct and hidden dependencies by temporarily excluding even the standard principle of propositional extensionality. The checker also inspects prohibited names in the existing Init environment. In that script, the source patterns and simulated axiom reports stay in memory. No control writes or compiles a proof with an admission, an extra postulate or a native shortcut.

The allowed logical dependencies are `propext`, `Classical.choice` and `Quot.sound`. The [formal scope](../noisy-tomography.pdf#page=15) records what these checks establish. In a failed run the driver returns nonzero and saves the partial report. Each completed check retains its own log and exit. Follow the first failed condition, then inspect any dependent steps marked SKIP.

For focused tests of the reader after preparing the environment, run

```bash
"$SHTUKA_PYTHON" -IBm pytest -c tests/pytest.ini -p no:cacheprovider -q tests/test_science.py tests/test_dashboard.py
```

These focused checks omit the full independent native comparison, report fixtures and formal verification.
