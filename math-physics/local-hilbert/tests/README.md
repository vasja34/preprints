# Reproducing the results

**Website** <https://vasja34.github.io/preprints/math-physics/local-hilbert/>

Extract the complete article, including the two PDFs. Use a terminal in the article folder, one level above this guide. The [Reader Lab](../dashboard.html) works locally in a browser without software installation.

## Choose a run

| Command | Scope |
|---|---|
| `bash src/verify_results.sh --quick` | Source safeguards, Python environment, dashboard regeneration check, release Rust controls, six exact stream comparisons, mathematical and reader tests. Formal verification is skipped |
| `bash src/verify_results.sh --lean` | Source safeguards, clean article build, controls, independent audits of the two import roots and fresh kernel replay for each |
| `bash src/verify_results.sh` | Combined run |
| Append `--offline` | Require a prepared local environment. Missing dependencies cause a failure |

The [driver](../src/verify_results.sh) prints its run directory under `$XDG_CACHE_HOME/absolute-shtuka/local-hilbert/runs/`, using `$HOME/.cache` by default. Files stay outside the article. The final terminal receipt is saved as `formal-verification.txt` beside `stages.tsv`. Each operation has a reason, status and log. Inspect the first failure and any completed checks, including a parallel job that finished independently. SKIP gives no successful evidence for the omitted step. The full and formal-only modes require the final line `FORMAL VERIFICATION PASSED` for formal confirmation. The quick path must finish with `FORMAL VERIFICATION SKIPPED (--quick)` on success. Incomplete or inconsistent evidence fails.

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

- [Finite calculations](../src/python/README.md) compare all rows, in order. They include the exact sphere ruler, changed inputs, a deliberately invalid projection cap, weighted sign lists, and exact rational recordings. Negative inputs and inaccurate certificate orientations are tested separately.
- [Browser tests](test_dashboard.py) cover decisions, all 256 two-bit card and move combinations, individual bit toggles, history, reset, thresholds, failed data initialization, keyboard navigation, static and print views. A local file check has no remote publishing step.
- [Report tests](test_formal_report.py) include synthetic fixtures for success, interruption, malformed evidence and simultaneous failures. A test fixture cannot certify a proof. Real receipts refer only to actual stages in that run.
- [Proof checks](../src/lean/README.md) inspect project sources, imports, forbidden declarations, diagnostics and the [statement index](../src/lean/results.csv). Read `checks/`, `lean/proof-inputs.sha256`, `lean/controls.log`, and the `core` and `reader` subdirectories under `lean/`. Compare each `statements.log` with `axioms.tsv`. Inspect the replay logs and exits for both roots.

The mathematical scope is stated in the [formal guide in the article](../local-hilbert.pdf#page=17). The allowlist is `propext`, `Classical.choice` and `Quot.sound`. Replaying declarations checks their precise types and formal dependencies. Interpretation, numerical software, bibliographic priority and the relationship of the exercises to those types need their own review.
