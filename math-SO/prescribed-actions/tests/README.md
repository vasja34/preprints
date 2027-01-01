# Reproduction and reports

**Website** <https://vasja34.github.io/preprints/math-SO/prescribed-actions/>

Run from the article root. The reference environment uses Linux, Bash, GNU coreutils, Python 3.12.3, Chromium 159 with Playwright 1.66.0, Rust and Cargo 1.96.1 with Clippy and rustfmt, and the [pinned Lean distribution](../src/lean/lean-toolchain) with Lake and leanchecker. Install the Python versions in [requirements.txt](requirements.txt) in a virtual environment. Use `SHTUKA_PYTHON` for its absolute interpreter path, `CHROMIUM` for the Chromium executable and `LEAN_BIN` for the matching Lean binary. Put the toolchain directory on PATH. With those tools in place no network access or extra Lean packages are needed.

```bash
bash src/verify_results.sh --quick --offline
bash src/verify_results.sh --lean --offline
bash src/verify_results.sh --offline
```

Choose one command for the desired scope. Quick runs include the proof-source audit, Rust, exact Python comparisons, controls for report failures and the [browser checks](test_dashboard.py). Proof execution is skipped. Lean alone runs the kernel checks without the finite and browser comparisons. The last command includes both. Inside the new run directory under `$XDG_CACHE_HOME/absolute-shtuka/prescribed-actions/runs` (default cache `$HOME/.cache`), inspect `stages.tsv`, the stage logs, `formal-verification.txt`, and when applicable `tests.xml` and `lean/`. A skipped stage supplies no proof. The total number of declarations includes definitions and structures.

For a focused check run `python3 -IB src/python/actions.py`. It uses only standard-library integers. It recovers both inclusions for cases 256 and 973 and both twelve-line examples. The specimen tables, their sizes and the distinct-child transport are described in the [paper](../prescribed-actions.pdf#page=12). Exact comparisons require no floating tolerance. Decimal growth prices in the Lab are displayed to two places.
