# Running and interpreting the checks

**Website** <https://vasja34.github.io/preprints/math-biology/codon-comparisons/>

Run these commands from the directory containing [the paper](../codon-comparisons.pdf). A full run uses Bash, GNU core utilities, Git, Python 3.11+ with venv and pip, Chromium, stable Rust with rustfmt and clippy for edition 2024, and elan with the [selected Lean toolchain](../src/lean/lean-toolchain). Allow space for the locked Mathlib dependencies. Installing missing packages or a browser and the initial dependency fetch require a connection. No external service is used to evaluate the mathematics.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
bash src/verify_results.sh --lean
```

Use any one command. Quick runs check proof sources, [Python dependencies](requirements.txt), the dashboard bundle, Rust, Python and tests including browser and reporter controls. They end in `FORMAL VERIFICATION SKIPPED (--quick)` on success. Full runs add the [two formal roots](../src/lean/README.md). The third command isolates the formal work. Specify `--offline` as an extra option for installed tools and previously prepared dependencies. Set `SHTUKA_PYTHON` to a Python executable with the exact packages in the requirements file, `CHROMIUM` to a local Chromium executable and `SHTUKA_PACKAGES` to a directory of clean Lake dependency checkouts at the pinned revisions when automatic discovery is unsuitable. Use an absolute external cache. No existing article build is needed.

Each run prints its new directory under `$XDG_CACHE_HOME/absolute-shtuka/codon-comparisons/runs`, by default below `~/.cache`. The terminal report is also saved as `formal-verification.txt`. Read `stages.tsv` for the exit codes, run identifiers and digests of completed driver stages, the named logs for individual checks and `tests.xml` for test cases. A failure returns nonzero. Keep that run directory and partial report. Each PASS concerns only the completed check it names. FAIL points to a diagnostic. SKIP means a mode or failed prerequisite prevented the check. A successful formal run ends in `FORMAL VERIFICATION PASSED`. A successful quick run cannot establish that result. See [the proof index](../src/lean/results.csv) for which printed statements are covered.

For focused calculations use the following commands.

```bash
python3 -IB src/python/reference.py
python3 -IB src/python/reference.py --demo 1
python3 -IB visualizations/dashboard.py
```

The first command recalculates nine CSV files from the [27 frozen rows](../src/python/tables.tsv) and compares bytes. The second follows masks 1, 2, 48, 4 to representative 1. The third checks the offline page. These commands omit formal replay. The [Rust control](../src/rust/README.md) solves the finite problems by separate algorithms.

[Scientific tests](test_science.py) compare packed digits, indexed rows, designs, changed controls and all 27 routes. [Browser tests](test_dashboard.py) cover history, reset, printing, blocked data, scripting off, narrow screens, every reply source, alternative masks and free inputs. [Reporter tests](test_formal_report.py) use artificial evidence to distinguish skipped, incomplete and inconsistent checks. No test evaluates cellular translation.
