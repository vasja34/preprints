# Running and interpreting the checks

**Website** <https://vasja34.github.io/preprints/math-biology/observed-together/>

Run these commands from the directory containing [the paper](../observed-together.pdf). A full run uses Bash, GNU core utilities, Git, Python 3.11+ with venv and pip, Chromium, stable Rust with rustfmt and clippy for edition 2024, and elan with the [selected Lean toolchain](../src/lean/lean-toolchain). Allow space for the locked Mathlib dependencies. Installing missing packages or a browser and the initial dependency fetch require a connection. No external service is used to evaluate the mathematics.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
bash src/verify_results.sh --lean
```

Use any one command. Quick runs check proof sources, [Python dependencies](requirements.txt), the dashboard bundle, Rust, Python and tests including browser and reporter controls. They end in `FORMAL VERIFICATION SKIPPED (--quick)` on success. Full runs add the [two formal roots](../src/lean/README.md). The third command isolates the formal work. Specify `--offline` as an extra option for installed tools and previously prepared dependencies. Set `SHTUKA_PYTHON` to a Python executable with the exact packages in the requirements file, `CHROMIUM` to a local Chromium executable and `SHTUKA_PACKAGES` to a directory of clean Lake dependency checkouts at the pinned revisions when automatic discovery is unsuitable. Use an absolute external cache. No existing article build is needed.

Each run prints its new directory under `$XDG_CACHE_HOME/absolute-shtuka/observed-together/runs`, by default below `~/.cache`. The terminal report is also saved as `formal-verification.txt`. Read `stages.tsv` for the exit codes, run identifiers and digests of completed driver stages, the named logs for individual checks and `tests.xml` for test cases. A failure returns nonzero. Keep that run directory and partial report. Each PASS concerns only the completed check it names. FAIL points to a diagnostic. SKIP means a mode or failed prerequisite prevented the check. A successful formal run ends in `FORMAL VERIFICATION PASSED`. A successful quick run cannot establish that result. See [the proof index](../src/lean/results.csv) for which printed statements are covered.

For focused calculations use the following commands.

```bash
python3 -IB src/python/reference.py
python3 -IB src/python/reference.py --csv
python3 -IB visualizations/dashboard.py
```

The reference calculation reads the [pinned 27 AAs rows](../src/python/tables.tsv) in TCAG order, last letter varying fastest. It checks ranks for all eight panel subsets, explicit obstructions, the three-copy count and recovery of eight copies. The CSV mode prints the comparison table. A bundle check alone compares bytes. None of these three commands checks proofs. [Rust](../src/rust/README.md) supplies a second calculation.

[Scientific tests](test_science.py) include a direct comparison of the packed rows, all paired designs, changed and inadmissible reports and an independent fresh input. [Browser tests](test_dashboard.py) exercise every table and purchase, steps and failure branches, history, resets, printed and static alternatives and narrow windows. [Reporting tests](test_formal_report.py) distinguish skipped, incomplete and inconsistent evidence. No test evaluates the behavior of a cell or ribosome.
