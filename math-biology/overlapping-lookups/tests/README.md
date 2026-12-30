# Running and interpreting the checks

**Website** <https://vasja34.github.io/preprints/math-biology/overlapping-lookups/>

Run these commands from the directory containing [the paper](../overlapping-lookups.pdf). A full run uses Bash, GNU core utilities, Git, Python 3.11+ with venv and pip, Chromium, stable Rust with rustfmt and clippy for edition 2024, and elan with the [selected Lean toolchain](../src/lean/lean-toolchain). Allow space for the locked Mathlib dependencies. Installing missing packages or a browser and the initial dependency fetch require a connection. No external service is used to evaluate the mathematics.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
bash src/verify_results.sh --lean
```

Use any one command. Quick runs check proof sources, [Python dependencies](requirements.txt), the dashboard bundle, Rust, Python and tests including browser and reporter controls. They end in `FORMAL VERIFICATION SKIPPED (--quick)` on success. Full runs add the [two formal roots](../src/lean/README.md). The third command isolates the formal work. Specify `--offline` as an extra option for installed tools and previously prepared dependencies. Set `SHTUKA_PYTHON` to a Python executable with the exact packages in the requirements file, `CHROMIUM` to a local Chromium executable and `SHTUKA_PACKAGES` to a directory of clean Lake dependency checkouts at the pinned revisions when automatic discovery is unsuitable. Use an absolute external cache. No existing article build is needed.

Each run prints its new directory under `$XDG_CACHE_HOME/absolute-shtuka/overlapping-lookups/runs`, by default below `~/.cache`. The terminal report is also saved as `formal-verification.txt`. Read `stages.tsv` for the exit codes, run identifiers and digests of completed driver stages, the named logs for individual checks and `tests.xml` for test cases. A failure returns nonzero. Keep that run directory and partial report. Each PASS concerns only the completed check it names. FAIL points to a diagnostic. SKIP means a mode or failed prerequisite prevented the check. A successful formal run ends in `FORMAL VERIFICATION PASSED`. A successful quick run cannot establish that result. See [the proof index](../src/lean/results.csv) for which printed statements are covered.

For focused calculations use the following commands.

```bash
python3 -IB src/python/reference.py
python3 -IB src/python/reference.py --csv
python3 -IB visualizations/dashboard.py
```

The reference calculation uses the [pinned 27 AAs rows](../src/python/tables.tsv) in TCAG order with the third base varying fastest. It checks every width from two to seven for the standard boundary distribution, all four optimal standard groupings, the short witnesses, periodic controls and the full comparison. Use `--record SA` to reconstruct four spellings, `--csv` for the catalogue and `--certificates` for the period-three and period-four survivors. The final two columns give the first successful width and position, counted from one. Dashes indicate failure at every finite width. The [Rust control](../src/rust/README.md) computes successful counts separately. A dashboard bundle check alone compares bytes. These focused commands omit the formal checks.

[Scientific tests](test_science.py) compare the packed row with letters, verify the missing corner, check the endpoints with a biased transition law and forbidden transitions, and compare the decoder with direct codon matching. [Browser tests](test_dashboard.py) exercise free inputs, changes of table, the erased reply, controls for the source and groups, history, reset, printing and narrow layouts with scripting on and off. [Reporter tests](test_formal_report.py) use artificial evidence to distinguish skipped, incomplete and inconsistent checks. None of these tests evaluates cellular translation.
