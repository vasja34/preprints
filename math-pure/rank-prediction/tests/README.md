# Reproduce the edition

**Website** <https://vasja34.github.io/preprints/math-pure/rank-prediction/>

Use Linux, Bash, Python 3.12 with venv, Chromium, Rust with Cargo, rustfmt and Clippy supporting edition 2024, and elan with [Lean 4.37.1](../src/lean/lean-toolchain). The [test dependencies](requirements.txt) and [Lake inputs](../src/lean/lake-manifest.json) are pinned. Run from the unzipped article root. Keep caches outside it.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh --lean
bash src/verify_results.sh
```

Choose the last command for all checks. Quick runs verify the inventory, Python environment, dashboard bytes, Rust tests, Python comparison and browser and reporter tests. They deliberately end with FORMAL VERIFICATION SKIPPED (--quick). Lean-only runs skip the calculation stages. A full run creates a clean Lean project, checks dependencies and sources, compiles, audits the indexed declarations and all required proofs, runs negative controls and replays both import closures with a fresh kernel. Expect FORMAL VERIFICATION PASSED only when all requested checks and evidence reconciliation succeed.

## Installed resources

By default the driver can install a private Python environment and Chromium and obtain the locked Lake packages. For an offline run install the exact Python requirements and Chromium first. Set SHTUKA_PYTHON to the absolute interpreter, CHROMIUM to the browser and SHTUKA_PACKAGES to the already built locked Lake packages directory containing mathlib and its dependencies. Append `--offline` to the command. Use the installed Lean version. SHTUKA_PARALLEL=1 runs the two replays concurrently if memory permits. The default is sequential. LEAN_NUM_THREADS controls Lean jobs.

## Evidence and limits

Each run prints its own directory under `$XDG_CACHE_HOME/absolute-shtuka/rank-prediction/runs/` or the same path below `~/.cache`. It prints the report and saves `formal-verification.txt`. Read `stages.tsv` for durations, exits and log digests. The `checks` directory records the individual formal checks, and `lean` holds proof-input hashes, statements, audits and kernel logs for formal runs. A PASS cites completed evidence. A FAIL identifies the failed check, reason and available evidence. A SKIP gives the mode or unmet prerequisite. A failed run exits nonzero. Preserve its folder with partial results. An interrupted driver may leave only the stage logs if the operating system prevents the final report.

[Python](../src/python/reference.py) and [Rust](../src/rust/README.md) use separate calculations. There are 255 deterministic scales from 2 to 256, 288 sparse scans, 1,771 three-atom mixtures with repetition and 729 graphs. The mixture support is of degrees 1, 1, 3, 16, 16, 16 and 32 plus unused mass. Labelled factors of equal degree are distinct. Failure controls cover illegal budgets, an inadmissible jump, three unsatisfied competitors, the exact edge of the tolerance and six changed proof assertions. The graph comparison specializes to positive scalar weight two. The browser checks fractional allocations, bad denominators, both query outcomes, spending, navigation, changes of model, printing and the static article links.

The [browser tests](test_dashboard.py) exercise the local file. [Reporter checks](test_formal_report.py) submit missing and contradictory evidence. [Formal scope](../src/lean/README.md) records which conclusions require further arguments in the paper.
