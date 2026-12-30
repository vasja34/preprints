# Reproduce the edition

**Website** <https://vasja34.github.io/preprints/math-pure/finite-marks/>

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

Each run prints its own directory under `$XDG_CACHE_HOME/absolute-shtuka/finite-marks/runs/` or the same path below `~/.cache`. It prints the report and saves `formal-verification.txt`. Read `stages.tsv` for durations, exits and log digests. The `checks` directory records the individual formal checks, and `lean` holds proof-input hashes, statements, audits and kernel logs for formal runs. A PASS cites completed evidence. A FAIL identifies the failed check, reason and available evidence. A SKIP gives the mode or unmet prerequisite. A failed run exits nonzero. Preserve its folder with partial results. An interrupted driver may leave only the stage logs if the operating system prevents the final report.

[Python](../src/python/reference.py) and [Rust](../src/rust/README.md) use separate calculations. There are 121 words, 392 hat positions, 2,401 vectors of stop levels, 1,316 atomic weight lists, 145 positions for the bands, 104 trial settings and 288 tail tests. The prime example counts levels with one active hat. The hat rows test the conditional arithmetic product when a collision exists. They do not claim a collision at prime two in stage one. Tests cover excess mass, missed divisibility, a bad seed, a zero success probability, bounds for both tail sums and six rejected proof mutations. The offline browser exercises the controls, saved history, print view and script-free fallback.

The [browser tests](test_dashboard.py) exercise the local file. [Reporter checks](test_formal_report.py) submit missing and contradictory evidence. [Formal scope](../src/lean/README.md) records which conclusions require further arguments in the paper.
