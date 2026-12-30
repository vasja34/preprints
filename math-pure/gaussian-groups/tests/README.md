# Reproduce the edition

**Website** <https://vasja34.github.io/preprints/math-pure/gaussian-groups/>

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

Each run prints its own directory under `$XDG_CACHE_HOME/absolute-shtuka/gaussian-groups/runs/` or the same path below `~/.cache`. It prints the report and saves `formal-verification.txt`. Read `stages.tsv` for durations, exits and log digests. The `checks` directory records the individual formal checks, and `lean` holds proof-input hashes, statements, audits and kernel logs for formal runs. A PASS cites completed evidence. A FAIL identifies the failed check, reason and available evidence. A SKIP gives the mode or unmet prerequisite. A failed run exits nonzero. Preserve its folder with partial results. An interrupted driver may leave only the stage logs if the operating system prevents the final report.

[Python](../src/python/reference.py) and [Rust](../src/rust/README.md) use separate calculations. There are 606 exact records and 16 rational interval cases. The repeated-label enumeration covers the 494 nonzero multiplicity vectors of total at most eight on four lines and compares 508 distinct pairs of roots within these vectors. The maximum squared distance is 1/8. This is an independent finite check on general tree reasoning. [Arithmetic tests](test_calculations.py) cover interval rounding, the individual charges and both a refusal and an inconclusive estimate. The cube test enumerates the sixteen affine rules, the shuffle probabilities of all 256 configurations and all triple projections. The browser independently uses the sum of label digits. Endpoints, the parity event, infeasible probabilities and 61 evaluation points of the limiting curve are checked separately. The latter verify the display, not the asymptotic statement. The browser checks the 144 die outcomes, discrete control values and the full grid of 11,644 rank and probability comparisons. It compares each side to a rational enclosure using that F depends on h and w while P depends on the danger cutoff.

The [browser tests](test_dashboard.py) exercise the local file. [Reporter checks](test_formal_report.py) submit missing and contradictory evidence. [Formal scope](../src/lean/README.md) records which conclusions require further arguments in the paper.
