# Test the witness bounds

**Website** <https://vasja34.github.io/preprints/math-SO/two-witnesses/>

Start in the directory containing [the paper](../two-witnesses.pdf). Keep the folder name `two-witnesses`. The [Reader Lab](../dashboard.html) opens as a local file. The script creates a fresh run directory outside the tree and prints its path at startup.

## Environment

Use Bash, GNU coreutils, Git, Python 3.12 with venv, system Chromium, stable Rust with Cargo, Clippy and rustfmt, and Lean with Lake and leanchecker. The tested tools include Python 3.12.3, Chromium 159, rustc 1.96.1 and the exact [Lean 4.37.1 pin](../src/lean/lean-toolchain). The [Python lock](requirements.txt) pins all eight packages including pytest, Playwright and pypdf. The Cargo and Lake manifests require no external packages. The full run needs the pinned Lean distribution installed in advance for offline use.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
bash src/verify_results.sh --lean --offline
```

Run the first for calculations and browser tests, the second for all stages or the third for formal checks alone. For an offline full run, first provide an environment with the Python lock installed. Set `SHTUKA_PYTHON` to its absolute Python path and `CHROMIUM` to the system browser if it is not on PATH. Then run `bash src/verify_results.sh --offline`. A normal run without a selected Python creates an isolated test environment. The optional `SHTUKA_PARALLEL=1` runs the two independent audits concurrently. Use the default sequential setting to save memory.
 
## What counts as evidence

Look under `$XDG_CACHE_HOME/absolute-shtuka/two-witnesses/runs`, normally below `~/.cache`. The terminal formal report is also in `formal-verification.txt` beside `stages.tsv`. Rows of the stage table carry the status, time, exit code and log digest. Follow the cited logs, `checks` and `lean`. Use `tests.xml` for individual assertions. PASS requires a completed check. FAIL gives the cause, evidence and a nonzero exit. SKIP identifies an omitted stage or a missing prerequisite. On failure keep the partial run directory.

Quick mode checks proof source integrity but saves FORMAL VERIFICATION SKIPPED. Only full and formal runs can certify the indexed [Lean scope](../src/lean/README.md). Check the pinned sources and inputs, negative controls, module inventory, elaborated statements, allowed axiom lists and both fresh replays. A general proof of a formula cannot be inferred from an agreement of finite tables.

## Focused controls

Run `python3 -IB src/python/transfer.py` for the mark 27 calculation and comparisons. The expected coverage is 2,187 direct plus 4,374 transported. Run [both implementations](../src/rust/README.md) to regenerate all tables or check every lift column. The [arithmetic tests](test_arithmetic.py) multiply the relabelling matrices, exhaust two negative congruences and count intersections through height 15. [Browser tests](test_dashboard.py) exercise the 385 entry triples in the stamp menu, 961 comparison pairs, changed heights and primes, script failure, navigation, history, resets and print. The layout check uses 25 viewport sizes with scripts on and off. [Report tests](test_formal_report.py) simulate failure modes in temporary directories. Only the actual proof run supplies kernel evidence.
