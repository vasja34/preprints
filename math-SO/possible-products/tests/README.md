# Reproduce the comparisons

**Website** <https://vasja34.github.io/preprints/math-SO/possible-products/>

Start in the directory containing [the paper](../possible-products.pdf). Keep the folder name `possible-products`. The [Reader Lab](../dashboard.html) opens as a local file. The script creates a fresh run directory outside the tree and prints its path at startup.

## Environment

Use Bash, GNU coreutils, Git, Python 3.12 with venv, system Chromium, stable Rust with Cargo, Clippy and rustfmt, and Lean with Lake and leanchecker. The tested tools include Python 3.12.3, Chromium 159, rustc 1.96.1 and the exact [Lean 4.37.1 pin](../src/lean/lean-toolchain). The [Python lock](requirements.txt) pins all eight packages including pytest, Playwright and pypdf. The Cargo and Lake manifests require no external packages. The full run needs the pinned Lean distribution installed in advance for offline use.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
bash src/verify_results.sh --lean --offline
```

Run the first for calculations and browser tests, the second for all stages or the third for formal checks alone. For an offline full run, first provide an environment with the Python lock installed. Set `SHTUKA_PYTHON` to its absolute Python path and `CHROMIUM` to the system browser if it is not on PATH. Then run `bash src/verify_results.sh --offline`. A normal run without a selected Python creates an isolated test environment. The optional `SHTUKA_PARALLEL=1` runs the two independent audits concurrently. Use the default sequential setting to save memory.

## Check one example

```bash
python3 -IB src/python/reconstruct.py 6 '[ [0,1,2,1,3,2] ]' --coefficient -4
python3 -IB src/python/reference.py
```

The list gives tag indices in increasing order followed by radii in tag order. Every unlisted triple is asserted empty. The first command gives minimum 3 and settings 0, −8, −12, 1, −3, 2. A request for coefficient 2 exits nonzero. Changing the radii to 1, 1, 1 rejects the input even with unlimited length. The second command reads the eight CSV tables in `fixtures`. To regenerate and compare them see [the native instructions](../src/rust/README.md). These two focused calls skip the browser and Lean.

## What counts as evidence

Look under `$XDG_CACHE_HOME/absolute-shtuka/possible-products/runs`, normally below `~/.cache`. The terminal formal report is also in `formal-verification.txt` beside `stages.tsv`. Rows of the stage table carry the status, time, exit code and log digest. Follow the cited logs, `checks` and `lean`. Use `tests.xml` for individual assertions. PASS requires a completed check. FAIL gives the cause, evidence and a nonzero exit. SKIP identifies an omitted stage or a missing prerequisite. On failure keep the partial run directory.

Quick mode checks proof source integrity but saves FORMAL VERIFICATION SKIPPED. Only full and formal runs can certify the indexed [Lean scope](../src/lean/README.md). Check the pinned sources and inputs, negative controls, module inventory, elaborated statements, allowed axiom lists and both fresh replays. A general proof of a formula cannot be inferred from an agreement of finite tables.

The browser tests check all lamp settings, detector identity, new and invalid cases, state restoration, failure before initialization, print, and geometry at 25 sizes with scripts on and off. The reconstruction tests use fresh endpoint incidences, missing compulsory triples, invalid overlaps and signed placements. The formal report tests perturb evidence in disposable copies. All arithmetic comparisons are exact.
