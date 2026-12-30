# Reproduce the results

**Website** <https://vasja34.github.io/preprints/math-pure/unary-height-tests/>

Work from the root of the unpacked `unary-height-tests` folder. Preserve the folder name and the tree. Each verification run writes a fresh directory outside the article. The driver does not rebuild the papers or distribute anything.

## Choose the check

| Command | Work performed | Successful formal verdict |
|---|---|---|
| `bash src/verify_results.sh` | Calculations, source inventory, offline page, tests, clean Lean build, rejection controls, dependency audits, individual axiom checks and two fresh replays | `FORMAL VERIFICATION PASSED` |
| `bash src/verify_results.sh --quick` | All ordinary article checks including the proof source scan, Rust, Python, browser and report controls. No Lean compilation or kernel replay | `FORMAL VERIFICATION SKIPPED (--quick)` |
| `bash src/verify_results.sh --lean` | Proof checks with the source inventory and the full formal verification path. Numerical and browser checks are omitted | `FORMAL VERIFICATION PASSED` |

Add `--offline` to any mode to require local prerequisites. `--quick` and `--lean` are mutually exclusive. `--help` describes the interface. A failed verification exits with a nonzero status. Preserve its run directory and the first failing log.

## Tools

- Linux, Bash, GNU core utilities and Python 3.12 with the standard library. Examples written in Python do not require installation of the test packages. For the ordinary checks use Python with `venv` and pip, or supply an environment with [the pinned requirements](requirements.txt), including pytest, Playwright and pypdf.
- Chromium with its platform libraries. The test browser is offline. The driver looks for `CHROMIUM`, then the `chromium` command. Playwright can use its own installed Chromium. When no executable is selected or found, an online run can install one into the run directory.
- Rust and Cargo with rustfmt and Clippy. Tested with Rust 1.96.1, Cargo 1.96.1 and Chromium 159. The [Rust crate](../src/rust/README.md) uses the 2024 edition, a lockfile and no third-party crates.
- For Lean use Git, Lean and Lake through the [pinned toolchain](../src/lean/lean-toolchain), Lean 4.37.1. The [manifest](../src/lean/lake-manifest.json) fixes Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and fixes the other eight dependencies. Allow disk space for the dependency checkouts, their build products, a temporary clean article build and the logs. The full run can take much longer than the numerical checks.

The ordinary command can fetch Python packages and the browser. For a proof run the installed Lean toolchain must match. When no checkout is available and fetching is enabled, Lake can fetch the locked dependencies. The driver uses an isolated work directory and ignores any previous article build. If reusing dependencies, each must be at the pinned Git revision with a clean status. Keep cached build products consistent with the corresponding checkout and toolchain.

## Preparing a local environment

With the required system tools and Chromium installed, one way to prepare the test environment while online is

```bash
envdir="$(mktemp -d)"
python3 -m venv "$envdir/venv"
export SHTUKA_PYTHON="$envdir/venv/bin/python"
"$SHTUKA_PYTHON" -m pip install -r tests/requirements.txt
bash src/verify_results.sh --quick --offline
```

For an existing setup, set `SHTUKA_PYTHON` to the absolute path of the environment's Python executable. In offline mode the default is the current `python3`. Set `CHROMIUM` to the browser executable when it is installed under a different name. A Playwright-managed browser also works with the corresponding browser cache.

For offline proof work, have the pinned toolchain installed and set `SHTUKA_PACKAGES` to the absolute path of the directory containing the nine complete dependency checkouts. For example, if you have already prepared the dependencies in this article's Lean project, use

```bash
export SHTUKA_PACKAGES="$PWD/src/lean/.lake/packages"
bash src/verify_results.sh --offline
```

The export above requires that directory to exist. A fresh unpacking contains no such dependencies. Without the variable, the driver looks first in `src/lean/.lake/packages` and otherwise under the cache in `absolute-shtuka/lean-deps/` followed by the SHA-256 of the manifest file. An explicit missing path fails even in online mode. Run with `SHTUKA_PARALLEL=1` only if there is memory for both import checks at once. Sequential checks are the default. `LEAN_NUM_THREADS` defaults to 5.

## Reproduce one result at a time

From the unpacked root run

```bash
D=src/python/demo.py
E=tests/examples
python3 -IB "$D" marks --trace
python3 -IB "$D" marks --order zx
python3 -IB "$D" marks --word sum --a 2 --b 1
python3 -IB "$D" compile "$E/pair.json" --level 1 --show
python3 -IB "$D" translate "$E/pair.json"
python3 -IB "$D" layers "$E/pair.json" --evaluate
python3 -IB "$D" layers "$E/slope-two.json" --evaluate
python3 -IB "$D" scalar 2 2
python3 -IB "$D" scalar 3 2
python3 -IB "$D" depth 2 2 4
```

- **Pair.** The two heights are −1, with lists F equal to (−1/4, −3/4) and (−1/2, −1/2). G is (−1, −1, 0, 0) on both sheets. The grid has 30 positions per side. The first refusal is on F1 at −1/2. With `--order zx`, x is read first and the grid gives [−2, 1]. The number of calls includes all positions after the first refusal. In `marks` choose either overlap dimension from 0, 1, 2, k from 1 to 1,024 and rounds from 0 to 256.
- **Sum.** Dimensions 2,1 place the original B first. Ten grid positions per side pass. The search uses four calls on the first side and two on the second. A tie at −3/4 on G1 defeats transfer. With no successful threshold on a row, the search has nothing to send.
- **Expressions.** [pair.json](examples/pair.json) gives typed operations and matrices. Start here to change an input. Dimension and coordinate orders must match the expression. Indices start at zero and the rightmost coordinate is read first. Use exact integers or quoted rational strings. `compile` produces the two lists. `--level` selects the common quotient language. `translate` converts a common word to equations with named subgroups and back. The returned word can be syntactically different. The tests compare meanings on finite inputs.
- **Layers.** Integer internal shifts allow a finite presentation and 2w probes per unary occurrence. A final rational threshold is allowed. `--show` includes the probe trees, which can be large. `--evaluate` uses four channels and only the names U and V. The pair gives twelve probes and 36 positions per side. The first refusal lies on the second probe at 1/2, position 5. The [slope-two](examples/slope-two.json) example yields (−3/2, −3/2) by coordinates and (−2, −1) by layers. Only the totals are forced to agree.
- **Multiplication.** The two scalar commands give (−1, 0) and (0, −1). At depth two the sizes for multiplication by four are both four. Their base-two logarithms are two. The scalar and depth tools take a nonzero multiplier. For these commands and the layer calculation use primes 2, 3, 5, 7, 11 or 13. The cyclic depth command allows 1 through 256. Use `python3 -IB src/python/demo.py --help` for the additional structural exercises.

For comparison of exact formulas against the supplied data, and for the independent native run, use

```bash
python3 -IB src/python/reference.py --python-only
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo build --release --locked --offline --manifest-path src/rust/Cargo.toml
python3 -IB src/python/reference.py
```

Both runs should give 64,728 rows across eight tables. The last includes a byte comparison to fresh Rust output. See [counts, domains and algorithms](../src/rust/README.md). These checks are exact. The bounds reported for a finite observation protocol refer to unresolved mathematical measurements. They are distinct from numerical rounding.

With the prepared Python and the same built Rust executable, these focused checks can be run separately.

```bash
python3 -IB visualizations/dashboard.py
python3 -IB tests/lean/verify.py --sources
"$SHTUKA_PYTHON" -IBm pytest -p no:cacheprovider -q tests/test_dashboard.py
"$SHTUKA_PYTHON" -IBm pytest -p no:cacheprovider -q tests/test_formal_report.py
"$SHTUKA_PYTHON" -IBm pytest -p no:cacheprovider -q tests/test_compiler.py tests/test_protocol.py tests/test_layers.py tests/test_calculations.py
```

[Browser tests](test_dashboard.py) cover both projection orders, the 35 × 35 plane pairs at mesh four, mesh and bisection schedules for representatives of all overlap dimensions, strict ties, direction, applied edits, history, resets, narrow screens, printing, absent scripts and failed initialization. [Report tests](test_formal_report.py) include inconsistent, incomplete and stale records. The other tests compare lists, thresholds, cyclic sizes and residue computations with separate calculations. None of these focused commands compiles Lean.

## Reading the evidence

The run directory appears at startup under `$XDG_CACHE_HOME/absolute-shtuka/unary-height-tests/runs/`. When unset, the cache root is `$HOME/.cache`. Choose an absolute path outside the article. Two files summarize the run.

- `stages.tsv` gives the stages, durations, exit values, log hashes and run identity. Look for `sources.log`, `rust.log`, `reference.log`, `tests.log` and `tests.xml` in ordinary runs.
- `formal-verification.txt` reproduces the terminal report. Each line gives the status, reason and its evidence. A skipped check supplies no proof assurance. The [reporter](../src/formal_report.py) reconciles the [individual check records](lean/progress.py) with their outputs.

In a full proof run inspect `lean/build.log`, `lean/diagnostics.tsv`, `lean/revisions.tsv`, `lean/proof-inputs.sha256` and `lean/controls.log`. The build must start empty and account for all 1,297 source modules. The diagnostics table classifies allowed warnings in adapted foundations. An article warning, unclassified diagnostic or proof admission fails. The [negative controls](lean/negative_tests.py) include an omitted premise, a changed comparison target, a changed level, admissions, extraneous axioms, unsafe and partial dependencies and compilation shortcuts. Rejection of the invalid cases is the expected result.

In `lean/core/` and `lean/reader/` inspect `modules.txt`, `declarations.tsv`, `statements.log`, `axioms.tsv`, `audit.log` and `replay.log`. The [two imports](../src/lean/README.md) overlap. Their index partitions have 1,809 and 145 distinct names. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A declaration may use fewer. The [driver](../src/verify_results.sh) checks source identities again after the formal work.

**Boundary of the check.** The Lean kernel verifies formal proofs. An independent reader must compare their definitions, quantifiers, hypotheses and conclusions with the mathematics in the [paper](../unary-height-tests.pdf#page=33). Neither successful replay nor agreement on a finite exercise decides the open question about all internally minimal systems.
