**Website** <https://vasja34.github.io/preprints/math-pure/third-input/>

# Local checks

Use the [paper](../third-input.pdf#page=9) and the [lab](../dashboard.html) locally. The site address above is for deposit. Run from the extracted directory containing README.md. Keep the source files together and unmodified. The driver writes outside the reader directory.

## Requirements

Use Linux with Bash, GNU coreutils, Git, Python 3.11 or later with venv and pip, Chromium, and stable Rust with Cargo, rustfmt and Clippy supporting edition 2024. Full or formal runs also need Elan, Lean 4.37.1, Lake and the packages pinned in [lake-manifest.json](../src/lean/lake-manifest.json). The library is [Mathlib](https://github.com/leanprover-community/mathlib4) under Apache-2.0, used with [Lean](https://github.com/leanprover/lean4) under Apache-2.0. Dependencies and browser binaries are obtained separately. Python packages are pinned in [requirements.txt](requirements.txt).

```bash
python3 src/python/reference.py --example
bash src/verify_results.sh --quick
bash src/verify_results.sh --lean
bash src/verify_results.sh
```

The example checks the seven masks and three targets. A quick run checks proof sources, Python dependencies, the dashboard bundle, release-mode Rust checks, the full census and integer readback on 23 tables and pytest including Chromium. Formal checks are SKIP in that mode. The Lean-only run builds and audits the proofs and performs two fresh kernel replays. The last command runs both groups. Normally the driver can fetch missing packages, and can install a test browser when needed.

## Offline runs

Prepare a virtual environment outside the reader tree with `python3 -m venv "$HOME/third-input-env"` and `"$HOME/third-input-env/bin/python" -m pip install -r tests/requirements.txt`. Set `SHTUKA_PYTHON` to that absolute Python path. Set `CHROMIUM` to your executable if needed. Install the pinned Lean toolchain in advance. Set `SHTUKA_PACKAGES` to a directory with clean Git checkouts at the exact manifest commits and their built dependencies, such as a matching Lake project's `.lake/packages`. The driver checks each revision and working tree. Use a short temporary path for Chromium.

```bash
export SHTUKA_PYTHON="$HOME/third-input-env/bin/python"
bash src/verify_results.sh --quick --offline
bash src/verify_results.sh --offline
```

## What to inspect

The driver prints and saves `formal-verification.txt` and prints the run directory under `$XDG_CACHE_HOME/absolute-shtuka/third-input/runs/`, with `$HOME/.cache` as the default cache. `stages.tsv` gives each executed stage, elapsed seconds, exit code and log digest. Read the matching stage log, `tests.xml`, `checks/` and, in formal runs, `lean/`. PASS requires the corresponding check to finish. On failure the driver stops, returns nonzero and saves a partial report. Read FAIL with its reason and log, and SKIP with the mode or failed prerequisite. A successful quick run ends its formal report with `FORMAL VERIFICATION SKIPPED (--quick)`. A successful full run ends it with `FORMAL VERIFICATION PASSED`.

[Proof scope](../src/lean/README.md) · [Rust commands](../src/rust/README.md) · [Lab checks](../visualizations/README.md)

## Reading a pass

A successful formal report certifies the checks on the supplied formal statements. Overall mathematical coverage is partial. Use [the formal scope](../third-input.pdf#page=10) when citing a result.

[The exhaustive reference](fixtures/exhaustive.csv) records the 21 size and residue combinations. Columns from `planes` to `duplicate_in_layer` describe the enumeration before filters. Here `planes` counts candidate digit spaces and `bimodules` counts those stable under left and right multiplication. The final three columns refer to the necessary composition filters. Only the last compares retained hulls across exponents. Every printed zero there must agree with a direct key comparison.

[The independent enumeration](../src/python/independent.py) starts from trace constraints for the scalar case. It compares the complete sets of singular normals across all retained sizes. For the other forms it uses direct evaluation at pairs on 28 planes and excludes every extra class. [The image calculation](../src/python/projection.py) solves the rational commutator system, saturates at the prime and compares last-digit directions. [The rule checker](../src/python/reference.py) regenerates every table before opening the saved examples. It reads trees from children to parents, checks the return polynomial and compares the results with the [four](fixtures/p2_rules.csv) and [eight](fixtures/cube_first_rules.csv) examples, the [second table at eight](fixtures/cube_second_rules.csv) and the pairs at nine and twenty-five. The older cube uses [integral blocks](fixtures/eleven.csv).
