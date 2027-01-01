**Website** <https://vasja34.github.io/preprints/math-SO/ternary-cost/>

# Local checks

Use the [paper](../ternary-cost.pdf#page=11) and the [lab](../dashboard.html) locally. The site address above is for deposit. Run from the extracted directory containing README.md. Keep the source files together and unmodified. The driver writes outside the reader directory.

## Requirements

Use Linux with Bash, GNU coreutils, Git, Python 3.11 or later with venv and pip, Chromium, and stable Rust with Cargo, rustfmt and Clippy supporting edition 2024. Full or formal runs also need Elan, Lean 4.37.1, Lake and the packages pinned in [lake-manifest.json](../src/lean/lake-manifest.json). The library is [Mathlib](https://github.com/leanprover-community/mathlib4) under Apache-2.0, used with [Lean](https://github.com/leanprover/lean4) under Apache-2.0. Dependencies and browser binaries are obtained separately. Python packages are pinned in [requirements.txt](requirements.txt).

```bash
python3 src/python/reference.py --example
bash src/verify_results.sh --quick
bash src/verify_results.sh --lean
bash src/verify_results.sh
```

The example checks four closed loops and 64 strip lengths. A quick run checks proof sources, Python dependencies, the dashboard bundle, release-mode Rust checks, integer readback on seven tables and pytest including Chromium. Formal checks are SKIP in that mode. The Lean-only run builds and audits the proofs and performs two fresh kernel replays. The last command runs both groups. Normally the driver can fetch missing packages, and can install a test browser when needed.

## Offline runs

Prepare a virtual environment outside the reader tree with `python3 -m venv "$HOME/ternary-cost-env"` and `"$HOME/ternary-cost-env/bin/python" -m pip install -r tests/requirements.txt`. Set `SHTUKA_PYTHON` to that absolute Python path. Set `CHROMIUM` to your executable if needed. Install the pinned Lean toolchain in advance. Set `SHTUKA_PACKAGES` to a directory with clean Git checkouts at the exact manifest commits and their built dependencies, such as a matching Lake project's `.lake/packages`. The driver checks each revision and working tree. Use a short temporary path for Chromium.

```bash
export SHTUKA_PYTHON="$HOME/ternary-cost-env/bin/python"
bash src/verify_results.sh --quick --offline
bash src/verify_results.sh --offline
```

## What to inspect

The driver prints and saves `formal-verification.txt` and prints the run directory under `$XDG_CACHE_HOME/absolute-shtuka/ternary-cost/runs/`, with `$HOME/.cache` as the default cache. `stages.tsv` gives each executed stage, elapsed seconds, exit code and log digest. Read the matching stage log, `tests.xml`, `checks/` and, in formal runs, `lean/`. PASS requires the corresponding check to finish. On failure the driver stops, returns nonzero and saves a partial report. Read FAIL with its reason and log, and SKIP with the mode or failed prerequisite. A successful quick run ends its formal report with `FORMAL VERIFICATION SKIPPED (--quick)`. A successful full run ends it with `FORMAL VERIFICATION PASSED`.

[Proof scope](../src/lean/README.md) · [Rust commands](../src/rust/README.md) · [Lab checks](../visualizations/README.md)

## Reading a pass

A successful formal report certifies the checks on the supplied formal statements. Overall mathematical coverage is partial. Use [the formal scope](../ternary-cost.pdf#page=11) when citing a result.

The exact [targets](fixtures/targets.csv) specify named generators and sizes. Read literal triples from the builder, then check [degree and reachability](fixtures/degree.csv) and [integer reductions](fixtures/regular_read.csv). The controller also checks [component values and first derivatives](fixtures/components.csv) from [ten components](fixtures/circuits.txt). Each expected file is compared byte for byte only after reconstruction. Temporary triples are generated on each run. The largest example contains 99,344 vertices. The specific builder uses dense intermediate matrices on small boundaries. Its seven examples do not implement a general optimizer.
