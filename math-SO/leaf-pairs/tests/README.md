**Website** <https://vasja34.github.io/preprints/math-SO/leaf-pairs/>

# Local checks

Use the [paper](../leaf-pairs.pdf#page=7) and the [lab](../dashboard.html) locally. The site address above is for deposit. Run from the extracted directory containing README.md. Keep the source files together and unmodified. The driver writes outside the reader directory.

## Requirements

Use Linux with Bash, GNU coreutils, Git, Python 3.11 or later with venv and pip, Chromium, and stable Rust with Cargo, rustfmt and Clippy supporting edition 2024. Full or formal runs also need Elan, Lean 4.37.1, Lake and the packages pinned in [lake-manifest.json](../src/lean/lake-manifest.json). The library is [Mathlib](https://github.com/leanprover-community/mathlib4) under Apache-2.0, used with [Lean](https://github.com/leanprover/lean4) under Apache-2.0. Dependencies and browser binaries are obtained separately. Python packages are pinned in [requirements.txt](requirements.txt).

```bash
python3 src/python/reference.py --example
bash src/verify_results.sh --quick
bash src/verify_results.sh --lean
bash src/verify_results.sh
```

The example prints only the two opening lists. A quick run checks proof sources, Python dependencies, the dashboard bundle, release-mode Rust checks, the independent census and pytest including Chromium. Formal checks are SKIP in that mode. The Lean-only run builds and audits the proofs and performs two fresh kernel replays. The last command runs both groups. Normally the driver can fetch missing packages, and can install a test browser when needed.

## Offline runs

Prepare a virtual environment outside the reader tree with `python3 -m venv "$HOME/leaf-pairs-env"` and `"$HOME/leaf-pairs-env/bin/python" -m pip install -r tests/requirements.txt`. Set `SHTUKA_PYTHON` to that absolute Python path. Set `CHROMIUM` to your executable if needed. Install the pinned Lean toolchain in advance. Set `SHTUKA_PACKAGES` to a directory with clean Git checkouts at the exact manifest commits and their built dependencies, such as a matching Lake project's `.lake/packages`. The driver checks each revision and working tree. Use a short temporary path for Chromium.

```bash
export SHTUKA_PYTHON="$HOME/leaf-pairs-env/bin/python"
bash src/verify_results.sh --quick --offline
bash src/verify_results.sh --offline
```

## What to inspect

The driver prints and saves `formal-verification.txt` and prints the run directory under `$XDG_CACHE_HOME/absolute-shtuka/leaf-pairs/runs/`, with `$HOME/.cache` as the default cache. `stages.tsv` gives each executed stage, elapsed seconds, exit code and log digest. Read the matching stage log, `tests.xml`, `checks/` and, in formal runs, `lean/`. PASS requires the corresponding check to finish. On failure the driver stops, returns nonzero and saves a partial report. Read FAIL with its reason and log, and SKIP with the mode or failed prerequisite. A successful quick run ends its formal report with `FORMAL VERIFICATION SKIPPED (--quick)`. A successful full run ends it with `FORMAL VERIFICATION PASSED`.

[Proof scope](../src/lean/README.md) · [Rust commands](../src/rust/README.md) · [Lab checks](../visualizations/README.md)

## Exact totals

[profiles.csv](fixtures/profiles.csv) has 37 rows for sorted depth multisets on two to eight leaves. `all_labelled_trees` repeats the unfiltered count per size. Count it once per size to get 146,599. Python prints `619 53181 8144 443 167050 154712` for retained trees, within-profile tree pairs, distinct supports summed over profiles, rectangles, query masks and separating masks. Only sizes two to six contribute to the mask enumeration. In `distances`, −1 means an empty minimum. For larger sizes the two mask counts are zero and `minimum_queries` is −1 because no masks were enumerated. All comparisons use exact integers. There is no sampling or numerical tolerance.
