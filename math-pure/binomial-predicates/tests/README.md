# Checks from the extracted directory

**Website** <https://vasja34.github.io/preprints/math-pure/binomial-predicates/>

Run in Linux with Bash, Git, coreutils, Python 3.12 with pip and venv, Chromium, a Rust 2024 toolchain with Cargo, rustfmt, and Clippy, and [Elan with the pinned Lean toolchain](../src/lean/README.md). Keep writable cache and temporary directories outside the extracted folder and keep Python assertions enabled.

```bash
python3 -IB src/python/reference.py
bash src/verify_results.sh --quick
bash src/verify_results.sh --lean
bash src/verify_results.sh
```

The first command uses only the Python standard library. The `--quick` command checks the Lean source inventory, dashboard bundle, Rust controls, Python/Rust parity, and Playwright browser tests while skipping Lean compilation. The `--lean` command builds and independently replays both Lean roots. The default command runs every stage.

## Offline setup

Use a prepared Python environment matching [requirements.txt](requirements.txt) and point `SHTUKA_PYTHON` to its interpreter (and `CHROMIUM` to a local Chromium binary if needed):

```bash
python3 -m venv "$HOME/.venvs/binomial-predicates"
export SHTUKA_PYTHON="$HOME/.venvs/binomial-predicates/bin/python"
"$SHTUKA_PYTHON" -m pip install -r tests/requirements.txt
"$SHTUKA_PYTHON" -m playwright install chromium
bash src/verify_results.sh --quick --offline
```

For `bash src/verify_results.sh --offline`, provide clean built Lean dependencies matching `src/lean/lake-manifest.json` via `SHTUKA_PACKAGES` or `$XDG_CACHE_HOME/absolute-shtuka/lean-deps/<manifest-sha256>`. Set `SHTUKA_PARALLEL=1` to run the two fresh kernel replays concurrently.

## Reading the results

The first output line names a fresh directory under `$XDG_CACHE_HOME/absolute-shtuka/binomial-predicates/runs`. Inspect `formal-verification.txt`, `stages.tsv`, and the cited logs. Quick mode prints `FORMAL VERIFICATION SKIPPED (--quick)`; full and Lean modes print `FORMAL VERIFICATION PASSED` only after every check and both fresh kernel replays exit `0`.

- [Reference tests](test_reference.py) verify the 15 landmarks, boundary collapse criteria, cyclic cancellation, capacity bounds, 512-input Walsh–Hadamard recovery, and invalid-input rejections.
- [Rust controls](../src/rust/README.md) sweep `1..=12000` (16,195,150 safe probes and 1,775 composite boundary collapses) and all 512 Walsh–Hadamard vectors independently.
- [Dashboard tests](test_dashboard.py) exercise every interactive instrument, no-JS fallback, print CSS, and 22-viewport Reader Lab layout invariants.
- [Negative Lean controls](lean/negative_tests.py) verify rejection of forbidden source patterns, unapproved axioms, runtime escapes, and three mutated mathematical claims (`WrongBound`, `WrongCollapse`, `WrongPacking`).
- [Report tests](test_formal_report.py) verify tamper detection, missing evidence, and interrupted-stage reporting.
