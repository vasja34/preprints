# Checks from the extracted directory

**Website** <https://vasja34.github.io/preprints/math-pure/shorter-not-faster/>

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
python3 -m venv "$HOME/.venvs/shorter-not-faster"
export SHTUKA_PYTHON="$HOME/.venvs/shorter-not-faster/bin/python"
"$SHTUKA_PYTHON" -m pip install -r tests/requirements.txt
"$SHTUKA_PYTHON" -m playwright install chromium
bash src/verify_results.sh --quick --offline
```

For `bash src/verify_results.sh --offline`, provide clean built Lean dependencies matching `src/lean/lake-manifest.json` via `SHTUKA_PACKAGES` or `$XDG_CACHE_HOME/absolute-shtuka/lean-deps/<manifest-sha256>`. Set `SHTUKA_PARALLEL=1` to run the two fresh kernel replays concurrently.

## Reading the results

The first output line names a fresh directory under `$XDG_CACHE_HOME/absolute-shtuka/shorter-not-faster/runs`. Inspect `formal-verification.txt`, `stages.tsv`, and the cited logs. Quick mode prints `FORMAL VERIFICATION SKIPPED (--quick)`; full and Lean modes print `FORMAL VERIFICATION PASSED` only after every check and both fresh kernel replays exit `0`.

- [Reference tests](test_reference.py) verify cost inversion (`W1`, `trade371`), optimal probe depth and unimodular slope separation (`W2`), paired-total churn (`W3`, `budget-pairs`, `paired371`), batch permutation invariance, cold-batch break-even, width-3 root brackets (`W4`, 17,472-check sweep), clock-support blindness and 7,500-pair profile classification (`W5`, 8 `paired28` 260–264 bit semiprimes), monotone time windows (`W6`, 2,548 exhaustive `L = 12` runs), the exact 84-bit Suyama ECM collapse replay (`W7`, `k = 797`), Schemmel CRT curvature (`105` pairs), dilogarithm quadrature and cubic error bounds (`8` pairs), compressed Frobenius sum codes (`25` pairs), the exact 4-valued divisibility-mask DFT across all 276 odd semiprimes `3 <= p < q < 100`, 3D Walsh–Hadamard Parseval conservation (`W8`, `8 * 173 = 31^2 + 423 = 1384`), and live Reader Lab preset consistency.
- [Rust controls](../src/rust/README.md) verify every finite certificate independently in zero-dependency Rust 2024 with `unsafe_code = "forbid"` and `overflow-checks = true`.
- [Dashboard tests](test_dashboard.py) exercise all five interactive instruments, no-JS fallbacks, print CSS, and 22-viewport Reader Lab layout invariants.
- [Negative Lean controls](lean/negative_tests.py) verify rejection of forbidden source patterns, unapproved axioms, runtime escapes, and three mutated mathematical claims (`WrongCostInversion`, `WrongDepthBound`, `WrongWalshFactor`).
- [Report tests](test_formal_report.py) verify tamper detection, missing evidence, and interrupted-stage reporting.
