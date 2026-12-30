# Checks from the extracted directory

**Website** <https://vasja34.github.io/preprints/math-physics/two-standard-calibration/>

Run in Linux with Bash, Git, coreutils, Python 3.12 with pip and venv, Chromium, a Rust 2024 toolchain with Cargo, rustfmt and Clippy, and [Elan with the pinned Lean toolchain](../src/lean/README.md). Use writable cache and temporary directories outside the extracted folder. Keep Python assertions enabled.

```bash
python3 -IB src/python/reference.py
bash src/verify_results.sh --quick
bash src/verify_results.sh --lean
bash src/verify_results.sh
```

The first command uses the standard library. The quick command checks the proof inventory, bundle, Rust controls, computations and browser tests. The formal-only command builds the Lean project and checks both roots. The last command includes both sets. A first online run may fetch dependencies into the cache or the temporary project.

## Offline setup

Use a prepared Python interpreter matching [requirements.txt](requirements.txt). Set `SHTUKA_PYTHON` to its absolute path. Point `CHROMIUM` to a compatible executable or install the matching Playwright browser. For example, the following steps prepare a test environment outside the article.

```bash
python3 -m venv "$HOME/.venvs/calibration"
export SHTUKA_PYTHON="$HOME/.venvs/calibration/bin/python"
"$SHTUKA_PYTHON" -m pip install -r tests/requirements.txt
"$SHTUKA_PYTHON" -m playwright install chromium
bash src/verify_results.sh --quick --offline
```

For `bash src/verify_results.sh --offline` install the pinned toolchain and provide clean, built Lean package checkouts in `SHTUKA_PACKAGES` or in `$XDG_CACHE_HOME/absolute-shtuka/lean-deps/` followed by the SHA-256 of the Lake manifest. Alternatively use the local package directory of an already prepared Lean project. The directory must contain Mathlib and all locked dependency directories. The cache base defaults to `$HOME/.cache`. The two replays run sequentially by default. Set `SHTUKA_PARALLEL=1` for concurrent replay on a machine with sufficient memory.

## Reading the results

The first line identifies a fresh directory under `$XDG_CACHE_HOME/absolute-shtuka/two-standard-calibration/runs`. Read `formal-verification.txt` with `stages.tsv` and the cited logs. Quick mode must say SKIPPED for formal verification. Failure, missing evidence and unrun checks have separate statuses. Inspect both replay logs, the statement and axiom reports and the negative controls before attributing a proof result. Mathematical interpretation requires independent inspection.

[Reference checks](test_reference.py) compare the exact grid, hand list, cutoff ties and invalid inputs. [Rust](../src/rust/README.md) uses independent ordering and cost. The wave control checks 101 early starts per arm and a later failure using an absolute tolerance of 2 × 10⁻¹³ on the early residuals. This finite calculation supplements the [exact proof](../src/lean/Calibration/Window.lean). [Deliberate errors](lean/negative_tests.py) test rejection of altered mathematics and proof shortcuts. [Report tests](test_formal_report.py) exercise missing, inconsistent and interrupted evidence.
