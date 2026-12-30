# Reproduce the experiments

**Website** <https://vasja34.github.io/preprints/math-physics/borrowing-entanglement/>

Extract the complete folder and run commands from its root. Use a Linux shell with Bash, Git, coreutils, Python 3.12 with venv and pip, Chromium, Rust 2024 with rustfmt and Clippy, and the [pinned Lean environment](../src/lean/README.md). Provide writable temporary and cache directories outside the extracted folder. Keep Python assertions enabled.

```bash
python3 -IB src/python/reference.py --example
python3 -IB src/python/reference.py --size 4096 --input 1 --target 0.5 0.5
bash src/verify_results.sh --quick
bash src/verify_results.sh --lean
bash src/verify_results.sh
```

The first two commands require Python with NumPy. The other examples in the paper also use SciPy. Activate the environment below before running individual examples. In the example the overlap is √3/2 and the squared error is 2 − √3. The second command compares a finite shifted sine list with the predicted limit. Quick mode checks source consistency, the dashboard, Rust, computations and tests. It reports formal verification as skipped. Lean mode runs only the proof checks. The unqualified command includes both.

## Dependencies and offline use

If no Python is supplied, the driver can create a virtual environment, install [the exact packages](requirements.txt) and obtain Chromium when missing. To prepare a reusable environment, run the following before going offline. Use a system Chromium in `CHROMIUM` or install the browser for Playwright.

```bash
tools="$(mktemp -d)"
python3 -m venv "$tools/venv"
source "$tools/venv/bin/activate"
export SHTUKA_PYTHON="$tools/venv/bin/python"
"$SHTUKA_PYTHON" -m pip install -r tests/requirements.txt
"$SHTUKA_PYTHON" -m playwright install chromium
bash src/verify_results.sh --quick --offline
```

For `bash src/verify_results.sh --offline` also prepare the [Lean checkouts](../src/lean/README.md). Run the two replays sequentially by default. Set `SHTUKA_PARALLEL=1` to run the two checks concurrently on a machine with sufficient memory.

## What to inspect

* [Mathematical tests](test_mathematics.py) include exact ties, invalid data, a finite binary enumeration and independent small matrices. [Dashboard tests](test_dashboard.py) exercise the local file in Chromium. [Report tests](test_formal_report.py) challenge the report with absent, malformed and contradictory evidence.
* [Rust](../src/rust/README.md) recomputes 312 uniform cases. [Python](../src/python/controls.py) repeats 216 by explicit products, tests 138 tridiagonal optima, checks shell and replication tables and compares two integrations. Eigenvalue and distance tolerances are 2 × 10⁻¹³ and 2 × 10⁻¹¹. For the five stored integration rows the tolerance is 5 × 10⁻¹² per value. Grid agreement is numerical evidence. Strict signs are proved separately.
* [The proof driver](lean/check.py) checks both roots. [Negative tests](lean/negative_tests.py) exercise the audit against inadmissible inputs. See the [index](../src/lean/results.csv) for statement locations and the [proof guide](../src/lean/README.md) for limits.

The first line announces a unique run under `$XDG_CACHE_HOME/absolute-shtuka/borrowing-entanglement/runs`, defaulting to the user cache under `~/.cache`. Inspect `stages.tsv`, the named logs, `tests.xml`, `checks` and `formal-verification.txt`. A stage failure stops the run with a nonzero exit and retains the available evidence. A skipped stage certifies nothing. The printed report explains each missing or failed check. Compare the report with `lean/core` and `lean/reader` before using it to support a formal claim.
