# Reproduce the results

From the directory containing the PDFs, choose one command.

| Command | What it checks |
|---|---|
| `bash src/build_and_publish.sh --quick` | Source hashes and imports, exact arithmetic, C++ and Rust comparisons, the proof index and the interactive dashboard in an offline browser |
| `bash src/build_and_publish.sh --lean` | A clean Lean build, declaration and axiom checks, negative controls and two independent kernel replays |
| `bash src/build_and_publish.sh` | Both sets of checks |

Each run prints a new directory under `~/.local/state/absolute-shtuka/`, or under `SHTUKA_OUTPUT` if set. Read `stages.tsv` and the log for each stage. Errors stop the run with a nonzero exit code. Reports stay on your machine. Pick locations outside the source tree for outputs and caches.

## Examples and browser tests

The reference host used GNU/Linux, Bash, GNU coreutils, Python 3.12 with `venv`, GCC 13.3 with C++20, Cargo and Rust 1.96.1, rustfmt, Clippy and Chromium. The script creates a virtual environment in the run directory and installs the [pinned packages](requirements.txt). To reuse an environment, set `SHTUKA_PYTHON` to the path of its Python executable. It looks for `chromium` on your path, or uses the executable specified by `CHROMIUM`. If needed, Playwright downloads a browser.

For one calculation, try `python3 -IB src/python/observations.py --prime 3 --depths 2 4 3 9 27 81`. To regenerate the offline page after editing the [interactive examples](../visualizations/README.md), run `python3 -IB visualizations/dashboard.py --write`. Running without `--write` compares the generated page with the supplied file.

## Formal proofs

Install Git, Elan and the [pinned Lean toolchain](../src/lean/lean-toolchain) with Lake and `leanchecker`. Lake obtains [Mathlib and its dependencies](../src/lean/lake-manifest.json) if needed. The reference run used about 16 GiB for the dependency checkout and 10 GiB for the clean build, plus toolchains and caches. Allow more space for a first run. Each kernel replay used about 8–9 GiB of memory. The replays run sequentially. Set `LEAN_NUM_THREADS` to change the default of five.

Follow the [proof index](../src/lean/results.csv) and [Lean guide](../src/lean/README.md). The `lean/core` and `lean/reader` output directories contain declaration tables, printed statements, axiom reports and replay logs. The quick source check establishes file identity and the import structure. The two kernel replays require the Lean run.

For cached runs, set `SHTUKA_PACKAGES` to an absolute path containing clean Git checkouts of the pinned Lake packages with their build caches. A populated `src/lean/.lake/packages` directory is also recognized. Append `--offline` to use installed tools and dependencies. For the example tests this requires a pinned `SHTUKA_PYTHON` and an installed browser.
