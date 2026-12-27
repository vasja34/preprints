# Reproducing the checks

Extract the entire archive. Work from the folder containing [the article guide](../README.md). Open the PDFs and [offline lab](../dashboard.html) without installing any tools. The commands below are for Linux and Bash.

## Requirements

- Python 3.11 or later with virtual environments. Use [requirements.txt](requirements.txt) for the pinned test environment. Set `SHTUKA_PYTHON` to its executable. The driver can create a separate environment when online.
- Chromium on the path or `CHROMIUM` set to a compatible executable. Without an installed browser, online mode can install Playwright Chromium in the run directory.
- Rust with edition 2024, Cargo, rustfmt and Clippy. The native control has no third-party crates.
- For the proof stage, Git, elan with the [pinned toolchain](../src/lean/lean-toolchain), Lake and the toolchain’s `leanchecker`. The [manifest](../src/lean/lake-manifest.json) gives exact revisions. For offline testing use clean, prebuilt dependency checkouts matching the lock. Set `SHTUKA_PACKAGES` to the directory containing these checkouts, or put them under `src/lean/.lake/packages` or the cache’s `lean-deps/<manifest SHA-256>`. The proof stage checks the revisions and builds the article itself in isolation. Allow adequate disk and memory for two complete replays. They run sequentially by default. Set `SHTUKA_PARALLEL=1` only when resources allow.

## Select one mode

```bash
bash src/verify_results.sh --help
bash src/verify_results.sh --quick --offline
bash src/verify_results.sh --offline
```

The quick run checks proof sources and inventory, the Python environment, the regenerated dashboard, Rust, the exact reference and the test suite. It explicitly skips compilation and kernel replay. The default adds full Lean verification. Use `--lean` for just the formal stages. Omit `--offline` to allow downloading missing dependencies. The quick and formal-only flags are mutually exclusive.

A full check includes rejected invalid examples, clean compilation, an audit of the types and values reachable from all article declarations, axiom reports, coverage against [results.csv](../src/lean/results.csv) and fresh kernel replays of `History` and `History.All`. Only the standard foundations `propext`, `Classical.choice` and `Quot.sound` are allowed. The small controls in [negative_tests.py](lean/negative_tests.py) are deliberately invalid files built in a temporary directory. None is an input to the scientific library.

## Read the results

The terminal gives a new run directory below `$XDG_CACHE_HOME/absolute-shtuka/microscope-telescope/runs`, defaulting to the user cache. The report `formal-verification.txt` sits beside `stages.tsv`. Check the exit code and the stage log for the first failure. An unavailable browser, mismatched package, modified source or failed proof means the requested run did not pass. A quick success saves a skipped formal verdict. The per-operation records under `checks/` distinguish a failed check from a later operation that could not run.

[The numerical tests](test_measurements.py) compare 4,096 distinct modular results with rational arithmetic. [Two further comparisons](test_threshold.py) check 20,400 lengths each, using ordinary pairs of axes and then four-dimensional blocks at the same ten rational masses. They also check all nine central ranks reported by the second control and the difference of the two raised intersections. [The dashboard tests](test_dashboard.py) exercise the controls, back and forward history, no-script and failed initialization paths, print visibility and the mobile index. [The reporting tests](test_formal_report.py) exercise false success and incomplete evidence. Kernel replay checks the formal statements. Their mathematical scope and the application to the marked structure are explained in [the Lean guide](../src/lean/README.md).
