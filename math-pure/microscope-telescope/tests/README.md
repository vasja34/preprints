# Reproducing the checks

**Website** <https://vasja34.github.io/preprints/math-pure/microscope-telescope/>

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

A full check includes rejected invalid examples, clean compilation, an audit of the types and values reachable from all article declarations, axiom reports, coverage against [results.csv](../src/lean/results.csv) and fresh kernel replays of `FieldView` and `FieldView.All`. Only the standard foundations `propext`, `Classical.choice` and `Quot.sound` are allowed. The small controls in [negative_tests.py](lean/negative_tests.py) are deliberately invalid files built in a temporary directory. None is an input to the scientific library.

## Read the results

Each run prints its own path below `$XDG_CACHE_HOME/absolute-shtuka/microscope-telescope/runs`. The default cache is `~/.cache`. The terminal report is also saved as `formal-verification.txt` beside `stages.tsv`. Read one verdict per check.

* PASS records completion of the indicated operation with the named evidence. Check the stage logs, the records under `checks/` and, for proof runs, the two sets of module and declaration tables under `lean/`. The index has 99 theorems, 34 definitions and seven structures.
* FAIL records the operation, diagnosis and location of the log. The driver returns a nonzero exit code and retains the partial report. A source mismatch, missing browser or missing dependency can prevent later operations.
* SKIP identifies a mode restriction or the earlier failed prerequisite. A successful quick run ends with `FORMAL VERIFICATION SKIPPED (--quick)`. Only a complete proof run with the required audits and both replays can report a formal pass.

[Finite checks](test_experiments.py) include independent examples of transport, layer recovery, movement of an internal mark, homology, network thinning and the six-object inequality. [Browser tests](test_dashboard.py) exercise the controls, history, adverse cases, the mobile index, offline operation, script failure and print. [Reporter tests](test_formal_report.py) check the treatment of faulty evidence. The [native calculations](../src/rust/README.md) and their Python comparison run separately from the theorem prover.

The [formal guide](../src/lean/README.md) states the extra mathematical inputs and the conclusions that remain on paper. A machine check of formal declarations cannot adjudicate the interpretation or priority of the research.
