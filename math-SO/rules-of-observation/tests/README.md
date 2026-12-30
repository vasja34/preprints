# Repeating the checks

**Website** <https://vasja34.github.io/preprints/math-SO/rules-of-observation/>

Run from the [extracted reader folder](../README.md), keeping the PDFs and their companion files together. The driver builds in a new directory below `$XDG_CACHE_HOME/absolute-shtuka/rules-of-observation/runs`, defaulting to the user's cache. It leaves the reader files untouched. Keep the cache outside the extraction.

## Prerequisites

Use a Linux shell with Bash, standard GNU utilities, Python 3.12, Chromium, Rust 2024 with Cargo, rustfmt and Clippy, and Lean 4.37.1 through elan with Lake and leanchecker. The Rust crate uses only the standard library. The Lake project requires only the pinned Lean distribution. For the calculation and browser stages use the exact packages in [requirements.txt](requirements.txt). Set `SHTUKA_PYTHON` to the absolute path of that environment's Python. In offline mode the fallback is `python3`. Set `CHROMIUM` if the executable is elsewhere.

With network access, the driver without `--offline` can create a temporary Python environment and install the listed packages and a browser if missing. The offline commands below assume the tools are already installed. The formal run starts in a clean copy of the project. Give it space for compiled objects and keep the terminal open until the final verdict. `LEAN_NUM_THREADS` defaults to 5.

| Command | Scope |
| --- | --- |
| `bash src/verify_results.sh --quick --offline` | Check proof sources, the HTML bundle, Rust, the two calculations and the tests. The formal verdict is skipped on success. |
| `bash src/verify_results.sh --lean --offline` | Check the source inventory, build from clean inputs, inspect declarations, exercise rejection controls and replay both import roots. |
| `bash src/verify_results.sh --offline` | Run both sets of checks in sequence. |

The [proof guide](../src/lean/README.md) gives the distinction between the two roots. Use the [Rust guide](../src/rust/README.md) and [Python guide](../src/python/README.md) to run narrower calculations. The browser tests run offline. No web server is needed.

## Read the report

The run directory is printed at startup. The final report is printed and saved as `formal-verification.txt` beside `stages.tsv`. Each attempted stage records its status, elapsed seconds, exit code, log digest and run name. The operation records in `checks/` distinguish a completed check from one that was interrupted or never reached. The driver retains the earlier results when a later step fails.

* `controls.tsv` gives the row counts and SHA-256 of each fixture and both newly generated streams under `controls/`. The comparison is byte for byte, including row order and line endings.
* `tests.xml` and `tests.log` identify the executed tests. [Calculations](test_observations.py), [browser trials](test_dashboard.py), [document checks](test_edition.py) and [report controls](test_formal_report.py) cover different risks.
* `lean/proof-inputs.sha256`, `lean/build.log`, `lean/diagnostics.tsv`, `lean/revisions.tsv` and the exit records identify the formal inputs and build. In `lean/core/` and `lean/reader/` look for the module lists, declaration tables, statements, axiom tables and fresh replay logs.
* [Deliberate failures](lean/negative_tests.py) run only on disposable examples. The control first checks nearby correct results. It then demands rejection of twelve changes to the stated results, including a literal inequality in place of a structural one, an incorrect repetition count and a reversed witness, as well as untrusted axioms, missing modules and other prohibited dependencies. The positive control must still pass.
* The audit traverses types and values. The permitted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. Each individual declaration can depend on a smaller set. Report tests use synthetic logs and modified copies to check that missing, inconsistent and interrupted evidence cannot silently earn a pass.

Only a successful full or formal-only run confirms the formal checks for its inputs. A reader still has to compare the propositions with the mathematical argument. Finite experiments, performance claims and correctness of the interface are separate questions.
