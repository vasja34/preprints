# Repeat the checks

**Website** <https://vasja34.github.io/preprints/math-SO/arithmetic-laws/>

Start in the [extracted article folder](../README.md). Keep the two PDFs, the two Markdown abstracts and the other reader files together. Nothing has to be uploaded. The offline checks need an installed toolchain and packages. Reading the worked examples needs only a browser.

## Choose the scope

| Command | What it checks |
| --- | --- |
| `bash src/verify_results.sh --quick --offline` | Source inventory, reader bundle, Rust, Python, table agreement, browser, printed destinations and report tests. No proof compilation or kernel replay. |
| `bash src/verify_results.sh --lean --offline` | Source inventory, dependencies, clean formal build, audits, rejection controls and fresh replay of both import roots. |
| `bash src/verify_results.sh --offline` | All of the above. |

The driver prints a new directory under `$XDG_CACHE_HOME/absolute-shtuka/arithmetic-laws/runs`, defaulting to the home cache. Use an absolute cache path outside the article folder. Keep the terminal open through the final verdict. The driver builds in the run area and leaves the reader tree intact.

## Prerequisites

Use Linux with Bash, GNU utilities, Git, Python 3.12, Chromium, a current Rust toolchain supporting the 2024 edition with Cargo, rustfmt and Clippy, and Lean 4.37.1 through elan with Lake and leanchecker. The Rust crate uses the standard library. For the calculation and browser stages point `SHTUKA_PYTHON` at an executable with the exact [test packages](requirements.txt). In offline mode the default is `python3`. Set `CHROMIUM` to an executable path if needed.

The [Lean project](../src/lean/README.md) needs Mathlib and its dependencies at all nine revisions in the [lock file](../src/lean/lake-manifest.json). For offline use set `SHTUKA_PACKAGES` to a directory containing the clean Git checkouts as immediate children, with dependencies and build tools already prepared. The default looks first for the project's Lake package directory and then under `$XDG_CACHE_HOME/absolute-shtuka/lean-deps` in a folder named by the SHA-256 digest of the lock file. Article objects are built from scratch. The default `LEAN_NUM_THREADS` is 5.

These Lean files use ordinary imports. The library sets `allowNonModules` to declare this choice to Lake when importing module-system dependencies. The checker retains compiler diagnostics and rejects warnings in the build and replay logs. For each formal command an output stream exceeding 32 MiB stops verification. The partial log records the cutoff. Its digest and the actual process exit remain available even if the command had already exited successfully.

With network access, omit `--offline` to let the driver prepare a temporary Python environment, install a browser when necessary and let Lake obtain missing locked dependencies. Install the pinned Lean distribution and Rust tools first. Download and compilation time depend on the local cache.

## Interpret the result

Open `formal-verification.txt` beside `stages.tsv` in the printed run directory. The same formal report appears in the terminal. A successful quick run reports formal verification as skipped. Only a successful full or formal-only run can give the formal pass. Use the report for the actual run and the actual files.

* Each stage in `stages.tsv` records its status, exit code, time and log digest. `checks/` records individual operations as they start and finish. A pass requires the recorded check and its matching output. A failure points to the diagnosis and log. A skip gives the mode or the missing prerequisite. When a stage fails, the command exits nonzero and retains its partial report.
* `controls.tsv` gives 15 row counts and the SHA-256 digests of the stored, Python and Rust streams. `controls/` holds the recomputations. See the [table guide](../src/README.md), [Rust guide](../src/rust/README.md) and [Python guide](../src/python/README.md).
* `tests.xml` and `tests.log` cover [child lists](test_construction.py), [controls](test_controls.py), [offline and print experiments](test_dashboard.py), [publication checks](test_edition.py), [mixed declaration types](test_inventory.py) and [report failures](test_formal_report.py). The last group exercises missing, interrupted and altered evidence on disposable inputs.
* `lean/proof-inputs.sha256`, `lean/revisions.tsv`, `lean/build.log`, `lean/diagnostics.tsv` and the exit records identify the formal inputs and clean compilation. The [checker](lean/check.py) clears inherited Lean paths. [Audit.lean](lean/Audit.lean) inspects declarations and dependencies. Each of `lean/core/` and `lean/reader/` has its own module list, declaration table, statement log, axiom table, audit and replay log. The permitted foundations are `propext`, `Classical.choice` and `Quot.sound`.
* The [rejection controls](lean/negative_tests.py) include twelve changed mathematical statements, warning and source checks, incomplete reports, missing modules, impermissible axioms, admissions and runtime dependencies. They run against temporary inputs, check the intended rejection and require a successful positive control. Inspect `lean/controls.log`.

A mechanical check addresses the formal statements it actually reads. The correspondence with the article, the proof of an algorithm and the behaviour of a running implementation are separate questions.
