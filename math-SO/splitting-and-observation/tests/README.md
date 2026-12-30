# How to check the results

**Website** <https://vasja34.github.io/preprints/math-SO/splitting-and-observation/>

Keep the unversioned reader folder intact. Run the commands from that folder. No external observations or datasets are needed. Reading the [paper](../splitting-and-observation.pdf) or using the [Lab](../dashboard.html) requires none of the build tools.

## Local setup

The tested environment is Linux with Bash, coreutils and Python 3.12. For computations and browser tests provide the [pinned packages](requirements.txt), Chromium (tested with 159), Rust and Cargo (tested with 1.96.1), Clippy, rustfmt and rustdoc. Set `SHTUKA_PYTHON` to an absolute path to the interpreter with those packages, or use that environment's python3. Set `CHROMIUM` to the installed executable if it is outside the search path. For proof verification install [Lean 4.37.1](../src/lean/lean-toolchain) including Lake and leanchecker. No external Lake packages are used.

With those prerequisites available, choose one of the following. The first runs the reader and source checks. The second also builds the proofs from scratch and replays both roots.

```bash
bash src/verify_results.sh --quick --offline
bash src/verify_results.sh --offline
```

The `--lean` option selects only formal checks and needs no Python packages outside the standard library. Without the offline flag the driver can set up Python and Chromium in the run directory. The native crate is locked and built offline. All browser contexts run offline. The source folder remains separate from the output. A new run writes under `$XDG_CACHE_HOME/absolute-shtuka/splitting-and-observation/runs/` with `$HOME/.cache` as the default cache base. The driver prints the exact path.

## Read each check at its own scale

- [Card cases](test_cards.py) compare complete replies from the [Python procedure](../src/python/README.md) and [Rust control](../src/rust/README.md). They include 363 words through length five, 1,521 recipe and input pairs through length three, 20,736 four-word trials through length two, 9,261 triples of reduced forms through distance ten and five further fixtures. The two byte streams must be equal. The reporter checks the batch size and digests against the independent expected values. It also reconciles the pass count with the test XML and rejects missing, repeated or unsuccessful cases. Fourteen separate malformed inputs require nonzero exits and preservation of the first good answer. Additional checks vary the rules and the protocol.
- [Browser cases](test_dashboard.py) run the actual page. They check the initial positions and changed rows against hand calculations, then compare the candidate lists and light readings with direct prefix search. The header and index are exercised with and without scripts at 22 sizes. Display checks allow subpixel rounding. Card answers must agree exactly.
- [Proof checks](lean/check.py) snapshot the sources, isolate a clean copy, build with the pinned tools and inspect both import closures. They check the index, declaration inventory and axioms, and run the fresh kernel checker separately on each root. The [negative cases](lean/negative_tests.py) inject errors in isolated inputs. See [the formal scope](../src/lean/README.md) and [index](../src/lean/results.csv).
- [Report controls](test_formal_report.py) use disposable records to check the rejection of missing or inconsistent evidence. A passing test of a fabricated record says nothing about the mathematical results.

| Record | What to inspect |
|---|---|
| `stages.tsv`, stage logs | Each attempted stage, duration, exit code and log digest |
| `tests.xml`, `card-controls.tsv` | Individual test cases and three digests for the stream comparison |
| `checks/` | Operation outcomes with causes and checked evidence |
| `lean/proof-inputs.sha256`, `lean/exits.tsv` | Snapshot and build command records |
| `lean/core/`, `lean/reader/` | Module and declaration inventories, actual types, dependencies and independent replays |
| `formal-verification.txt` | The same report printed at the terminal, with article, mode, run, diagnosis and final status |

A PASS identifies a completed operation. A FAIL gives its own diagnostic and the process returns a nonzero status. A SKIP records an omitted check or an earlier stop. A broken reporter also causes failure. Retain the whole report directory when investigating a problem.

Quick mode ends in **FORMAL VERIFICATION SKIPPED (--quick)** on success. Only a fully validated default or formal-only run can end in **FORMAL VERIFICATION PASSED**. Compare the actual statements with [the printed claims](../splitting-and-observation.pdf#page=17). The replays check formal implications. They cannot decide if a physical protocol fits the assumptions.
