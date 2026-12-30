# Reproducing the results

**Website** <https://vasja34.github.io/preprints/math-pure/beyond-fixed-marks/>

Work in the extracted `beyond-fixed-marks` directory. The single [driver](../src/verify_results.sh) verifies the reader files locally. It writes its logs, temporary project and compiler products outside the article. Keep the root name and directory layout intact. You need no typesetting system.

## Select a run

| From the article root | Checks | Last line of a successful formal report |
|---|---|---|
| `bash src/verify_results.sh` | Source inventory, Python environment, offline page, Rust, independent table comparison, tests and the full formal path | `FORMAL VERIFICATION PASSED` |
| `bash src/verify_results.sh --quick` | The same reader checks up to and including the tests. Skips Lean compilation, dependency audits and kernel replays | `FORMAL VERIFICATION SKIPPED (--quick)` |
| `bash src/verify_results.sh --lean` | Proof sources, clean build, formal controls, dependency audits, indexed declarations and both fresh replays. Omits the reader experiments | `FORMAL VERIFICATION PASSED` |

Append `--offline` to require local dependencies. Choose only one of `--quick` and `--lean`. Use `--help` for the command interface. A verification failure gives a nonzero exit and a partial report.

## Prerequisites

- Linux, Bash, GNU core utilities and Python 3.12. The worked examples use the standard library. For the test suite, install the [exact test packages](requirements.txt), including pytest, Playwright and pypdf. The driver disables third-party pytest plugin autoloading.
- Chromium with its system libraries. Set `CHROMIUM` to an absolute executable path or make `chromium` available on the search path. A Playwright browser installation matching the test environment can also be used. Chromium 159 was used for the browser checks.
- For the reader checks use Rust, Cargo, rustfmt and Clippy. The tested Rust and Cargo versions are 1.96.1. The [crate](../src/rust/README.md) has no external packages. Keep the lockfile.
- For the formal checks use Git, Lean and Lake with [Lean 4.37.1](../src/lean/lean-toolchain). The [manifest](../src/lean/lake-manifest.json) pins Mathlib to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and eight further packages to their revisions. Allow room for the dependent libraries, a complete temporary build, two sets of logs and the source files. The article build starts with no article objects.

Without `--offline` the driver can prepare a Python environment in its run directory and install the matching browser when needed. Lake can fetch missing locked packages. Install the system tools and the pinned Lean toolchain first. To keep Python dependencies for use offline, prepare them once while online.

```bash
envdir="$(mktemp -d)"
python3 -m venv "$envdir/venv"
export SHTUKA_PYTHON="$envdir/venv/bin/python"
"$SHTUKA_PYTHON" -m pip install -r tests/requirements.txt
```

An existing environment works too. Point `SHTUKA_PYTHON` at its Python executable. With `--offline` and no variable, the driver uses the current `python3`. The exact package versions must match. Browser calculations and tests run without network access.

For offline proof work use `SHTUKA_PACKAGES` to select the directory containing the nine clean pinned Git checkouts, including `mathlib`, with matching toolchain build products. The default search is `src/lean/.lake/packages` when present, otherwise `$XDG_CACHE_HOME/absolute-shtuka/lean-deps/` followed by the SHA-256 of the manifest. If `XDG_CACHE_HOME` is unset the base is `$HOME/.cache`. An explicitly selected missing directory fails. A fresh unpacking includes the article proof sources and the lock, without the dependency checkouts. `LEAN_NUM_THREADS` defaults to 5. The two replay paths run in sequence unless `SHTUKA_PARALLEL=1` is set.

## Read the formal report

Each verification prints its own run directory under `$XDG_CACHE_HOME/absolute-shtuka/beyond-fixed-marks/runs/`. Keep that directory. The terminal report must match `formal-verification.txt`, saved next to `stages.tsv`. Each stage log has an exit status and digest. In `checks/` each recorded operation has a run identity, a result, a reason and a checksum. Outputs with separate files also have their own digests.

- **PASS** applies to the named check. Source scans detect forbidden constructs and verify the inventory. They cannot confirm a proof. Formal confirmation additionally requires the clean build, controls, individual checks, two audits and two completed fresh replays.
- **FAIL** gives a reason and evidence. Inspect the named stage log, `proofs.log` and the relevant log under `lean/`. An interrupted check differs from a check that never began. If the reporter itself fails, preserve `report-errors.log` and the raw stage table.
- **SKIP** records the mode or failed prerequisite. Passing the numerical and browser tests with `--quick` still leaves formal verification skipped.

The [proof guide](../src/lean/README.md) gives the two roots and their sizes. Compare `lean/proof-inputs.sha256`, `version.log`, `build.log`, `diagnostics.tsv`, `revisions.tsv` and `controls.log` under `lean/`. The root-specific evidence is in `lean/core/` and `lean/reader/`. Inspect each `exits.tsv` there and the one under `lean/`. The nine command records cover the version check, build, controls and three commands for each root. A started replay is insufficient. A successful run checks the module closure, transitive dependencies, declarations, indexed statements, axiom reports, log identities, process completion and unchanged inputs. The kernel allows the stated foundations of propositional extensionality, classical choice and quotient soundness. An independent mathematical reader must decide whether the formal statements express the claims in the text.

[Source inventory](lean/sources.tsv) · [Theorem index](../src/lean/results.csv) · [Declaration audit](lean/Audit.lean) · [Rejection controls](lean/negative_tests.py) · [Report validation](../src/formal_report.py) · [Isolated report tests](test_formal_report.py)

The negative controls distinguish weak and strict endpoints, fresh and repeated names, both directions of a length, the cleaned and uncleaned target, a single shift and arbitrary shifts, rebuilding, target balance and a change of quotient. They also check missing modules, admissions, unproved axioms, unsafe and partial code and native evaluation shortcuts. Deliberate bad declarations occur in temporary test files. The isolated report tests use synthetic records and cannot certify a theorem.

## Calculate one instance

Use the [finite observer](../src/python/observe.py) directly from the article root.

```bash
python3 -IB src/python/observe.py cut 1/2 1/2 2
python3 -IB src/python/observe.py window 1/4 3/4 2
python3 -IB src/python/observe.py length 1 3 3
python3 -IB src/python/observe.py columns 0 1
python3 -IB src/python/observe.py escape 4
python3 -IB src/python/observe.py menu 3 2 9 81
```

| Inputs, in order | First useful result and change to try |
|---|---|
| `cut rank target rounds` | At the tie the first gaps are 1/4 and 9/16. Through round two the counts are 66 and 100. Change only the rank to 2/3. Both rules now predict coverage. |
| `window low high rows` | Width 1 fails with low response 7/16. The command prints accepted rows. Width 2 with count 4 gives low response 14911/65536 and high gap 2401/65536. Next comes width 3. |
| `length a b stop` | The row at 3 attains 2. Stop at 2 to get 1. |
| `columns base ceiling` | The shapes are (base + 1, base + 1) and (base + 2, base). At base 0, ceiling 1, raw maxima are 0 and 1/2. The unavoidable Y charge is 1/2. [Correct the row](../dashboard.html#ceiling) before subtracting. |
| `escape last` | Line 4 shows size 1/64, reservation 1/16, cumulative reservation 15/16 and bounds 1/160 and 1/16 on the infinite cost above level four. Reservations can exceed actual nested costs. |
| `menu prime entries…` | With 2, 9 and 81 the cap is 4. Both gcds at 243 are 243. At 729 the gcds are 243 and 729. Omit 81 and the first separator becomes 81. |

Fractions are exact. Use integers or fractions with at most six digits per part and reduced numerator and denominator through 100. The cut lies strictly between zero and one. Ranks and ordered window endpoints lie in [0,1]. Supply 1–4 rounds or 1–6 window rows. A conservative 12,000-bit product budget can stop the calculator. Ruler inputs run from 0 to 100, column parameters from 0 to 20 and patch counts from 1 to 100. Menus allow a prime up to 97 and at most 16 signed nonzero entries of magnitude through 1,000,000. As a rejection test, `python3 -IB src/python/observe.py menu 3 2 0` should exit 2. A size limit is a property of this implementation, not a mathematical impossibility.

## Independent data checks

The [Python reference](../src/python/reference.py) calculates expected numeric rows. [Rust](../src/rust/README.md) computes the finite controls independently and must reproduce the [CSV files](fixtures) byte for byte. Every row is checked, in order, with no numerical tolerance. Each table has a header excluded from the counts.

| Table | Rows | Range and quantity |
|---|---:|---|
| [grids](fixtures/grids.csv) | 363 | Alphabet 2–6, all success counts, widths 1–4, 0–4 blocks, at most 20,000 assignments. Count failures. |
| [lengths](fixtures/lengths.csv) | 675 | Primes 2, 3, 5. All ticks through each depth 0–4, both costs, shortfall and two-sided error allowance. |
| [profiles](fixtures/profiles.csv) | 13,275 | Same primes, heights 0–4, every ceiling through that height and all ordered pairs of two-column shapes. Charges and best differences count **half-units**. Divide by two for the displayed costs. |
| [patches](fixtures/patches.csv) | 88 | Last step 1–8. Every ceiling through that step. Nested = 1 means the same left edge, 0 means unused ground. Divide the last three counts by `columns` for areas. |
| [depth](fixtures/depth.csv) | 7,203 | Primes 2, 3, 5, all two-by-two matrices on entries −3 through 3, three depth layers. |
| [interval](fixtures/interval.csv) | 35,970 | Primes 2, 3, 5, 7. All matrices on residue representatives and four additional matrices per prime, with the prescribed source labels at depth two. |
| [extension](fixtures/extension.csv) | 1,792 | Four coefficient labels, all 256 matrices, seven sources. Compare the images for two coefficient actions. |
| [arithmetic](fixtures/arithmetic.csv) | 65,876 | All pairs of labels with 1, 2, 3, 4 or 8 bits. Compare different operations on the same labels. |
| [powers](fixtures/powers.csv) | 11,051 | Primes 2, 3, 5, 7, 11, 13, positive powers up to 32,768, multipliers −128 to 128. |
| [rows](fixtures/rows.csv) | 11,720 | Every subgroup, row and divisor of the modulus for moduli 2, 3, 4, 5, 7 and 8. |
| [matrix](fixtures/matrix.csv) | 29,576 | Primes 2, 3, 5, 7. All matrices with two rows and two columns, all target subspaces. |
| [scalar](fixtures/scalar.csv) | 976 | Same four primes, exponents 1–4, multipliers −30 to 30. |
| [flags](fixtures/flags.csv) | 3,655 | Primes 2, 3, 5, 7, 11. All six entries in −1, 0, 1 and two special patterns per prime. |
| [cyclic](fixtures/cyclic.csv) | 500 | Same five primes, depths 1–4, multipliers −12 to 12 and an auxiliary prime distinct from the first. |
| [identity](fixtures/identity.csv) | 6,750 | Same parameters with every pair of depths between zero and the chosen depth. |
| [support](fixtures/support.csv) | 500 | Same ranges as cyclic. Compare total and visible image counts. |

Total **189,970**. The tables on ambient clocks, matrix and layer operations, coefficient choices and finite supports check arithmetic used for comparison with earlier results. A finite control cannot establish an infinite join, a universal reconstruction or the cardinal obstruction.

## Focused checks

```bash
python3 -IB src/python/reference.py --python-only
python3 -IB visualizations/dashboard.py
python3 -IB tests/lean/verify.py --sources
```

These commands compare Python with the fixtures, check the [offline bundle](../dashboard.html) and scan proof sources. They omit the fresh Rust comparison, browser execution, Lean build and replays. See [native commands](../src/rust/README.md) and [Lab experiments](../visualizations/README.md). With the test environment selected, the following reads the actual offline page and exercises [browser](test_dashboard.py) and [report](test_formal_report.py) controls.

```bash
"$SHTUKA_PYTHON" -IBm pytest -q -p no:cacheprovider tests/test_dashboard.py tests/test_formal_report.py
```

For the full set including the [observer tests](test_observers.py) use the driver so the release-mode binary and test environment are ready.
