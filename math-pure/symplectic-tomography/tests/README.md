# Reproduce the results

**Website** <https://vasja34.github.io/preprints/math-pure/symplectic-tomography/>

Extract the whole archive. From the directory containing the [research paper](../symplectic-tomography.pdf), choose one command.

| Command | Scope |
|---|---|
| `bash src/verify_results.sh` | Run the complete calculation, document, browser and Lean checks below. |
| `bash src/verify_results.sh --quick` | Check the Lean source inventory, calculations, certificates, printed results and dashboard. Skip compilation of the Lean proofs and kernel replays. |
| `bash src/verify_results.sh --lean` | Build the proof library from source, inspect the declarations and run the controls and both fresh replays. |

The [driver](../src/verify_results.sh) works locally. No TeX installation is needed. There is no upload step. The first failure stops the run with a nonzero status. Keep the source tree unchanged during verification. The driver names a new run directory under `$XDG_CACHE_HOME/absolute-shtuka/symplectic-tomography/runs`. The cache base defaults to `$HOME/.cache`. It must be an absolute path outside the article tree. Build intermediates, environments and reports there are disposable. Save any reports you want to retain before clearing your cache.

## Prerequisites

Tested on x86-64 GNU/Linux with Bash, GNU coreutils, Git 2.43, Python 3.12.3 with venv and pip, Rust 1.96.1 with Cargo, rustfmt and Clippy, and Chromium 159. Install the [Lean toolchain](../src/lean/lean-toolchain) with Elan for proof checks. It supplies Lake and `leanchecker`. The exact direct and transitive revisions are in [lake-manifest.json](../src/lean/lake-manifest.json). The Mathlib dependency directory takes roughly 16 GiB here. Allow additional space for the toolchains, reports and any first build of dependencies. Replaying large imports needs several GiB of free memory. Replays run sequentially by default.

The first run may require internet access to obtain dependencies. The driver creates an isolated Python environment and installs the [pinned requirements](requirements.txt) unless `SHTUKA_PYTHON` specifies a ready interpreter. It uses `CHROMIUM` if specified, otherwise `chromium` on the path. If neither is available it asks Playwright to install Chromium under the run directory. The dashboard itself runs offline.

Append `--offline` to use already installed tools. Supply the pinned Python environment through `SHTUKA_PYTHON` or the active `python3` command, a local Chromium executable and the installed Lean toolchain. The dependency checkouts and compiled imports must already be available. Make sure that Elan can resolve the pinned version locally. For an isolated network test, disable external access at the operating system level as well.

- `SHTUKA_PACKAGES` may point to the directory containing all nine clean Git checkouts and their Lake caches. Otherwise the driver uses a populated `src/lean/.lake/packages` if available, then the directory named by the SHA-256 of the lockfile under `$XDG_CACHE_HOME/absolute-shtuka/lean-deps`. The setup checks all revisions and refuses dirty checkouts.
- `LEAN_NUM_THREADS` defaults to five. On a host with enough memory, `SHTUKA_PARALLEL=1` runs the two proof inspections and replays side by side. The default runs one root at a time. Avoid clearing the dependency cache while a build is in progress.

## What to look for

Read `stages.tsv` and the corresponding logs in the reported directory. Each requested stage must say `PASS`. The full run has ten preliminary stages and one proof stage. A quick run stops after the ten and records skipped verification. The [calculation tests](test_calculations.py), [observation tests](test_observations.py) and [browser tests](test_dashboard.py) use the built release-mode Rust binary and write `tests.xml`. The quick checks cover the following.

- Compare exact certificates with 44 integer directions, check two systems of units, recompute the inverses by direct elimination and compare every printed row with the data.
- Check 90 rational matrices exactly and 40 floating-point cases with maximum entry error below $10^{-10}$ for each of three reconstructions. Reject incompatible inputs and distinguish irrational intermediate values. See the [Python notes](../src/python/README.md).
- Compare the [exhaustive Rust enumeration](../src/rust/controls/README.md) and [closed formulas](../src/rust/README.md) with the displayed experiments. Test all 25 recipes, 81 grid points, eight sign cases and eight pair counts. The six-answer examples have four candidates each. The first final walk separates one set and gives a tie on the other.
- Check the two sets of eight dial sectors against dot products. Test both signed areas and every lean. Solve all eight envelopes, including every incorrect option. Compare each completed table and each walk with direct dot products and vector addition. For each grid point switch between perpendicular and tilted axes. Verify both plots from the projection equations, including the excluded rim.
- Recompute 193 points on each of two individual rank curves using the standard normal distribution. At both leans try every slider level at each of the three offered primes. Predict the joint answer, compare the three strips to direct sign tests and check that the first local readout occurs after the intersection is formed.
- Hold the two tips fixed while testing three third walks, including the constant second walk. Rebuild all eight dot product tables from the mixed examples and check the unasked sums. Run both routes on each tilted table, including deliberately incorrect guesses. Check the two paid answers on all three hidden cards.
- Compare both transforms of each four-pair seed with the printed list. Check each paid query, rejection and repeated root in the [rational energy reconstruction](../src/python/reconstruction.py).
- Verify PDF credits, page numbers, outlines, embedded fonts, local links, the printed labels in the [proof index](../src/lean/results.csv), browser controls, keyboard and touch operation, history, reset, static drawings and printing. Tests use Chromium offline. Different PDF viewers may request confirmation for local links.

## Formal checks

[check.py](lean/check.py) copies only the article sources into a new work directory, omits previous builds, checks the toolchain and builds the complete root. [verify.py](lean/verify.py) requires all 1,158 project modules, their exact hashes and the two expected import graphs. The 75 tomography modules supply 872 indexed declarations, each assigned to one inspection file. The other 1,083 modules supply the arithmetic construction and its foundations. The full audit and replay include these dependencies. The [proof guide](../src/lean/README.md) explains the hypotheses.

[Negative tests](lean/negative_tests.py) create disposable bad fixtures, including hidden assumptions, unfinished terms and native evaluation. They also try to use an insufficient lower bound, a different target, a false integer check, another marking and a theorem without its size condition. Two further tests try to take one away from the single-cut optimum on actual hidden tuples and to replace a rational intersection with a single cut. Rejection of these examples is part of the test. No fixture is imported by the article.

Under `lean/`, look for `proof-inputs.sha256`, `revisions.tsv`, `build.log`, `diagnostics.tsv` and `controls.log`. The adapted arithmetic dependencies under `Foundations` have 1,578 recorded diagnostics. The checker requires an exact match of file, line, column and category. These include linter suggestions, deprecations, class reducibility and exponent limits. Any warning in the tomography or witness modules or any unclassified diagnostic stops the check.

In each of `lean/core/` and `lean/reader/` check the declarations table, `audit.log`, `statements.log`, `axioms.tsv` and `replay.log`. Every executed Lean command must have status zero and a log digest in its corresponding `exits.tsv`. The two `leanchecker --fresh` calls cover the core and complete imports independently. They overlap. Adding their declaration counts would double count the core.

The checks allow only `propext`, `Classical.choice` and `Quot.sound` from Init. The auditor checks the complete logical dependency closure and classifies compiler-generated runtime helpers separately. It rejects a logical dependency on an unsafe or partial definition. Mechanized proofs concern the stated mathematical objects. Numerical samples and browser tests check the separate implementations.

### Formal verification report

Each run prints **FORMAL VERIFICATION REPORT** and writes `formal-verification.txt` beside `stages.tsv`. `PASS` identifies a completed check. `FAIL` gives its diagnostic. `SKIP` explains why the check did not run. Find individual records under `checks/` and inspect the cited logs. A failed check or missing required evidence produces a nonzero exit. An abrupt process kill may leave only partial records.

Only a complete default or `--lean` run can issue **FORMAL VERIFICATION PASSED**. The driver validates nine exits and log digests, the input manifest and the two axiom tables against Lean output. See `lean/core/axioms.tsv` and `lean/reader/axioms.tsv` for declaration details. A successful `--quick` run reports **FORMAL VERIFICATION SKIPPED**. Its source scans cannot certify proof dependencies. Review the match between the formal statements and the paper separately.
