# Reproducing the article

**Website** <https://vasja34.github.io/preprints/math-pure/smith-entropy/>

Extract the entire directory to a local disk. Open a shell beside the two PDFs, one level above this guide. The Lab itself needs only a modern browser. The verification driver uses a Linux environment with Bash, GNU coreutils, Git and Python. Python 3.12, Chromium, stable Rust with the 2024 edition, and Lean 4.37.1 form the reference setup.

## Select the check

| Command from the article root | Work performed |
|---|---|
| `bash src/verify_results.sh` | Source checks, pinned Python setup, dashboard, Rust, reference comparison, tests and formal verification |
| `bash src/verify_results.sh --quick` | The same finite checks, omitting the Lean build, audits and replays |
| `bash src/verify_results.sh --lean` | Formal verification including source checks. Omits the finite computations and browser tests. |
| `bash src/verify_results.sh --offline` | All stages with local dependencies. The offline option can also accompany either restricted mode. |

The commands write outside the paper folder. No account, remote computation or private research archive is required. The [driver](../src/verify_results.sh) prints a fresh run directory under `$XDG_CACHE_HOME/absolute-shtuka/smith-entropy/runs/`, using `$HOME/.cache` when the variable is unset. Use an absolute cache path with room for a fresh Lean build. An invalid command line or unwritable destination can prevent creation of a run directory.

## Tools

- For the full or quick command install Cargo, rustfmt and Clippy. The [crate](../src/rust/README.md) builds offline with its lockfile. The default driver provisions a temporary Python environment with [these exact packages](requirements.txt) when none is supplied. Install Python venv support. Set `SHTUKA_PYTHON` to an existing Python executable to use a prepared environment. The driver verifies each dependency version. Chromium can be on PATH or supplied as `CHROMIUM`. Otherwise in online mode Playwright can install its browser. Provide the browser's system libraries.
- For the full or Lean command install elan and the toolchain from [lean-toolchain](../src/lean/lean-toolchain). Lake uses the [manifest](../src/lean/lake-manifest.json). An online run can fetch missing sources. Offline, set `SHTUKA_PACKAGES` to a directory containing all nine pinned, clean Git checkouts, one per package name, with prepared dependency builds. The driver also recognizes `src/lean/.lake/packages` or a directory under `absolute-shtuka/lean-deps` in the cache named by the SHA-256 of the manifest. It copies the article sources into a fresh work directory, excluding project build files. Only the external dependency cache is eligible for reuse.
- For a prepared offline installation, set `SHTUKA_PYTHON`, `CHROMIUM` and `SHTUKA_PACKAGES` as needed before running. The offline driver will fail on missing requirements. It uses five Lean threads by default. `LEAN_NUM_THREADS` adjusts this. `SHTUKA_PARALLEL=1` permits the two root checks to run concurrently when memory allows.

## What to inspect

Start with `formal-verification.txt`. The same report appears in the terminal. Each PASS identifies a completed operation and its supporting files. FAIL gives the diagnosis and the most relevant log or record. SKIP gives a mode exclusion or a failed prerequisite. Errors after setup leave partial evidence, report failure and return a nonzero code. Use `stages.tsv` for stage order, elapsed seconds, exit codes and log hashes. For individual safeguards inspect `checks/`. A report that contradicts the recorded operations cannot certify the proofs.

- Successful quick checks end in `FORMAL VERIFICATION SKIPPED (--quick)`, even when all finite computations agree. A full or formal-only success requires `FORMAL VERIFICATION PASSED` and exit zero. A failed run ends in `FORMAL VERIFICATION FAILED`. Read the failure lines before the skipped operations.
- `sources.log` for the quick or full path checks modules and inventories. `dashboard.log` checks the standalone page against its sources. `rust.log` covers format, Clippy, release build, tests and documentation. The [Python reference](../src/python/reference.py) and [Rust control](../src/rust/src/lib.rs) must agree on 1025 output rows from 556 requests. Compare the sorted `reference.txt` and `native.txt` with `cmp reference.txt native.txt` inside the run directory. `requests.txt` keeps the original input order. `tests.log` and `tests.xml` cover [numerical examples](test_science.py), [browser interactions](test_dashboard.py) and [report safeguards](test_formal_report.py).
- `proofs.log` and `lean/proof-inputs.sha256` identify the proof run. Check `lean/build.log`, `diagnostics.tsv`, `revisions.tsv` and `controls.log` in the Lean evidence directory. [Negative controls](lean/negative_tests.py) include changes to the planar and unequal bounds, prime count, fixed cost, first index and second signed index, plus checks on the audit itself. An unexpected error is not a successful negative control.
- In both `lean/core/` and `lean/reader/` inspect `modules.txt`, `declarations.tsv`, `audit.log`, `statements.log`, `axioms.tsv`, `exits.tsv` and `replay.log`. The driver checks each indexed name and kind, audits dependencies and runs `leanchecker --fresh` on the corresponding root. It allows only `propext`, `Classical.choice` and `Quot.sound`. The two counts of 1,139 and 1,145 modules overlap. There are 474 and 34 separate indexed targets. The [proof map](../src/lean/results.csv) lists definitions as well as theorem entries.
- For correspondence read [the formal guide](../src/lean/README.md) and compare the statements to the [paper](../smith-entropy.pdf#page=16). The kernel verifies the encoded mathematics. Independently check the quantifiers, identity of the numerical witness, observation costs, and boundary hypotheses.

For a fast isolated comparison with Python and Cargo, run `python3 -IB src/python/reference.py`. Expect 487 lists with 2006 individual steps, 474 profiles, 163512 ordered comparisons, and 9724 short streams of replies. The mixed case gives 30976 with factors 7744 and 4. A direct run prints the summary. The public driver also stores the three row files.

## Interpreting the comparisons

The integer computations in [lattice.py](../src/python/lattice.py) use primitive dual forms in two bases and maximal-rank minors. The Rust program diagonalizes primal generators and puts back a saturated basis. The Python calculation also checks the price after clearing the rational coefficients in the log expression and comparing integers. The small calculations have no rounding tolerance. For visual approximations printed to six places in the Lab, allow half a unit in the last place plus 10⁻¹² for evaluation. Every pass decision on the diagonal uses the exact integer inequality.

For recovery, one side builds local shapes from a budget. The [other side](../src/python/layers.py) lists divisibility-ordered factors, constructs witnesses differing at a single address and compares every alternative. The 9724 streams are those of length zero to three over the six powers at B = 8 and one extra power, with three possible replies. Contradictions and repetitions count. These computations do not establish a new arithmetic realization.

## Scope of the proof report

A missing row, changed log, nonzero process exit or failed prerequisite must remain visible. Inspect failed attempts in their own run directories. A later run has its own identities. The report covers the shipped Lean statements and the checks named in it. Compare the meaning and use of those statements separately, especially the conditional comparison with the numerical absolute shtuka.
