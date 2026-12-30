# Reproduce the cubic experiments

**Website** <https://vasja34.github.io/preprints/math-pure/cubic-lifts/>

Start in the extracted `cubic-lifts` directory. The [paper](../cubic-lifts.pdf#page=16), [companion](../cubic-lifts-companion.pdf#page=6) and [Lab](../dashboard.html) can be read offline. The following commands need only Python's standard library.

```bash
python3 -IB src/python/practice.py 41 2 1 1 auto 145=41 814=41
python3 -IB src/python/practice.py 41 2 1 1 auto 186=41 814=41
```

Expect `(42, 83)` and `(616, 1)`. Enter the prime, depth, two known residues, then a slope or `auto`. Each remaining argument sets one power coefficient. Omitted entries vanish. A full forward comparison precedes the answer. Exit 2 means invalid parameters, 3 means no usable pair, 4 means inconsistency.

Try these **expected failures** separately.

```bash
python3 -IB src/python/practice.py 37 2 0 9 auto
python3 -IB src/python/practice.py 5 2 1 1 1 3=5 11=5 12=5
```

The second record needs `17=5` in place of `12=5`. Repairing it gives `(16, 21)`. The decoder allocates arrays proportional to the modulus.

## Requirements and run modes

The tested system uses 64-bit GNU/Linux, Bash, GNU coreutils, Git, Python 3.12.3 with venv and pip, a system linker, Rust and Cargo 1.96.1 with rustfmt and Clippy, and Chromium 159. The [Rust crate](../src/rust/README.md) uses the standard library. The [Python requirements](requirements.txt) pin the browser and test packages. No TeX installation is needed.

Use Lean 4.37.1 with Lake and `leanchecker`. Elan selects the compiler from [lean-toolchain](../src/lean/lean-toolchain). The [lockfile](../src/lean/lake-manifest.json) pins Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and all dependencies. Allow space for the first dependency build.

Choose one command for your purpose.

```bash
bash src/verify_results.sh
bash src/verify_results.sh --quick
bash src/verify_results.sh --lean
```

- The default checks sources, Python packages, HTML regeneration, Rust, reference computations and tests. A clean Lean build, controls, statement inspections, transitive audits and two fresh kernel replays follow.
- `--quick` runs the non-compiling proof checks and the calculations and tests. Success ends in `FORMAL VERIFICATION SKIPPED (--quick)`.
- `--lean` checks only the formal project. Only the full and proof-only modes can finish with `FORMAL VERIFICATION PASSED`.
- Add `--offline` to any command to require installed tools and cached dependencies. Missing requirements cause failure. Keep all run output outside the article.

The default online calculation path can install pinned Python packages in a fresh environment and fetch a Chromium build. To prepare a reusable interpreter for offline checks, use

```bash
python3 -m venv "$HOME/.local/share/cubic-lifts-tests"
export SHTUKA_PYTHON="$HOME/.local/share/cubic-lifts-tests/bin/python"
"$SHTUKA_PYTHON" -m pip install -r tests/requirements.txt
export CHROMIUM="$(command -v chromium)"
bash src/verify_results.sh --quick --offline
```

Set `SHTUKA_PACKAGES` to the absolute path of a directory with clean, built Git checkouts named as in the lockfile. The default choices are `src/lean/.lake/packages` or the folder named after the lockfile SHA-256 in `$XDG_CACHE_HOME/absolute-shtuka/lean-deps`. The cache base defaults to `$HOME/.cache`. On a first online run Lake can fetch missing packages into the temporary project. With prepared dependencies use `bash src/verify_results.sh --offline`. The article modules always build from source on the formal path.

## What each check measures

| Check | Expected result and boundary |
|---|---|
| [References](../src/python/reference.py) | Exact byte comparisons against [pairs](data/pairs.csv), [density](data/density.csv), [coverage](data/coverage.csv), [lifts](data/lifts.csv) and [examples](data/examples.csv). Rust independently reproduces pairs, density and examples. |
| [Census](../src/python/census.py) | 93 primes from 5 through 499. For the 83 from 41, exactly 7,008,920 smooth ordered models, 42,916 scaling orbits, 43,508 slots including 332 singular slots and 353,212 contact triples. |
| [Regeneration](../src/python/certificate.py) | Fourteen Lean witness modules identical byte for byte. The proof checks distinct abscissae. The independent computation checks ordinarity of the supplied witnesses too. |
| [Profile controls](../src/python/profiles.py) | Twelve lift trials, 1,406 primitive directions up to unit scaling at 37², all 161,051 quintic lifts at depth two at 11 and three failures of rank sufficiency. |
| [Cubic tests](test_cubics.py) | Small exhaustive direction classes, flexes, binary and parity rules, horizontal control, lost phase, deeper digits, bad certificates and false replies. |
| [Distances](test_distance.py) | Two exact records at 41. Six separate direct complex enumerations at small primes with absolute tolerance `1e-10`. The proof uses exact identities. |
| [Browser](test_dashboard.py) | Hand and fresh records, rejection, navigation, narrow screens, failed initialization, script-free and print routes. |
| [Reports](test_formal_report.py) | Missing, duplicated or inconsistent evidence and controls on success messages. |

For a focused browser check use `"$SHTUKA_PYTHON" -IBm pytest -p no:cacheprovider -q tests/test_dashboard.py`. It omits the reference calculation and formal proofs.

## Reading a run

The command prints an absolute run directory under `$XDG_CACHE_HOME/absolute-shtuka/cubic-lifts/runs`. In it `formal-verification.txt` contains the final report printed in the terminal. `stages.tsv` records stage order, status, seconds, exit, log SHA-256 and run identity. A failed run exits nonzero with `FORMAL VERIFICATION FAILED` and preserves partial output. If the reporter fails, inspect `report-errors.log` and the stage records.

- A PASS identifies the operation and measured evidence. A FAIL points to the diagnostic and log. A SKIP identifies the chosen mode or earlier failed requirement. Incomplete evidence cannot establish success.
- The `checks` directory separates source reading, admissions, new assumptions, trust shortcuts, unsafe or partial declarations, imports and later operations.
- Under `lean` inspect `proof-inputs.sha256`, `version.log`, `build.log`, `diagnostics.tsv`, `revisions.tsv`, `controls.log` and `exits.tsv`. The final comparison checks that proof inputs stayed fixed.
- Each of `lean/core` and `lean/reader` has its own `modules.txt`, `declarations.tsv`, `audit.log`, `statements.log`, `axioms.tsv`, `replay.log` and `exits.tsv`. Check the three exits and log hashes per root. A replay start alone is insufficient.
- The [proof guide](../src/lean/README.md) and [index](../src/lean/results.csv) distinguish 716 named entries from 518 theorem-kind entries. Only `propext`, `Classical.choice` and `Quot.sound` are permitted foundations.

The kernel checks the elaborated statements. Independent reading must establish their mathematical meaning and the accuracy of the prose. The checks make no claim of historical priority.

## One rounded complex sample

```bash
python3 -IB src/python/nearest.py 41 2 1 1 13 -2.20 -13.47
```

The last two arguments are the real and imaginary parts of the unnormalized sample. For the slope chart, [nearest.py](../src/python/nearest.py) simulates the public reference, obtains the two class sums and tests 41 projection scores followed by 82 squared distances. The winning row and tick are 3 and 9. The heights are 842 and 1593, the lift is (124, 821), and the distance rounds to 0.004697. At the origin any orientation is allowed. On exact ties the mathematical rule permits either answer. The program compares machine values and uses the smallest indices for equal final scores.

The demonstration takes an integer tilt and least residues at a smooth short equation with exactly two reduced contacts, both ordinary with distinct abscissae. It limits q to 200,000 and each sample component to absolute value at most 10¹⁰⁰. Calibration uses O(q) space. The implementation stores O(h) directions and ticks. [Tests](test_nearest.py) compare all direct sums on five grids to absolute tolerance 1e−10 and test deliberately perturbed scores. This empirical check does not certify binary64 errors or settle a close tie. The theorem concerns independently bounded errors in the scores.
