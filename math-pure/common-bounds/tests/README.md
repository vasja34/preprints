# Reproducing the checks

**Website** <https://vasja34.github.io/preprints/math-pure/common-bounds/>

Start in the unzipped **common-bounds** directory. Use Bash and GNU tools on Linux with a writable cache outside the article. No server is required. Keep Python assertions enabled. Allow enough space for new build products. The programs create a distinct run directory and leave the reader files untouched.

| Goal | Command | Successful result |
|---|---|---|
| Recalculate the examples with Python | `python3 -IB src/python/reference.py` | `522 records, sha256` |
| Rebuild the page in memory and compare bytes | `python3 -IB visualizations/dashboard.py` | `Verified dashboard.html` with a digest |
| Check proof source hashes and both closures | `python3 -IB tests/lean/verify.py --sources` | All indexed files present, imports closed |
| Check the Python, Rust, browser and reporting controls | `bash src/verify_results.sh --quick` | Stages pass, formal verification explicitly skipped |
| Clean build and both fresh Lean replays | `bash src/verify_results.sh --lean` | `FORMAL VERIFICATION PASSED` for indexed statements |
| Run both groups | `bash src/verify_results.sh` | All stages pass, two replay logs and saved report |

Add `--offline` to a driver command to require local packages. A missing dependency is an error. The native comparison is exact. The lab also displays rounded decimals. Its map checks these to within 5.01 × 10⁻⁸ and compares the identifying regions exactly.

## Tools

* Use Python 3.11 or later with `venv` and pip. The reference program uses the standard library. The browser checks use the exact versions in [requirements.txt](requirements.txt), including Playwright and pytest. A regular run creates its test environment if needed. For a reusable environment set `SHTUKA_PYTHON` to its absolute interpreter path. Install Chromium or set `CHROMIUM` to the executable. Without a system browser the regular driver can install Playwright Chromium. Browser tests run offline.
* Use a Rust toolchain supporting edition 2024 with Cargo, rustfmt and Clippy. [Native commands and limits](../src/rust/README.md) describe the calculations. The driver uses an isolated target directory. No third-party crates are required.
* For the full and Lean modes, install Lean 4.37.1 via Elan, including Lake and leanchecker. Use Git and the exact revisions in [the manifest](../src/lean/lake-manifest.json). The lock pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Allow network access on an initial setup or supply the dependency checkouts in advance. No previously compiled article objects are used.

A reusable Python setup on a machine with Chromium is

```bash
python3 -m venv "$HOME/.local/share/absolute-shtuka/paper-tests"
export SHTUKA_PYTHON="$HOME/.local/share/absolute-shtuka/paper-tests/bin/python"
"$SHTUKA_PYTHON" -m pip install -r tests/requirements.txt
bash src/verify_results.sh --quick --offline
```

For a fully offline proof run, `SHTUKA_PACKAGES` can name a directory containing one clean Git checkout per package, with its package name as subdirectory and HEAD equal to the locked revision. Also prepare dependency build objects in those checkouts for fast reuse. With no override the driver checks `src/lean/.lake/packages` and then `$XDG_CACHE_HOME/absolute-shtuka/lean-deps/<sha256 of lake-manifest.json>`. The cache base defaults to `$HOME/.cache`. The Lean toolchain must already be available.

## Reading one receipt

Open the **Run directory** printed on the first line. Its `stages.tsv` records the exit, elapsed time and log checksum of each executed stage. `formal-verification.txt` contains the terminal report. Each PASS relies on a completed, evidenced check. For a FAIL start with the named diagnostic and the matching stage log. The exit is nonzero and evidence up to the failure is retained. A SKIP gives the reason, including quick mode and incomplete prerequisites. Missing evidence never counts as a pass.

1. `sources.log` and `checks/` cover source hashes and prohibited constructs. This step cannot check proof terms.
2. In a full run inspect `proofs.log` and `lean/build.log`. `lean/controls.log` includes an accepted control and rejection of necessity in place of equivalence, the first chord in place of the exact value, an unclosed goal, missing declarations, hidden assumptions and untrusted evaluation. Intentionally invalid snippets are confined to temporary test modules.
3. In each of `lean/core` and `lean/reader`, compare `modules.txt`, `declarations.tsv`, `audit.log`, `statements.log`, `axioms.tsv` and `replay.log` with the [proof index](../src/lean/results.csv). The only allowed foundations are `propext`, `Classical.choice` and `Quot.sound`. Type and origin are checked. Each root is freshly replayed. The reader root imports the mathematical core and adds separate exercises.
4. For the remaining stages see `dashboard.log`, `rust.log`, `reference.log`, `tests.log` and `tests.xml`. [Reader Lab checks](../visualizations/README.md) and [formal scope](../src/lean/README.md) explain the distinction between examples, general results and the boundary of the replay.

## Finite targets

The first three lines from [the Python reference](../src/python/reference.py) give the costs of the first two chords, a grid with zero residual but a nonzero allowance, two negative rectangle masses and the three powers in the map. The 522 records from Python and Rust must agree byte for byte. See [the record groups](../src/rust/README.md). The digest of the stream is `6086043a684c2623e458af0d526e5cb833fcb2dbc7dd073b4a57b40a0d3b1201`.

[Mathematical tests](test_bounds.py) include malformed inputs, exact interval enclosures and changes of sampling schedule. [Browser tests](test_dashboard.py) revisit every sixteenth pair, match all 24 search paths with the independent Python decoder and check the three matching equations at five widths for each type of test. A reading outside the permitted noise range suppresses the second-batch guarantee. The bad result at the origin after a uniform downward shift is intentional.

The two-bound experiment checks 961 pairs of increases in half units. Of these 496 are possible and 31 minimize the sum. The Python test moves 512 bins directly for each of those 31 cases. At both endpoints and at the equal split it compares 262,144 positive prefix pairs per case against the one-cut formulas. A separate check uses 31 rational scales to compare the three prices. These calculations are independent of the 522-record Rust comparison.

The tests exercise finite cases. Limits, extremality and the exact quantifier order require the proofs and the [statement index](../src/lean/results.csv).
