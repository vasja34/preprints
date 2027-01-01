# Verification guide

**Website** <https://vasja34.github.io/preprints/math-pure/octahedral-orbits/>

Use Bash, GNU core utilities, Git and Python 3.11 or later on Linux. Keep the extracted directory name `octahedral-orbits` since the formal report uses it as its identifier. In the article directory run the commands below. The default command runs both the reader tests and the full formal checks. It can download dependencies. The article directory stays unchanged.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh --lean
bash src/verify_results.sh
```

The quick suite needs the exact versions in [requirements.txt](requirements.txt) and Chromium capable of running headlessly. By default the driver creates a temporary virtual environment and uses installed Chromium or installs the Playwright browser. The browser tests run offline on local files. The formal suite requires Elan and the [specified toolchain](../src/lean/lean-toolchain). The manifest fixes nine packages. Real-time kernel replays can take several minutes each.

## Preparing an offline run

While connected, prepare dependencies in a separate environment. An existing clean cache matching all pinned Git revisions can be reused by setting `SHTUKA_PACKAGES` to the absolute directory containing the package checkouts.

```bash
python3 -m venv "$HOME/.venvs/octahedral"
export SHTUKA_PYTHON="$HOME/.venvs/octahedral/bin/python"
"$SHTUKA_PYTHON" -m pip install -r tests/requirements.txt
"$SHTUKA_PYTHON" -m playwright install chromium
(cd src/lean && lake exe cache get)
bash src/verify_results.sh --offline
```

For a system browser set `CHROMIUM` to the executable path. The offline option requires the installed tools. Set `SHTUKA_PARALLEL=1` only if there is memory for two simultaneous Lean replays. The default runs them sequentially.

## Independent calculations

```bash
python3 -IB src/python/reference.py 11 13 19 43 173 283
python3 -IB src/python/gram.py
python3 -IB src/python/matrix_probe.py
python3 -IB visualizations/figures.py
python3 -IB visualizations/dashboard.py
```

The first command uses Euler's criterion and normalized quaternion products. The survivor counts after the first two restrictions are 4, 3 and 2 for roots of 3, 5 and −7 respectively. All finish at zero. [The integral check](test_certificates.py) computes the three norm rows, the hits and the survivor counts in each quadratic order, checking the pivots and the gcd of minor norms before specialization. The tests also enumerate square remainders and check both signs for all eligible primes up to 1000. Integer arithmetic gives 25,920 Gram records and 8,676 retained, with exact frequencies in [gram.json](data/gram.json). The matrix control works independently with two by two matrices, searching the incident stabilizers for primes 11, 13, 19, 29, 43 and 173. Compare [matrix.jsonl](data/matrix.jsonl) byte for byte. These are deterministic checks with no numerical tolerance. Neither a successful search nor an empty finite search proves the all-prime statement.

## Reading a result

The run folder is under `$XDG_CACHE_HOME/absolute-shtuka/octahedral-orbits/runs` with the cache defaulting to `$HOME/.cache`. Read `formal-verification.txt` and `stages.tsv` together. Check the exit status and the named logs, including `tests.log` or `proofs.log`. Individual records in `checks` identify the attempted tests. A completed stage has a digest. A failed command exits nonzero and retains the partial report. SKIP can mean the requested mode omitted a stage or an earlier stage failed. Only a complete successful formal or default run confirms both replays. The result of `--quick` alone cannot do that.

The [declaration index](../src/lean/results.csv) covers the Lean articles and reader lemmas. [Control fixtures](lean/negative_tests.py) deliberately contain invalid declarations. They must be rejected and are never imported into the proof roots. The reporting tests additionally check inconsistent and missing evidence.
