# Reproduction

**Website** <https://vasja34.github.io/preprints/math-pure/smith-layers/>

Use Linux with Bash, Python 3.12 or newer, venv, Git, a recent stable Rust with Cargo, rustfmt and Clippy, Elan with the compiler in [lean-toolchain](../src/lean/lean-toolchain), Lake and Chromium. The driver uses the versions in [requirements.txt](requirements.txt), the Cargo lock and the Lean manifest. No TeX installation is needed. Run from the extracted folder root.

```bash
bash src/verify_results.sh
bash src/verify_results.sh --quick
bash src/verify_results.sh --lean
```

The first command suffices for a complete run. Each invocation uses a fresh directory under ${XDG_CACHE_HOME:-$HOME/.cache}/absolute-shtuka/smith-layers/runs. Inspect formal-verification.txt beside stages.tsv, tests.xml for the reader suite and the lean subdirectory for formal logs. A failing stage gives a nonzero exit. The quick route skips formal replay. The Lean-only route skips browser and computational tests.

For offline use, supply --offline. Set SHTUKA_PYTHON to an absolute Python executable with the locked packages and CHROMIUM to the browser executable when needed. Set SHTUKA_PACKAGES to the directory of clean pinned dependency Git checkouts with their build caches, or use the cache under absolute-shtuka/lean-deps named by the manifest SHA-256. With network access the default driver can provision missing Python packages, a browser and the locked Lean dependencies.

The dashboard tests check hand calculations, rejected inputs, Back and Forward, script failure, narrow layouts, print visibility and navigation. Reporter tests exercise deliberate failures on temporary copies. The [finite tables](data/) give 127 reduced lists, 24 dense records, 24 lifts, 24 pairs of pin indices and 78,125 signed arrays. The two −1 fields at weight five in dense.csv mark values unavailable in the original run. Rust prints their new direct values. The separate Python computation uses exact integers and no third-party libraries.

```bash
python3 -IB src/python/reference.py
python3 -IB visualizations/dashboard.py
```

Each PASS in the report refers to a completed operation. Follow its recorded log or JSON file in the checks directory. A FAIL points to the cause and available evidence. A SKIP identifies the selected mode or a failed prerequisite. Preserve the partial report if a command fails. The accepted foundations are propext, Classical.choice and Quot.sound. The proof input digest, module inventory, declaration tables, per-declaration axioms, diagnostics, exit records and fresh replay logs let a reader distinguish clean elaboration from source-only checks. The two statement logs show the exact hypotheses.

## Reading a formal run

The two roots have 1,265 and 1,283 modules. Each closure includes the same 1,098 inherited sources. Only the 1,808 declarations listed in the [article index](../src/lean/results.csv) count as article entries. The [proof guide](../src/lean/README.md) explains the hypotheses. The source register pins each file. The checker classifies diagnostics only at their locations in the inherited Foundations libraries. A warning from the article, an unclassified diagnostic or a proof admission fails verification. See lean/diagnostics.tsv for the actual record.

The driver clears external Lean search paths for the build. It never uses a previously built article object. Only the locked package checkouts and their dependencies may be reused. The two fresh replays run sequentially by default. The run directory retains failures as well as successes. A full check requires both replays to finish. A successful quick check reports formal verification as skipped.
