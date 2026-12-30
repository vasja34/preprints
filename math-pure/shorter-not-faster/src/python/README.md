# Python 3 Standard-Library Reference (`reference.py`)

**Website** <https://vasja34.github.io/preprints/math-pure/shorter-not-faster/>

Zero-dependency Python 3 reference script matching `src/rust` bit-for-bit across all seven deterministic control families and validating `controls.csv`.

## Usage

```bash
python3 -IB src/python/reference.py
python3 -IB src/python/reference.py /path/to/shorter-not-faster-controls
```

When passed the compiled Rust binary path, `reference.py` compares the canonical JSON outputs byte-for-byte and exits nonzero on any discrepancy.
