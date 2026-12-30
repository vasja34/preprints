# Python Reference (`src/python/`)

**Website** <https://vasja34.github.io/preprints/math-pure/cache-barriers/>

Standard-library Python 3 implementation independently reproducing all seven control families and eight primary worked witnesses of **Breaking Linear Cache Barriers: Nonlinear Sliding Counters, Dual Phase Filters, and Montgomery Content for Integer Factorization in an Absolute Shtuka**.

- `reference.py`: verifies every numerical claim against `controls.csv` and, when invoked with the compiled `cache-barriers-controls` Rust binary path, enforces exact bit-for-bit JSON equality between Rust and Python.
- `controls.csv`: pinned tabular reference values for all 61 scalar and vector control metrics.

```bash
python3 -IB src/python/reference.py
```
