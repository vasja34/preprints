# Counting by individual objects

**Website** <https://vasja34.github.io/preprints/math-SO/emergence-of-constants/>

From this directory, with a Rust 2024 toolchain including Clippy and rustfmt, run

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo test --locked --release --offline
printf '0 2 2 2\n0 3 2 2\n' | cargo run --quiet --locked --release --offline
```

Rows are `t u R k`. Output rows are `11 15 6 53` and `11 15 7 33`. The third field is the maximum price before taking its integer square root. The last field counts ordered lists. Zero in the input length slot requests window statistics only and emits a zero placeholder in the last field.

[The library](src/lib.rs) iterates coefficient pairs, computes the shifted price directly and propagates counts by exact expenditure. It does not call the Python row formulas or remaining-allowance recurrence. Both paths must agree exactly in [the comparison](../../tests/test_readings.py). There are no external crates.

Trace must be zero or one, the coefficient from 1 to 4,000,000 and the radius from 1 to 2,048. Collecting bins requires radius at most 107. The list control supports at most 1,025 bins and length 512, with checked unsigned 128-bit counts. Unsupported inputs and overflow fail. Use the arbitrary-precision Python calculation for the long examples in the paper.
