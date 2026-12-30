# Independent grid control

**Website** <https://vasja34.github.io/preprints/math-physics/two-standard-calibration/>

This Rust 2024 crate has no third-party dependencies. It walks the rotation in pairs of signed integers, subtracts unit intervals as needed and sorts with an exact comparison. The eleven supported indices are 0 through 10. Out-of-range indices return `None`. Coefficients of the visited nodes have absolute values below 8200. Even the scaled comparison of a gap with 3/(2q) has coefficients below 190 million, so the squares and their doubles fit signed 64-bit arithmetic. Overflow checking remains on in release builds.

Run from the extracted directory with Rust, Cargo, rustfmt and Clippy.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo test --manifest-path src/rust/Cargo.toml --release --locked --offline
cargo run --manifest-path src/rust/Cargo.toml --release --locked --offline
python3 -IB src/python/reference.py "$CARGO_TARGET_DIR/release/two-standard-calibration-controls"
```

Each line contains p, q, observed cost, allowed cost, a and b. The maximum gap is a + b√2. Python independently uses integer square roots, a permutation of residues and the telescoping cost. It rejects any difference in the six integers. The last line must be `8119 5741 13858 17221 -4756 3363`.
