# Uniform-copy control

**Website** <https://vasja34.github.io/preprints/math-physics/borrowing-entanglement/>

Run from the extracted folder with Cargo, rustfmt and Clippy. The crate uses Rust 2024 and the standard library. The comparison was developed with rustc 1.96.1. The binary takes no arguments and writes CSV to standard output.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo test --manifest-path src/rust/Cargo.toml --release --locked --offline
cargo run --manifest-path src/rust/Cargo.toml --release --locked --offline > "$CARGO_TARGET_DIR/weights.csv"
```

[The grid](src/main.rs) combines thirteen exponents from 2 through 22, four families and copy counts 2, 3, 4, 5, 7 and 10. For rank 2^k, method 0 is flat, 1 harmonic, 2 an unshifted sine and 3 the shifted sine. There are 312 rows after the header. [The library](src/lib.rs) obtains the repeated side for zero-based position i from parent floor(i/q), compensating the sum and the product roundoff. It avoids storing a q-fold array.

Compare `raw_dot` with `best_dot` after sorting, `delta` with the Euclidean error, `bound` with the overlap angle divided by 2π and `scaled` with the distance times log(n)/(π log(q)). Compare `peak` with the largest normalized side. These are floating-point diagnostics for uniform targets. The best ordering of a given list need not be the best choice of list.

[The Python check](../python/controls.py) compares every row to [the reference grid](../../tests/data/weights.csv) within 3 × 10⁻¹² and explicitly forms the repeated vector for 216 small cases within 2 × 10⁻¹² in distance. Use [the verification driver](../../tests/README.md) to run both paths.
