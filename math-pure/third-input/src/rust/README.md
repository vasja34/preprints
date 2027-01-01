# Exact native controls

**Website** <https://vasja34.github.io/preprints/math-pure/third-input/>

From the reader root use a fresh working directory. Rust uses the standard library with checked release arithmetic. The executable refuses to overwrite output files.

```bash
work=$(mktemp -d)
export CARGO_TARGET_DIR="$work/build"
cargo build --manifest-path src/rust/Cargo.toml --release --locked --offline
"$CARGO_TARGET_DIR/release/third-input-controls" > "$work/four.csv"
cmp "$work/four.csv" tests/fixtures/exhaustive.csv
(cd "$work" && "$CARGO_TARGET_DIR/release/third-input-controls" --tables)
cmp "$work/p2_rules.csv" tests/fixtures/p2_rules.csv
```

[Enumeration](src/main.rs) uses two bit planes for each matrix over the integers modulo four. It retains carries when multiplying lifts. It compares the reduced bases and lift residues across all admissible sizes. The [polynomials](src/square.rs) and [binary tree generator](src/returns.rs) handle the 23 examples. The output CSV files include terminal multiplicities, rules and the odd-prime blocks. The counts are specific to this input family. See [independent checks](../../tests/README.md).
