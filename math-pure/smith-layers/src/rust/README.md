# Integral controls

**Website** <https://vasja34.github.io/preprints/math-pure/smith-layers/>

Run from the extracted root with a writable scratch directory.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cd src/rust
cargo test --release --locked --offline
cargo run --release --locked --offline
```

The program reads data relative to this directory. Release arithmetic checks overflow. No external crate is needed. For weights 2 through 5 the dense matrix uses only subset tests. Euclidean Smith elimination, rank reduction and a second pivot pass after division by the prime are separate calculations. Missing-pair and duplicate-column tests compare the complete dense list to the reduced array and all small minors. Five scaled columns test the fixed-size family.

Above weight three one explicit minor bounds the index. Pascal residues modulo that bound and successive pivots at each of its prime powers recover the three factors without the formula. Decimal limbs retain the full shape counts. The signed test compares every digit word by two independent algorithms, exterior minors and Euclidean elimination. Each stored pin row is an arithmetic check on the supplied values. Another control builds 30 pairs of full pinned systems for cyclic examples and computes their indices directly. The Python reference uses unrestricted integer column reduction.
