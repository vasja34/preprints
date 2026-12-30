# Independent finite controls

**Website** <https://vasja34.github.io/preprints/math-pure/copula-intervals/>

From the unzipped reader root, with Rust edition 2024, Cargo, rustfmt, Clippy, Bash and Python 3.11 or later, run

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
(
  cd src/rust &&
  cargo fmt --check &&
  cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings &&
  cargo build --release --locked --offline &&
  cargo test --release --locked --offline --workspace &&
  RUSTDOCFLAGS="-D warnings" cargo doc --release --locked --offline --no-deps
) &&
python3 -IB src/python/reference.py --compare "$CARGO_TARGET_DIR/release"
```

The crate uses only the standard library with overflow checks enabled in release mode. The binaries take no input files or arguments. The reference program starts them and checks their output with zero tolerance. Direct finite checks omit browser testing and formal replay. The [full driver](../../tests/README.md) includes both.

For orders 1 to 6, `intervals` grows alternating-sign rows and tests cumulative endpoint pairs. Python uses a bit representation of tables. At six the comparison gives 7,436 arrays, 7,517,457 narrow pairs, 2,605,042 with no permutation and zero of these satisfying the four rectangle inequalities. The seven-row witness excludes 5,040 permutations. See [the exact reference lines](../data/intervals.tsv).

For order seven `seven` grows pairs of rows with reachable column sets. Python joins two halves by their compatible boundaries. The programs agree on all eight encoded failures among 140,260,714 endpoint pairs of width at most one satisfying the four inequalities. For order 54 `visibility` sums rectangle contributions and propagates possible sets of occupied columns. None survive row 51. The independent Python parity test uses empty cells and a binary linear system.

Python also verifies all sixteen repairs, the two signed triples, 9,735 local crossings, 115 designated-reading lifts and the order-106 example with 32,160,241 rectangle checks and 60 scales. See [the reference calculation](../python/reference.py).
