# Independent finite controls

**Website** <https://vasja34.github.io/preprints/math-pure/hidden-dimension/>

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

For three levels `forests` combines eight rooted components and records the minimum cost per six-count input for one to ten nodes. Python enumerates compositions, checks capacities and uses the excess formula. The comparison matches all 2,141 records, including their integer costs. Zero is a valid cost. An empty input is excluded.

The Python suite separately checks 3,082 tree arrays through six levels, sharp rational examples, bases over fields with two and three elements, the 13 and 997 examples, the additive construction, cutoff certificates through fourteen levels and rank calculations through W = 512. For the stability bound [the transport calculation](../python/stability.py) checks all 3,026 negative-score trees in this range. See [the arithmetic](../python/reference.py) and [the proof supplements](../notes/combinatorics.md).
