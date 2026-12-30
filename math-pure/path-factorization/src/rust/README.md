# Independent relation control

**Website** <https://vasja34.github.io/preprints/math-pure/path-factorization/>

[The Rust library](src/lib.rs) works on the eight letters ordered by (S,U,V). It forms orbits of unordered pairs under the two flips and the swap. It adjoins the diagonal, takes unions of orbits and checks transitivity by equality of related rows. The Python control instead enumerates every set partition and checks the generators. Rust tests balance by row and column sums and counts erasures by multiplication. Python tests independence by conditional tables and lists individual outcomes.

Run in this directory with stable Rust supporting edition 2024 and Cargo. The crate uses only the standard library. Place build output outside the reader tree.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo test --release --locked --offline
cargo run --release --locked --offline
python3 -IB ../python/reference.py
```

Expect 14 tags, rules 0000, 0110, 1001, 1111 and 11 count rows. The row for seven auxiliary bits is 512, 0, 4, 508 in (S,T) order. The library rejects word lengths outside 1 through 24. The comparison covers 2 through 12. A deliberately nontransitive graph must fail. Neither enumerator constructs a point of the completed geometry.
