# Independent finite control

**Website** <https://vasja34.github.io/preprints/math-biology/observed-together/>

Run from this folder with stable Rust supporting edition 2024. There are no third-party crates. Direct build products outside the reader folder.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo test --release --locked --offline
```

[The library](src/lib.rs) reads the 27 supplied rows from [tables.tsv](../python/tables.tsv). Each input is 64 ordered addresses. The output contains eight ranks per identifier, followed by the number of distinct three-single reports among the 45,760 populations of exactly three copies, including repetitions. The first test compares all 27 lines with [counts.csv](../python/counts.csv) byte for byte. Two further tests exercise invalid tables and a constant reply function.

The native version groups incidence rows as sets of 64 addresses and performs elimination modulo 65,537. It separately keys each triple by nine sorted reply bytes, one block per start. [Python](../python/reference.py) uses rational column elimination and a separate enumeration. The two calculations share the public input and comparison convention. No floating point tolerance is used. Full rank modulo a prime implies full rank over the rationals. Deficient modular rank alone would leave the question open. Explicit exchanges in the [price proof](../../observed-together.pdf#page=8) establish failure.
