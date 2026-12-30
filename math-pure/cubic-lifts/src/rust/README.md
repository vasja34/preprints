# Integer controls

**Website** <https://vasja34.github.io/preprints/math-pure/cubic-lifts/>

The crate uses Rust 2024 and the standard library. The release profile checks overflow. See [the manifest](Cargo.toml) and [lockfile](Cargo.lock). From this directory, with Cargo 1.96.1, rustfmt, Clippy and a system linker, run

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo test --release --locked --offline --workspace
RUSTDOCFLAGS="-D warnings" cargo doc --release --locked --offline --no-deps
cargo build --release --locked --offline
"$CARGO_TARGET_DIR/release/cubic-lifts-controls" pairs | cmp - ../../tests/data/pairs.csv
"$CARGO_TARGET_DIR/release/cubic-lifts-controls" density | cmp - ../../tests/data/density.csv
"$CARGO_TARGET_DIR/release/cubic-lifts-controls" examples | cmp - ../../tests/data/examples.csv
```

Each `cmp` succeeds silently for identical bytes. [The command line](src/main.rs) accepts exactly one mode and prints CSV. An invalid mode exits 2. The full [reader driver](../verify_results.sh) chooses a fresh target directory and also performs independent Python comparisons.

- `pairs` follows the exhaustive first-repetition test on squared slopes. For every smooth pair at each prime from 5 to 499 it asks whether two distinct ordinary contact abscissae occur at a nonzero slope. `-1,-1` indicates no first failure.
- `density` visits triples $(a,x,y)$, infers $b$, tracks the actual signs and counts **all** successful nonzero slopes. The [two traversals](src/lib.rs) yield 93 field rows each. [Python](../python/census.py) weights distinct scaling orbits, checks signs and inspects the certificate triples separately.
- `examples` compares full counts for the obstruction in all 1,406 primitive direction classes at 37² and checks the [quintic](src/quintic.rs) at 11² over all 161,051 parameter lifts. [The Python comparison](../python/profiles.py) includes a separate interpolation calculation.

All comparisons are exact. None extends the finite interval or proves the all-depth statements. For the analytic step and the verified finite implication see [the proof guide](../lean/README.md).
