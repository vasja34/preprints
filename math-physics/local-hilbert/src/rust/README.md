# Independent finite controls

**Website** <https://vasja34.github.io/preprints/math-physics/local-hilbert/>

The [library](src/lib.rs) and [command](src/main.rs) use stable Rust, edition 2024, a lockfile, release overflow checks and no external dependencies. Run these commands in this directory.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo build --release --locked --offline
cargo test --release --locked --offline --workspace
RUSTDOCFLAGS="-D warnings" cargo doc --release --locked --offline --no-deps
"$CARGO_TARGET_DIR/release/local-hilbert-controls" strict
"$CARGO_TARGET_DIR/release/local-hilbert-controls" four
python3 -IB ../python/reference.py compare "$CARGO_TARGET_DIR/release/local-hilbert-controls"
```

Each command mode writes one ordered CSV stream. Diagnostics go to standard error. The [reference](../python/reference.py) compares the entire stream with a separate algorithm.

| Mode | Rows | Rust calculation | Python comparison |
|---|---:|---|---|
| `grid` | 406,900 | Build five heights on each of 1–4 axes and subtract decoded coordinates | Base-five product recurrence |
| `ranks` | 66,066 | Count image and kernel elements. Test the scalar basis and use duality for the outer sum | Elimination and all sign sums, orders 1–4 |
| `graphs` | 262,404 | Kernel size of each difference | Intersections of explicit graphs, orders 1–3 |
| `probes` | 66,066 | Count killed and fixed vectors | Enumerate projection sign changes |
| `strict` | 564 | Build masks by the trace on the eight-element field modulo x³ + x + 1 | Read the [printed table](../../local-hilbert.pdf#page=12) directly |
| `four` | 65,536 | Construct all 225 trace masks by field multiplication modulo x⁴ + x + 1 | Rotate words along the [printed cycle](../../local-hilbert.pdf#page=13) |

The `four` stream gives the two trace counts, three slacks and two squared-distance numerators in row-packed order. Only the trial slack may be negative. It fails twice. The exact score values follow after division by 96 and 696.

The `strict` stream has 512 frequency rows, 49 short edges and 3 partner rows. For vector u, take the mask of the form x ↦ Tr(t x/u). The upper list takes t = 1 twice and each nonzero trace-zero t once. The recording takes each nonzero trace-zero t three times and each trace-one t other than 1 twice. The original shift values are the multiplication maps of 2, 4 and 6 in this field representation. Each value in the stream is an exact integer. The vote thresholds are checked separately in the unit tests. The comparison makes no enumeration claim beyond the listed ranges.
