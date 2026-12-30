# Exact finite arithmetic

**Website** <https://vasja34.github.io/preprints/math-pure/absolute-shtuka/>

This Rust 2024 crate supplies independent checks of the field operations and diagonal grids. We tested it with Rust and Cargo 1.96.1. It has no third-party crates. Release arithmetic checks overflow and the library forbids unsafe code.

Run from this directory. If you use an external `CARGO_TARGET_DIR`, keep it exported for the Python tests.

```sh
cargo fmt --check
cargo clippy --locked --offline --all-targets --all-features -- -D warnings
cargo test --locked --offline --release --workspace
RUSTDOCFLAGS="-D warnings" cargo doc --locked --offline --no-deps
cargo build --locked --offline --release
"${CARGO_TARGET_DIR:-target}/release/shtuka-finite" lines
```

Each mode emits a CSV header and one record per input. Unknown modes and extra arguments give usage and exit status 2. The public, documented [library](src/lib.rs) exposes checked constructors. Invalid codes, zero periods and arithmetic overflow are tested separately.

| Mode | Computation | Rows |
|---|---|---:|
| `operations` | Every field sum and product. Nonzero multiplication uses cyclic exponents. | 16 |
| `lines` | Evaluate each row and its coefficient square on each generator (1, s). | 64 |
| `extension` | Rank on zero, the plane and five lines. Decode the reference generator (k, 1) using inversion. | 1,792 |
| `grid` | For 1 ≤ d,e ≤ 32 compute size de, gcd(d,e) components and lcm(d,e) steps per component. | 1,024 |

Each field operation has bounded cost. For example, `2,2,1,0,1,0,1` in `lines` records the slope θ with row (θ,1). The plane case uses a determinant and the zero test. The grid uses Euclidean division, logarithmic in the smaller period. Each generator streams records in deterministic order. The [tests](../../tests/test_calculations.py) compare the four outputs byte for byte against Python or the [reference controls](controls/README.md). The independent [enumerator](src/bin/shtuka-controls.rs) also evaluates Gaussian tails by quadrature. Run the [five comparisons](controls/README.md) to check all 42,339 rows.
