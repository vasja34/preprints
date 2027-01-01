# Four finite controls

**Website** <https://vasja34.github.io/preprints/math-SO/prescribed-actions/>

The crate has no third-party dependencies. Run in Bash from the article root with Rust 1.96.1. All programs work with the supplied fixed ranges and checked release arithmetic.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo build --manifest-path src/rust/Cargo.toml --locked --offline --release
python3 -IB src/python/reference.py --native "$CARGO_TARGET_DIR/release"
```

The [reference comparison](../python/reference.py) regenerates 13 tables in temporary directories or on standard output. It checks byte identity with [the fixture set](../data), rejects reuse of an existing output directory and verifies the 1024 columns in `lifts.csv`. All three directory writers require one new output path.

| Program | Inputs and output | Separate check |
|---|---|---|
| `graphs` | 1494 fixed cases. Counts, coefficients, switches, child tables and polynomials | Python uses depth histograms from raw edges and integer polynomial division for selected graphs |
| `marked` | 48 background constructions. Marked, circuits, recipes and rules tables | Python checks child arity, sizes and reported minor against the requested torsion order |
| `components` | Witnesses and 189 rows of finite determinant statistics | Connectivity of three witnesses is checked independently. Aggregate rows are regenerated, without a second exhaustive scan |
| `six` | `children` and `patterns` write CSV. `verify` reads lift columns in `src/data` | Python repeats all column equations and compares the commutants with integer generators |

The exact action comparison for the two selected orders is separate from byte equality of the files. These programs cover finite schedules. They do not optimize over arbitrary binary tables.
