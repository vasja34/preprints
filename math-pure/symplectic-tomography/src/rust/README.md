# Exact integer walks

**Website** <https://vasja34.github.io/preprints/math-pure/symplectic-tomography/>

The library [symplectic-walks](src/lib.rs) evaluates integer step counts by adding the four coordinates, then squaring. It also computes doubled shears for the plane tie, signed disk remainders and the budget rows. No external crates are required. Checked `i128` arithmetic distinguishes overflow, invalid inputs and centres off the half-integer grid. An intermediate result outside the type can produce an error even when the final mathematical value would fit.

From the extracted directory, with Rust 1.96.1, Cargo, rustfmt and Clippy installed, run

```bash
cache="${XDG_CACHE_HOME:-$HOME/.cache}/absolute-shtuka"
mkdir -p "$cache"
export CARGO_TARGET_DIR="$(mktemp -d "$cache/walks.XXXXXXXX")"
cd src/rust
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo test --release --locked --offline --workspace
cargo build --release --locked --offline
for name in four ties disk budgets; do
    "$CARGO_TARGET_DIR/release/symplectic-walks" "$name" | cmp - "../../visualizations/$name.csv"
done
```

[The executable](src/main.rs) accepts a single table name. It prints the header and 8, 25, 81 or 8 rows, respectively, in the units of [the experiment](../../visualizations/README.md). Unknown names and extra arguments return a nonzero status. The [article driver](../verify_results.sh) runs the tests, builds the documentation and checks all 122 rows against Python. The constants in `units.csv` use unbounded rational arithmetic and are checked separately.

The independent [walk search](controls/README.md) enumerates candidate coordinates without calling the formula library. Compare both generators on the same two tables.
