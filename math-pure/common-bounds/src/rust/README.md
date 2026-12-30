# Two calculations of the same finite observations

**Website** <https://vasja34.github.io/preprints/math-pure/common-bounds/>

Run these commands from the article root with Python 3.11 or later and a Rust toolchain for edition 2024.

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

[The executable](src/main.rs) accepts no arguments or input files. The [library](src/lib.rs) uses checked release arithmetic with signed 128-bit integers on these fixed inputs. It has no external crate dependencies. It finds the upper vertices of a row by keeping a stack and interpolating the remaining spans. [Python](../python/reference.py) tries every pair of endpoints with arbitrary-precision fractions. For a rounded inverse reading Rust compares squares during integer search. Python computes an integer square root.

| Records | What is compared |
|---|---|
| 400 | Four inputs at each order 1 through 10. All nodes before the sweeps, six intermediate tables and three stopping defects |
| 70 | Every chord step for s = 1/2 through 1/8 in reciprocal integers and one to ten contacts |
| 1 | Signed rectangle checks including −3/16 and −1/192 |
| 27 | Tail grids for three orders and nine parameter pairs |
| 24 | Ten decisions per search for four cuts, three rounding denominators and two directions |

The reference command checks the entire reduced-fraction stream, including its order and line endings. Use `python3 -IB src/python/reference.py --emit` to see it. These commands omit the browser and Lean. The [full driver](../../tests/README.md) includes both.
