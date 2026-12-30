# Three native controls

**Website** <https://vasja34.github.io/preprints/math-SO/two-witnesses/>

Run from the article directory. The [driver](../verify_results.sh) sets an external Cargo target. For a focused comparison with installed stable Rust and Python use

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo build --release --locked --offline --manifest-path src/rust/Cargo.toml
python3 -IB src/python/reference.py --native "$CARGO_TARGET_DIR/release"
```

- [review](src/bin/review.rs) builds the four pairs of trees from packet codes. Modes `patterns` and `children` emit tables. Mode `verify` reads `lifts.csv` in the data directory and checks all 1,024 columns for exact or residue conditions as indicated. [Python](../python/review.py) independently reconstructs the ranks and columns by solving linear systems.
- [places](src/bin/places.rs) enumerates output images and polynomial roots. Modes `oneplace`, `polynomials`, `rootlist` and `simultaneous` print the four tables checked from [basis inputs](../python/places.py).
- [transfer](src/bin/transfer.rs) emits `records`, `cover`, `tests` and `comparisons`. [Python](../python/transfer.py) checks full masks by the gcd rule, all shifts by applying the conjugates on both axes, the valuation classes of candidate roots and class comparisons by independent conditions.

All emitted tables must agree byte for byte with [the fixtures](../data). Run `review verify` with that directory as working directory. The comparison command arranges this. The bounded cases have exact integer arithmetic with overflow checks. The tools are sized for the fixed specimens in the article. No results are extrapolated to larger inputs. Negative congruences exclude roots, and positive cases must give integral tables. A mismatch or an unknown native mode fails the command. There are no third-party crate dependencies.
