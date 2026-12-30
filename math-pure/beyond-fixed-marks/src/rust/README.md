# Finite counts in Rust

**Website** <https://vasja34.github.io/preprints/math-pure/beyond-fixed-marks/>

The crate uses the standard library, the Rust 2024 edition and [Cargo.lock](Cargo.lock). Release builds keep overflow checks and assertions. The programs enumerate finite examples. They have no access to an arithmetic Gaussian geometry. All displayed CSV entries are integers.

## Two experiments

Run from the article root. A fresh target directory keeps compiler output outside the article.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo build --release --locked --offline --manifest-path src/rust/Cargo.toml
cargo test --release --locked --offline --manifest-path src/rust/Cargo.toml --workspace
bin="$CARGO_TARGET_DIR/release/beyond-fixed-marks-controls"
"$bin" menu 3 2 9
"$bin" menu 3 2 9 81
"$bin" row 4 1 0 0 2 1 1 2
python3 -IB src/python/reference.py
```

In [menu](src/experiments.rs) supply a prime 2–97 and up to sixteen nonzero signed multipliers of magnitude at most 1,000,000. The highest valuation is *b*, with zero for an empty menu. The last two rows add the adjacent powers of exponents *b* + 1 and *b* + 2. For each multiplier the program counts inputs sent to zero and independently finds the image by enumerating residues. The two pairs of output columns are kernel size and image index for the smaller and larger clock.

The last rows should read `3,2,81,27,27,81,81` and `3,4,729,243,243,729,729`. In [the paper](../../beyond-fixed-marks.pdf#page=20) the entries are the base-three exponents of these numbers. The second menu causes a new choice of both groups. It does not model rebuilding on the covered subgroup.

For [row](src/lib.rs) supply *m x y z w a b d*. Take the span of (*x*, *y*) and (*z*, *w*) modulo *m*. Apply the row (*a*, *b*) and compare with the multiples of *d*. The modulus lies between 2 and 8, all coordinates use representatives 0 through *m* − 1, and *d* must be a positive divisor of *m*. The result is `4,3855,1,1,2,4,2,4,4`. Bit *m y + x* of the mask records membership of (*x*, *y*).

An invalid prime, zero menu entry, malformed row or out-of-domain parameter makes the program exit nonzero. The menu explicitly declines enumeration above 1,000,000 positions on the larger clock. The [Python calculator](../python/observe.py) can still use the gcd formula there. Several background tables deliberately include the zero map as a finite control.

## Complete table comparison

Run the binary with one table name from the [test guide](../../tests/README.md) to print that CSV. The last Python command above generates its own expected rows, checks the [fixtures](../../tests/fixtures) by column and runs every table for a byte comparison. It must finish with `189970 exact rows agree across 16 tables (Python, Rust and fixtures).`

| Entry point | How the counts are made | Different calculation in Python |
|---|---|---|
| [experiments.rs](src/experiments.rs) | Visit all assignments to the finite grid and actual multiples on a cyclic ruler. Count kernels and images in separate loops. | Multiply numbers of losing assignments per block, subtract depths, use gcds. |
| [ceilings.rs](src/ceilings.rs) | Intersect cyclic subgroups and compare every pair of test readings. Fill actual columns for each placement of thin strips. | Compute clipped heights, excesses and rational sums of layer widths. |
| [comparisons.rs](src/comparisons.rs) | Enumerate finite images and layers. Test two coefficient actions and basic operations on integer labels. | Use truncated elementary divisors, equations for the coefficient action and polynomial division. |
| [lib.rs](src/lib.rs) and [main.rs](src/main.rs) | Generate spans, count images and cuts, and visit finite points for scalar, flag and support controls. | Close subgroups by adjoining elements, use determinants, gcds, valuations and cardinality formulas. |

Grid time is proportional to the number of assignments times the number of slots inspected. A menu with *s* entries visits O((*s* + 2) *p*^(*b*+2)) clock positions and uses linear space in the largest clock. In the two-column experiment there are (*w* + 1)² legal tests at ceiling *w*. Larger inputs can become impractical before the mathematical statements stop applying.

Return to the [Reader Lab](../../dashboard.html) or [proof guide](../lean/README.md).
