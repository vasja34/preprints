# Counting without a rank oracle

**Website** <https://vasja34.github.io/preprints/math-pure/unary-height-tests/>

A projection can have the right image size for the wrong reason. To check the kernel as well, [the Rust program](src/main.rs) visits points. [An independent Python calculation](../python/reference.py) uses divisibility, determinants and subgroup closure. Both have to match the same eight [tables](../../tests/fixtures/). Every cell is an integer. The comparison allows zero error and checks order, multiplicity, headers and row counts. The Rust output must match the CSV bytes, including line endings.

## One row by hand

In the square modulo four take generators (1,1), (0,2). Its eight points have coordinates of equal parity. The map (x,y) ↦ x + y takes the two even values. Four inputs give zero. If the target subgroup is the multiples of two, the sum still contains two values and all eight inputs belong to the cut.

Run from the unpacked article root. Cargo needs a Rust toolchain with the 2024 edition. The crate uses the standard library and has no external crates. Set an absolute output directory outside the article. Keep this variable in the shell for the Python comparison.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo build --manifest-path src/rust/Cargo.toml --offline --locked --release
control="$CARGO_TARGET_DIR/release/unary-height-tests-controls"
"$control" row 4 1 1 0 2 1 1 2
```

```text
modulus,mask,a,b,step,projection,fibre,join,cut
4,42405,1,1,2,2,4,2,8
```

In `row m x y z w a b d`, the two vectors (x,y), (z,w) generate the source. The last three inputs specify the linear form (a,b) and target step d. Use canonical residues between zero and m − 1, with 2 ≤ m ≤ 8 and d a positive divisor of m. The mask records (u,v) at bit m·v + u. Try replacing the form by (1,0). Its image has four elements and its zero fibre has two. The new join and cut have sizes four and four. [Plane](src/lib.rs) rejects a zero step, noncanonical coordinates and moduli outside its range.

## Which calculations are independent?

In the table, S denotes 2, 3, 5, 7 and T also includes 11. Where q occurs use 3 for p = 2 and 2 otherwise. All finite ranges include both endpoints. Counts exclude headers.

| Command | Rows | Domain | Independent calculation |
|---|---:|---|---|
| `rows` | 11,720 | m = 2, 3, 4, 5, 7, 8. Every subgroup of the square, row and divisor step | Grow the subgroup lattice one point at a time, then use greatest common divisors and membership |
| `matrix` | 29,576 | p in S. All 2 × 2 matrices, zero, each line and the full plane | Compute rank from minors and restrict the target by equations |
| `flags` | 3,655 | p in T. All 729 ternary arrays with three rows of length two and two special arrays per p | Difference successive prefix ranks. Rust restricts the kernel after each row |
| `scalar` | 976 | p in S, depths 1 to 4, multiplier −30 to 30 | Greatest common divisor of the modulus and multiplier |
| `powers` | 11,051 | p in T or 13, positive powers through 32,768, multiplier −128 to 128 | Count prime powers dividing the multiplier and check the greatest common divisor |
| `cyclic` | 500 | p in T, n from 1 to 4, multiplier t from −12 to 12 | Count divisibility exponents for the pⁿ and q summands separately |
| `identity` | 6,750 | Same p, n and t, with 0 ≤ a,b ≤ n | Compute max(0, b − a − v) with v the exponent truncated at n |
| `support` | 500 | Same p, n and t as `cyclic` | Compare image sizes on the product and its first summand by divisibility |

The row and matrix tables give cardinalities. The flag table has three rank increments, their sum and a kernel size. The cyclic table has exponents. The scalar and power tables include the zero multiplier as a finite boundary test. For it every tested prime power divides zero. The formula for nonzero scalar observations in the article has a different domain.

## Run the comparisons

```bash
cargo test --manifest-path src/rust/Cargo.toml --locked --offline --release
python3 -IB src/python/reference.py
```

Expect **64,728** rows across eight tables. To check only the formulas against the CSV files, use `python3 -IB src/python/reference.py --python-only`. To inspect a full output, use the corresponding command, for example `"$control" flags`. This writes a CSV stream to standard output. The [public driver](../verify_results.sh) also checks formatting, Clippy, tests and documentation in an isolated target directory. These finite controls test the examples and their implementations. The proofs for general systems start [here](../lean/README.md).
