# Independent finite controls

**Website** <https://vasja34.github.io/preprints/math-pure/smith-entropy/>

The crate uses the standard library, Rust 2024 and checked release arithmetic. It has no registry dependencies. From the article root, with a recent stable toolchain including rustfmt and Clippy, run

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cd src/rust
cargo fmt --check
cargo clippy --offline --locked --release --all-targets --all-features -- -D warnings
cargo build --offline --locked --release
cargo test --offline --locked --release --workspace
RUSTDOCFLAGS="-D warnings" cargo doc --offline --locked --release --no-deps
printf '%s\n' 'J A 2 2 4,1 UW0 1,1,2 2,-1,1' 'J B 2 2 2,2 UW0 1,1,2 2,-1,1' | "$CARGO_TARGET_DIR/release/smith-entropy-controls"
```

The two lines give `J A |2:4,162:4` and `J B |4:4,81:4`. Each pair gives an index and an unnormalized rank gain. A binary outside the source tree leaves the archive unchanged. The [reader driver](../verify_results.sh) chooses its own target directory.

## Read or change the batch

One request per line. The vertical bars in output separate fields. Lists within a field use commas. In an input list a single hyphen denotes the empty list.

| Input | Meaning | Output |
|---|---|---|
| `J tag p q d1,d2 rows col1 col2` | [Saturate](src/lattice.rs) after every column. Give min(p,q) factors, padding with units. A column is a comma list in row order. | Ordered pairs index:gain. A redundant column has index one and gain zero. |
| `P 16 1` | [Enumerate](src/profiles.rs) all profiles with order at most 16 and width at most 1. | One line per group, giving invariant factors, full widths, powers asked adaptively and essential powers. The grid runs by increasing prime and then increasing positive depth. |
| `F bin 8 4 2,2` | Fill a length of 8 with width at most 4, starting with rounded widths 2,2. | `F bin \|2,2,1,1,1,1` |
| `E mov 256 65536 11` | Starting at 256, multiply by 11 as often as the cap permits. | `E mov \|2,30976` |

In J, use 1–6 letters from 0, U, W, V and at most 12 columns. Both dimensions are positive and their sum is at most 12. Each input coefficient has absolute value at most 1024. Factors from 1 to 1000000 must be in divisibility order with each divisible by the next. These are parsing limits. Intermediate values must also fit signed 128-bit integers. Exhaustion of that range stops the calculation with an arithmetic error. It says nothing about the truth of the theorem. Use the small examples or the independent unbounded Python arithmetic for comparison.

P admits positive bounds through 256 and widths through 3. F uses nonnegative 64-bit counts, a positive width ceiling, nonincreasing input and a target of at most 4096. E uses positive 128-bit inputs with initial order at most the cap and multiplier greater than one. The caller chooses a prime in the required interval for the moving-prime construction. The multiplier routine itself also works for composite multipliers.

An invalid input, inconsistent shape or incomplete J list returns exit 2 with the offending line. Earlier batch rows may already have been written. For example, `J short 1 1 4 UW 1,0` leaves the first flag incomplete.

## Why compare two algorithms?

The [primal calculation](src/lattice.rs) takes the basis (1,1),(0,d) of each coupled block. It diagonalizes the old saturated basis plus all images of a new column, tracking inverse ambient changes of basis. The product of nonzero absolute pivots is the index. Replacing them with units prepares the next saturation. The [Python calculation](../python/lattice.py) intersects primitive dual constraints and takes gcds of maximal-rank minors in two choices of basis. A separate flag computation checks the product and transport.

The [profile search](src/profiles.rs) spends an integer budget while growing local widths. Its recovery function sees only replies. [The Python oracle](../python/layers.py) instead lists invariant factors and compares all competing replies. To compare the programs from the article root run `python3 -IB src/python/reference.py`. This also exercises inconsistent inputs and output corruption. No numerical tolerance is used.
