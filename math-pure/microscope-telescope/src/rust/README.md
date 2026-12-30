# Finite controls

**Website** <https://vasja34.github.io/preprints/math-pure/microscope-telescope/>

The [library](src/lib.rs) and [row writer](src/main.rs) use Rust 2024 with checked release arithmetic and no external crates. The [article driver](../verify_results.sh) keeps the build outside the reader folder and runs formatting, Clippy, release compilation, tests, documentation and the Python comparison. To check just the numerical part in a Linux shell, start in the [reader folder](../../README.md).

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo test --release --offline --locked --manifest-path src/rust/Cargo.toml
cargo build --release --offline --locked --manifest-path src/rust/Cargo.toml
python3 -IB src/python/reference.py
```

[The independent calculation](../python/reference.py) invokes the program and compares all 70,970 rows in order. Each row begins with its family name followed by space-separated integers.

| Family | Rows | Program | Comparison |
|---|---:|---|---|
| image | 1,440 | Enumerate outputs for primes 2, 3, 5 and 7, depths 1 to 4, multipliers 1 to 90 | Count lost digits by divisibility |
| cards | 2,401 | Scan integer thresholds on every four-score deck from −3 to 3. Output three costs multiplied by 24 | Sort scores, integrate the centered top fraction and invert |
| mass | 15 | Read the occupied coordinates on both sides, in units of 1/24 | Interpolate between endpoint and balance masses |
| graph | 1,024 | Propagate signs on all retained subsets of the signed square with its diagonal | Subtract incidence ranks by rational and binary elimination |
| binary | 66,066 | Count kernel vectors and separating bit pairs for all binary square matrices of orders 1 to 4 | Binary elimination and the rank formula |
| pair | 15 | Count displaced atoms for all pairs among the six objects | Measure binary difference ranks |
| words | 8 | Enumerate patterns visible to each subset of readers in both systems | Count recoverable independent bits |
| mask | 1 | Compare repeated and transverse marks over the ring modulo nine | Count the dimensions of the two resulting images |

The Python calculation also compares three ways of reading the cost on 5,625 cases and checks 5,050 affine input pairs and three rational tail bounds. Integer enumeration and these independent formulas concern the finite models. The [article](../../microscope-telescope.pdf#page=21) explains the extra reasoning for measured subspaces.
