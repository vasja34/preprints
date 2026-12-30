# Native controls

**Website** <https://vasja34.github.io/preprints/math-SO/possible-products/>

Use Rust edition 2024 with Cargo, rustfmt and Clippy. From the main directory, give Cargo a fresh external build directory. There are no registry dependencies.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo build --manifest-path src/rust/Cargo.toml --release --locked --offline
cargo test --manifest-path src/rust/Cargo.toml --release --locked --offline
python3 -IB src/python/reference.py --native "$CARGO_TARGET_DIR/release"
```

The last command calls the four release programs in scratch space, compares the CSV bytes with [the fixtures](../../tests/fixtures) and checks the answers with independent Python calculations. The checks use integers throughout. All eight tables must agree.

| Program | Scope | Independent calculation |
|---|---|---|
| [devices](src/bin/devices.rs) | 1,260 projections, 36 matches including 16 without a unit | [Enumerate or span bit patterns](../python/devices.py) |
| [panels](src/bin/panels.rs) | 15,656 ordered panels, 949 families and their profiles | [Labelled gaps, constraints and packing](../python/panels.py) |
| [joint](src/bin/joint.rs) | 84 complete examples, 18 retained circuits and 378 deletions | [Alternate paths and displacements](../python/joint.py) |
| [glue](src/bin/glue.rs) | 495 periodic panels, 20 partial examples on the line and 422 deletions | [Residue and path checks](../python/glue.py) |

[The marking function](src/lib.rs) propagates demands on a finite input graph. It returns one consistent assignment or reports failure. A caller can set all unused lamps to zero. The periodic controls impose a separate constraint on detectors. No periodic hypothesis enters the theorem. These focused commands omit browser and Lean checks. [Run the complete suite](../../tests/README.md) for both.
