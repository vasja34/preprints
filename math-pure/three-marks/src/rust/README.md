# Independent control

**Website** <https://vasja34.github.io/preprints/math-pure/three-marks/>

The Rust executable divides a fixed small integer by the selected prime, evaluates the two scalar equations for transversality, and adds indicators of clipped lifetimes. The independent [Python reference](../python/reference.py) enumerates sets of residues, eliminates six rational vectors, and tests ordinary integer congruences directly. The comparison includes 393 ordered outputs. None of these finite tests checks the analytic continuation argument or constructs the numerical arithmetic object.

[Library](src/lib.rs) · [output](src/main.rs) · [manifest](Cargo.toml) · [locked version](Cargo.lock). Run `cargo test --release --locked --offline` here. The reader command compares the executable output with the [Python calculation](../python/reference.py).
