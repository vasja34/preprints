# Exact finite controls

**Website** <https://vasja34.github.io/preprints/math-SO/shared-laws/>

The two binaries in this locked Rust crate use the standard library. They emit CSV to standard output. All release arithmetic checks overflow. Build outside the paper tree. From its top level run

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
(
  cd src/rust
  cargo fmt --check
  cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
  cargo build --locked --offline --release
  cargo test --locked --offline --release --workspace
)
python3 -IB src/python/reference.py --native "$CARGO_TARGET_DIR/release"
```

[Law controls](src/bin/laws.rs) take one of `classes`, `local`, `solutions` and `profiles`. [Unary controls](src/bin/arity.rs) take `targets`, `expressions` or `contrast`. Any unknown mode exits with code 2. Keep output order. The [reference checker](../python/reference.py) requires byte equality with each table. The independent arithmetic checks use [laws.py](../python/laws.py) and [arity.py](../python/arity.py).

| Table | Input domain and independent comparison |
|---|---|
| classes | All nonempty pairs of subsets of lengths 1 through 6. Compare first uncovered lengths and the six restricted square tests. |
| local | Primes through 19, t from zero through p² − 1. Compute exact divisibility by successive powers. |
| solutions | Same primes, exponents 1 through 3 and lengths 1 through 48. Python evaluates the original homogeneous equation for both signs, using unbounded integers. |
| profiles | 128 selections of the seven nonempty three-bit profiles, plus the empty profile, at cutoffs 1 and 2. |
| targets | Every sublist of lengths from a cutoff 1 through 5 up to 10. Minimize by exhaustive comparison of equal spectra. |
| expressions | All 103 antichains on 1 through 10 including the empty one. Compare signed solution masks for settings ±1 through ±12 and trials ±1 through ±10. |
| contrast | Prefixes ending at 1 through 64. Compare the maximal odd elements and size in bits of the least common multiple. |

All comparisons are exact. The fixtures are [reader data](../python/tables). The [paper](../../shared-laws.pdf#page=11) separates these counts from its general proofs.
