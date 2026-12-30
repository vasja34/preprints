# Native calculation

**Website** <https://vasja34.github.io/preprints/math-SO/rules-of-observation/>

The crate uses Rust 2024, the standard library and checked release arithmetic. It has no downloaded dependencies. The [driver](../verify_results.sh) checks formatting, lints, builds, tests and documentation, keeping build products in a separate run directory. It then passes the compiled executable to the [Python comparison](../python/README.md).

To inspect just one design from the extracted root, direct Cargo's output to a fresh temporary folder.

```bash
CARGO_TARGET_DIR="$(mktemp -d)" cargo run --quiet --locked --offline --release --manifest-path src/rust/Cargo.toml -- plan 9 24 28 5
```

The four inputs are the activation threshold, the marker level, the width and the depth. The first fork gives 10 markers and 12 places to the left. The resulting tree is `((3+7)+(7+7))`. A missing tree prints a dash. A list can fit the width and still exceed the available slots.

Replace `plan 9 24 28 5` by a table name to generate the entire corresponding CSV stream. The files in [data](../data/) contain the expected output.

| Source | Names | Operation |
| --- | --- | --- |
| [capacity.rs](src/capacity.rs) | `capacity`, `signed` | Maximize across width splits, compare with packing, then remove pairs and check the short blocks on literal cards. |
| [stages.rs](src/stages.rs) | `stages` | Form possible factors of a representative and refine their records under additions. |
| [probe.rs](src/probe.rs) | `probe`, `menus` | Cancel words in the six positions and group devices by the visible transcript. |
| [plans.rs](src/plans.rs) | `plans`, `plan` | Store the first successful tree in layer order. Independently minimize the slots of lists of bounded length. |
| [examples.rs](src/examples.rs) | `ground`, `turns`, `bags` | Construct small complete records and compare answers before and after a common addition. |

The single-plan command accepts 2 ≤ m ≤ 12, m ≤ c ≤ 24, 1 ≤ k ≤ 48 and 0 ≤ t ≤ 7. It rejects unsupported parameters with exit code 2. This differs from an infeasible design in the supported range, which returns a normal data row. None of the domain limits are conjectured mathematical bounds.
