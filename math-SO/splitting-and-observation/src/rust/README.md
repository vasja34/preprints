# Check the same cases in integer coordinates

**Website** <https://vasja34.github.io/preprints/math-SO/splitting-and-observation/>

The [Rust library](src/lib.rs) uses the [dictionary proved in the paper](../../splitting-and-observation.pdf#page=9). A contributes one, B contributes minus one and C contributes zero. This calculation is independent of the stack and prefix search in [Python](../python/README.md).

For a failed pair the constructed light asks whether the residual weight is divisible by twice the difference. If the settings coincide after trading, accept precisely a zero residual. For the raw recipe output a separate nested loop writes each slot, since an integer cannot recover the spelling.

The [stream program](src/main.rs) reads the [same four request formats](../python/README.md). Try this from the extracted folder with Rust and Cargo installed.

```bash
printf '%s\n' 'row BCABA' 'copy BAA BB' 'trial B BAA BB BB' 'pair C AA AAAA' | cargo run --release --offline --locked --quiet --manifest-path src/rust/Cargo.toml --target-dir "${XDG_CACHE_HOME:-$HOME/.cache}/absolute-shtuka/splitting-controls"
```

The four replies must agree field for field with the worked table in the Python guide. The crate uses the standard library. It rejects an empty row, a noncard, a wrong arity or an input row longer than 32. The largest absolute weight of a tested product with its side is at most 32³ + 32. All arithmetic is exact with checked release overflow. Inputs to the mathematical theorem have no such fixed length cap.

The [driver](../verify_results.sh) also checks formatting, diagnostics, release builds, native tests and documentation before [comparing 31,886 replies](../../tests/test_cards.py).
