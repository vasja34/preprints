# Rust 2024 Controls (`shorter-not-faster-controls`)

**Website** <https://vasja34.github.io/preprints/math-pure/shorter-not-faster/>

Zero-dependency Rust 2024 verification crate (`unsafe_code = "forbid"`, `overflow-checks = true` in release profile) independently reproducing all seven deterministic control families of **Shorter Is Not Faster: Reproducible Benchmarks, Negative Controls, and Audits of Integer Factorization in an Absolute Shtuka**:

1. **Cost inversion, optimal depth, and slope separation (`run_cost_and_depth`):** Witness W1 (`1000 < 1040` on `80 < 100`), audited `trade371` trade-off rows, 25-pair optimal probe-depth sweep (`t* = a / b`), and 60-pair unimodular lattice slope-separation check.
2. **Paired-total churn, batch permutation invariance, and cold-batch break-even (`run_paired_churn_and_cold`):** Eight audited paired contingency rows (`budget-pairs` and `paired371`), 100 deterministic within-batch permutation trials, and 50 cold-start break-even tuples.
3. **Width-3 shared root brackets and segment balance (`run_root_brackets`):** Witness W4 (`H = 100, a = 31, b = 47`, 256 rational grid points for `D = 5` and `D = 7`), multi-scale integer-scaled sweep across `H ∈ {16, 32, 64, 100}` and `D ∈ {3, 5, 7, 11}`, and unit carry-bit segment balance.
4. **Clock-support blindness and 260–264 bit paired semiprime audit (`run_clock_support_controls`):** Exact `D`-supported enumeration across `D ∈ {6, 10, 30}` and `1 <= m <= 200`, 7,500-pair return-profile classification audit, Witness W5 (`D = 6, m = 60`), and exact `BigInt` product checks for all eight 260–264 bit semiprimes from `paired28`.
5. **Monotone time windows and directed scanning (`run_time_window_controls`):** Witness W6 (`L = 7, a = 2, b = 5`) and exhaustive verification across all 2,548 `(a, b, k)` triples at `L = 12`, including pointwise-equivalent score preservation.
6. **84-bit Suyama ECM collapse replay, Schemmel CRT, and dilogarithm bounds (`run_ecm_schemmel_and_dilog`):** Full `BigInt` Suyama ECM replay on `N = 11,552,463,190,319,537,703,422,197` (`s = 17`, `B1 = 960`) without using `p` or `q` until cross-check, exhaustive Schemmel CRT counts across all odd primes `3 <= p < q <= 53`, Simpson quadrature and `delta^3 / 45` bounds on all eight dilogarithm pairs, and `Z/7Z x Z/11Z` band saturation.
7. **Compressed Frobenius sum codes, 4-valued mask DFT, and 3D Walsh Parseval (`run_compressed_dft_and_walsh`):** Exhaustive Frobenius power and sum laws across 25 odd semiprimes, exact Good–Thomas prime-factor 1D DFT across all 276 odd semiprimes `3 <= p < q < 100`, Witness W8 (`8 * 173 = 31^2 + 423 = 1384`), and a 4-level 3D dyadic Parseval tower.

## Commands

```bash
cd src/rust
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo build --locked --offline --release
cargo test --locked --offline --release --workspace
RUSTDOCFLAGS="-D warnings" cargo doc --release --locked --offline --no-deps
```

Pass `--json` to the compiled binary to compare its canonical JSON output bit-for-bit against `src/python/reference.py`.
