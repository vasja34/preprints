# Exact Integer Controls (Rust)

**Website** <https://vasja34.github.io/preprints/math-pure/binomial-predicates/>

This crate provides zero-dependency integer controls in pure Rust (`edition = "2024"`,
`overflow-checks = true`, `unsafe_code = "forbid"`).

## What it verifies

1. **Exhaustive safe-window staircase and dual-number jet (`1..=12000`):** confirms that
   `JetState::decode()`, `1 + divisor_mass(n, k) mod n`, and `gcd(n, k!) > 1` agree on
   every safe query `0 <= k < 2 * min_fac(n)` (`16,195,150` probes), and cross-checks
   independent exact prime-power CRT `binom_probe_mod(n, k)` on every safe query for
   `2 <= n <= 512` and on the critical indices `{0, p - 1, p, 2p - 1}` for every
   composite `513 <= n <= 12000`.
2. **Complete `k = 2p` boundary collapse census (`2..=12000`):** checks exact CRT
   binomial residues `C(n, 2p) mod n` against the odd (`no prime in (p, 2p)` and
   `p | (n/p + 3)`) and even (`n ≡ 2 or 10 mod 24`) criteria.
3. **Sharp vs. baseline factoring (`1..=12000`):** runs both `factor_sharp`
   (at most `2(b(n) - 1)` safe queries) and the power-of-two baseline (at most
   `3(b(n) - 1)` queries) while asserting safety on every probe.
4. **Known-support Walsh--Hadamard exhaust (`S = (2, 5, 7), K = 3`):** calibrates
   primes `p ≡ 1 (mod 16)` and verifies exact 9-bit recovery across all 512 inputs.

## Commands

```bash
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo build --locked --offline --release
cargo test --locked --offline --release --workspace
RUSTDOCFLAGS="-D warnings" cargo doc --release --locked --offline --no-deps
```
