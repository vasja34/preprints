# [Universal Density Barriers for Small-Map Integer Factorization<br>and Monotone Predictors in an Absolute Shtuka](density-barriers.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Why does an integer-factoring rule that catches 100% of small semiprimes miss almost every large one?

Suppose someone hands you a balanced odd semiprime N = pq (two distinct odd primes of comparable size) and proposes a quick integer-factoring shortcut. For any tiny multipliers u, v ∈ {1, 2}, the algebraic identity (up + vq)² − 4uvN = (up − vq)² means that if you know a modulus M dividing |up − vq| and the shifted sum T = up + vq lands within 2M² of floor(2√(uvN)), a short congruence check per square-root branch modulo M² immediately recovers p and q.

**Try it by hand on N = 35 = 5 · 7.** Set u = v = 1 and collect prime divisors from the fixed pool {2, 3, 5} together with N − 1 = 34 and N + 1 = 36. Here floor(2√35) = 11, T = 5 + 7 = 12, and M = 2 divides both |5 − 7| = 2 and N − 1 = 34. Since T − 11 = 1 ≤ 2 · 2² = 8, the rule splits 35 on the first check.

**Predict before reading further.** Test this exact rule (u, v ∈ {1, 2}, primes {2, 3, 5} plus all prime divisors of N − 1 and N + 1) on every balanced semiprime with 256 ≤ p < q ≤ 512: it catches **100.0%** (all 903 / 903 pairs). Move up to [1,024, 2,048] on a fixed 48-prime sample (1,128 pairs), and it still catches **98.94%** (1,116 / 1,128). Now push eight bits higher to [262,144, 524,288]. Before checking the answer below or testing your guess live in the offline [Reader Lab](dashboard.html#question), predict what fraction of sampled semiprimes are still reachable.

**The difficult step and why the rule collapses.** Allowing prime divisors of N − 1 = pq − 1 looks hard to bound because those primes seem to depend on the hidden factor q. Yet one elementary identity deletes q without dividing by v: p(up − vq) + v(pq − 1) = up² − v. For N = 35, every common divisor of 5 − 7 and 34 must divide 5² − 1 = 24, which never mentions 7. Once q vanishes, every allowed prime for a fixed p is trapped in a tiny q-free pool, and Rankin's smooth-number sieve forces reachability down to **48.40%** (546 / 1,128 sampled pairs) at X = 262,144 and asymptotically X^(−σ/2 + o(1)) → 0 — even if an omniscient oracle peeks at (p, q) to choose (u, v, M).

**Limit of this example and absolute-shtuka setting.** On the prime-branch continuum (W, Φ) of an absolute shtuka (one branch X_p per prime p carrying a limit circle of period log p), our barriers govern all pre-fixed polynomial-size probe families — not subexponential sieves with growing factor bases (such as the Quadratic Sieve or General Number Field Sieve), super-polynomially oscillatory predictors, adaptive elliptic-curve walks, or quantum period finding.

![Balanced-semiprime small-map reachability decay from 100.0% (exhaustive 903/903 at X = 256) to 48.4% (546/1,128 on a fixed 48-prime sample at X = 262,144).](visualizations/decay.svg)

- [Open the offline Reader Lab](dashboard.html#question) to test the prediction puzzle, inspect any semiprime's q-elimination polynomial and shell index K, or toggle mod-64 bands.
- [Read the illustrated companion](density-barriers-companion.pdf) and [see why knowing shell index K splits N while monotone curves miss](density-barriers-companion.pdf#page=2).
- [Open the research article](density-barriers.pdf) or jump straight to the [Coppersmith–LLL and two-table CRT algorithms](density-barriers.pdf#page=7).
- Inspect the [Lean proof index](src/lean/results.csv).

## What we found

Across five recurring probe families (formalized in six main theorems and propositions) on balanced odd semiprimes N = pq (X ≤ p < q ≤ 2X, bit scale b₀ := ⌈log₂(2X)⌉), we prove quantitative density and spectral barriers paired with exact constructive thresholds, without claiming general complexity lower bounds outside these classes or polynomial-time integer factorization:

1. **Small-map and polynomial-neighbor barrier ([Theorem 2.1](density-barriers.pdf#page=2)):** for bounded weights u, v ≤ U and window multiplier K₀ ≤ b₀^A, exact homogenized elimination R_F(p) deletes q without inverting v, confining every witnessing prime to a q-independent pool S(p, u, v) of size O(b₀^(2A+1)); paired with the short-cofactor bound r² ≤ 16 K₀ U X and Rankin's smooth-number bound, reachability decays as X^(−σ/2 + o(1)) for every fixed 0 < σ < min(1, 1/(2A + 1)).
2. **Shell-index stability vs. monotone predictors ([Theorem 2.2](density-barriers.pdf#page=3), [Theorem 2.3](density-barriers.pdf#page=3)):** for H = ⌈√N⌉, t = (p + q)/2, and dyadic stride m = 2^α dividing (q − p)/2, the smaller-factor map P(s) = s − √(s² − N) has uniform Lipschitz slope ≤ √2 · N^(1/4) in √(s − H), so knowing the shell index K = ⌊√J⌋ (where J = ⌊(t − H)/m²⌋) to polynomial error E deterministically factors N (bit length b = ⌈log₂ N⌉) via a 2b-dimensional Coppersmith–LLL lattice. Yet any bounded-piece monotone predictor of K succeeds on at most X^(−1/2 + o(1)) pairs (fixed moduli) or X^(−σ/2 + o(1)) pairs (dictionary plus polynomial neighbors).
3. **Periodic Haar flatness, local clocks, and two-table CRT ([Proposition 2.4](density-barriers.pdf#page=3)):** nonnegative P-periodic windows of length h = kP + r (k ≥ 1 full periods) satisfy |L − R|/(L + R) ≤ 1/(2k) with exact uniform-half total variation min(r, P − r)/h modulo P; for public exponent C = (N + 1)/2 − H and base g coprime to N, the maximal local clock divisor D = 2^(1+[N≡3 mod 4]) · 3^([N≡2 mod 3]) ∈ {2, 4, 6, 12} divides C − J universally; two-table CRT addressing over coprime sizes U, V (L = UV) and window length W' is unique with sharp carry cap ⌈W'/L⌉; and lifting modulo N² via a ↦ a^N erases all extra digits.
4. **Absolute-shtuka flow centralizer, modular maps, Weyl phases, and size-map barrier ([Theorem 2.5](density-barriers.pdf#page=3)):** on the compact prime-branch base (W, Φ), the topological centralizer Z(Φ) is canonically isomorphic to ∏_p (R, +) (no prime permutations); modulo M = 64 · 3 · 5 · 7 · 11 · 13 · 17 = 16,336,320, rank_Q(A_M) = rank_Q(C_M) = 99,792 with 2,043,595,008,000 nonzeros (0.76575%), invertible density rank 128 (vs. 2,187 unrestricted), minimal three-row shift span {1, 3, 5}, and 8,423,415 linearly independent scaled tables; squarefree-scaled start phases equidistribute on T^h; early hits at depth ratio τ = T/(B + 1) obey C_{3/4} · τ (C_{3/4} ≈ 1.276139625); size-interval partitions of N/X² into M_int ≤ X^(5/6 − ε) intervals stay at accuracy 1/2 + o(1); and explicit multiplier caches need Ω_η(B^(2−η)) entries (n/3 − o(n) advice bits).
5. **Walsh–Weil Jacobi spectra and algebraic-torus return barriers ([Theorem 2.6](density-barriers.pdf#page=4)):** any bounded combination of m polynomial Jacobi symbols of total degree D and common F₂-rank r obeys |f̂(k)| ≤ 2D(1/p + 1/q) + 2^(r/2) D²/√N, while Brun–Titchmarsh large prime factors of Φ_k(p) above Y = (log X)^(5A+D+6) cap polynomial-time algebraic-torus return probes at (log X)^(−D) on almost every pair.

## Worked witnesses (by hand and by control code)

Compare six concrete witnesses verified across Lean 4, Rust, and Python ([Example 10.1](density-barriers.pdf#page=16)); the first four are directly checkable by hand, while the last two are computed by the bundled control code and certified algebraically:

| Witness | Input | Exact invariant | Mode / barrier illustrated |
|---|---|---|---|
| q-Elimination | N = 35 = 5 · 7, F(N) = N − 1 | m = 2 \| R_F(5) = 24, r² = 1 ≤ 80 | By hand: q removed without inverting v |
| Local clock | N = 77 = 7 · 11 | H = 9, J = 0, C = 30, D = 6 \| (C − J) | By hand: maximal local divisor D ∈ {2, 4, 6, 12} |
| Two-table CRT | U = 15, V = 11, s = 100 | 100 + 165 = 5·11 + 3·15 + 1·165 | By hand: unique carry triple (5, 3, 1) |
| Mod-64 disjoint | w = 1 vs. w = 9 (both density 4) | {2, 18, 46, 62} ∩ {6, 10, 54, 58} = ∅ | By hand: seven density bits do not fix phase |
| Jacobi mass | N = 539 = 7² · 11 vs. N = 35 | B₅₃₉ = ∑_{gcd(k,N)>1} \|χ̂_N(k)\|⁴ = 13020/290521 vs. B₃₅ = 0 | Control code: squareful vs. squarefree spectrum |
| Rank-6 torus | N = 118,515,151 = 10,357 · 11,443 | gcd(N, u_num^m − u_den^m) = 10,357 (6397-bit m) | Control code: smooth p² − p + 1 outside generic barrier |

## Construction algorithm

1. **Coppersmith–LLL from approximate shell index K̂:** for N ≥ 65,536 (bit length b = ⌈log₂ N⌉), Hensel-lift up to four square roots P₀ mod 2m of N (where m = 2^α divides (q − p)/2), cover the 2E + 1 shells by O(E) intervals of radius X_lat = ⌊N^(1/4)/16⌋, and run LLL on the 2b-dimensional triangular lattice to recover p in poly(b, E) time.
2. **Two-table CRT clock filter:** for a base g coprime to N, coprime sizes U, V (L = UV), and window length W', precompute g^(D·aV) and g^(D·bU) mod N, scanning unique carry triples (a, b, κ) with κ ≤ ⌈W'/L⌉ along J ≡ C (mod D).

See the [derivation](density-barriers.pdf#page=6) and [algorithm specification](density-barriers.pdf#page=7).

## Proof and computation

The [Lean proof guide](src/lean/README.md) indexes **92 theorems and 110 declarations** across 11 modules (`DensityBarriers` and `DensityBarriers.All`), verified without `sorry` or custom axioms, while marking the exact boundary between machine-checked discrete theorems and analytic sieve, lattice, flow, Weyl, and Weil proofs ([Section 12](density-barriers.pdf#page=18)). The [Rust control crate](src/rust/README.md) (`unsafe_code = "forbid"`, zero external crates) and the independent [Python reference](src/python/reference.py) verify all 7 CRT axes (exact Q-ranks and F_{10^9+7} Gram determinants), all 12 landmarks, the 2,962-semiprime clock sweep up to 20,000, the 6-scale small-map decay sweep, the 4,950-pair early-hit sample, Walsh–Weil DFT bounds, Jacobi squareful mass, and the 6397-bit rank-6 torus split on N = 118,515,151 with bit-for-bit parity. See the [Reader Lab guide](visualizations/README.md) for the interactive experiments.

## Reproduce the results

Open [dashboard.html](dashboard.html) locally in any browser (fully offline, strict CSP). From the extracted directory, run:

```bash
python3 -IB src/python/reference.py
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command runs the standard-library reference checks. The `--quick` command checks the Lean source inventory, dashboard bundle, zero-dependency Rust crate, Rust/Python parity, and Playwright browser tests while skipping Lean compilation. The full command additionally compiles all 11 Lean modules from a clean tree, runs negative statement-mutation controls (`WrongEliminate`, `WrongHaar`, `WrongCarry`), and replays both proof roots with `leanchecker --fresh`. See the [test guide](tests/README.md) for environment details and outputs.

## Subject classification

- **Primary Subject** `math.NT` — Number Theory
- **Secondary Subjects** `math.DS` — Dynamical Systems · `cs.DS` — Data Structures and Algorithms
- **[MSC2020](https://msc2020.org/)** Primary `11Y05` · Secondary `11N36`, `11K38`, `11T23`, `11Y16`, `37B99`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/density-barriers>\
**Website** <https://vasja34.github.io/preprints/math-pure/density-barriers/>

Research preprint, 27 December 2026. Codex provided AI assistance. Please send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com) with the theorem or example and the relevant input.

```bibtex
@misc{moldavskyDensityBarriers,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Universal Density Barriers for Small-Map Integer Factorization and Monotone Predictors in an Absolute Shtuka},
  year = {2026},
  note = {Research preprint, 27 December},
  orcid = {https://orcid.org/0009-0003-6223-4785}
}
```
