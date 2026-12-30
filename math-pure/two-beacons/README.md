# [Two Beacons on Frequency One: Orthogonal Character Channels, Divisor Spheres,<br>and Optimal Route Costs for Integer Factorization in an Absolute Shtuka](two-beacons.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can a single fixed frequency read a hidden prime factor of N = 8,137?

Suppose someone hands you an odd semiprime N = rs = 8,137 inside the prime-branch geometry of an absolute shtuka and asks you to read off a prime factor without searching over unknown frequencies. Pick the smallest public integer c ≥ 2 with Jacobi symbol J(c, 8137) = −1: here c = 5, computed from 8,137 alone without knowing any factors, and label the prime where 5 is a square as r and the other prime as s. Now mark a bright dot (Z₅(x) = 1) at every residue 0 ≤ x < 8,137 where gcd(x² − 5, 8137) > 1. Hidden inside 8,137, these 206 marks form a periodic two-beacon train repeating every r steps.

**Try the natural Fourier guess first.** Almost everyone listens to a periodic train with a standard cosine wave (the DFT). At fixed frequency k = 1, the cosine sum cancels to exact **0%**. Even if an oracle handed you the true prime frequency k = 103, the two beacons sit so close to quarter-turn cancellation that the cosine amplitude plunges to **1.99%** of full strength!

**Predict before reading further.** Without knowing either prime factor of 8,137: (1) can *any* simple periodic wave at fixed frequency k = 1 still return a nonzero integer that splits 8,137? (2) If so, how many of the 206 marks do you actually need to evaluate it—all 8,137 residues, all 206 marks, or just the first *two* marks? Before checking below or testing your guess live in the offline [Reader Lab](dashboard.html#question), make both predictions.

**Try it by hand on N = 8,137, c = 5.** Replace the cosine by the integer triangular wave K_N(x) = N − 4 min(x, N − x) (for 0 ≤ x < N). The first two positive solutions of gcd(x² − 5, 8137) > 1 are **u = 20** (since 20² − 5 = 395 = 5 · 79) and **v = 59** (since 59² − 5 = 3,476 = 44 · 79). Because the unknown cofactor s = 103 = 2 · 51 + 1 is odd, the 51 positive shifts u + jr (1 ≤ j ≤ 51) in (0, N/2) (descending slope −4) pair with the 51 shifts u + (s − j)r = N − (jr − u) in (N/2, N) (ascending slope +4), cancelling u inside every pair, while the unpaired j = 0 anchor x = u contributes N − 4u. Summing all 51 pairs plus this anchor collapses sN − r(s² − 1) − 4u = r − 4u, so the entire frequency-one sum depends only on the first two beacons: **A(1) = 2(v − 3u) = 2(59 − 60) = −2**. Immediately, A(1)² − 64c = 4 − 320 = −316 and **gcd(−316, 8137) = 79**! Meanwhile, doubling the harmonic rescues the standard DFT from 1.99% at k = 103 to **99.92%** at k = 206, and swapping the triangular kernel for the quadratic Bernoulli kernel K_N^(2) flips the extracted factor from 79 to the opposite prime **103** (S₂ = −172,834).

**Where the computational difficulty moves (and honest limits).** Removing the frequency search never produces a free polynomial-time factoring algorithm, and none of our theorems constitutes an unconditional complexity lower bound. Across all five constructions in the prime-branch geometry of an absolute shtuka, difficulty obeys an exact conservation law: continuous two-phase separation collapses outside critical half-width η*(N) = (1/2) log(1 + 1/N) ~ 1/(2N); single-point Monte Carlo estimation of lag-1 orthogonal channels incurs exact variance N² − 2Ns − s²; locating the two beacons (u, v) or computing A(1) without factors transfers the work into root-finding or dense weighted Jacobi-square sums (while naive X^N − X proxies and polynomial doubling break algebraically, and smooth-order chains split only smooth multiplicative orders); and computing the scalar optimal divisor-route cost M(N) or 1-bit toll Hit(N, τ) is deterministically polynomial-time equivalent to factoring itself.

![Comparison on N = 8,137 (c = 5): standard DFT vanishes at k = 1 and drops to 1.99% at k = 103 before jumping to 99.92% at k = 206, whereas the integer triangular wave at fixed frequency k = 1 collapses onto K_79 at the two beacons u = 20 and v = 59, returning A(1) = −2 and gcd(−316, 8137) = 79.](visualizations/beacons.svg)

- [Open the offline Reader Lab](dashboard.html#question) to test the N = 8,137 prediction puzzle, compute beacons/Bernoulli/idempotent values on any semiprime up to 20,000, slide the divisor-sphere arc width η/η*(N), test smooth-order counterexamples, and run the divisor-free `unpack` route decoder.
- [Read the illustrated companion](two-beacons-companion.pdf) and [see three one-input swaps that expose every rescue mechanism and barrier](two-beacons-companion.pdf#page=2).
- [Open the research article](two-beacons.pdf) or jump straight to the [Construction Algorithm](two-beacons.pdf#page=8).
- Inspect the [Lean proof index](src/lean/results.csv).

## What we found

Across five unified equivalence and cost-migration theorems in the prime-branch geometry of an absolute shtuka (without claiming polynomial-time integer factorization or unconditional complexity lower bounds):

1. **Divisor spheres and critical coherence width ([Theorem 2.1](two-beacons.pdf#page=2)):** under the log gcd inner product ⟨v(a), v(b)⟩ = log gcd(a, b), the Euclidean diameter sphere S_N on [v(1), v(N)] (squared radius ρ_N² = (1/4) log N) contains *exact* divisors (excess 0), has empty integer interior, projects every integer orthogonally onto P_N v(d) = v(gcd(N, d)), and separates every non-divisor by Δ_N^sph(d) = log(d / gcd(N, d)) ≥ log 2 (exact indicator I_N(d) = [d < 2 gcd(N, d)]). In the continuous two-phase hyperbolic lift H_{N,η}(θ), alien peaks vanish if and only if η ≤ η*(N) = (1/2) log(1 + 1/N), and for an odd semiprime N = rs the endpoint-subtracted interior normalized centered second moment equals (log(s/r))²/4 + η²/6.
2. **Orthogonal character channels at lag one and exact variance barrier ([Theorem 2.2](two-beacons.pdf#page=3)):** for odd N, the Gauss-sum kernel |G_N(k)|²/N = gcd(k, N) (failing at N = 2). For an odd semiprime N = rs with public unit a (J(a, N) = −1, χ_r(a) = +1, χ_s(a) = −1), divisor-free square-count combinations U = (R₁ + R_a)/2 − 1 = χ_r and V = (R₁ − R_a)/2 − J = χ_s are orthogonal and read C_U(1) = −s, C_V(1) = −r, C_{U+V}(1) = −(r + s) directly at lag 1 alongside exact conic counts T(1) = (r − 1)(s − 1) and T(a) = (r − 1)(s + 1) = N − 1 + r − s. Yet single-point Monte Carlo estimation Ξ(x) = −N U(x)U(x + 1) has exact variance N² − 2Ns − s², requiring Ω(r²) samples for constant relative error.
3. **Harmonic-pair floor and cubic collision decoding ([Theorem 2.3](two-beacons.pdf#page=4)):** for Z_c(x) = 1 − J(x² − c, N)² on odd semiprimes r, s > 3 with J(c, N) = −1, pairing harmonics (s, 2s) guarantees max(|Ẑ_c(s)|, |Ẑ_c(2s)|) ≥ Ẑ_c(0)/2 = s unconditionally. For f_c(x) = x³ + cx, the cubic collision-energy difference Δ_c^cub = E_c − E₁ = 2λ_s(2r − 1 − 2λ_r) recovers r directly from Δ_c^cub and J(−3, N).
4. **Two beacons on frequency one, Bernoulli branch swap, idempotent, and obstructions ([Theorem 2.4](two-beacons.pdf#page=4)):** the integer triangular wave K_N telescopes every odd residue class onto fixed frequency k = 1, giving A(1) = 2(r − 4u) = 2(v − 3u), r = gcd(A(1)² − 64c, N), and r = |A(1)| − A(2)/2 from only the two earliest beacons (u, v); setting δ₁ = |A(1)|/2, whenever r > 16c we have δ₁² ≥ r + 16c. Swapping to quadratic/quartic Bernoulli kernels selects the opposite factor s = gcd(S₂, N) (and s = gcd(S₄, N) for r ≠ 5), while squaring J transforms factor-blind moments L_m into factor-revealing moments M_m^mask ≡ 2sc^m (mod N) whenever m = 0 or (s − 1) ∤ 2m. In R_c = (Z/NZ)[X]/(X² − c), Q(X) = ∏(X − x) = X W_res yields the coordinate-free idempotent e = W_res D_res⁻¹ (gcd(e, N) = r, gcd(e − 1, N) = s); replacing Q(X) by X^N − X fails generically, naive doubling fails to close, and the smooth-order chain z_j = c^(D_B 2^j) mod N yields e at j = β − 1 *if and only if* odd(ord_r(c)), odd(ord_s(c)) | D_B and v₂(ord_r(c)) < β = v₂(s − 1).
5. **Optimal divisor-route equivalence and 1-bit toll ([Theorem 2.5](two-beacons.pdf#page=5)):** on saturated prime-by-prime routes from N to 1, removing prime factors in nonincreasing order uniquely minimizes the multiplicative state cost M(N) = ∏ n_i at every step simultaneously. From only (N, M(N)²), the exact block identity M(N)² = N^(μ+1) d^(μ−1) M(d)² lets the divisor-free decoder `unpack` recover the full prime-power factorization in deterministic polynomial time, and the 1-bit optimal toll Hit(N, τ) = [N / p_max(N) ≤ τ] binary-searches p_max(N) in O(log N) adaptive queries.

## Worked witnesses (by hand and by control code)

Compare six concrete witnesses verified across Lean 4, Rust 2024, Python 3, and the offline Reader Lab ([Example 10.1](two-beacons.pdf#page=14)):

| Witness | Input | Exact fixed-address outputs | Decoded factor / verdict |
|---|---|---|---|
| Divisor sphere & channels | N = 77 = 7 · 11, d = 14, a = 2 | Δ_77^sph(14) = log 2; alien leaks at 0.75/1.5/4.0 η*: 0, 14 (max 1/3), 41 (max 3/4); C_U(1) = −11, T(2) = 72, Var = 4,114 | r = 7, s = 11; cubic Δ₂^cub = −22 ⇒ 7 |
| Two beacons & Bernoulli | N = 8,137 = 79 · 103, c = 5 | u = 20, v = 59; DFT 1.99% → 99.92%; A(1) = −2, A(2) = −154; S₂ = −172,834 | gcd(−316, 8137) = 79; gcd(S₂, N) = 103 |
| Idempotent vs. X^N − X proxy | N = 8,137, c = 5 | W_res = 1,501, D_res = 677, e = 2,370 (full resultant 4,740); proxy P̃ = 7,851 | gcd(2370, 8137) = 79; proxy misses (gcd 1) |
| Smooth-order necessity | (221, c = 67) & (589, c = 160), B = 3 | 67⁶ ≡ (+1, −1) mod (17, 13); 160³ ≡ (+1, −1) mod (31, 19) | Splits despite v₂(r−1) > v₂(s−1) or odd(r−1), odd(s−1) ∤ D₃ |
| Optimal route & 1-bit toll | N = 539 = 11 · 7², M = 184,877 | `unpack` prime-power blocks (p^μ, μ) → [(11, 1), (49, 2)]; Hit(539, 48) = 0, Hit(539, 49) = 1 | 11 · 7², p_max(539) = 11 |
| Optimal route | N = 847 = 11² · 7, M = 456,533 | `unpack` prime-power blocks (p^μ, μ) → [(121, 2), (7, 1)] | 11² · 7 |

## Construction algorithm

1. **Algorithm A (Two-beacon, channel, cubic, idempotent, and conditional smooth-order decoder):** pick the smallest public c ≥ 2 with J(c, N) = −1; decode r = gcd(A(1)² − 64c, N) from any readout within error < 2 of A(1) (or from beacons (u, v)), opposite factor s = gcd(S₂, N) or −C_U(1), r from Δ_c^cub, or (r, s) from e; optionally run the bounded smooth-order chain z_j = c^(D_B 2^j) mod N with explicit non-smooth failure reporting.
2. **Algorithm B (Divisor-free `unpack` from (N, M(N)²)):** repeatedly find maximal j with n^j | q, set d = gcd(n, q / n^j), extract integer (j − 1)-th root of n / d, update (n, q) ← (d, (q / n^j) / d^(j − 2)), and verify ∏ p^μ = N.
3. **Algorithm C (1-bit toll binary search):** binary-search the minimal τ* ∈ [1, n − 1] with Hit(n, τ*) = 1 in ≤ ⌈log₂ n⌉ queries to peel off p_max(n) = n / τ* until n = 1.

See the [derivation](two-beacons.pdf#page=7) and [Construction Algorithm](two-beacons.pdf#page=8).

## Proof and computation

The [Lean proof guide](src/lean/README.md) indexes **153 theorems (143 core + 10 witness) and 188 declarations across 9 modules** (`TwoBeacons` and `TwoBeacons.All`), kernel-checked in Lean 4.37.1 without `sorry` or custom axioms, while marking the exact boundary between machine-checked discrete theorems and analytic Hilbert, integration, complex-exponential, Frobenius, and bit-complexity proofs ([Section 12](two-beacons.pdf#page=16)). The [Rust control crate](src/rust/README.md) (`unsafe_code = "forbid"`, `overflow-checks = true`, zero external crates) and the independent [Python reference](src/python/reference.py) verify all 261,632 divisor-sphere checks, 1,533 continuous arc checks, 127 odd-modulus Gauss sums (16,383 pairs), all 1,464 odd semiprimes (r, s > 3, N ≤ 10,000), 20,496 triangular folding equalities, 13,176 even-moment checks, 1,464 idempotent vs. proxy comparisons, 1,464 smooth-order `iff` checks plus counterexamples, 2,000 `unpack` decodings, and 19,900 1-bit tolls with bit-for-bit parity. See the [Reader Lab guide](visualizations/README.md) for the interactive experiments.

## Reproduce the results

Open [dashboard.html](dashboard.html) locally in any browser (fully offline, strict CSP). From the extracted directory, run:

```bash
python3 -IB src/python/reference.py
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command runs the standard-library reference checks. The `--quick` command checks the Lean source inventory, dashboard bundle, zero-dependency Rust crate, Rust/Python parity, and Playwright browser tests while skipping Lean compilation. The full command additionally compiles all 9 Lean modules from a clean tree, runs negative statement-mutation controls (`WrongThreshold`, `WrongFold`, `WrongHit`), and replays both proof roots with `leanchecker --fresh`. See the [test guide](tests/README.md) for environment details and outputs.

## Subject classification

- **Primary Subject** `math.NT` — Number Theory
- **Secondary Subjects** `cs.CC` — Computational Complexity · `cs.DS` — Data Structures and Algorithms
- **[MSC2020](https://msc2020.org/)** Primary `11Y05` · Secondary `11L05`, `11A07`, `11T23`, `11Y16`, `68Q17`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/two-beacons>\
**Website** <https://vasja34.github.io/preprints/math-pure/two-beacons/>

Research preprint, 27 December 2026. Codex provided AI assistance. Please send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com) with the theorem or example and the relevant input.

```bibtex
@misc{moldavskyTwoBeacons,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Two Beacons on Frequency One: Orthogonal Character Channels, Divisor Spheres, and Optimal Route Costs for Integer Factorization in an Absolute Shtuka},
  year = {2026},
  note = {Research preprint, 27 December},
  orcid = {https://orcid.org/0009-0003-6223-4785}
}
```
