# [Breaking Linear Cache Barriers: Nonlinear Sliding Counters, Dual Phase Filters,<br>and Montgomery Content for Integer Factorization in an Absolute Shtuka](cache-barriers.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can one integer counter break a linear cache barrier—or does it pay a hidden bill?

Suppose you watch an unknown odd composite integer N = 77 = 7 · 11 through a width-k = 3 coprimality window on the prime-branch observer interface of an absolute shtuka Ω′. Placed at x, the window inspects the three consecutive integers x + 1, x + 2, x + 3 and outputs U₇₇(x, 3) = 1 if all three are coprime to 77, and 0 if at least one shares a prime factor with 77.

**Try an offline linear table first.** Look at the 4 × 4 table M(i, j) = U₇₇(i + (3 − j), 3) for 0 ≤ i, j ≤ 3: every entry on and above the diagonal is **1** (all integers in the window stay strictly below 7), while every entry strictly below the diagonal is **0** (the window crosses 7). Because M is unitriangular, its determinant is 1 over *every* field K (even modulo 2). Therefore any *offline separable linear cache* U(x + y, k) = ∑ f_u(x) g_u(y) with zero online queries requires rank **r ≥ k + 1 = 4**—and on a dyadic window k = 2^b < p*(N)/2 (where p*(N) is the smallest prime factor of N), rank at least **2^b + 1**, exponential in the bit-width b!

**Predict before reading further.** (1) If you give up random-access jumps and slide the window one integer to the right at a time (x ↦ x + 1), can you track the exact same coprimality bit U_N(x, k) using **just one single integer register**, whether k = 3 or k = 2²⁰? (2) If so, does that give a free polynomial-time factoring shortcut, or where does the computational bill move instead? Before reading below or testing your guess live in the offline [Reader Lab](dashboard.html#question), make both predictions.

**Check by hand on N = 77, k = 3.** Store a single integer counter C₇₇(x, 3) counting how many of {x + 1, x + 2, x + 3} share a factor with 77, using the hit indicator b(z) = 1[gcd(77, z) > 1]. At x = 3, the window {4, 5, 6} has **C(3) = 0** hits (so U = 1). Sliding one step right drops 4 (b(4) = 0) and admits 7 (b(7) = 1), updating in one subtraction and one addition: **C(4) = C(3) − b(4) + b(7) = 0 − 0 + 1 = 1**, and the nonlinear threshold **U(4) = 1[C(4) = 0] = 0** flips immediately! That single register works for every k, breaking the offline linear cache barrier by changing three rules at once: sequential unit shifts instead of random access, **two fresh boundary GCDs per step** (so scanning to √N still pays Θ(√N) GCDs), and a nonlinear zero-test readout.

**Where the barriers survive (and honest limits).** Neither the sliding counter nor our phase filters yield polynomial-time general integer factorization, and none of our results is an unconditional circuit or Turing-machine lower bound. Three barriers survive nonlinearity completely: arbitrary subset-beacon masks on an odd prime factor r_f biject onto cycle edge-unions of C_{r_f}, forcing ≥ ⌊r_f/2⌋ bits of lossless state (exact cycle edge-union count U₇₉ = 19,746,989,890,722,951,446 > 2⁶⁴ at r_f = 79); fixed-schedule 4aN close-square corridors hit all 406 small semiprimes with 101 ≤ p < q ≤ 251 yet miss the 27-bit semiprime 114,189,877 = 10,007 · 11,411 across all 756 cells and obey an Ω(X^{2/3}/(log X)^{10/3}) coverage barrier; and on modular density towers m | M, Weil–Kloosterman cancellation holds interval contrast to O_ε(M^{1/2+ε}). Alongside these three barriers, three coordinate-loss mechanisms quantify what dropping a coordinate costs: unshifted 2-adic center squaring t² ≡ N (mod D²/4) loses exactly **1 bit globally** (2 bits per fixed root) relative to Steinfeld–Zheng's sum lift unless parity-shifted; scalar trace projection of the norm-1 distance phase introduces 4-vs.-2 aliases whenever the local-order gcd g = gcd(a, b) divides 2; and unnormalized Montgomery chains encode addition-path history inside common scaling factors without creating new independent factor bits.

![Comparison of the 4x4 unitriangular linear cache barrier on N = 77 (k = 3), the O(1)-state online sliding counter escape, and surviving structural barriers and coordinate-loss costs.](visualizations/barriers.svg)

- [Open the offline Reader Lab](dashboard.html#question) to test the N = 77 prediction puzzle, slide the O(1) counter and inspect F₂-rank matrices live, compare the 756-cell corridor miss on 114,189,877 against Steinfeld–Zheng's lost bit on 183,641, inspect 4-vs.-2 trace aliases on 3,569, and compare Montgomery addition paths to 7P at ℓ = 11.
- [Read the illustrated companion](cache-barriers-companion.pdf) and [see three one-input swaps that expose every mechanism](cache-barriers-companion.pdf#page=2).
- [Open the research article](cache-barriers.pdf) or jump straight to the [Construction Algorithm](cache-barriers.pdf#page=8).
- Inspect the [Lean proof index](src/lean/results.csv).

## What we found

Across four constructive barrier-and-escape theorems on the prime-branch observer interface of an absolute shtuka Ω′ (without claiming polynomial-time general integer factorization, unconditional complexity lower bounds, or an external Scholze-type identification of Ω′):

1. **Linear cache rank, finite-precision Newton closure, and nonlinear cycle edge-unions ([Theorem 2.1](cache-barriers.pdf#page=3)):** The monotone GCD prefix G_k(N) = gcd_{0≤i≤k}(N, C(N, i)) satisfies G_k(N) ≠ N ⇔ p*(N) ≤ k without boundary rebounds (e.g., C(95, 10) ≡ 1 mod 85 while G₁₀(85) = 17); tilted N²-lifts collapse onto untilted projections; and any offline separable linear cache over any field K for U_N(x + y, k) (2k < p*(N)) requires rank r ≥ k + 1 (≥ 2^b + 1 for dyadic k = 2^b). In R_m = (Z/mZ)[X]/(X² − c), Newton differences vanish identically at Kempner threshold d(m) = min{j : m | j!} (d(65,536) = 18), while over F_s[X]/(X² − c) block folding fixes exact shift rank j + 1 for j < s. Arbitrary subset-beacon masks Z_S(t) biject onto edge-unions of C_{r_f} (no 010), yielding ≥ 2^{⌊r_f/2⌋} distinct masks (U_n = 2U_{n−1} − U_{n−2} + U_{n−3}).
2. **Online sliding counter escape, corridor bounds, and Steinfeld–Zheng's lost bit ([Theorem 2.2](cache-barriers.pdf#page=3)):** The O(1)-state counter C_N(x + 1, k) + b_N(x + 1) = C_N(x, k) + b_N(x + k + 1) with nonlinear readout U_N = 1[C_N = 0] bypasses the offline linear rank barrier at 2 boundary GCDs per unit shift. A b(b + 1)-cell close-square corridor splits small-ratio semiprimes yet misses 114,189,877 across all 756 cells, matching the fixed-schedule barrier Ω(X^{2/3}/(log X)^{10/3}). Along the 2-adic address tree t² ≡ N (mod 2^k), unshifted center squaring mod D²/4 is periodic mod D²/8, losing exactly **1 bit globally** (8 vs. 4 classes mod D²/2) and **2 bits per fixed root** (4 vs. 1 class) relative to Steinfeld–Zheng's sum lift 2a ≡ r + r⁻¹ N (mod D²), whereas parity-shifted squaring t² ≡ N + D²/4 (mod 2D²) restores and sharpens the center class to period D².
3. **Dual phase filters, 4-vs.-2 trace aliases, Haar density towers, and Weil–Kloosterman decay ([Theorem 2.3](cache-barriers.pdf#page=4)):** The half-sum clock 2^C ≡ 2^J (mod N) (forced divisor D_loc ∈ {2, 4, 6, 12}) pairs with the norm-1 quadratic-algebra phase z = (5 + u)/(5 − u) in (Z/NZ)[u]/(u² − d) ((d/N) = −1), satisfying z^{(N−1)/2} = z^{ev}. Scalar trace produces **4 peaks** mod lcm(a, b) if and only if g = gcd(a, b) | 2 (and 2 otherwise), while full algebra coordinates pin the unique class ev. Frobenius subspace descent, Haar-orthogonal Pythagorean density towers, Weil–Kloosterman interval discrepancy O_ε(M^{1/2+ε}), and a carry-ordered lifted two-table band factorizer complete the filter layer.
4. **Montgomery differential-addition content and scheduling controls ([Theorem 2.4](cache-barriers.pdf#page=5)):** Over any DVR (O, v) with 2B(A² − 4) ∈ Oˣ, residue-field primitivity of (F, T, H) and xDBL is proved directly, forcing unit proportionality v(λ) = 0 and the exact content formulas c(R_+) = 2c(P) + 2c(Q) + c(D) + v(d₀ e₀) and c(R_2) = 4c(P) along unnormalized DAGs with weights (2, 2, 1) and 4—accompanied by horizon-permutation invariance and quotient-fiber collision controls.

## Worked witnesses (by hand and by control code)

All eight concrete witnesses are certified simultaneously in Lean 4, Rust 2024, Python 3, and the offline Reader Lab ([Example 10.1](cache-barriers.pdf#page=14)):

| # | Witness | Exact values | Verified outcome |
|---|---|---|---|
| W1 | N = 85 = 5 · 17 | C(95, 10) % 85 = 1 vs. G_k(85) = [85, 17, 17, 1] at k = 4, 5, 10, 17 | Rebound eliminated by monotone GCD |
| W2 | N = 77 = 7 · 11, k = 3 | 4 × 4 unitriangular M (rank 4); C(3) = 0 → C(4) = 1 | O(1) counter escapes rank-4 linear barrier |
| W3 | m = 65,536 & r_f = 79 | d(2⁸) = 10, d(2¹⁶) = 18, d(3⁹) = 21; U₇₉ = 19,746,989,890,722,951,446 | Exact Kempner closure vs. 65-bit nonlinear bound |
| W4 | N = 114,189,877 = 10,007 · 11,411 | b = 27; all 756 corridor cells = 1; Algorithm C splits directly | Machine-checked 27-bit corridor miss |
| W5 | N = 1,891 = 31 · 61 | Corridor (1,6)→61, (2,1)→31; 2⁹⁰²≡4; z⁹⁴⁵ = (1220, 1831), 2Re≡549 | All three phase mechanisms agree |
| W6 | N = 3,569 = 43 · 83, d = 3 | a = 44, b = 82, g = 2, lcm = 1804; trace peaks {20, 636, 1168, 1784} | Full algebra isolates unique hit 1784 |
| W7 | N = 183,641 (409 · 449) & 2,993 | α = 3, D = 8: SZ 4 vs. 7 global; fixed r = 1: 1 vs. 4; parity-shifted: {429} | Exact 1-bit global / 2-bit per-root separation |
| W8 | 10y² = x³ + x, P = (2, 1), ℓ = 11 | 5P + 2P (diff 3P, 11²|242) ⇒ c₁₁ = 2; 6P + P (diff 5P) ⇒ c₁₁ = 0 | Identical rational point 7P, distinct contents |

## Construction algorithm

1. **Algorithm A (Hybrid corridor, sliding-counter, and window factorizer):** scan the b(b + 1) close-square cells T(a, j) = ⌊√(4aN)⌋ + j; on a miss, fall back to complete block-window scanning (`solve`) or O(1)-state sequential sliding.
2. **Algorithm B (2-adic tree and parity-shifted Steinfeld–Zheng lift):** screen [⌈√N⌉, ⌊√(9N/8)⌋] mod D²/2 via Steinfeld–Zheng's linear lift a(r), and when r mod D is known and k − h is odd, sharpen to t² ≡ N + D²/4 (mod 2D²).
3. **Algorithm C (Carry-ordered lifted dual-phase band factorizer):** combine forced clock divisor D_loc ∈ {2, 4, 6, 12}, lifted local screens (m ∈ {8, 16, 9}), balanced two-table CRT splitting, and carry-ordered band meet-in-the-middle with optional norm-1 verification.
4. **Algorithm D (Exact Montgomery content tracker):** propagate c(R_+) = 2c(P) + 2c(Q) + c(D) + v(d₀ e₀) and c(R_2) = 4c(P) along unnormalized addition/doubling DAGs.

See the [derivation](cache-barriers.pdf#page=7) and [Construction Algorithm](cache-barriers.pdf#page=8).

## Proof and computation

The [Lean proof guide](src/lean/README.md) indexes **179 theorems (171 core + 8 witness) and 227 declarations across 11 modules** (`CacheBarriers` and `CacheBarriers.All`), kernel-checked in Lean 4.37.1 without `sorry` or custom axioms, while marking the exact boundary between machine-checked theorems and analytic proofs ([Section 12](cache-barriers.pdf#page=16)). The [Rust control crate](src/rust/README.md) (`unsafe_code = "forbid"`, `overflow-checks = true`, zero external crates) and independent [Python reference](src/python/reference.py) verify all 255 monotone/rebound checks, 551 full-rank shift matrices and 55,651 sliding-counter cells, Kempner thresholds and brute-force cycle edge-unions (r = 3..20) plus U₇₉, 406 small corridor hits vs. the 756-cell 27-bit miss, 141 balanced lost-bit pairs (395 vs. 752 global; 141 vs. 405 per-root), 229 dual-phase semiprimes (133 four-peak, 96 two-peak), 12 Haar-tower identities, 5 lifted band splits (including 114,189,877 and 33-bit 4,845,740,243), and all **24 Montgomery curves / 2,880 exact pairs** with bit-for-bit parity. See the [Reader Lab guide](visualizations/README.md) for the interactive experiments.

## Reproduce the results

Open [dashboard.html](dashboard.html) locally in any browser (fully offline, strict CSP). From the extracted directory, run:

```bash
python3 -IB src/python/reference.py
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command runs the standard-library reference checks. The `--quick` command checks the Lean source inventory, dashboard bundle, zero-dependency Rust crate, Rust/Python parity, and Playwright browser tests while skipping Lean compilation. The full command additionally compiles all 11 Lean modules from a clean tree, runs negative statement-mutation controls (`WrongRank`, `WrongLostBit`, `WrongContent`), and replays both proof roots with `leanchecker --fresh`. See the [test guide](tests/README.md) for environment details and outputs.

## Subject classification

- **Primary Subject** `math.NT` — Number Theory
- **Secondary Subjects** `cs.CC` — Computational Complexity · `cs.DS` — Data Structures and Algorithms
- **[MSC2020](https://msc2020.org/)** Primary `11Y05` · Secondary `11Y16`, `11A07`, `11L05`, `11G05`, `11T23`, `68Q17`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/cache-barriers>\
**Website** <https://vasja34.github.io/preprints/math-pure/cache-barriers/>

Research preprint, 27 December 2026. Codex provided AI assistance. Please send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com) with the theorem or example and the relevant input.

```bibtex
@misc{moldavskyCacheBarriers,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Breaking Linear Cache Barriers: Nonlinear Sliding Counters, Dual Phase Filters, and Montgomery Content for Integer Factorization in an Absolute Shtuka},
  year = {2026},
  note = {Research preprint, 27 December},
  orcid = {https://orcid.org/0009-0003-6223-4785}
}
```
