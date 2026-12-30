# [One Bit to Factor Them All:<br>Sharp Query Complexity of Binomial Predicates and Linear Receiver Capacity in an Absolute Shtuka](binomial-predicates.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can one yes-or-no test miss a factor at the very edge?

Pick a composite number N (with binary length b(N) and smallest prime factor p*(N)) and a threshold k ≥ 0. Define the binomial probe C(N, k) = binom(N + k, k) and look at its remainder C(N, k) mod N — asking only one yes-or-no question: does C(N, k) mod N differ from 1?

Try N = 9 = 3 × 3 (where p*(9) = 3). For k = 1 and k = 2, binom(10, 1) = 10 ≡ 1 and binom(11, 2) = 55 ≡ 1 (mod 9): the alarm stays silent. At k = 3, binom(12, 3) = 220 ≡ 4 (mod 9): the alarm rings, and stays at 4 for k = 4 and k = 5. Now step to the boundary k = 6 = 2 × 3: binom(15, 6) = 5005 = 9 × 556 + 1 ≡ 1 (mod 9). The alarm drops completely silent!

Now compare two composite numbers with smallest prime factor p* = 5: N = 35 = 5 × 7 and N = 85 = 5 × 17. Both share the safe window 0 ≤ k < 10 and hit the boundary at k = 10. Does C(N, 10) collapse back to 1 for 35, for 85, or for both?

![Normalized safe-window binomial staircase C(N,k)/N for N=35 and N=85 showing collapse to 1 mod 85 at k=10 for N=85 and survival at 6 mod 35 for N=35.](visualizations/staircase.svg)

For N = 35, the second prime factor 7 lies inside (5, 10), raising the staircase a second time to 13 (mod 35) and leaving C(35, 10) ≡ 6 (mod 35) — the alarm survives. For N = 85, no prime divides 85 inside (5, 10) and 5 divides 17 + 3, so C(85, 10) ≡ 1 (mod 85) collapses silently back to 1. Test any integer N live in the [Reader Lab](dashboard.html#staircase).

- [Read the illustrated companion](binomial-predicates-companion.pdf) and [check the boundary cliff by hand](binomial-predicates-companion.pdf#page=2).
- [Open the research article](binomial-predicates.pdf) or jump straight to the [doubling-minus-one algorithm](binomial-predicates.pdf#page=8).
- [Trace factoring in 2(b(N)−1) queries](dashboard.html#factor), [pack three channels into two wires](dashboard.html#packing), or inspect the [Lean proof index](src/lean/results.csv).

## What we found

Inside the safe window 0 ≤ k < 2p*(N), the binomial probe C(N, k) = binom(N + k, k) satisfies C(N, k) ≡ 1 + mass(N, k) (mod N), where the divisor-mass increment mass(N, k) = sum_{2 ≤ i ≤ k, i | N} (N / i) satisfies 0 ≤ mass(N, k) < N. Because the increment stays strictly below N, C(N, k) can never wrap back to 1 (mod N) on p*(N) ≤ k < 2p*(N) (even at N = 2 or N = 6, where 1 + mass hits 0 mod N). Therefore the single bit β(N, k) = 1[C(N, k) ≢ 1 (mod N)] coincides exactly with 1[p*(N) ≤ k] and 1[gcd(N, k!) > 1]. At the boundary k = 2p*(N), silent collapse happens for odd N ≥ 3 if and only if N has no prime divisor in (p*, 2p*) and p* | (N/p* + 3), and for even N ≥ 2 if and only if N ≡ 2 or 10 (mod 24).

Forbidding risky jumps k ≥ 2θ doubles the exact minimax query complexity of monotone search on [2^r, 2^(r+1)−1] (for every r ≥ 1) from Bentley–Yao's unrestricted 1·r to **2r − 1** on [2, 2^(r+1)−1] and **2r** on the unbounded domain [2, ∞) (already forced on [2, 2^(r+1)]). Querying β(J, k) on each remaining cofactor J ≥ 2 via the oblivious doubling-minus-one algorithm (`factorSharp`) factors every integer N ≥ 1 completely in at most **2(b(N) − 1)** safe queries (tight for this schedule at N = 2^m and N = 12, and 0 queries for N = 1). This resolves the *query complexity* of integer factorization sharply; the *bit complexity* of evaluating one query remains open, and classical polynomial-time factorization is not claimed.

## Try it on paper

Compare five small composite numbers at their exact boundary k = 2p*(N), alongside their safe-window factoring counts:

| N | Smallest prime p* | Boundary 2p* | C(N, 2p*) mod N | Collapses? | Sharp queries (cap 2(b(N)−1)) |
|---:|---:|---:|---:|---|---:|
| 9 | 3 | 6 | 1 | Yes (unique prime square) | 4 (cap 6) |
| 10 | 2 | 4 | 1 | Yes (10 ≡ 10 mod 24) | 6 (cap 6) |
| 14 | 2 | 4 | 8 | No (14 ≢ 2, 10 mod 24) | 6 (cap 6) |
| 35 | 5 | 10 | 6 | No (extra prime 7 in (5,10)) | 8 (cap 10) |
| 85 | 5 | 10 | 1 | Yes (smallest odd squarefree) | 12 (cap 12) |

In the [worked hand example](binomial-predicates.pdf#page=15), N = 35 splits into [5, 7] in 8 safe queries (direct tariff 40) against a cap of 10, and the known-support Walsh–Hadamard decoder recovers 20/7 = 2² · 5¹ · 7⁻¹ in the exact minimum of 9 binary answers using calibration primes (401, 449, 641).

## Construction algorithm

1. **Safe doubling-minus-one sweep:** starting at t = 1, query β(J, 2^(t+1) − 1) (thresholds 3, 7, 15, …) until the first "yes" reply. Because every "no" proves p*(J) ≥ 2^(t+1), every query stays strictly below 2p*(J).
2. **Octave bisection:** binary-search [2^t, 2^(t+1) − 1] in t safe queries to isolate p = p*(J) exactly in 2t = 2(b(p) − 1) queries.
3. **Complete factorization:** append p, replace J by J / p, and repeat until J = 1. Superadditivity of b(·) − 1 caps total queries at 2(b(N) − 1).

See the [derivation](binomial-predicates.pdf#page=6) and [algorithm specification](binomial-predicates.pdf#page=8).

## Why it matters

Query efficiency and bit efficiency sit on opposite sides of a sharp wall. If evaluating one safe query β(J, k) costs at most A · b(J)^e bit operations, then complete integer factorization incurs total oracle cost at most 2A · b(N)^(e+1) (plus O(b(N)³) outer arithmetic). Conversely, any direct evaluation paying at least k steps (the direct tariff) faces a universal super-polynomial barrier on balanced semiprimes p < q ≤ 2p; symmetric perturbations in the kernel of fixed cyclic projections cancel the first Pascal peak at X^p without introducing any nonzero term on [0, 2p) \ {p}; and on the compact prime-branch space W of an absolute shtuka (where each prime branch p carries amplitude 1/log p and supports the factorization observable), d-dimensional linear receivers in the dual space C(W)* are governed exactly by d-block vector packing — capping three branches on two wires at 1/2 instead of 2/3, and amplitude visibility over primes in [X, 2X] at Θ(d/X). Fixing a known finite prime support S of size s collapses these barriers completely to exact sK-bit recovery.

## What was known and what changes here

The [prior-work section](binomial-predicates.pdf#page=5) separates Babbage–Sondow binomial primality tests, Bentley–Yao unrestricted search, Pollard–Strassen factorial evaluation, Auerbach–Lavi vector packing, Katona small-support adaptive trees, and Corrales-Rodrigáñez–Schoof support recovery from the sharp boundaries proved here: the complete odd/even collapse criteria at k = 2p*, the zero-gap 2r−1 / 2r safe-window minimax bounds, the 2(b(N)−1) factoring bound, the universal direct-tariff barrier, the formalized rank-2 separation 1/2 < 2/3, and Grunwald–Wang-safe sK-bit recovery over abelian base fields.

## Technical abstract

A single one-bit binomial predicate, queried adaptively at most 2(b(N) − 1) times at safe thresholds k < 2p*(J) across remaining cofactors J ≥ 2, completely factors every integer N ≥ 1 ([Theorem 2.1](binomial-predicates.pdf#page=2), [Theorem 2.4](binomial-predicates.pdf#page=3)), while single-query bit complexity remains open. We classify silent boundary collapse at k = 2p*(N) for both parities ([Theorem 2.3](binomial-predicates.pdf#page=3)), establish exact safe-window minimax search depths 2r − 1 (bounded) and 2r (unbounded), prove a super-polynomial direct-tariff barrier on balanced semiprimes ([Theorem 2.5](binomial-predicates.pdf#page=4)), characterize d-dimensional linear receivers in the dual space C(W)* of an absolute shtuka's prime-branch continuum W by d-block vector packing ([Theorem 2.6](binomial-predicates.pdf#page=4)), and contrast this with exact sK-bit Walsh–Hadamard recovery on a fixed s-prime support ([Theorem 2.7](binomial-predicates.pdf#page=4)).

## Proof and computation

The [Lean proof guide](src/lean/README.md) indexes 132 theorems and 201 declarations across 11 modules (`BinomialPredicates` and `BinomialPredicates.All`), verified without `sorry` or custom axioms, while cleanly separating machine-checked discrete theorems from the two analytic proofs (Banach-space vector packing on C(W)* and Chebotarev existence of calibration primes). The [Rust control crate](src/rust/README.md) sweeps all 12,000 integers (16,195,150 safe probes; 1,775 = 999 even + 776 odd boundary collapses; 263,042 sharp vs. 277,692 baseline queries) and all 512 Walsh–Hadamard inputs with zero external crates. The [Python reference](src/python/reference.py) independently verifies every landmark, cyclic cancellation, capacity witness, and Walsh decoding and confirms bit-for-bit parity with Rust. See the [Reader Lab guide](visualizations/README.md) for the interactive experiments.

## Reproduce the results

Open [dashboard.html](dashboard.html) locally in any browser (fully offline, strict CSP). From the extracted directory, run:

```bash
python3 -IB src/python/reference.py
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command runs the standard-library reference checks. The `--quick` command verifies the Lean source inventory, dashboard bundle, zero-dependency Rust crate, Rust/Python parity, and Playwright browser tests while explicitly skipping Lean compilation. The full command additionally compiles all 11 Lean modules from a clean tree, runs negative statement-mutation controls, and replays both proof roots with `leanchecker --fresh`. See the [test guide](tests/README.md) for environment details and outputs.

## Subject classification

- **Primary Subject** `math.NT` — Number Theory
- **Secondary Subjects** `cs.CC` — Computational Complexity · `math.CO` — Combinatorics
- **[MSC2020](https://msc2020.org/)** Primary `11Y05` · Secondary `68Q17`, `11A51`, `11B65`, `46B07`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/binomial-predicates>\
**Website** <https://vasja34.github.io/preprints/math-pure/binomial-predicates/>

Research preprint, 27 December 2026. Codex provided AI assistance. Please send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com) with the theorem or example and the relevant input.

```bibtex
@misc{moldavskyBinomialPredicates,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {One Bit to Factor Them All: Sharp Query Complexity of Binomial Predicates and Linear Receiver Capacity in an Absolute Shtuka},
  year = {2026},
  note = {Research preprint, 27 December},
  orcid = {https://orcid.org/0009-0003-6223-4785}
}
```
