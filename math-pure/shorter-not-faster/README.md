# [Shorter Is Not Faster: Reproducible Benchmarks, Negative Controls,<br>and Audits of Integer Factorization in an Absolute Shtuka](shorter-not-faster.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Does a shorter search always run faster—and does a passing benchmark transfer to random semiprimes?

Suppose you audit an integer-factorization search on the prime-branch coordinate interface of an absolute shtuka Ω′. Two everyday benchmark tests look decisive at first glance: a revised schedule trims distinct candidate starts by 20% (or ties its baseline at 338 solved inputs out of 512), and a restricted-clock probe solves 128/128 structured 256-bit semiprimes.

**Predict before reading further.** (1) If baseline schedule A runs a = 100 starts at u = 10 work units per start while candidate B cuts starts by 20% to b = 80 at v = 13 work units per start, does the shorter route run faster—and when two schedules tie 338-to-338 on 512 shared inputs, how many inputs can silently flip outcomes? (2) If a cyclic group of order 60 = 12 · 5 is probed only at 6-smooth ticks t = 2^i 3^j—even by an adaptive oracle that inspects the state x before choosing t—can both x = 15 and x = 16 return to 0 mod 60, and can any return-profile postprocessor tell order 5 apart from order 7? Make both predictions before checking below or testing them live in the offline [Reader Lab](dashboard.html#question).

**Check both predictions by hand.** First, total work is starts times per-start cost: A pays 100 × 10 = **1,000**, whereas the 20% shorter route B pays 80 × 13 = **1,040** (+4% slower!) because v/u = 1.30 > 1.25 = a/b (`shorter_is_slower`). In the audited single-core schedule cohort `trade371` (`Z → P`), **139 of 782 (17.77%)** fewer-start 84-bit inputs run strictly slower (31.84% on 80-bit `main`). On the paired budget cohort `budget-pairs` (`G` vs. `Z3`), tied totals 338 = 338 force `only_base = only_new`, hiding **236/512 (46.09%)** flipped inputs (`both = 220, gained = 118, lost = 118, neither = 56`, union 456) while mean starts worsen 17,636.25 → 20,080.83. Second, because gcd(5, 6) = 1, every 6-smooth tick satisfies 5 | tx ⇔ 5 | x (`arbitrary_choice`): x = 15 returns at t = 12, whereas x = 16 never returns (leaving exactly 12/60 = 1/5 returning states), and unsupported orders 5 and 7 share identical all-false return profiles (`postprocessor_blind`). That exact law explains why a restricted-clock probe solves 128/128 structured 256-bit inputs (`S`) yet **0/128** random controls (`R`, upper bound 6.53 × 10⁻²⁷), and why on the 260–264-bit control cohort `paired28` a fixed-grid Ω′ probe solves **0/8** random semiprimes where FLINT solves **8/8**.

**Honest scope.** Neither our audit laws nor any probe tested here yields polynomial-time general integer factorization, asymptotic superiority over standard engines, an unconditional complexity lower bound, or an external Scholze-type identification of Ω′. Instead, four constructive theorems turn recurring benchmark illusions into exact, machine-checked invariants.

![Summary of the four audit mechanisms: cost inversion and paired-total churn, sharp width-3 fixed-point root brackets, clock-support blindness vs. directed monotone scanning, and projective ECM collapse with 3D Walsh–Hadamard Parseval energy conservation.](visualizations/audits.svg)

- [Open the offline Reader Lab](dashboard.html#question) to test the two-part prediction puzzle, explore cost inversion and paired-total churn (cohorts `trade371`, `budget-pairs`, `paired371`), test width-3 root brackets (`D = 5` vs. `D = 7`), compare `D`-smooth clock blindness against directed monotone scanning, and inspect the 84-bit Suyama ECM collapse replay (`k = 797`), 4-valued mask DFT, and 3D Walsh–Hadamard Parseval split.
- [Read the illustrated companion](shorter-not-faster-companion.pdf) and [see three one-input swaps that test every audit](shorter-not-faster-companion.pdf#page=2).
- [Open the research article](shorter-not-faster.pdf) or jump straight to the [Construction Algorithm](shorter-not-faster.pdf#page=7).
- Inspect the [Lean proof index](src/lean/results.csv).

## What we found

Across four constructive audit and negative-control theorems on the prime-branch coordinate interface of an absolute shtuka Ω′:

1. **Cost inversion, optimal depth, slope separation, and paired-total blindness ([Theorem 2.1](shorter-not-faster.pdf#page=2)):** For a > b > 0 and u, v > 0, bv > au ⇔ v/u > a/b with exact rate factorization hits/starts = (hits/blocks)·(blocks/starts), Smith-type ratio ordering x/c_x ≥ y/c_y, unique quadratic probe-depth peak t/(a + bt)² ≤ 1/(4ab) at t* = a/b, and unimodular slope exclusion under |ad − bc| ≥ 1. Within-batch permutations preserve the first winning batch; equal aggregate totals on paired outcomes conceal exactly 2·only_base ≤ 2·min(T, n − T) flipped inputs; and cold-start setup amortization breaks even at k* = ⌈(s_fast − s_slow)/(r_slow − r_fast)⌉.
2. **Radical-ray spirals, carry-bit geometry, and width-3 root brackets ([Theorem 2.2](shorter-not-faster.pdf#page=3)):** Square-class rays scale radially, irrational slopes never return to the integer lattice, parallel floor translates satisfy unit segment balance ≤ 1, and fixed-point approximations a ≤ x < a + 1, b ≤ y < b + 1 (a, y < H, zH ≤ ab < (z + 1)H) pin w := xy/H inside the sharp width-3 enclosure z ≤ w < z + 3, guaranteeing a unique bucket q when r + 3 ≤ D and at most two adjacent buckets {q, q + 1} whenever D ≥ 3.
3. **Mandatory negative controls: clock-support blindness and monotone time windows ([Theorem 2.3](shorter-not-faster.pdf#page=3)):** Under D-admitted ticks (t | D^k), every coprime factor h cancels identically (h | choose(a)·x ⇔ h | x) even under arbitrary adaptive selectors, fixing exact survival fraction 1/h; two orders share a return profile iff they are equal or neither is D-supported, blinding every return-profile postprocessor to unsupported orders. Meanwhile, two rising Boolean branches on [0, L] disagree on the exact interval [min(a, b), max(a, b)), admitting sound and complete directed scanning from any start k ∈ [0, L] invariant under pointwise-equivalent scoring.
4. **Spectral, Schemmel, projective-ECM, compressed-code, and 3D Walsh audits ([Theorem 2.4](shorter-not-faster.pdf#page=3)):** Rounding S = 2 log p log q to f ≥ m − 2 fractional bits determines p + q uniquely for odd primes p < q < 2^m, while truncating at R < p collapses identically to 0. Schemmel counts A(p, q, k) = (p − k)(q − k) obey uniform curvature Δ²A = 2 and boundary peak q − p + 1, while I(δ) = θ² satisfies 0 ≤ (L²/2 − 2δ + δ²/6) − S ≤ δ³/45 unconditionally. Unnormalized Montgomery xADD collapses irreversibly to (0, 0) under any of three exact degeneracy conditions, distinct-field products (0, a₂)·(b₁, 0) = (0, 0) saturate both branches simultaneously, compressed Frobenius codes satisfy x^{pq+1} = x^{p+q} and x^{pq} + x = x^p + x^q, coherent cones factor uniquely through inverse-limit towers, the non-unit divisibility mask has exact 4-valued complex DFT p·1[p|k] + q·1[q|k] − 2 (3-valued off DC), and the 8-point 3D Walsh–Hadamard transform satisfies H(H(x)) = 8x and 8∑x_i² = H_0² + ∑_{r=1}^7 H_r².

## Worked witnesses (by hand and by control code)

All eight concrete witnesses are certified simultaneously in Lean 4, Rust 2024, Python 3, and the offline Reader Lab ([Example 10.1](shorter-not-faster.pdf#page=13)):

| # | Witness | Exact values | Verified outcome |
|---|---|---|---|
| W1 | Cost inversion (`100, 80, 10, 13`) | `100·10 = 1,000 < 1,040 = 80·13`; `trade371`: `139/782` slower | 20% shorter route runs 4% slower |
| W2 | Depth & slope separation | `a = 12, b = 3 ⇒ t* = 4 (1/144)`; `(31, 61)` slopes `(2,1),(1,1)` | Unique depth peak & `|p − q| > 29` certified |
| W3 | Paired-total blindness | `G` vs. `Z3`: `338 = 338` (`220, 118, 118, 56`); `Q` vs. `P`: `569 = 569` | Hides `236/512` (46.09%) and `72/1,024` flips |
| W4 | Width-3 root bracket | `H = 100, a = 31, b = 47, z = 14 ⇒ w ∈ [14, 17)` | `D = 5` hits `{2, 3}`; `D = 7` pins unique `2` |
| W5 | Clock-support blindness | `D = 6`, order `12·5 = 60`: `x = 15` returns, `x = 16` never | `12/60 = 1/5` return; `Profile_6(5) = Profile_6(7)` |
| W6 | Monotone time window | `L = 7, a = 2, b = 5`: window `{2, 3, 4}` | Scan from `0 → 2`, from `7 → 4`, from `3 → 3` |
| W7 | 84-bit ECM & Schemmel | `N = 11,552,463,190,319,537,703,422,197`, `s = 17`, `k = 797` | `xADD(5Q,2Q;3Q)` collapse persists to `p`; `Δ²A = 2` |
| W8 | Frobenius, DFT, & 3D Walsh | `2^78 ≡ 2^18 (mod 77)`; `N = 35` DFT `{10, 5, 3, -2}`; `x = [3,1,4,1,5,9,2,6]` | `8·173 = 31² + 423 = 1,384`; `H(H(x)) = 8x` |

## Construction algorithm

1. **Algorithm A (Paired contingency, cost-inversion, and cold-batch audit):** match baseline and candidate input-by-input, report all four paired cells and flip counts, measure `fewer_slower` rates against `a/b`, and compute exact cold break-even `k*`.
2. **Algorithm B (Certified width-3 root-bucket allocator):** compute integer `z = ⌊ab/H⌋` and `(q, r) = (z ÷ D, z mod D)`, emitting `{q}` when `r + 3 ≤ D` and `{q, q + 1}` otherwise.
3. **Algorithm C (Mandatory clock-support negative control and directed scan):** pair every structured `D`-supported cohort `S` with a matched random semiprime cohort `R`, and run complete up/down directed scanning on monotone branches.
4. **Algorithm D (Exact projective ECM collapse replay and spectral conservation audit):** replay Suyama ECM without using `p, q` to pinpoint the first `(0, 0)` collapse, check Schemmel curvature and dilogarithm bounds, verify Good–Thomas exact mask DFTs, and assert integer `3`D Walsh Parseval conservation across tower depths.

See the [derivation](shorter-not-faster.pdf#page=6) and [Construction Algorithm](shorter-not-faster.pdf#page=7).

## Proof and computation

The [Lean proof guide](src/lean/README.md) indexes **148 theorems (140 core + 8 witness) and 165 declarations across 11 modules** (`ShorterNotFaster` and `ShorterNotFaster.All`), kernel-checked in Lean 4.37.1 without `sorry` or custom axioms, while marking the exact boundary between machine-checked theorems and the four analytic proofs ([Section 12](shorter-not-faster.pdf#page=14)). The [Rust control crate](src/rust/README.md) (`unsafe_code = "forbid"`, `overflow-checks = true`, zero external crates) and independent [Python reference](src/python/reference.py) verify all 89 cost/depth/slope checks, 158 paired/permutation/cold controls, 17,728 width-3 root-bracket and segment-balance checks, 8,108 clock-support and 260–264-bit `paired28` checks, 2,549 exhaustive time-window runs, the exact 84-bit Suyama ECM collapse replay (`k = 797`, `M_bits = 1,374`), 105 Schemmel CRT pairs, 8 dilogarithm quadrature/cubic bounds, 25 Frobenius pairs, all **276 odd semiprime mask DFTs (`3 ≤ p < q < 100`)**, and the 4-level 3D Walsh Parseval tower with exact bit-for-bit JSON parity (`2,204` bytes). See the [Reader Lab guide](visualizations/README.md) for the interactive experiments.

## Reproduce the results

Open [dashboard.html](dashboard.html) locally in any browser (fully offline, strict CSP). From the extracted directory, run:

```bash
python3 -IB src/python/reference.py
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command runs the standard-library reference checks. The `--quick` command checks the Lean source inventory, dashboard bundle, zero-dependency Rust crate, Rust/Python parity, and Playwright browser tests while skipping Lean compilation. The full command additionally compiles all 11 Lean modules from a clean tree, runs negative statement-mutation controls (`WrongCostInversion`, `WrongDepthBound`, `WrongWalshFactor`), and replays both proof roots with `leanchecker --fresh`. See the [test guide](tests/README.md) for environment details and outputs.

## Subject classification

- **Primary Subject** `math.NT` — Number Theory
- **Secondary Subjects** `cs.CC` — Computational Complexity · `cs.DS` — Data Structures and Algorithms
- **[MSC2020](https://msc2020.org/)** Primary `11Y05` · Secondary `11Y16`, `11A07`, `11G05`, `68Q25`, `68W40`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/shorter-not-faster>\
**Website** <https://vasja34.github.io/preprints/math-pure/shorter-not-faster/>

Research preprint, 28 December 2026. Codex provided AI assistance. Please send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com) with the theorem or example and the relevant input.

```bibtex
@misc{moldavskyShorterNotFaster,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Shorter Is Not Faster: Reproducible Benchmarks, Negative Controls, and Audits of Integer Factorization in an Absolute Shtuka},
  year = {2026},
  note = {Research preprint, 28 December},
  orcid = {https://orcid.org/0009-0003-6223-4785}
}
```
