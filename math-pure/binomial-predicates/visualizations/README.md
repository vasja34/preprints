# Reader Lab

**Website** <https://vasja34.github.io/preprints/math-pure/binomial-predicates/>

Open [dashboard.html](../dashboard.html) directly in a browser. No local server or network connection is needed, and the file enforces a strict `default-src 'none'` Content Security Policy with SHA-256 script and style digests.

## What you can explore

1. **Bet on the edge (`#question`):** predict whether `N = 35` or `N = 85` collapses silently at `k = 2p = 10` before revealing the exact residues.
2. **Safe staircase (`#staircase`):** inspect exact BigInt binomial remainders `C(N, k) mod N`, divisor mass, and `gcd(N, k!)` across `0 <= k <= 2p` for preset landmarks (`9, 10, 14, 35, 77, 85, 221`) or any fresh integer `2 <= N <= 500`, including the rejected unsafe jump at `k = 2p`.
3. **Factor in `2(b-1)` (`#factor`):** step through doubling-minus-one (`factorSharp`) versus the power-of-two baseline on any integer `2 <= N <= 12000`, inspecting query counts, safe ceilings, and direct tariffs.
4. **Three channels, two wires (`#packing`):** vary branch count `M` and receiver dimension `d` to compare the discrete sensitivity ceiling `d/M` against the exact linear packing bound `1 / ceil(M/d)` and test the rank-2 diagonal-dominance obstruction at `(M = 3, d = 2)`.
5. **Known support: 9 bits (`#walsh`):** choose any signed exponents `(e2, e5, e7)` in `[-4, 3]^3` (default `20/7 = 2^2 * 5^1 * 7^-1`) and step through all three lifted-modulus rounds (`m = 4, 8, 16`) at calibration primes `(401, 449, 641)`.

From the extracted directory run `python3 -IB visualizations/dashboard.py` to check that `dashboard.html` matches its editable HTML, CSS, and JavaScript sources (use `--write` to rebuild after deliberate edits). The Playwright suite in [test_dashboard.py](../tests/test_dashboard.py) tests all five instruments, script-free fallbacks, print layout, and 22 responsive viewports.
