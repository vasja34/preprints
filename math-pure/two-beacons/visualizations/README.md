# Reader Lab

**Website** <https://vasja34.github.io/preprints/math-pure/two-beacons/>

Open [dashboard.html](../dashboard.html) directly in a browser. No local server or network connection is needed, and the file enforces a strict `default-src 'none'` Content Security Policy with SHA-256 script and style digests.

## What you can explore

1. **Frequency-one prediction (`#question`):** predict whether a fixed frequency `k = 1` wave can split `N = 8,137` (`c = 5`) and how many root beacons it needs before revealing the harmonic cancellation (`1.99% → 99.92%`) and triangular collapse (`A(1) = -2`, beacons `(20, 59)`).
2. **Two beacons & opposite branches (`#beacons`):** pick a landmark semiprime (`8,137`, `77`, `143`, `323`, `899`, `1,147`) or enter any odd semiprime `N = rs ≤ 20,000` (`r, s > 3`) to inspect its public unit `c`, two beacons `(u, v)`, `A(1)`, `A(2)`, `gcd(A(1)² − 64c, N) = r`, opposite-branch Bernoulli sum `S₂` (`gcd = s`), harmonic pair amplitudes, and exact idempotent `e` versus the failed `X^N − X` proxy.
3. **Divisor sphere & critical half-width (`#sphere`):** inspect `Δ_N^sph(d) = log(d / gcd(N, d))` and orthogonal shadow `P_N v(d) = v(gcd(N, d))`, and slide the arc scale `η / η*(N)` from `0.50` to `4.00` to watch alien peaks jump from `0` (at `0.75 η*`) to `14` (at `1.50 η*`) and `41` (at `4.00 η*`) on `N = 77`.
4. **Orthogonal channels & smooth-order chain (`#channels`):** compute lag-1 autocorrelations `C_U(1) = −s`, `C_V(1) = −r`, conic counts `T(1), T(a)`, exact single-point variance `Var(Ξ) = N² − 2Ns − s²`, and test the conditional smooth-order chain `z_j = c^(D_B 2^j) mod N` on `N = 8,137`, `N = 221 (c = 67)`, and `N = 589 (c = 160)` against the exact per-`c` `iff` condition.
5. **Optimal divisor route & 1-bit toll (`#route`):** run the divisor-free `unpack(N, M(N)²)` decoder step by step on `N = 539`, `N = 847`, `N = 49`, `N = 360`, or any custom `2 ≤ N ≤ 2,000`, and slide the toll threshold `τ` to watch `Hit(N, τ)` jump from `0` to `1` at `N / p_max(N)`.

From the extracted directory run `python3 -IB visualizations/dashboard.py` to check that `dashboard.html` matches its editable HTML, CSS, and JavaScript sources (use `--write` to rebuild after deliberate edits). The Playwright suite in [test_dashboard.py](../tests/test_dashboard.py) tests all five instruments, script-free fallbacks, print layout, and 22 responsive viewports.
