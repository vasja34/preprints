# Reader Lab

**Website** <https://vasja34.github.io/preprints/math-pure/density-barriers/>

Open [dashboard.html](../dashboard.html) directly in a browser. No local server or network connection is needed, and the file enforces a strict `default-src 'none'` Content Security Policy with SHA-256 script and style digests.

## What you can explore

1. **Small-scale bet (`#question`):** predict how steeply balanced-semiprime small-map reachability falls between `X = 256` and `X = 262,144` before revealing the exact census curve.
2. **Elimination & shell landmarks (`#elimination`):** pick any of the 12 landmark semiprimes or enter a custom odd prime pair `(p, q)` to compute its exact `q`-free elimination polynomial `R_F(p)`, shell index `K`, maximal local clock divisor `D`, and public clock exponent `C`.
3. **Two-table CRT & Haar flatness (`#crt-haar`):** vary coprime table sizes `(U, V)` and offset `s` to inspect the unique carry decomposition `s + UV = aV + bU + kUV`, alongside a live `P`-periodic window contrast slider checking `|L - R|/(L + R) <= 1/(2k)` and exact uniform-half total variation `min(r, P - r)/h`.
4. **Mod-64 3-row bands & CRT rank (`#mod64`):** toggle residue classes `w mod 8` to verify that any two rows miss at least one of `{8, 32, 64}` while `{1, 3, 5}` spans all seven dyadic bands, and compare disjoint equal-density rows `w = 1` and `w = 9`.
5. **Early-hit law & spectral bounds (`#spectral`):** inspect the 4,950-pair early-hit census against `C_{3/4} * tau` (`C_{3/4} ≈ 1.276139625`), compare squareful (`N = 539`) versus squarefree (`N = 35`) Jacobi spectral mass, and view the 6397-bit rank-6 torus split on `N = 118,515,151`.

From the extracted directory run `python3 -IB visualizations/dashboard.py` to check that `dashboard.html` matches its editable HTML, CSS, and JavaScript sources (use `--write` to rebuild after deliberate edits). The Playwright suite in [test_dashboard.py](../tests/test_dashboard.py) tests all five instruments, script-free fallbacks, print layout, and 22 responsive viewports.
