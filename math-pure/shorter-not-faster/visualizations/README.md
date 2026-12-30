# Offline Reader Lab (`dashboard.html`)

**Website** <https://vasja34.github.io/preprints/math-pure/shorter-not-faster/>

Fully offline, zero-dependency, CSP-locked HTML laboratory built from `visualizations/{reader.html.in,reader.css,navigation.css,tables.js,reader.js,navigation.js}` using `python3 visualizations/dashboard.py --write`.

## Interactive Instruments

1. **Two-Part Audit Prediction (`#question`):** Spoiler-free opening puzzle testing route cost inversion (`100 × 10` vs. `80 × 13`) and adaptive `6`-smooth clock support on cyclic order `60 = 12 · 5`.
2. **Cost Inversion, Probe Depth & Paired-Total Churn (`#cost`):** Interactive `bv > au ⇔ v/u > a/b` calculator, quadratic probe-depth slider (`t* = 4`), audited `budget-pairs` / `paired371` tied-total churn selector (`236/512` and `72/1,024` flips), and `trade371` summary table.
3. **Sharp Width-3 Root Brackets (`#bracket`):** Live integer-division bucket allocator (`W4`: `H = 100, a = 31, b = 47`) switching between two-bucket confinement (`D = 5` → `{2, 3}`) and unique confinement (`D = 7` → `{2}`).
4. **Clock-Support Blindness & Monotone Time Windows (`#clock`):** Survival fraction `1/h` tester across `D ∈ {6, 30}` and interactive directed scan on horizon `L = 7` (`00` → scan up, `11` → scan down).
5. **Projective ECM Collapse, 4-Valued Mask DFT & 3D Walsh Parseval (`#signal`):** 84-bit Suyama ECM collapse ledger (`k = 797`, `M_bits = 1,374`), 4-valued non-unit divisibility-mask DFT selector (`N = 35, 77, 143`), and live 8-point 3D Walsh–Hadamard Parseval calculator (`8 · 173 = 31² + 423 = 1,384`).

## Rebuild and Verify

```bash
python3 -IB visualizations/dashboard.py --write
python3 -IB visualizations/dashboard.py
```
