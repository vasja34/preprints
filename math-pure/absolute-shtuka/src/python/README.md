# Exact local readings

**Website** <https://vasja34.github.io/preprints/math-pure/absolute-shtuka/>

[observations.py](observations.py) evaluates the power-tower formula of Theorem 12.1. Run it with small primes and nonzero integer multipliers. The last row always names the first separating power, even when it already occurs in the input. The values `width_h` and `width_k` are measured codimensions of the full images. The CSV records one place of the construction. All other primes can be treated independently.

```bash
python3 -IB src/python/observations.py --prime 3 12 45 81
```

The command checks the decimal output before printing any CSV. A separating power beyond the Python integer conversion limit produces a diagnostic and exit code 2. Here the largest valuation is four. Depth four and depth five agree on the chosen inputs. The extra row for 243 gives kernel sizes 4 and 5 and image codimensions 9 and 10. Use `--depths 2 4` to study the opening pair.

# Reading a cut to six decimal places

Run `python3 -I -B src/python/reference.py` from the paper directory with Python 3.12. It checks all four files in [visualizations](../../visualizations/). Add `--output /path/to/a/new/directory` to generate a separate copy. No packages, randomness, disk cache or network are required. An invalid input, an ambiguous rounding interval or a byte difference fails the run.

## What the numbers mean

* `operations.csv` lists the 16 ordered pairs of elements of the field with four elements. Codes 0, 1, 2 and 3 stand for 0, 1, θ and θ + 1. Coefficients are the two bits in increasing degree. Addition uses exclusive or. Multiplication reduces a binary polynomial modulo θ² + θ + 1.
* `lines.csv` lists the 64 choices of slope s and row (a, b). The last four entries are a + bs, a² + b²s and the two indicators of a nonzero image. At (θ, θ, 1) these columns are 0, 1, 0, 1. The generator (1, s) stays fixed. The [finite checks](../rust/controls/README.md) also test matrices with two rows.
* `tails.csv` gives the integer j, the upper tail of a standard normal at z = j/100 in millionths, the threshold b = z √(log 2) in millionths and half the upper tail in ten-millionths. At j = 100 the row is `100,158655,832555,793276`. Only the middle row represents the exact half by symmetry. `tables.js` carries these same signed integers, including the field tables.

## Error control

All bounds use exact fractions. Truncate the alternating arctangent series at 20 and 21 terms at 1/5 and 1/239 and use the identity π = 16 arctan(1/5) − 4 arctan(1/239). When subtracting, exchange the endpoints of the second interval. This bounds the normal density constant through the reciprocal square root. For log 2, use 24 terms of 2 atanh(1/3). The positive tail is at most 9/8 times its first term. Integer square roots with scale 10²⁴ round the lower endpoint down and the upper endpoint outwards.

On 0 ≤ t ≤ 3 set u = t²/2. The Taylor remainder for exp(−u) has the sign of the first omitted term. The polynomials through degrees 35 and 36 in u therefore bound the integrand from below and above. Integrate the polynomials exactly from 0 to z, multiply by the normalization interval and subtract the resulting interval from 1/2. For negative z use symmetry. Each sample costs at most 36 recurrence steps after initialization. The grid is deliberately bounded to 601 samples. These are finite numerical checks. The general law comes from the proof in the paper.

The three output columns are rounded **independently**. Acceptance requires the entire scaled interval to lie strictly inside one rounding cell. The absolute error is below 0.0000005 for the tail and threshold and below 0.00000005 for the independent overlap. Computing the probability from a rounded b can change the last digit. At j = −111, z gives 0.866500 while b rounded to −0.924136 gives 0.866501. Never use a rounded display as a subsequent input.

[Comparison tests](../../tests/test_calculations.py) also check symmetry, strict ordering, a floating-point calculation using `erfc`, invalid field values and out-of-range cuts. The independent Rust program handles finite fields and grids. It does not evaluate the Gaussian integral.
