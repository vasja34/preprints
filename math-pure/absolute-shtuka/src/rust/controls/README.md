# Independent finite controls

**Website** <https://vasja34.github.io/preprints/math-pure/absolute-shtuka/>

The [Rust enumerator](../src/bin/shtuka-controls.rs) computes the tables from scratch. It uses only the standard library. The formula library computes ranks and periods separately. Each Python driver checks every row by a different method and compares the entire output with the supplied CSV, including the header. Run these commands from the article directory with Cargo and Python 3.12.

```sh
python3 -I -B src/rust/controls/finite/reproduce.py
python3 -I -B src/rust/controls/periods/reproduce.py
```

| Table | Inputs and output | Expected cases |
|---|---|---:|
| [interval](finite/data/interval.csv) | Two coordinates over integers modulo p² at p = 2, 3, 5, 7. Compare finite image size with the recorded exponent and defect. | 35,970 |
| [extension](finite/data/extension.csv) | Each of 256 matrices over the four-element field, on seven domains. Compare ranks before and after squaring and the combined image. | 1,792 |
| [torus](periods/data/torus.csv) | All ordered pairs of periods from 1 to 32. Return the product, number of diagonal orbits and orbit length. | 1,024 |
| [transfer](periods/data/transfer.csv) | Four primes and towers of degrees k dividing m dividing n with n ≤ 60. Check the recorded weights on the sampled inputs. | 2,952 |
| [window](periods/data/window.csv) | Standard normal upper tails from −3 to 3 in steps of 0.01, rounded in millionths. | 601 |

**Domain key.** Matrix codes pack the four entries into successive pairs of bits, lowest pair first. The field codes are 0, 1, θ, θ² in that order. Space −3 is zero, −2 the plane, −1 the horizontal line and 0 the vertical line. For k = 1, 2, 3 the reference generator is (k, 1) in field codes. The reader uses (1, s), hence s is the multiplicative inverse of k. The finite field identity k⁻¹ = k² for k ≠ 0 makes this conversion explicit. Squaring acts on the coefficients only.

The `stable` column marks the five domains defined over the prime field. Each of the two remaining domains has 30 rank changes, giving 60 in total. For other matrices on these same domains the rank can stay fixed. The viewer has a different domain of 64 one-row cases with 12 changes. The Rust enumerator checks the combined image by enumeration. The Python and Rust formulas compute its dimension as the sum of two ranks.

**Limits.** The cost is proportional to the enumerated inputs times the finite image search for each. The programs have fixed small bounds. Two labels (k = 0 and k = p + 1) in the interval calculation encode the same generator modulo p². The total counts cases. The reported defect alone cannot prove the reduction law A6. Selected tower weights and rounded samples cannot prove an infinite assertion. A changed byte, a mismatch in an assertion or a compiler error invalidates the corresponding comparison. See the [test suite](../../../tests/test_calculations.py) and [Gaussian error analysis](../../python/README.md).
