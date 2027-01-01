# Formal scope

**Website** <https://vasja34.github.io/preprints/math-pure/third-input/>

[Pairs](Pairs.lean) proves seven theorems. The record and hull results work for arbitrary families of functions. Restrict the passing maps to endomorphisms when applying the equivalence to rings. The auxiliary theorem `closed_unique` assumes closure among all functions. The result `equal_valuations` uses the valuation inequalities as hypotheses.

[Pairs.All](Pairs/All.lean) adds ten theorems. Entry (i, j) is bit 3i+j, starting at the top left with bit zero. Read each binary vector in the same low-bit-first order. Mask 320 stands for the digit 000000101. The list `allowed` is the binary span of the five printed coefficients. `all_pairs` tests 64 binary input pairs. `no_triple` excludes a common member of that list on the three basis cards. `different_digits` checks one separating digit in two lists at eight.

The [index](results.csv) has 17 theorem rows and 12 definitions. Both import closures contain the first module. Avoid adding their declaration counts. The formal scope excludes construction of the two lists from polynomials, strict realization, classification, enumeration and the universal minima. See the [formal section](../../third-input.pdf#page=10) and [test guide](../../tests/README.md).
