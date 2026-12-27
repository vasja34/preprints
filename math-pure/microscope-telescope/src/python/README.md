# Rational table and decoder

From the [article folder](../../README.md), run any of these commands with Python 3.11 or later. Only the standard library is needed.

```bash
python3 -IB src/python/reference.py
python3 -IB src/python/reference.py --depth 3
python3 -IB src/python/reference.py --depth 2 --dump
python3 -IB src/python/reference.py --sum 231/128
python3 -IB src/python/reference.py --sum 1421/768
python3 -IB src/python/reference.py --sum 15/8 --error 1/100
```

Expect 407 of 408 and 611 of 612 identical sums. The table includes both alternatives for each labelled query. The last three calls give `AB`, `reject` and `BA`. A rejected exact reading with loss 230/1536 violates both necessary ranges. A supported error is an inclusive absolute bound on the reported **sum** strictly below 43/3072.

[reference.py](reference.py) uses exact fractions. A row of the table is a constant plus the listed multiples of the two unknown triple ranks in B. They refer to masses 1/2 and 1/8, in that order. Repeated unknowns are shared. The rectangle [1/6, 1/4] × [0, 1/64] gives outer bounds. It need not be the attainable set. The address uses a subset of XYZ in that order, with `-` in a table standing for the empty subset, followed by k, i, j. A reference is always present except in the explicit control.

The driver streams the table. Its linear scan keeps only a constant number of records at once. Space for the counters grows with the number of bits in the depth. Invalid depths, masses and addresses are rejected. The [tests](../../tests/test_measurements.py) also exercise the binary masks on zero-based positions. The theorem uses ideal real-valued ranks. This program never infers an unknown Gaussian triple law from the examples.

## Build a worst pair at two levels

```bash
python3 -IB src/python/flags.py --mass 1/4 --atoms
python3 -IB src/python/flags.py --mass 1/8 --error 43/3072
python3 -IB src/python/flags.py --mass 1/8 --triple 0 --error 43/3072
python3 -IB src/python/flags.py --mass 233/1000
python3 -IB src/python/flags.py --mass 117/500
```

[flags.py](flags.py) accepts rational masses above zero through one half. It computes the least possible gap and a decision guarantee for a closed error bound per sum. A separate line gives the losses on the selected model. The first call shows 35/192 in either order and prints one weight per ordered word. At 1/8 the least gap is 43/1536. At half that gap two reports can meet. The third call uses a different local triple with greater separation, leaving the uniform guarantee unchanged. The last two calls straddle the exact boundary.

For a mass up to 1/3 you may supply a raised B triple from zero through the square of that mass. Above 1/3 the command implements the one indicated extremal choice. The program checks pair marginals, splits tagged axes into opposite cells and matches them by removing the smaller remaining weight at each step. At least one piece is exhausted per step. It computes intersections from those planes. This first example has only the smaller auxiliary comparison. See the [four-dimensional control](../rust/README.md) for both cuts.
