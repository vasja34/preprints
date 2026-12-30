# Exact finite experiments

**Website** <https://vasja34.github.io/preprints/math-physics/local-hilbert/>

From the article directory use Python 3.12. No numerical packages or network access are required.

```bash
python3 -IB src/python/reference.py
python3 -IB src/python/reference.py match 2 9
python3 -IB src/python/reference.py match 2 6
python3 -IB src/python/reference.py plane 25 20 32 18 34
python3 -IB src/python/reference.py plane 25 20 34 18 34
python3 -IB src/python/reference.py strict
python3 -IB src/python/reference.py four
python3 -IB src/python/reference.py scale 3 1/2
```

[reference.py](reference.py) without options checks six ordered tables against their digests. The combined and quick drivers also compare every byte with [Rust](../rust/README.md). The printed counts are 406,900 grid pairs, 66,066 matrix differences, 262,404 graph pairs, 66,066 projection counts and 564 certificate entries. Counts exclude headings. The numerical tests use integer arithmetic and exact fractions. The finite matrix routines support orders 1 through 4. A larger order may still satisfy the mathematical theorem. The threshold command can handle much larger orders because it operates on the radius and tolerance only.

[The calculation module](cards.py) encodes position (i, j) at bit k i + j, starting with position zero. The identity at order two is 9, and the anti-diagonal is 6. Both matching commands give optimum squared length 2. A singular shift is rejected. The plane commands use a squared radius followed by the four squared readings. Expect coordinates (3, 4), then a failed balance. Input fractions may be written as 1/2. These formulas assume certified axes and genuine distances. Passing a transcript through a formula cannot certify the measuring device.

For an explicit rational recording use `audit_recording(k, t, rows, cap)`. Supply one row of coordinates per packed card in increasing order at k from 1 to 3. The routine checks every rectangle, then returns the first least-cost pair, ordered by the smaller packed label, with the squared cost first, and the matching mean. See [changed examples](../../tests/test_cards.py). For exact sign coordinates `sharp` gives masks and a common denominator. Each squared length is the number of changed signs divided by that denominator. No rounded square root enters the comparison.

The `four` command takes the [four weight rows](../../local-hilbert.pdf#page=14) and checks all 65,536 matrices. `four_values(a)` returns two trace counts, three slacks and the two numerators of the squared distances. Divide the last two by 96 and 696 respectively. The third slack is deliberately negative at Y and Z. This rejects the trial score, even though every rank-one character passed.

The auxiliary sign sums in the rank table use the ordinary bit pairing. The projection and certificate tables use the trace of a product, which requires transposing one factor when using that pairing. The [seven printed rows](../../local-hilbert.pdf#page=12) supply the mask data. Transposing the three directions without moving the lists changes 70 to 62 and produces six failures in the upper test.
