# From ranks and records to a fit

**Website** <https://vasja34.github.io/preprints/math-physics/noisy-tomography/>

Run from the extracted article directory. Python 3.12 and its standard library suffice. The inputs are public measurement labels and numbers in the stated units. No part of the general solver takes a hidden matrix.

```bash
python3 -IB src/python/reference.py cards
python3 -IB src/python/reference.py triple 5/2 2 4 --steps 2
python3 -IB src/python/reference.py triple 2 81/128 32/9 --steps 80
python3 -IB src/python/reference.py fit 1 1 1 1 2
python3 -IB src/python/reference.py fit 1 3 1 1 1 --unit
python3 -IB src/python/reference.py
```

- `cards` uses [ranks.py](ranks.py) to decode the thirteen thousandths in question order. It returns 2, 81/128 and 32/9. Only the subsequent scoring function has the true energies. It checks each answer against a rational enclosure of a Gaussian tail using Machin's formula, alternating Taylor bounds and dyadic square roots. The alternating H, L, H, L example is independent of those thirteen answers.
- `triple A B S` is for raw directions and penalty one. Enter decimals, integers or fractions. [exact.py](exact.py) starts in (0, 1 + max(0,A,B,S)]. For S = 4 above, step two keeps (5/2, 15/4] and returns (24/23, 4/23, 16/23) in order (a, c, b). At 80 steps the decoded ranks give approximately (1.993225586, 0.473886374, 0.617498714). The exact upper trial and a bound on its squared Frobenius error precede any interpretation of the rounded entries. The shortcut can return `None` while the full solution exists.
- `fit g penalty readings...` uses [solver.py](solver.py) with one reading for each row of the chosen g in [labels.tsv](../data/labels.tsv). The first two numbers are parameters. For g = 1 use three readings. Both examples above recover the identity at step zero. For `--unit` divide **each** energy by the squared length of the corresponding integer vector. The admissibility check requires a strictly supercritical rational penalty, except that the raw triple also accepts exact equality. For a safe choice use a right endpoint from [thresholds.tsv](../data/thresholds.tsv). Inverting the squared pairing matrix and checking shifted positive pivots reproduces these intervals.
- Without arguments [reference.py](reference.py) performs the internal controls. For the independent comparison see [Rust](../rust/README.md). The full [verification driver](../verify_results.sh) runs the comparison automatically.

For a negative fraction, place options first and insert `--` before the positional arguments. This keeps the command parser from treating a leading minus as an option. For example,

```bash
python3 -IB src/python/reference.py triple --steps 2 -- -1/2 2 4
python3 -IB src/python/reference.py fit --tol 1/10000 -- 1 1 -1/2 2 4
```

The two-step trial is (24/95, 4/95, 64/95). The second command continues to a certificate for the same input.

## Numerical limits

The general iteration diagonalizes real symmetric matrices with cyclic Jacobi rotations in binary64. A trial is only accepted after reinterpreting its entries as exact binary fractions, checking positive definiteness and testing the exact rational stationarity residual against [Proposition 7.11](../../noisy-tomography.pdf#page=8). The default tolerance is 1/10,000,000, with a check every 25 steps and at the budget. Use `--tol` and `--limit` to change these parameters. A failure to certify a trial within the budget, a range error or a rejected penalty gives no accepted answer. The printed pure correction is a numerical illustration, separate from the error certificate on the input to that correction.

The scale routine `rational_scan` takes a callback that reads a rank at a positive label multiplier. Supply rational parameters, a verified cutoff in the overlap and a maximum block radius. The callback must satisfy the assumed error bound. `calibrate` is a floating simulation of a growing search or a search on a supplied positive band. Its parameter check uses a rational gap, but the realized scales, comparisons and powers are rounded. Near contact or outside the numerical range these routines may stop without a guarantee. At zero error the analytic inverse gives a one-query solution. The examples make no claim about the cost of sampling a rank.
