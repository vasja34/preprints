# Reconstructing a table from the paid answers

**Website** <https://vasja34.github.io/preprints/math-pure/symplectic-tomography/>

The [reference calculation](reference.py) implements the inverse from [§7](../../symplectic-tomography.pdf#page=9). Use Python 3.12. All four programs in this directory use only the standard library. Run them from the extracted article directory.

```bash
python3 -IB src/python/reconstruction.py
python3 -IB src/python/reference.py
python3 -IB src/python/certificates.py
python3 -IB src/python/observations.py
```

## One exact calculation

A squared length is a rational number in this example. Represent an angle by the sign and square of its cosine. This starts **after** converting the probabilities. It avoids rounding an irrational cosine. An empty first tuple of angles means that the first vector has no earlier vector to compare with.

```python
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0, str(Path("src/python").resolve()))
from reference import Cosine, Readings, exact_decode

data = Readings(
    first=(1, 1),
    within=((), (Cosine(0, 0),)),
    across=((Cosine(1, F(1, 3)),),
            (Cosine(1, F(1, 6)), Cosine(1, F(2, 3)))))
assert data.count() == 6
assert exact_decode(data) == [[1, 0, 1, 1], [0, 1, 1, 2],
                              [1, 1, 3, 3], [1, 2, 3, 6]]
```

The field `first` supplies just the first block diagonal. Within column j, `within` has j entries and `across` has j+1, with indices starting at zero. No partner length is passed. In each prefix $r$ choose $q$ as the square of its first nonzero component, or one for the zero prefix. Ratios give $v=r/\sqrt q$. Use $qv^\top P^{-1}v$ for the squared radius, where $P$ is the leading block. Solve columns in descending order. Restore steps using the factor $\sqrt{q\tau^2}$ only when the prefix is nonzero. The previously restored tail supplies the other terms of the numerator. This handles a zero prefix even when the partner length is irrational.

A nonpositive pivot or a nonpositive remaining allowance gives `OutsideImage`. A nonsquare rational radicand that the computation needs gives `NeedsRadicals`. The latter says the current arithmetic cannot complete a step. Compatible real data may require such a step. These routines assume correctly labelled inputs in the order above.

## Numerical comparison

The generator uses seed `814729 + 100*g + k`. It builds an upper triangular R with positive diagonal and a symmetric S, solves for $R^{-\mathsf T}$ and forms the Gram matrix of the frame with block rows $(R,RS)$ and $(0,R^{-\mathsf T})$. Case zero sets S to zero.

- Run ten rational cases per size for one through nine pairs. Check symmetry, the symplectic identity, the number of readings, equality of all recovered entries and exact re-encoding.
- For each of one through forty pairs use case eleven with floating-point normal tails and joint cut fractions. Compare the mixed reconstruction with the original matrix. Discard first lengths and check the normalized target. Supply one bearing of a sum per pair and check the original matrix again. The columns of errors are largest absolute entry discrepancies in this order.
- Require a finite error strictly below $10^{-10}$ in each run. The tolerance describes this experiment only. Near a probability endpoint the finite implementation can lose precision or fail to invert. The [boundary example](../../dashboard.html#limits) explains why there is no uniform guarantee of this kind for the mixed inverse.

## Certified bounds and finite tables

[certificates.py](certificates.py) reads [all four designs](../../tests/data/designs.json). It computes an exact congruence, inverse and outward bounds and compares the full text of the corresponding Lean certificates. No floating-point decision enters these tests. The final printout displays millionths. [An independent test](../../tests/test_calculations.py) inverts each matrix at each of the two scales by elimination and checks the radicands again.

[observations.py](observations.py) compares the five CSVs and their embedded data byte for byte. [The table guide](../../visualizations/README.md) specifies the units. These scripts check examples. The [formal proofs](../lean/README.md) establish the conclusions for arbitrary inputs.
## A second way to reconstruct the same table

[One table, two routes](../../dashboard.html#workbench) gives both runs by hand. The [energy calculation](reconstruction.py) takes one callable that returns an exact squared length for a named integer combination. The decoder never receives a hidden frame. Call `labels(g)` to see the order of the first `g(g+1)` queries. For each of the two cases in the exercise their answers are `[1,2,5,4,6,9]`.

1. `candidates(2, [1,2,5,4,6,9])` polarizes the sums, restores the columns from right to left and returns both Gram matrices. Supply `trace=[]` and retain that list to see which branch dies.
2. `separator(tables)` compares predicted values using the candidates only. Here it chooses `(1,0,1,0)`. Calling the device on that label gives 7 or 3.
3. `reconstruct(g, ask)` runs those steps and returns the selected matrix. A singleton needs no last question. The script demonstrates both cases and compares with a fresh mixed run.

This implementation accepts exact integers or `Fraction` inputs. A negative discriminant removes a branch. A zero discriminant gives one child. If any positive discriminant needs an irrational square root, `NeedsRadicals` stops the whole calculation, even if another branch was rational. That limit belongs to this small example program. The existence and separation theorems use real numbers.
