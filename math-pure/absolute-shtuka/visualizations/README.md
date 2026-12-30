# Experiments with absolute shtukas

**Website** <https://vasja34.github.io/preprints/math-pure/absolute-shtuka/>

Open [dashboard.html](../dashboard.html) directly in a browser. All the styles, diagrams, scripts and small data tables are embedded. Navigation within the page and the worked examples are available with scripting disabled. External files in this directory are the inputs for a rebuild.

## Three experiments to try first

1. In [Two notebooks](../dashboard.html#object) choose 9, 27 and 81. The prime is fixed at 3 and the depths are 2 and 4. The first difference and the first time you can certify both depths are different events. At 81 you still cannot tell whether B has a fifth layer. Try 243.
2. In [Test a tower](../dashboard.html#depth) compare successive depths instead. Choose the larger of 1 and the largest valuation tested as the smaller depth. For an empty list start at 1. The next power gives a new answer. Change the prime and see which parts depend only on the exponent. In [Build a new pair](../dashboard.html#probe-list), type 2, 3 and 18 at three. Test 27 first on the fixed pair, then add it before rebuilding. The new pair now agrees at 27. Change the place to five and paste −125 directly from the paper.
3. In [Recognition](../dashboard.html#insight) keep 1/2 and 5/8. Compare the quarter and eighth grids. At 5/8, the smaller input gives yes and equality gives no. Move one slider to 1 and try the smallest grid. The endpoint forms a band by itself.

Try [the origin lattice experiment](../dashboard.html#origin-test) separately. It compares two fixed torsion-free systems at 3. Cover the totals and predict the missing weight on each entire module. For a new calculation vary the request for C below it. A request of ¾ contributes another ¾ on top of one unit, while the origin still loses one.

The grid compares strict inequalities with a common denominator of 16. The proof for arbitrary real readings, including unbounded thresholds, is in [Thresholds.lean](../src/lean/AbsoluteShtuka/Recognition/Thresholds.lean). The numerical examples show how to read one measurement. The classification theorem quantifies over every permitted paired input.

## Follow the construction

Open [Build Ω](../dashboard.html#build-omega) for the six illustrated steps in Chapter 5. In [the ruler experiment](../dashboard.html#thirds), choose 2 to 8 bits. For each of the $N=2^k$ bit strings, read its integer value $i$ and take letter number $\lfloor 3i/N\rfloor$ starting at zero. The numbers of strings per letter differ by at most one. Each share tends to one third.

## Other comparisons

| View | What changes | What stays fixed |
|---|---|---|
| [Cut](../dashboard.html#cut) | Standardized threshold | One binary path |
| [Overlap](../dashboard.html#overlap) | Shared or independent support | The two marginal measurements |
| [Order of operations](../dashboard.html#gap) | Multiply before or after reduction | One half and one scalar |
| [Bound](../dashboard.html#budget) | Exponents at 2 and 3 | The weight of the starting cut |
| [Finite field](../dashboard.html#field) | Row coefficients are squared | The chosen line |
| [Vector](../dashboard.html#motion) | The occupied position | The distinguished space |
| [Double](../dashboard.html#families) | Independent pieces are allowed | All marked diagonal ranks |
| [Profiles](../dashboard.html#profiles) | The weight chosen at each prime | Rational data and the prescribed reductions |

The [comparison view](../dashboard.html#atlas) shares parameters with the individual experiments. Changing the doubling pattern leaves the local weights alone. A local reset only resets its inputs. The fixed opening pair and the editable tower use different depth parameters.

## Check the data

Run `python3 -IB src/python/reference.py` and `python3 -IB visualizations/dashboard.py` from the root. The first command checks the [field operations](operations.csv), [line tests](lines.csv), [tails](tails.csv) and [embedded data](tables.js). The second compares the page against its [layout](reader.html.in), [styles](reader.css), [navigation](navigation.js), [interaction code](reader.js) and [navigation styles](navigation.css). The [browser tests](../tests/test_dashboard.py) run offline. See the [test instructions](../tests/README.md).
