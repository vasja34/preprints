# Using the offline Reader Lab

**Website** <https://vasja34.github.io/preprints/math-pure/smith-entropy/>

Open [the Lab](../dashboard.html) in a modern browser. Use the numbered index or follow a path below the opening question. On a phone choose Labels to see the section names. Escape closes them. Enter or leave a field to commit a change to browser history. Back and Forward restore committed states. Reset restores a single experiment. Reset all restores the opening cases. The static worksheets remain readable with scripts disabled.

## Decide, change, check

| Experiment | A hand prediction | Then change something |
|---|---|---|
| [Hidden number](../dashboard.html#question) | At 2 and 4 the yes answers leave four candidates. | A no at 8 leaves 4 and 12. Ask about 3. Enter incompatible answers and undo one. |
| [Diagonal](../dashboard.html#rise) | For two lines, 16 gives equality. | At 17 add one direction. The cap changes to 45. Input dimensions 1–8 and orders through one million are free. |
| [Flags](../dashboard.html#flags) | With UW the order (1,1) then (1,0) spends one common factor. | Reverse, then try UW0 and columns 1,1,2 followed by 2,−1,1. Inspect both weights and both tables. Omit the last column to test the endpoint. |
| [Split the four](../dashboard.html#split) | Doubling sees two different kernels. | Use a zero or a four. Supply your own two invariant factors and check the gcds. |
| [Missing replies](../dashboard.html#solve) | Among sizes at most 16 a yes at 16 forces 16. | Try 4=0 8=1. The earlier width must be at least the later one. Compare every proposed rival with the entered replies. |
| [Choose in order](../dashboard.html#strategy) | The first deal gives 1, 1, 0, 1. | Deal again. A fresh compatible group is selected locally. Each step reads one layer. Worst case selects the trivial group. Finish and undo one reply. |
| [Two losses](../dashboard.html#length) | At rank eight, two binary layers account for four of eight factors. | Change rank, cutoff or targets. Overspend demonstrates an inconsistent record. The finite family uses quarter units at a single fixed prime with up to three positive limiting layers. |
| [Actual cuts](../dashboard.html#cuts) | Zero is a symmetry point for a centered Gaussian of positive scale. | Change the inference. The bound determines neither equality nor an arbitrary realization. This is a guided logical check. |

The whole-number and dial experiments concern different observations. Fixed questions in the first exercise filter the surviving numbers. In the strategy experiment the next address is chosen from previous replies, even though the program simulating an oracle has private access to the dial sizes. See the exact [observation model](../smith-entropy.pdf#page=4).

Inputs beyond a displayed control's range are outside this calculator. A failed entropy test, inconsistent record and unfinished column list have distinct mathematical meanings. A cleared list is complete if every starting row is V. The price and log displays round to six decimal places. Integer products and budget decisions use exact arithmetic. Each flag uses at most four columns of size at most six in absolute value. Each absolute permutation sum is bounded by 4! × 6⁴, so all marginal numerators and denominators are safe integers. Larger powers use BigInt.

Blue and violet distinguish the first and second alternatives. Read the labels, shape and underlines as well. Solid and dashed sections of the length bar measure included and omitted binary length on the same scale. The logs below the diagonal instrument report the two values plotted on a shared scale. Print hides the navigation and controls while retaining explanations and the selected calculation.

## Rebuild

The [template](reader.html.in), [styles](reader.css), [model](tables.js), [controller](reader.js), [index styles](navigation.css) and [navigation](navigation.js) form one page. The opening [figure](divisors.svg) also appears in the main README. From the folder containing the two PDFs run

```bash
python3 -IB visualizations/dashboard.py
```

This checks exact bytes. Add `--write` to rebuild an edited copy including its script and style hashes. The page loads no remote resources. Opening a linked outside reference is a separate browser action. Run `bash src/verify_results.sh --quick` for the [browser tests](../tests/test_dashboard.py) and independent finite controls. The [guide](../tests/README.md) explains what this skips.
