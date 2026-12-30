# Reader Lab

**Website** <https://vasja34.github.io/preprints/math-pure/beyond-fixed-marks/>

Open [dashboard.html](../dashboard.html) from the extracted directory. All computations and drawings run locally. Keep the PDFs, this directory and the rest of the reader tree together for the companion links and source checks. No server or network is needed.

## Try a question before looking at the answer

Start with [two halves](../dashboard.html#question). Choose the gap for a fresh domino. The two edges have different line styles as well as different colors. In [the hidden exercise](../dashboard.html#cut) ask either W or S first. When can you already decide? The six fractions are a guided exercise. The program applies the theorem to simulate an infinite reply. Each query costs one bit and represents an entire list.

For your own example change the inputs in a calculator, commit to a prediction and run it. You can record a prediction on paper. **Changed example** loads another set of inputs without solving it. Editing mathematical data clears the previous prediction and result. Use **Undo** once to drop pending edits or return to an earlier run. **Redo** restores it until a new attempt replaces that branch. Each board keeps up to forty recent attempts plus its initial state. **Reset** clears the board, **Reset all** the entire page. The question about hidden pieces and the free calculator below it have separate histories. Navigating to another section preserves the work on this page.

The worked examples give fixed hand calculations. The result beginning with your current inputs gives your calculation. If scripts are disabled or initialization fails, the hand calculations remain available. Tab between controls, use the arrow keys on focused wide tables, and press Escape to close the small-screen list of labels. Print to get a worksheet and the results of completed calculations. Print includes long test tables automatically and shows large fractions as exact products. Your foldouts return to their previous state.

| Experiment | Change and predict | Check independently |
|---|---|---|
| [Two lists](../dashboard.html#cut) | Compare 1/3 at a cut of 1/3 with 1/3 at a cut of 1/2. Does a small first gap imply coverage? | At the tie the first gaps are 8/27 and 512/729. [Block counting](../beyond-fixed-marks-companion.pdf#page=5) |
| [One window](../dashboard.html#window) | Use endpoints 1/3 and 2/3. Predict the first legal width. | Width 3 fails on the low side. Width 4 passes. Check the midpoint count in [the proof](../beyond-fixed-marks.pdf#page=7). |
| [Ruler](../dashboard.html#ruler) | Keep ticks 1 and 3, then shorten the stop from 3 to 2. | A maximum of 2 falls to 1. Use the [error allowance](../beyond-fixed-marks.pdf#page=11). |
| [Two stacks](../dashboard.html#ceiling) | Vary the ceiling through 0, 1 and 2. Try to get both halves at height 1. | Deduct the unavoidable charge from Y before subtracting. Check the [actual square counts](../beyond-fixed-marks-companion.pdf#page=7). |
| [Thin patches](../dashboard.html#patches) | Put four strips on the same left edge. Move them to unused ground. | The first charge is 131/192. The second is 15/16. The [infinite identity](../beyond-fixed-marks.pdf#page=14) uses nesting. |
| [Prime powers](../dashboard.html#menu) | Test 81, add it to the initial menu, predict the new distinguishing power. | At 243 both new kernels have 243 elements. The output counts are 1 and 3. See [the timing check](../beyond-fixed-marks-companion.pdf#page=10). |
| [Forgetting points](../dashboard.html#points) | Write a square array of bits. Predict the new column and separately what the marked comparisons imply. | A flipped diagonal disagrees with each row. [The two forbidden maps](../beyond-fixed-marks-companion.pdf#page=11) require different constructions. |
| [Four observers](../dashboard.html#observers) | Pick an input language and a desired comparison. | Read the corresponding hypotheses in [the paper](../beyond-fixed-marks.pdf#page=5). |

## Reading the limits

All mathematical decisions use integer or rational arithmetic. Heights, ticks and exponents are integers. The first gap bars truncate the fraction of a track at six decimal places before display. Pixel rounding and the scale of a thin strip can hide positive values. Use the exact tables. The grid budget of 12,000 bits is a conservative limit on expanding products. A factored product remains exact. A search stopped at width 64 or by that budget is incomplete. Neither limit is a mathematical obstruction. The two-column score is evaluated on a finite list of mutual costs. When both pieces exceed the ceiling, the empty test gives their total square counts. The Lab tries every split of each count, even beyond the height input limit, and keeps exactly the drawings with the observed costs. This extra finite check can narrow an interval. The arithmetic proof allows infinitely many test names and uses a choice of approximants.

In the clock experiment a star marks a formula-only prediction beyond the enumeration limit. The zeros for rebuilt systems use the theorem about the covered groups. A finite drawing of a matrix of bits supplies no evidence about infinite cardinalities by itself.

## Inspect the page

[Markup](reader.html.in) · [Styles](reader.css) · [Calculators](reader.js) · [Changed inputs](tables.js) · [Index behavior](navigation.js) · [Navigation layout](navigation.css) · [Opening drawing](halves.svg) · [Browser tests](../tests/test_dashboard.py)

From the article root check that the bundled HTML matches the sources, including the content policy hashes.

```bash
python3 -IB visualizations/dashboard.py
```

For a local modification, work on a copy. Run `python3 -IB visualizations/dashboard.py --write` in that copy to create its new bundle. See the [verification guide](../tests/README.md) for the offline reader checks.
