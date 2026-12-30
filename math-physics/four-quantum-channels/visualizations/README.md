# Using the clock

**Website** <https://vasja34.github.io/preprints/math-physics/four-quantum-channels/>

Open [the offline Lab](../dashboard.html). Start with a prediction before looking at the two rows. Solid blue marks the original trip, dashed plum the shifted trip. A stay and a flip carry their own labels and numbers. The [ticket drawing](tickets.svg) shows the initial state. In the companion the same calculation appears on [the second page](../four-quantum-channels-companion.pdf#page=2).

## Four routes through the proof

1. [One tick](../dashboard.html#question) and [two trips](../dashboard.html#pairs) give free input. For a fresh check choose 1 → 2 and 4 → 7 with flip chance 1/4. Predict the two masks before and after the tick. Both start at 011. Then 001 and 101 disagree. Check [the carry](../dashboard.html#carry) one step at a time. Changing the number of labels reduces each old label modulo the new size.
2. [Duplicate a column](../dashboard.html#columns). A tie on one comparison leaves the full scan open. Try the transpose as a failed positivity control. [Group joint answers](../dashboard.html#ranks) on two, three, eight or nine names. Change one label, omit a comparison or lower the threshold to zero. Prime selection does not change the model's rank. The final box scan in this section always uses eight names and threshold one.
3. [Deal a device](../dashboard.html#identify). Ask 0000 first. The random deal is for practice. It does not model samples from a physical measurement. The trap withdraws the promise. [Choose addresses](../dashboard.html#addresses) to see which unobserved entries can change together. A third query after a promised identification can test the illustrative trap. It cannot generally verify membership.
4. [Share a coin](../dashboard.html#independence) to break the product law. At the [error bound](../dashboard.html#limits), vary a dephasing probability. The maximum is computed exactly for the selected family. For this family only the matching output position can contribute.

Static paper cases remain available if scripts or history are unavailable. With controls enabled check the current values in the instrument. Adjacent prose describes the fixed exercises. Use the browser's Back and Forward buttons to restore earlier choices, Reset within a section or Reset all in the index. At narrow widths the Labels button expands the index. Escape closes it. Print includes the current results. A link fragment identifies a section, not another reader's full state.

## Scope and implementation

[Finite arithmetic](tables.js) uses integer numerators, exact equality masks, and large integers for the stability test. Ranks use a finite Gaussian series for display on the stated domain only. The entropy and rank columns are rounded. The logical test uses equality, the word count and the sign of the threshold. The available examples limit the calculator. The proof covers all the dimensions and thresholds in the [paper](../four-quantum-channels.pdf#page=7).

[The controller](reader.js) renders controls, labels and results from the same state. [The template](reader.html.in), [styles](reader.css), [index styles](navigation.css) and [navigation](navigation.js) are bundled locally with hashes for the scripts and style. From the article root, `python3 -IB visualizations/dashboard.py` checks byte equality. To regenerate an edited copy use `python3 -IB visualizations/dashboard.py --write`. A deliberately changed copy no longer has the original package identity. See [browser checks](../tests/test_dashboard.py) and the [verification guide](../tests/README.md).
