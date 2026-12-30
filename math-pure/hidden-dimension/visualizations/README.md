# Using the Reader Lab

**Website** <https://vasja34.github.io/preprints/math-pure/hidden-dimension/>

Open [dashboard.html](../dashboard.html) directly from disk. Keep the two PDFs beside it. No service, extension or external script is required. Use the numbered links to move between experiments. Use **Reset all** to restore the initial values. Without scripting the page retains the starting examples and their explanations.

In [Five nodes](../dashboard.html#question), predict the price before moving the outlined square. The group names, picture, fractions and one measured corner change together. [The excess](../dashboard.html#counts) is a separate six-integer input. Try the seven-node example, remove a child, break a capacity and reset. Counts are limited to 0 through 99 in this display. The [support experiment](../dashboard.html#support) varies one of fourteen fixed positions. The positions stay fixed. [Distance to an optimum](../dashboard.html#stability) combines 1 through 1,000 complete groups with a singleton. At ten copies the saved mass at the singleton and the two moves give transport cost 1/41.

Browser tests compare all 729 small count vectors with direct assignments of first and second children. They also verify each deletion word against all fourteen counts and check both ways of measuring the change in the last experiment.

From the reader root run `python3 -IB visualizations/dashboard.py` to compare the published page to the source assembly in memory. [The template](reader.html.in), [article controls](reader.js), [local data](tables.js), [styles](reader.css) and navigation files form one offline page. [The opening drawing](opening.svg) is also used in the root guide. The browser suite in [test_dashboard.py](../tests/test_dashboard.py) checks navigation, display and state. Run `bash src/verify_results.sh --quick --offline` with the [listed dependencies](../tests/README.md). That command skips the Lean replay.
