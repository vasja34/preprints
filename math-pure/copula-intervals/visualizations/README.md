# Using the Reader Lab

**Website** <https://vasja34.github.io/preprints/math-pure/copula-intervals/>

Open [dashboard.html](../dashboard.html) directly from disk. Keep the two PDFs beside it. No service, extension or external script is required. Use the numbered links to move between experiments. Use **Reset all** to restore the initial values. Without scripting the page retains the starting examples and their explanations.

In [Rooks](../dashboard.html#question), predict whether the two placements can be replaced by a single permutation. The two words are editable. The [repair selector](../dashboard.html#repair) uses the separate board after a specified swap. [Four weights](../dashboard.html#joint) exposes one crossing with an editable set of support labels. [Seven people](../dashboard.html#payments) uses six prepared plans. [Hidden sum](../dashboard.html#arity) accepts a reduced fraction and varies the number of inputs and the scale. It explores the projection specified in the theorem. The complete large board is outside the calculator.

Browser tests exercise the repair options, local support constraints, plan counts, fraction changes, rejected inputs and resets. The independent Python checks construct matrices rather than relying on the display.

From the reader root run `python3 -IB visualizations/dashboard.py` to compare the published page to the source assembly in memory. [The template](reader.html.in), [article controls](reader.js), [local data](tables.js), [styles](reader.css) and navigation files form one offline page. [The opening drawing](opening.svg) is also used in the root guide. The browser suite in [test_dashboard.py](../tests/test_dashboard.py) checks navigation, display and state. Run `bash src/verify_results.sh --quick --offline` with the [listed dependencies](../tests/README.md). That command skips the Lean replay.
