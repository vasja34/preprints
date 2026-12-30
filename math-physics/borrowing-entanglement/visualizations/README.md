# Reader Lab

**Website** <https://vasja34.github.io/preprints/math-physics/borrowing-entanglement/>

Open [dashboard.html](../dashboard.html) from the extracted folder in a modern browser with JavaScript and BigInt. It works offline. Keep both PDFs and the source folders beside it for the reading links. Static captions remain readable without scripting.

Start with [four squares](../dashboard.html#question). Predict what changing the list will do before switching to the sine. Then [match the labels](../dashboard.html#match) for sides 0.8 and 0.6. Try target areas 0.75 and 0.25, then 0.64 and 0.36. The two middle products tie in the second trial. An invalid negative area should give a reason and no new distance. Reset before comparing to the printed example. [Higher orders](../dashboard.html#orders) distinguish equal entropy from identical spectra.

[Reader logic](reader.js) evaluates the finite examples and [tables](tables.js) supply the stored data. Sorting typed rational squares uses exact integer comparisons where indicated. Square roots, logarithms and plotted curves use floating point. Finite plots cannot certify an asymptotic rate. Analytic illustrations are separate from the list experiments.

From the root, run `python3 -IB visualizations/dashboard.py` with Python 3.12 to check the bundled bytes. For a modified copy, `python3 -IB visualizations/dashboard.py --write` regenerates the HTML from [the template](reader.html.in), styles, data and scripts. Run `bash src/verify_results.sh --quick` for [browser checks](../tests/test_dashboard.py) and numerical comparisons. [Setup and output](../tests/README.md).
