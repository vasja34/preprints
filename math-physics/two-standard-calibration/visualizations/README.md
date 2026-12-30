# Reader Lab

**Website** <https://vasja34.github.io/preprints/math-physics/two-standard-calibration/>

Open [the Lab](../dashboard.html) directly. No server or network is required. Predict the position of the third mark. Select a gap in the time row. Then change the budget and tolerance and inspect every start and end. Query 8 illustrates why a launch after one can matter. Try a display running 2% fast. At tolerance 1/50 it passes the unit comparison exactly at the threshold and fails the diagonal.

The ratio switch changes the arm illustration only. The budget experiment keeps the diagonal and accepts budgets 1 to 100 with six tolerances including zero. Cutoffs use integers. Coordinates and plotted differences are rounded for display. The [integer calculation](../src/python/reference.py) handles larger exact grids. Move the launch slider to inspect both early comparisons on the joined wave. The late control fixes the unit arm so both endpoints stay in the window.

From the extracted directory run `python3 -IB visualizations/dashboard.py` to compare the bundle with the HTML, CSS and JavaScript sources. Use `--write` after deliberate edits to generate the offline file. The browser suite in [the tests](../tests/test_dashboard.py) exercises navigation, changed inputs, rejection, printing and script-free access. The saved picture shows both equal longest gaps after the prediction.
