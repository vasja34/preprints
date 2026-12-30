# Reading the examples offline

**Website** <https://vasja34.github.io/preprints/math-biology/observed-together/>

Open [dashboard.html](../dashboard.html) directly in a browser. Its six sections follow the [illustrated companion](../observed-together-companion.pdf). All figures, counts and code are local. The printed explanations and worked cases are usable without scripting. Use the section index for navigation. Browser Back and Forward revisit changes. Reset all restores the examples.

* Start with the [four cells](../dashboard.html#question). The dot and stroke name signals. Choose one to twelve cells and move the overlap between the attainable limits. The [static field](cells.svg) shows the initial case.
* Exchange second-site calls and then whole lines in [DNA phase](../dashboard.html#phase). Read which operation moves C away from A.
* Select a [printed row and two spellings](../dashboard.html#triplets). A common turn changes the question asked about both. A star stays visible and the table lookup continues.
* In [pair counts](../dashboard.html#mixtures) compare two particular reports and then check the guarantee over all count vectors. A repeated label in a sorted list counts again. The lab uses one graph on all 64 addresses for one or more pairs. Three pairs already include two. The four-copy obstruction explains the no-pair answer.
* [Recover copies](../dashboard.html#recover) is restricted to row 1 and the eight displayed bins. All other bins are zero. Each input lies between 0 and 99. The six edges are selected from the printed row. A shared endpoint has one remaining total even when it appears on several lines. Change a count, step forward and back, or compare the four presets. For arbitrary supports use [the general decoder](../src/python/reference.py).
* The [protein question](../dashboard.html#protein) asks what evidence of history would mean. It is a reading exercise.

The bundle uses [a template](reader.html.in), [a local copy of the rows](tables.js), [calculations](reader.js) and the accompanying styles and navigation. Run `python3 -IB visualizations/dashboard.py` from the article root to compare the assembled bytes. The optional `--write` rebuilds the file after an intentional source edit. See [the test guide](../tests/README.md) for scripted browser checks.
