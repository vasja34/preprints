# Which calendar reveals a hidden word?

**Website** <https://vasja34.github.io/preprints/math-pure/hidden-runs/>

The [calendar](../dashboard.html#calendar) compares two reporting rules. Select 0, 1, 2 and then 0, 1, 3. Turn on day four and check whether one more complete word appears. Change the local weights, retain each date independently or vary the number of roles in a full run.

The [model](tables.js) uses projected gradient and all 256 calendars. The [reader controls](reader.js) keep the seven choices in browser history. Compare [the rational calculation](../src/python/reference.py). The [opening picture](drawing.svg) is also available separately.

To rebuild from this directory run `python3 -IB dashboard.py --write`. Drop the final flag to check the exact bundle. The two scripts and the style sheet are embedded with their own content hashes. The page makes no network requests. Open the HTML file in the article root. The static experiment and its explanation remain available without scripts. With scripts the index follows the reader, the browser remembers changes and Reset all restores the opening.
