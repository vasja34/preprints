# One past, many observations

**Website** <https://vasja34.github.io/preprints/math-pure/brownian-neighbours/>

Use [the laboratory](../dashboard.html) to change one row, a band and its lag, the phase of a four-cell walk and a prediction frequency. At 0.16 the sign test rules out a common history. Try 0.32 and explain why it no longer does so. The arch walk illustrates a different profile from the sign test.

The [model](tables.js) evaluates normal integrals by series and a Simpson sum. The [controls](reader.js) keep all seven choices in browser history. The [drawing](drawing.svg) is one sign row. Compare [the reference](../src/python/reference.py).

To rebuild from this directory run `python3 -IB dashboard.py --write`. Drop the final flag to check the exact bundle. The two scripts and the style sheet are embedded with their own content hashes. The page makes no network requests. Open the HTML file in the article root. The static experiment and its explanation remain available without scripts. With scripts the index follows the reader, the browser remembers changes and Reset all restores the opening.
