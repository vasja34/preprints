# Two thresholds for the same grid

**Website** <https://vasja34.github.io/preprints/math-pure/two-thresholds/>

The [deck](drawing.svg) has sixteen cards. The [model](tables.js) checks the window constraints, selection of cards, position in the two regions and price of one repair. The inverse normal calculation uses bisection on the central interval. The [controls](reader.js) synchronize the selected readings with the conditional tail display. Decimal prices are rounded, while the decision uses integer coordinates. See [static explanations](reader.html.in).

To rebuild from this directory run `python3 -IB dashboard.py --write`. Drop the final flag to check the exact bundle. The two scripts and the style sheet are embedded with their own content hashes. The page makes no network requests. Open the HTML file in the article root. The static experiment and its explanation remain available without scripts. With scripts the index follows the reader, the browser remembers changes and Reset all restores the opening.
