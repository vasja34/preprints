# Copying one choice

**Website** <https://vasja34.github.io/preprints/math-pure/common-factors/>

Read [the static diagram](drawing.svg) in terms of observed probabilities. The controls in [the reader](reader.js) change the finite cut list, toggle shared thresholds and test a copy count. [The model](tables.js) works in integers for all charges and mismatch bounds. Entropy and the copy cost are displayed numerically. A button for an upper cut retains its stored choice when changing the first cut hides it. Reset all restores the equal halves and two equal upper bins.

Two distinct recipes are shown. The first gives upper bounds on covariance loss and uniform discrepancy. The second guarantees strict inequality off the listed cuts. The last experiment assumes a single recipe with the trial column budget agreeing at every upper cut. Its estimates test a consequence of that hypothesis. It does not generate random samples.

To rebuild from this directory run `python3 -IB dashboard.py --write`. Drop the final flag to check the exact bundle. The two scripts and the style sheet are embedded with their own content hashes. The page makes no network requests. Open the HTML file in the article root. The static experiment and its explanation remain available without scripts. With scripts the index follows the reader, the browser remembers changes and Reset all restores the opening.
