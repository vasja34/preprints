# Three switches and a Gaussian score

**Website** <https://vasja34.github.io/preprints/math-pure/feedback-loss/>

The [deck](drawing.svg) uses four blocks in score order. The [model](tables.js) builds the 48-card walk, checks error fractions and computes the two branches and the Gaussian step cost. The [controls](reader.js) highlight the current card and show the running rule, the target mix, local weight balance and a median obstruction. The opening deck is fixed. The instrument below it changes. See [the explanation](reader.html.in).

The branch view uses rounded constants for the integral root and the mask cutoff. For lengths between 0.8 and 2 the Gaussian panel integrates on one period by inverting a Fourier series. Its displayed bound uses the first three tails and a bound on the inverse displacement. A positive upper estimate alone gives no sign conclusion. The printed comparison uses rational bounds.

To rebuild from this directory run `python3 -IB dashboard.py --write`. Drop the final flag to check the exact bundle. The two scripts and the style sheet are embedded with their own content hashes. The page makes no network requests. Open the HTML file in the article root. The static experiment and its explanation remain available without scripts. With scripts the index follows the reader, the browser remembers changes and Reset all restores the opening.
