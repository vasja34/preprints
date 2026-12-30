# Reading the examples offline

**Website** <https://vasja34.github.io/preprints/math-biology/overlapping-lookups/>

Open [the Reader Lab](../dashboard.html) from disk. The document contains the styles, drawings, code and data it needs. The nearby PDFs and article files are separate links. No server, account or network request is required for an experiment. Without JavaScript the text, diagrams and fixed examples remain visible.

1. [Serine](../dashboard.html#question). Predict a base, reveal the shared position, then change alanine to proline.
2. [All spellings](../dashboard.html#recover). Type 1 to 40 replies from the standard row and press Enter. A star is a retained stop. Lowercase is accepted. SA leaves four spellings, RGGG leaves eight and ERA fails across the shared arginine. The display limit is unrelated to the mathematical statement.
3. [Join pieces](../dashboard.html#join). Select C and GA. Change the table. The highlighted cell now gives a different pair. Selecting a surviving cell cannot repair the full record. The lab enumerates the two triples and their joint report independently.
4. [Lost reply](../dashboard.html#gap). Show or hide the middle letter of the report, then add flanks. The two outside answers still agree.
5. [Uncertainty](../dashboard.html#loss). Select a width from 1 to 10. Each bar gives the number of input words or equally likely starting phases, weighted by the size of their report class. For uniform words the lab counts directly to width five and applies the [size law](../overlapping-lookups.pdf#page=7) above five. The logarithmic mean is rounded to six decimal places. The phase example always uses eight possible starts.
6. [Four groups](../dashboard.html#groups). Decode a six-letter DNA input, change its fourth base or compare grouping policies. For each policy the lab checks all 256, 1024 or 4096 inputs. A collision refutes a particular space. Claiming that no space works requires testing every space. Move the common start of a periodic example to see why a difference can stay hidden indefinitely.

The browser's Back and Forward commands revisit earlier choices. Reset all restores the opening settings. To rebuild the single file from the template and source use `python3 -IB visualizations/dashboard.py --write` at the article root. Omit `--write` for an exact comparison. The [tests](../tests/test_dashboard.py) exercise the assembled file offline.

