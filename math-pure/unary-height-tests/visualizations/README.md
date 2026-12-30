# Where Did the Second Point Go?

**Website** <https://vasja34.github.io/preprints/math-pure/unary-height-tests/>

Open [the Reader Lab](../dashboard.html) directly after unpacking. It runs offline in a current Chromium browser. The entire exercise, its styles, figures, arithmetic and history logic are already inside that file. Local links open the two PDFs, proof index, examples and guides. Author links are optional external destinations.

[Compile the two lists](../src/python/compiler.py) with `compile_word` and [run the grid or bisection](../src/python/protocol.py). For a separate count, [the reference calculation](../src/python/reference.py) takes any valid generators of V from the plane editor. It lists the image and zero-fibre sizes for each order by enumerating the sixteen pairs. Run these commands from the article root.

```bash
python3 -IB src/python/reference.py --planes 0100 0010
python3 -IB src/python/reference.py --planes 1000 0100
python3 -IB src/python/reference.py --planes 0010 0001
```

Reading z first gives 8 × 2, 4 × 4 and 16 × 1 respectively. Reading x first always gives 4 × 4. The Lab implements these calculations locally in JavaScript. It does not invoke Python.

## A first run with the answers covered

1. In [Two dots](../dashboard.html#question), read the occupied columns. Predict the replies before choosing **Count over zero**. The shaded strip marks the inputs in column zero. The thin line under each frame carries the projected outputs. Adding the coordinates uses addition modulo two.
2. [Make the list](../dashboard.html#lists). Write the counts of the four partners on paper. Reading both coordinates without a zero condition would double count a free bit on a diagonal.
3. At [the observer's desk](../dashboard.html#compare) keep the pair, read z first and set A → B with k = 2. Pick the row group in which you expect a refusal. Ask twice. The second question has threshold −1/2. Run the full grid to see all 30 positions on each sheet, including those after the first failure.
4. [Reveal the planes](../dashboard.html#planes). Count distinct sums, then the framed zeros. Expand *Check the two F1 probes* on each sheet to see the doubled residues modulo four, the first reduction and the reduction after division. Cover them and read x first. Which discrepancy disappears?
5. Set up the sum challenge from B to A. Compare the grid with the [two-round search](../dashboard.html#search). The latter sends just one successful threshold per eligible row. If no yes arose on a row, it sends nothing. At zero rounds the prior interval alone remains.
6. [Change the kind of question](../dashboard.html#layers) or [try the depth exercise](../dashboard.html#depth). Slope and scalar settings are independent of the plane editor. In the scalar exercise **Measure p²** replaces the multiplier by the selected prime squared.

**Try a new case.** Keep U fixed. On A use 1111 and 0011. On B use 0001 and 0010. Apply and cover. Predict the number of zero entries in each square. Compare the pair with z first, B → A, at k = 2 and k = 4. The first grid passes even though F2 at −1 reads no, yes. At the finer mesh F1 at −1/4 reads yes, no. To reproduce these observations by overlap dimensions, run from the unpacked root

```bash
python3 -IB src/python/demo.py marks --a 0 --b 1 --k 2 --trace
python3 -IB src/python/demo.py marks --a 0 --b 1 --k 4 --trace
```

Here `--a` always describes the first observer. The command reconstructs the counts and replies. Different generating pairs can give the same dimension. The screen keeps the actual strings.

## States, limits and conventions

- **Free input.** Each V takes two distinct nonzero four-bit generators. The two sheets change together on *Apply and cover* or Enter. A rejected edit keeps the last applied data and explains the error. Each sheet can be any of the 35 binary planes. U stays fixed. The pair and the sum are the two expressions offered here. Use [the compiler](../src/python/compiler.py) for other typed expressions.
- **Schedules.** The grid uses k from 1 to 8 and the search uses 0 to 6 rounds. The grid on heights starts at −1 and ends at 1. The first-layer grid runs from 0 to 1 and uses the external shift q − 1. Every threshold is strict. Outputs are exact integers or reduced fractions. A grid position costs one reply on each side. The adaptive search counts the two sides separately.
- **Independent exercises.** Choose one of the four slopes modulo four. For the scalar test use p in {2,3,5,7}, any nonzero integer with absolute value at most 1,000,000, a displayed threshold and two depths from 0 through 6. These ranges describe the controls. The general statements have their own hypotheses in [the research article](../unary-height-tests.pdf#page=6).
- **Reading the color.** A has a blue label and solid rule. B has a plum label and broken rule. Each cell lists the source first, even when it is B. An unasked question shows a dot. A refusal is marked *fail* as well as shaded. The common zero carries a frame. In the opening, N uses squares on a broken edge, E uses circles on a solid edge. The two small examples use separate names.
- **Navigation.** Select a number in the right index. On a narrow screen use *Labels* to read the names and Escape to close. Wide grids scroll within their own frame. Tab to that frame to scroll with the keyboard. Browser Back and Forward revisit applied settings. Reset all restores the starting experiments. Unapplied edits are temporary. The page uses local browser history and makes no network requests to compute a result.
- **On paper.** With scripts disabled or initialization interrupted, the pencil version remains available. Printing starts from the original worked sheets. The final page contains either blank tables or a separate record of applied settings and results. Closed answer keys stay covered in that record.

## Check the implementation

[Arithmetic](tables.js) enumerates the small groups and computes the bit replies by integer comparisons. The schedulers know the plan and the chosen precision. They obtain information about the two hidden sheets only by calling functions that return a single strict comparison bit. The [interaction code](reader.js) records applied experiments and renders each transcript. The cover simulates limited access in a game. The entire finite model is in the file. The computations demonstrate the protocols. They cannot decide the infinite hypothesis.

[Source page](reader.html.in) · [Article styles](reader.css) · [Index styles](navigation.css) · [Index behavior](navigation.js) · [Browser tests](../tests/test_dashboard.py)

From the article root run `python3 -IB visualizations/dashboard.py` to compare the offline page byte for byte with its bundled sources, including its style and script hashes. To rebuild after a local edit, add `--write`. This replaces only `dashboard.html`. The [test instructions](../tests/README.md) describe the independent arithmetic and layout checks.
