# Experiments to try

**Website** <https://vasja34.github.io/preprints/math-SO/splitting-and-observation/>

Open [the Reader Lab](../dashboard.html) directly. Each experiment starts from the same three trades unless you add the extra rule in the second one. No installation or network connection is needed. Read the cards as a row without spaces.

| Experiment | Prediction to make before checking |
|---|---|
| [The desk](../dashboard.html#question) | Can CC get shorter on the first move? Try erasing, then splitting. Change the hand to AC. The desk can display six cards. |
| [Legal moves](../dashboard.html#scan) | Trace BCABA from C and from AA. Edit the last letter. Enter up to twelve letters for each row. A start must be a form. With the extra trade the old trace remains for comparison. |
| [Counting](../dashboard.html#count) | Keep one input and advance the machine up to six times. Try AB, then A. Which input hides the changes? |
| [Instructions](../dashboard.html#copy) | Predict the **first** written copy of BAA on BB. Change the last slot of the recipe. The running form and each copy are shown separately. |
| [Hidden table](../dashboard.html#boxes) | Keep A,A and change just the extra row to B. The lights appear first. Open the calculation separately. Repeat with the switch. |
| [Neighbours](../dashboard.html#partners) | Make a guess before testing U,V. Inspect each candidate of the fixed light. Choose AAA and B. Add AA as a third setting T. Send each finished row W to the same light. Why do the answers differ? |
| [Unknown light](../dashboard.html#labels) | Choose a sealed example. Predict from the two labelled rows at C. Try a different X on the same maker. A single tie leaves both choices open. |
| [The next step](../dashboard.html#limits) | Ask what supplies the neutral point and whether the graph by itself chooses a direction. |

Inputs for counting, copying, multiplication and each setting admit one to six cards each. W admits twelve, and the last sealed game takes up to eight. Display bounds apply only here. The [handbook](../splitting-and-observation-companion.pdf#page=6) gives a method for any finite pair. A game with a fixed maker reveals three readings. The [claim about every detector](../splitting-and-observation.pdf#page=13) is a theorem about whole rows.

Use Tab and Enter or tap the controls. On a narrow screen, **Labels** expands the index and Escape closes it. Back and Forward revisit committed inputs. A reset can be local or apply to the entire page. Print gives a fixed worksheet with room to work. If scripts are disabled or the initial data fail their checks, the hand examples remain.

## How the page is made

[The template](reader.html.in), [style](reader.css), [initial data](tables.js), [experiments](reader.js) and [navigation](navigation.js) are assembled locally. The [trade drawing](trade.svg) is also embedded in the page. Letters and shapes identify the cards. The underline follows the spare C. The outlined vertex marks V whenever it belongs to the three-vertex window.

Run this from the extracted reader folder to compare the complete bundle, including its content policy, with the supplied sources.

```bash
python3 -IB visualizations/dashboard.py
```

[Browser checks](../tests/test_dashboard.py) compare the first wrong move, changed recipes, dark trials, intermediate candidates, touch and keyboard controls, reset, history, failed initialization and the worksheet. [Numerical controls](../tests/README.md) separately compare the mathematics.
