"""Drive the real local HTML and verify the arithmetic visible to a reader."""

import csv
from itertools import permutations
import sys
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from unittest.mock import patch

from playwright.sync_api import sync_playwright
import pytest
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture(scope="module")
def browser():
    # Chromium creates a Unix socket below its temporary directory. The
    # per-run report tree can exceed the platform's socket path limit.
    cache = Path(os.getenv("XDG_CACHE_HOME") or Path.home() / ".cache")
    if len(os.fsencode(cache)) > 45:
        cache = Path.home() / ".cache"
    cache.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(prefix="lab-", dir=cache) as tmp:
        paths = dict(TMPDIR=tmp, TMP=tmp, TEMP=tmp)
        with patch.dict(os.environ, paths), sync_playwright() as pw:
            machine = os.environ.get("CHROMIUM") or shutil.which("chromium")
            driver = pw.chromium.launch(
                executable_path=machine, args=["--disable-background-networking"]
            )
            try:
                yield driver
            finally:
                driver.close()


sys.path.insert(0, str(ROOT / "src/python"))
import from_sheet as build


def open_reader(context, errors):
    page = context.new_page()
    page.set_default_timeout(3500)
    page.on("pageerror", lambda error: errors.append(str(error)))
    page.on("console", lambda msg: errors.append(msg.text) if msg.type == "error" else None)
    page.on(
        "request",
        lambda request: errors.append(request.url) if not request.url.startswith("file:") else None,
    )
    page.goto((ROOT / "dashboard.html").as_uri())
    page.wait_for_function("document.documentElement.classList.contains('ready')")
    page.evaluate(
        "new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(()=>resolve(true))))"
    )
    return page


@pytest.fixture
def view(browser):
    errors = []
    with browser.new_context(offline=True, viewport={"width": 1460, "height": 936}) as ctx:
        page = open_reader(ctx, errors)
        yield page
    assert not errors, errors


def choose(page, key, keytype="set"):
    page.locator(f'button[data-{keytype}="{key}"]').click()


def fill(page, **inputs):
    for name, value in inputs.items():
        box = page.locator("#" + name)
        if box.evaluate("node => node.tagName") == "SELECT":
            box.select_option(str(value))
        else:
            box.fill(str(value))


def text(page, g):
    return page.locator("#out-" + g).inner_text()


def rows(name):
    with (ROOT / "src/data" / (name + ".csv")).open(encoding="utf8") as fp:
        return list(csv.DictReader(fp))


@pytest.mark.parametrize("enabled", [True, False])
def test_touch_and_landscape(browser, enabled):
    with browser.new_context(
        offline=True,
        java_script_enabled=enabled,
        has_touch=True,
        viewport={"width": 393, "height": 852},
        device_scale_factor=2,
    ) as ctx:
        view = ctx.new_page()
        view.goto((ROOT / "dashboard.html").as_uri())
        for width, height in [(393, 852), (852, 393)]:
            view.set_viewport_size({"width": width, "height": height})
            if enabled:
                button = view.locator('[data-pick="p"]')
                button.tap()
                assert "Only P" in text(view, "bet")
            assert view.locator(".after-bet").is_visible()
            assert view.locator(".tall-pair").is_visible() == (width < 540)
            view.evaluate("window.scrollTo(0,0)")
            if enabled:
                view.evaluate(
                    "new Promise(done=>requestAnimationFrame(()=>requestAnimationFrame(()=>done(true))))"
                )
            assert view.evaluate("document.documentElement.scrollWidth<=innerWidth")
            assert view.evaluate("""()=>{
             const box=s=>document.querySelector(s).getBoundingClientRect();
             return Math.abs(box(".mast").bottom-box(".rail-title").bottom)<1 &&
              box("main").right<box(".rail").left
            }""")
            if enabled:
                button.scroll_into_view_if_needed()
                view.locator('[data-desk="bet"] [data-history="reset"]').tap()


def test_options_fit_the_picker(view):
    """A page can fit even when the selected name is cut off."""
    fill(view, sheet="own", correction="custom")
    for width in (280, 320, 375, 390, 420, 480, 540, 541, 760, 850, 1024, 1200, 1460):
        view.set_viewport_size({"width": width, "height": 810})
        narrow = view.evaluate("""() => {
          const g = document.createElement("canvas").getContext("2d");
          const cut = [];
          for (const field of document.querySelectorAll("select")) {
            const s = getComputedStyle(field);
            g.font = [s.fontWeight,s.fontSize,s.fontFamily].join(" ");
            const space = field.clientWidth - parseFloat(s.paddingInlineStart)
              - parseFloat(s.paddingInlineEnd) - 20;
            for (const option of field.options)
              if (g.measureText(option.text).width > space) cut.push([field.id,option.text,space]);
          }
          return cut;
        }""")
        assert not narrow, (width, narrow)


def test_prediction_board_and_failure(view):
    p = view
    assert not p.locator(".after-bet").is_visible()
    choose(p, "both", "pick")
    assert "Only P" in text(p, "bet")
    choose(p, "p", "pick")
    assert text(p, "bet").startswith("Correct")
    assert p.locator(".after-bet").is_visible()
    assert (ROOT / "visualizations/boards.svg").read_text().strip() in (
        ROOT / "dashboard.html"
    ).read_text()
    assert "Out of reach" in text(p, "board") and "= 3. To get" in text(p, "board")
    choose(p, "plum")
    assert "Reachable" in text(p, "board") and "r = 0, s = 1" in text(p, "board")
    choose(p, "diagonal")
    assert "= 6. To get" in text(p, "board")
    choose(p, "six")
    assert "18/20" in text(p, "board") and "Out of reach" in text(p, "board")
    assert "(2, 18)" in p.locator("#out-board svg").get_attribute("aria-label")
    choose(p, "ty:2", "change")
    assert "r = 1, s = 1" in text(p, "board")
    fill(p, M=5)
    assert "must divide" in text(p, "board") and p.locator("#out-board svg").count() == 0
    fill(p, M=1, h=1, tx=1, ty=0, sx=0, sy=0)
    assert "Zero start" in text(p, "board") and "is not the origin" in text(p, "board")
    fill(p, tx=0)
    assert "is the origin" in text(p, "board")
    fill(p, sy=1)
    assert "Unavailable on the five names" in text(p, "board")
    for wrong in ("", "0", "1.5", "13"):
        fill(p, M=wrong)
        assert "calculator limit" in text(p, "board")


def test_meaning_of_board_and_count_colors(view):
    """Track filled dots, visible notes and selected answers across rerenders."""
    p = view

    def paint(selector):
        return p.locator(selector).evaluate("""e=>{
          const s = getComputedStyle(e);
          return [s.backgroundColor, s.color, s.borderLeftColor];
        }""")

    indigo = "rgb(85, 54, 158)"
    white = "rgb(255, 255, 255)"
    note = ["rgb(241, 238, 251)", "rgb(35, 31, 54)", "rgb(98, 67, 171)"]
    assert paint("#out-bet") == note
    for key in ["both", "p"]:
        choose(p, key, "pick")
        selected = ".first-instrument [aria-pressed=true]"
        p.locator(selected).hover()
        assert paint(selected) == [indigo, white, indigo]
        assert paint("#out-bet") == note
    for orientation, arrows in [(".wide-pair", "Left, indigo"), (".tall-pair", "Above, indigo")]:
        fig = p.locator(orientation)
        assert arrows in fig.locator("desc").text_content()
        assert fig.locator('[fill="#55369e"] circle[r="4"]').count() == 15
        assert fig.locator('[fill="#8a365c"] rect[width="8"]').count() == 40
        assert fig.locator('circle[r="11"][fill="none"]').count() == 2
    for board, shape, tone in [("plum","rect","#8a365c"), ("blue","circle","#55369e")]:
        choose(p, board)
        assert paint("#desk-board [aria-pressed=true]") == [indigo, white, indigo]
        assert p.locator("#out-board polygon").get_attribute("stroke") == tone
        assert p.locator(f'#out-board svg {shape}[fill="{tone}"]').count() > 0
        if board == "plum":
            assert paint("#out-board .result") == note
    choose(p, "eisen")
    bars = p.locator("#out-order svg")
    assert bars.locator('rect[fill="#55369e"]').count() == 7
    assert bars.locator('rect[fill="#8a365c"][stroke="#fff"]').count() > 0
    assert "Indigo base" in text(p,"order")


def test_two_comparisons(view):
    p = view
    assert "Both trays witness" in text(p, "trays")
    assert [z.replace("\n", "") for z in p.locator(".cards").all_text_contents()] == ["bco", "bco"]
    choose(p, "extra")
    assert "Same class" in text(p, "trays") and "counts disagree" in text(p, "trays")
    assert p.locator(".cards").all_text_contents() == ["abcof", "bcoo"]
    assert "Marked, but these trays fail" in text(p, "trays")
    choose(p, "up")
    assert "No trays can work" in text(p, "trays")
    choose(p, "zero")
    assert "Z is (0, 0)." in text(p, "trays") and "Both trays" in text(p, "trays")
    # A stationary difference of height three. Pad both trays by an extra f.
    fill(p, z="c c c", left="fcc", right="fab")
    assert "(0, 3)" in text(p, "trays") and "Both trays witness" in text(p, "trays")
    fill(p, z="f")
    assert "Different classes" in text(p, "trays") and "Same letters" in text(p, "trays")
    for bad in ("", "  ", "O", "9", "<em>"):
        fill(p, z=bad)
        assert "nonempty pile" in text(p, "trays") and p.locator("#out-trays i").count() == 0


def test_pasting_cannot_change_the_last_card(view):
    def paste(name, s):
        node = view.locator("#"+name)
        node.focus()
        node.select_text()
        view.keyboard.insert_text(s)
        assert node.input_value() == s
    fill(view, left="a", right="a")
    for count in (24, 47):
        paste("z", "o "*count+"c")
        got = text(view, "trays")
        assert "Z is (0, 1)" in got and "No trays can work." in got
        paste("z", "o"*count+"c")
        assert text(view, "trays") == got
    paste("z", "o"*49)
    assert "at most 48 letters" in text(view, "trays")
    fill(view, sheet="own")
    paste("rules", "a=ao,b=bo,c=co,o=af,"+" "*170+"f=bc")
    paste("unit", "o "*47+"c")
    assert "First everywhere positive k = 5" in text(view, "move")
    paste("unit", "o"*48+"c")
    assert "at most 48 letters" in text(view, "move")
    paste("factor", "X "*46+"AD")
    assert "The product is (0, −1)" in text(view, "box")
    paste("factor", "X"*47+"AD")
    assert "at most 48 letters" in text(view, "box")


def table_data(page, caption):
    return (
        page.locator("table")
        .filter(has=page.get_by_text(caption, exact=True))
        .locator("tbody tr")
        .evaluate_all(
            "rs => rs.map(row=>Array.from(row.cells).map(el=>el.innerText.replaceAll('−','-')))"
        )
    )


def test_add_identity_to_the_same_law(view):
    choose(view, "plusUnit")
    assert "First root x = 1" in text(view, "move")
    assert "Why keep one original card?" in text(view, "move")
    assert "(22, 13, 6, 21, 10)" in text(view, "move")
    got = table_data(view, "Tried list after 5 copies of H per input")
    for i, col in enumerate(zip(*(r[1:] for r in got))):
        expected = [int(x) for x in rows("five")[i]["positive"].split()]
        expected[i] += 1
        assert list(map(int, col)) == expected


def test_add_identity_to_the_same_law(view):
    choose(view, "plusUnit")
    assert "First root x = 1" in text(view, "move")
    assert "Why keep one original card?" in text(view, "move")
    assert "(22, 13, 6, 21, 10)" in text(view, "move")
    got = table_data(view, "Tried list after 5 copies of H per input")
    for i, col in enumerate(zip(*(r[1:] for r in got))):
        expected = [int(x) for x in rows("five")[i]["positive"].split()]
        expected[i] += 1
        assert list(map(int, col)) == expected


def test_make_a_move(view):
    p = view
    cols = rows("five")
    assert "First everywhere positive k = 5" in text(p, "move")
    for caption, spec in [
        ("Signed replacement list", "signed"),
        ("Tried list after 5 copies of H per input", "positive"),
    ]:
        got = table_data(p, caption)
        assert [" ".join(x) for x in zip(*(r[1:] for r in got))] == [r[spec] for r in cols]
    assert "(21, 13, 6, 20, 10)" in text(p, "move")
    choose(p, "short")
    assert "A zero is left" in text(p, "move")
    fill(p, spare=2)
    assert "A debt remains" in text(p, "move")
    choose(p, "one")
    assert "1, 2, 2" in text(p, "move") and "No possible move" in text(p, "move")
    assert not p.locator("#out-move").get_by_text("Signed replacement list").count()
    choose(p, "other")
    assert "First root x = 2." in text(p, "move") and "w² = (−4, −5)" in text(p, "move")
    assert "11 columns" in text(p, "move")
    choose(p, "split")
    assert "At zero level" in text(p, "move") and "First root x = 0" in text(p, "move")
    fill(p, trace=0, norm=1)
    assert "No possible move" in text(p, "move")
    fill(p, trace=4, norm=3)
    assert "First root x = 1" in text(p, "move")
    fill(p, sheet="own")
    assert p.locator("#rules").is_visible()
    fill(p, unit="acc", basis="c")
    assert "outside the mark" in text(p, "move")
    fill(p, unit="cc", basis="acc")
    assert "must give a basis" in text(p, "move")
    fill(p, unit="c", basis="acc", rules="a=aa,c=cc")
    assert "graph search" in text(p, "move")
    fill(p, rules="c=aa")
    assert "Each child" in text(p, "move")
    fill(p, rules="x=xx", unit="x", basis="x")
    assert "two free positions" in text(p, "move")
    fill(p, rules="a=aa,a=aa")
    assert "just one rule" in text(p, "move")
    fill(p, rules="A=AX,B=BX,C=CY,X=AC,Y=BZ,D=DY,Z=DD", unit="D", basis="AD", trace=1, norm=2)
    assert "At level 1" in text(p, "move") and "7 columns" in text(p, "move")
    fill(p, rules="A=AX,B=BY,C=CX,D=DY,X=BD,Y=AC", unit="B", basis="A")
    assert "outside the mark" in text(p, "move")


def test_same_input_three_products(view):
    p = view
    for k, w, value, sign in [
        ("neg", "(0, −1)", "determinant 2.", "No nonzero dot"),
        ("pos", "(0, 1)", "determinant 0.", "nonzero dot is erased"),
        ("nil", "(0, 0)", "determinant 1.", "exactly one dot"),
    ]:
        choose(p, k)
        assert "The product is " + w in text(p, "box")
        assert value in text(p, "box") and sign in text(p, "box")
        assert [p.locator("#" + i).input_value() for i in ["factor", "other"]] == ["AD"] * 2
    choose(p, "badbox")
    assert "No law" in text(p, "box")
    choose(p, "goodbox")
    assert "product is (0, −3)" in text(p, "box")
    fill(p, boxpile="o", factor="bc", other="acc")
    assert "product is (−2, 0)" in text(p, "box")
    fill(p, factor="acc", other="bc")
    assert "product is (−2, 0)" in text(p, "box")


def test_all_starts_and_individual_boundary(view):
    p = view
    for k, value, delta in [
        ("b", 3, 36),
        ("p", 1, 36),
        ("v", 2, 36),
        ("gcd", 2, 20),
        ("swap", 1, 7),
    ]:
        choose(p, k)
        assert f"Least index {value}." in text(p, "starts") and f"Δ = {delta}." in text(p, "starts")
    assert "This start wins" in text(p, "starts") and "unit e fails" in text(p, "starts")
    fill(p, x=0, y=1)
    assert "This start fails" in text(p, "starts") and "A winning start exists" in text(p, "starts")
    choose(p, "flat")
    assert "requires positive Δ" in text(p, "starts") and "This start wins" in text(p, "starts")
    fill(p, c=-1, b=1)
    assert "All ties · (−1, 0), (0, −1), (0, 1), (1, 0)" in text(p, "starts")
    fill(p, m=0)
    assert "Rejected" in text(p, "starts") and "All ties" not in text(p, "starts")


def test_blind_play_and_bill(view):
    p = view
    assert "5 possible answer patterns" in text(p, "hidden")
    assert "Bill 0" in text(p, "hidden")
    choose(p, "wins", "vote")
    assert "Both outcomes" in text(p, "hidden")
    choose(p, "now", "ask")
    assert "scale 2 · no" in text(p, "hidden")
    choose(p, "shift", "ask")
    assert "Bill 2" in text(p, "hidden") and "scale 2 · yes" in text(p, "hidden")
    assert "e loses" in text(p, "hidden")
    fill(p, shift=-3)
    choose(p, "now", "ask")
    assert "normalized shift is 3" in text(p, "hidden") and "Bill 3" in text(p, "hidden")
    choose(p, "all", "ask")
    assert "Bill 19" in text(p, "hidden")
    assert "rows (−3, 2) and (−9, 3)" in text(p, "hidden")
    assert "Least index among all starts is 2" in text(p, "hidden")
    assert p.locator("#out-hidden .cells .yes").all_text_contents() == ["0✓", "3✓"]
    choose(p, "B", "secret")
    assert "rows (" not in text(p, "hidden") and "Bill 0" in text(p, "hidden")
    choose(p, "keys", "ask")
    assert "Bill 4" in text(p, "hidden") and "e wins" in text(p, "hidden")
    choose(p, "all", "ask")
    assert "Bill 18" in text(p, "hidden")
    assert "rows (0, 1) and (−9, 0)" in text(p, "hidden")
    fill(p, cap=1)
    assert "Bill 0" in text(p, "hidden") and "e wins" in text(p, "hidden")
    choose(p, "keys", "ask")
    assert "Bill 0" in text(p, "hidden")
    fill(p, cap=0)
    assert "calculator limit" in text(p, "hidden")
    assert p.locator('[data-ask="all"]').is_disabled()
    fill(p, cap=7)
    choose(p, "new", "secret")
    choose(p, "all", "ask")
    assert "Bill 84" in text(p, "hidden") and "1 possible answer pattern" in text(p, "hidden")


def test_short_recovery_and_first_failure(view):
    p = view
    if not p.get_by_text("Replies to each known-residue list", exact=True).is_visible():
        p.get_by_text("Check every possible pair", exact=True).click()
    assert table_data(p, "Replies to each known-residue list") == [
        ["0", "1", "0", "0000", "yes"], ["0", "2", "3", "1000", "no"],
        ["0", "3", "0", "0100", "no"], ["0", "3", "3", "0010", "no"],
        ["0", "3", "6", "0001", "no"],
    ]
    for deal, mark in [("A", "β = 2, ρ = 3"), ("B", "β = 1, ρ = 0")]:
        choose(p, deal, "secret")
        choose(p, "keys", "ask")
        assert "One class left" in text(p, "hidden") and mark in text(p, "hidden")
        assert "Bill 4" in text(p, "hidden")
        assert p.locator("#out-hidden .cells .yes").count() == (deal == "A")
        choose(p, "all", "ask")
        assert "Bill 18" in text(p, "hidden")
    choose(p, "higher")
    assert "Two classes agree" in text(p, "price")
    assert "(2, 0) and (4, 0)" in text(p, "price")
    if not p.get_by_text("Replies to each known-residue list", exact=True).is_visible():
        p.get_by_text("Check every possible pair", exact=True).click()
    assert table_data(p, "Replies to each known-residue list") == [
        ["0", "1", "0", "0", "yes"], ["0", "2", "0", "1", "no"],
        ["0", "4", "0", "1", "no"], ["0", "4", "2", "1", "no"],
    ]
    choose(p, "ties")
    assert "All classes separated" in text(p, "price")


def test_cost_is_for_the_named_start(view):
    p = view
    assert table_data(p, "Known-residue prices") == [["0", "4", "(2, 3) (3, 0) (3, 3) (3, 6)"]]
    choose(p, "3_6", "omit")
    assert "rows (−6, 3) and (−15, 6)" in text(p, "price")
    assert p.evaluate("document.activeElement.dataset.omit") == "3_6"
    choose(p, "ties")
    assert "5 questions in the worst case" in text(p, "price")
    assert [z[1] for z in table_data(p, "Known-residue prices")] == ["3", "1", "1", "3"]
    assert table_data(p, "Withheld · try the active lists in this order") == [
        ["1", "3", "1", "4"],
        ["7", "3", "2", "5"],
        ["3", "1", "3", "4"],
        ["5", "1", "3", "4"],
    ]
    choose(p, "skip")
    assert "2 questions" in text(p, "price")
    assert table_data(p, "Withheld · try the active lists in this order") == [["2", "2", "0", "2"]]
    choose(p, "none")
    assert "All lists are empty" in text(p, "price")
    choose(p, "absent")
    assert "Empty promise" in text(p, "price") and "questions in" not in text(p, "price")
    fill(p, pt=2)
    assert "outside" in text(p, "price")
    fill(p, pt=-3, pn=4, ph=5, pm=1)
    assert "Δ = 7." in text(p, "price")


def test_windows_and_spectra(view):
    p = view
    assert "First excess at 9." in text(p, "order") and "Δ = 36" in text(p, "order")
    assert table_data(p, "Double the radius until one candidate remains")[:3] == [
        ["1", "3", "0", "5 and up"],
        ["2", "5", "0", "17 and up"],
        ["4", "27", "1", "17 to 64"],
    ]
    for k, n, r in [("gauss", 4, 2), ("eisen", 6, 4)]:
        choose(p, k)
        assert f"From {n} remove 2, leaving {r}" in text(p, "order")
    choose(p, "long")
    assert "No positive excess" in text(p, "order")
    choose(p, "extend", "operation")
    assert "First excess at 21" in text(p, "order") and "Δ = 83" in text(p, "order")
    assert "D = 3 is the first yes" in text(p, "level")
    assert text(p, "level").count("Square −3I is possible") == 2
    choose(p, "late")
    assert "beyond the displayed strip" in text(p, "level")
    choose(p, "include")
    assert "Everything at A" in text(p, "level")
    choose(p, "zeroLevel")
    assert "Everything at A" in text(p, "level") and "At zero level" in text(p, "level")
    fill(p, first=5, second=0)
    assert "Inclusion fails" in text(p, "level")
    fill(p, first=0)
    assert "Everything at A" in text(p, "level")


def test_undo_reset_and_document_visits(view):
    p = view

    def step(g, op):
        p.locator(f'[data-desk="{g}"] [data-history="{op}"]').press("Enter")

    def settle():
        p.evaluate("new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(()=>r(true))))")

    choose(p, "p", "pick")
    choose(p, "six")
    choose(p, "ty:2", "change")
    step("board", "undo")
    assert p.locator("#ty").input_value() == "15" and "18/20" in text(p, "board")
    step("board", "redo")
    assert p.locator("#ty").input_value() == "17" and "r = 1, s = 1" in text(p, "board")
    p.locator('.rail [href="#hidden"]').click()
    choose(p, "all", "ask")
    step("hidden", "undo")
    assert "Bill 0" in text(p, "hidden")
    step("hidden", "redo")
    assert "Bill 18" in text(p, "hidden")
    p.locator('.rail [href="#price"]').click()
    p.go_back()
    settle()
    assert p.url.endswith("#hidden") and "Bill 18" in text(p, "hidden")
    p.go_forward()
    settle()
    assert p.url.endswith("#price") and p.locator("#ty").input_value() == "17"
    # Leave the document without the network, return to the same visit.
    p.goto((ROOT / "README.md").as_uri())
    p.go_back()
    settle()
    assert p.locator("#ty").input_value() == "17" and "18" in text(p, "hidden")
    p.locator(".rail .reset").press("Enter")
    assert p.locator("#ty").input_value() == "0" and "Bill 0" in text(p, "hidden")
    assert not p.locator(".after-bet").is_visible() and "Only P" not in text(p, "bet")
    step("hidden", "undo")
    assert "Bill 18" in text(p, "hidden") and p.locator("#ty").input_value() == "0"


@pytest.mark.parametrize("mode", ["disabled", "partial", "normal"])
def test_paper_path_and_failed_initialization(browser, mode, tmp_path):
    with browser.new_context(
        offline=True,
        java_script_enabled=mode != "disabled",
        viewport={"width": 1230, "height": 775},
    ) as ctx:
        p = ctx.new_page()
        messages = []
        p.on("console", lambda event: messages.append(event.text))
        if mode == "partial":
            # Fail after several views have been rendered. Keeping the HTML and
            # its content policy intact makes the fallback test independent.
            p.add_init_script("""(function(){
              const inner=Object.getOwnPropertyDescriptor(Element.prototype,'innerHTML');
              Object.defineProperty(Element.prototype,'innerHTML',{
                get:inner.get, set(value) {
                  if(this.id==='out-price') throw Error('interrupted');
                  inner.set.call(this,value);
                },configurable:true
              })
            })()""")
        p.goto((ROOT / "dashboard.html").as_uri())
        if mode == "normal":
            assert p.locator("html.ready").count() == 1
        else:
            if mode == "partial":
                assert any("worked examples" in msg for msg in messages)
            assert p.locator("html.ready").count() == 0
            assert not p.locator(".live:visible").count()
            assert p.locator(".after-bet").is_visible() and "Only P." in text(p, "bet")
        assert p.locator(".rail a").count() == 10
        for anchor in p.locator(".rail a").all():
            assert p.locator(anchor.get_attribute("href")).count() == 1
        p.emulate_media(media="print")
        assert not p.locator("button:visible,input:visible,textarea:visible,.rail:visible").count()
        assert p.locator(".wide-pair").is_visible()
        path = tmp_path / "experiment.pdf"
        p.pdf(
            path=path, format="A4", margin={x: "14mm" for x in ["top", "bottom", "left", "right"]}
        )
        pages = [x.extract_text() for x in PdfReader(path).pages]
        # Fonts differ across platforms. Check that the full text route survives.
        full = " ".join(" ".join(pages).split())
        for key in [
            "Every third column",
            "20s = 18",
            "abcof",
            "(21, 13, 6, 20, 10)",
            "a prime divisor supplies a yes",
            "17 through 64",
            "Open questions",
        ]:
            assert key in full, key


def test_data_and_browser_use_the_same_boards(view):
    data = rows("grid")
    got = view.evaluate(
        """samples=>samples.map(([M,h,sx,sy])=>{
      const z=Arithmetic.board({M,h,sx,sy,tx:-1,ty:0});
      return [...z.w,z.area,Number(z.success)]
    })""",
        [[int(d[k]) for k in ["k", "h", "x", "y"]] for d in data],
    )
    assert got == [[int(d[k]) for k in ["tx", "ty", "tile", "west"]] for d in data]


def test_elimination_changes_order_and_names(view):
    inputs = []
    expected = []
    for spec in permutations("a=ao,b=bo,c=co,o=af,f=bc".split(",")):
        rules = ",".join(spec)
        inputs.append([rules, "c", "acc", 0, 3])
    for t, n in [(1, 2), (4, 3), (-2, 5)]:
        inputs.append(["A=AX,B=BX,C=CY,D=DY,X=AC,Y=BZ,Z=DD", "D", "AD", t, n])
    inputs.append(["A=AX,B=BX,C=CY,D=DY,X=AC,Y=BD", "D", "AD", 5, 6])
    for rules, e, w, t, n in inputs:
        a = build.run([rules, e, w, "choose", str(t), str(n)])
        expected.append(
            [a[k] for k in ["m", "q", "root", "T", "cell", "h", "offset", "signed", "M"]]
        )
    got = view.evaluate(
        """samples=>samples.map(([rules,unit,basis,trace,norm])=>{
      const r=Arithmetic.manufacture({sheet:"own",rules,unit,basis,trace,norm,correction:"auto"});
      function nums(z){return Array.isArray(z)?z.map(nums):Number(z)}
      return nums([r.level,r.q,r.x,r.T,r.cell,r.H,r.first,r.raw,r.M])
    })""",
        inputs,
    )
    assert got == expected


def test_every_price_in_the_small_tree_comparison(view):
    data = rows("decisions")
    got = view.evaluate(
        """samples=>samples.map(([m,t,n,H,s])=>{
      const r=Arithmetic.price(m,t,n,H);
      const group=r.groups.find(g=>g.s===s);
      return [group.c,r.live.length,r.cost,group.keys.map(k=>k.join(':')).join(' ')]
    })""",
        [[int(d[k]) for k in ["m", "t", "n", "H", "s"]] for d in data],
    )
    assert got == [
        [int(d["known"]), int(d["active"]), int(d["withheld"]), d["tests"]] for d in data
    ]


def test_answer_only_reconstruction(view):
    # Exercise every response class at every available bound.
    assert view.evaluate("""()=>{
      for(let h=1;h<=9;h++){
        const A=Arithmetic, people=A.species(3,0,9,h);
        for(const [j,person] of people.entries()){
          const ask=A.dealer(h,j);
          const short=A.price(3,0,9,h).groups[0].keys.map(([p,r])=>[r,p,ask(r,p)]);
          const expected=person[1]===1?"wins":"loses";
          if(A.deduction(h,short).answer!==expected) return false;
          const full=[];
          for(let k=1;k<=h;k++) for(let r=0;r<3*k;r++) full.push([r,k,ask(r,k)]);
          const got=A.deduction(h,full);
          if(!got.full || !A.equal(got.matrix,person))return false;
        }
      }
      return true;
    }""")


def test_histograms_and_unlabelled_squares(view):
    data = rows("squares")
    got = view.evaluate(
        """samples=>samples.map(([D,R])=>{
      const A=Arithmetic, t=D%2,n=(D+t)/4;
      const hist=A.counts(t,n,n).map(z=>z.length);
      const a=A.readCounts(hist),w=A.countAt(t,n,R);
      const last=A.windows(R=>A.countAt(t,n,R)).at(-1);
      return [a.delta,a.first,a.excess[a.first],w,Math.floor((w-2*R)/(4*R)),last[3],last[4]]
    })""",
        [[int(d[k]) for k in ["delta", "radius"]] for d in data],
    )
    assert got == [
        [int(d[k]) for k in ["delta", "first", "excess", "count", "bands", "delta", "delta"]]
        for d in data
    ]


def test_spectra_and_reduced_forms(view):
    data = rows("spectrum")
    assert view.evaluate(
        """a=>a.map(([m,d])=>Number(Arithmetic.spectral(m,d)!==null))""",
        [[int(r["level"]), int(r["delta"])] for r in data],
    ) == [int(r["admissible"]) for r in data]
    data = rows("indices")
    got = view.evaluate(
        """a=>a.map(T=>{
      const {X,Y,best}=Arithmetic.minimum(T);
      const opposite=Arithmetic.minimum(T.map(x=>-x));
      return [X,Y,best,opposite.best]
    })""",
        [[int(r[k]) for k in "abcd"] for r in data],
    )
    assert got == [[int(r[k]) for k in ["X", "Y", "minimum", "minimum"]] for r in data]


# Reader Lab layout checks
@pytest.mark.parametrize("active", [True, False])
def test_reader_lab_header_and_index(browser, active):
    """Exercise the actual masthead and index, including wrapping and no scripts."""
    sizes = [(1505,882),(1366,768),(1212,880),(1141,768),(1111,820),(1110,820),(1024,768),(900,390),(820,900),(790,880),
             (768,1024),(761,720),(760,720),(667,375),(611,740),(610,810),(580,720),
             (541,730),(490,740),(421,830),(420,830),(390,844),(360,795),(320,680),(280,640)]
    with browser.new_context(offline=True,java_script_enabled=active) as ctx:
        view=ctx.new_page()
        view.goto((ROOT/"dashboard.html").as_uri())
        assert view.locator("header .mast .brand").inner_text().split()==["Splitting","and","Observation","Reader","Lab"]
        links=view.locator(".mast nav a").evaluate_all("a=>a.map(n=>n.getAttribute('href'))")
        assert links==[ROOT.name+"-companion.pdf",ROOT.name+".pdf","README.md"]
        for width,height in sizes:
            view.set_viewport_size({"width":width,"height":height})
            if active:
                view.evaluate("new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(()=>resolve(true))))")
            result=view.evaluate("""() => {
              const box = s=>document.querySelector(s).getBoundingClientRect();
              const main=box("main"), rail=box(".rail"), title=box(".rail-title"), mast=box("header .mast");
              const line = s=>parseFloat(getComputedStyle(document.querySelector(s)).borderBottomWidth);
              const kicker=box(".opening-copy > .kicker"), first=box(".rail a");
              const heading=box(".opening-copy > h1"), panel=box(".lab-opening .first-instrument");
              const theme=getComputedStyle(document.querySelector(".lab-opening .first-instrument"));
              const center=r=>r.top+r.height/2;
              return [Math.abs(mast.bottom-title.bottom),line("header .mast"),line(".rail-title"),
                      main.right<=rail.left, rail.right<=innerWidth+0.5, rail.bottom<=innerHeight+0.5,
                      document.documentElement.scrollWidth<=innerWidth, Math.abs(mast.left-main.left)<1,
                      Math.abs(center(kicker)-center(first))<=1,
                      innerWidth>1110 ? Math.abs(heading.top-panel.top)<=1 : panel.top>=heading.bottom,
                      getComputedStyle(document.body).color==="rgb(35, 31, 54)",
                      getComputedStyle(document.body).backgroundColor==="rgb(251, 250, 248)",
                      theme.backgroundColor==="rgb(246, 244, 252)", theme.borderTopWidth==="4px",
                      theme.borderTopColor==="rgb(85, 54, 158)"];
            }""")
            assert result[0] <= .6 and result[1:3]==[1,1] and all(result[3:]), (width,height,active,result)
            assert view.locator(".rail .labels").is_visible()==(width<=760 and active)
        if active:
            view.locator(".rail a").last.click()
            button=view.locator(".rail .labels")
            bounds=button.bounding_box()
            assert 0<=bounds["y"] and bounds["y"]+bounds["height"]<=640
            button.press("Enter")
            assert view.locator(".rail.expanded").count()==1
            view.keyboard.press("Escape")
            assert button.evaluate("b=>b===document.activeElement && b.getAttribute('aria-expanded')==='false'")
# End Reader Lab layout checks
