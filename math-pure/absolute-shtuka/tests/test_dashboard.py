"""Exercise the actual bundled HTML over file: with Chromium offline."""
from __future__ import annotations

import csv
import io
import os
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import pytest
from playwright.sync_api import sync_playwright
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
READER = ROOT / "dashboard.html"
PRIMES = (2, 3, 5, 7, 11)


@pytest.fixture(scope="module")
def browser():
    # Chromium creates a Unix socket below its temporary directory. The
    # per-run report tree can exceed the platform's socket path limit.
    cache = Path(os.getenv("XDG_CACHE_HOME") or Path.home()/".cache")
    if len(os.fsencode(cache)) > 45:
        cache = Path.home()/".cache"
    cache.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(prefix="lab-", dir=cache) as tmp:
        paths = dict(TMPDIR=tmp, TMP=tmp, TEMP=tmp)
        with patch.dict(os.environ, paths), sync_playwright() as pw:
            machine = os.environ.get("CHROMIUM") or shutil.which("chromium")
            driver = pw.chromium.launch(executable_path=machine, args=["--disable-background-networking"])
            try:
                yield driver
            finally:
                driver.close()


@pytest.fixture
def page(browser):
    failures = []
    with browser.new_context(offline=True, viewport={"width": 1366, "height": 850}) as context:
        view = context.new_page()
        view.set_default_timeout(10000)
        view.on("pageerror", lambda err: failures.append(str(err)))
        view.on("requestfailed", lambda req: failures.append(req.url))
        view.on("request", lambda req: failures.append(req.url) if not req.url.startswith("file:") else None)
        view.on("console", lambda msg: failures.append(msg.text) if msg.type == "error" else None)
        view.goto(READER.as_uri())
        assert view.locator("html.ready").count() == 1
        yield view
    assert not failures


def data(file):
    with (ROOT / "visualizations" / file).open() as fh:
        records = csv.reader(fh)
        next(records)
        return [tuple(map(int, row)) for row in records]


def test_bundle(page, tmp_path):
    subprocess.run([sys.executable, "-I", "-B", ROOT / "visualizations/dashboard.py"], check=True)
    standalone = tmp_path / "mobile copy.html"
    shutil.copyfile(READER, standalone)
    page.goto(standalone.as_uri())
    assert page.evaluate("document.styleSheets.length") == 1
    assert page.locator("script[src],link[rel=stylesheet]").count() == 0
    page.locator('[data-z="100"]').click()
    assert page.locator("#mass").text_content() == "≈ 0.158655"
    assert page.locator("#chart-description").text_content().endswith("0.158655.")


def test_build_omega(page):
    links = page.locator("#build-omega li strong a")
    assert [a.get_attribute("href") for a in links.all()] == [
        f"absolute-shtuka-companion.pdf#page={p}" for p in range(6, 12)]
    for k in range(2, 9):
        page.locator("#bits").fill(str(k))
        n = 2 ** k
        letters = [3 * i // n for i in range(n)]
        a, b, c = [letters.count(j) for j in range(3)]
        assert page.inner_text("#letter-counts") == f"{n} strings · A gets {a}, B gets {b}, C gets {c}."
        assert page.inner_text("#letter-share") == f"1/{n}"
        assert float(page.get_attribute("#letter-a", "width")) == 480 * a / n
        assert float(page.get_attribute("#letter-b", "x")) == 480 * a / n
        assert float(page.get_attribute("#letter-b", "width")) == 480 * b / n
        assert page.get_attribute("#cells", "d").count("M") == n - 1


def test_cut_grid(page):
    samples = data("tails.csv")
    assert len(samples) == 601
    for prime in PRIMES:
        page.select_option("#prime", label=str(prime))
        rendered = page.evaluate("""() => {
          const byId = id => document.getElementById(id);
          const text = id => byId(id).textContent;
          const output = [];
          for (let j=-300;j<=300;j++) {
            byId('z').value = j;
            byId('z').dispatchEvent(new Event('input'));
            output.push([text('mass'),text('rational'),text('local'),text('reduced'),
              text('b-value'), Number(byId('area').getAttribute('x')),
              Number(byId('area').getAttribute('width')),Number(byId('cutpoint').getAttribute('cx'))]);
          }
          return output;
        }""")
        assert page.locator(".p").all_text_contents() == [str(prime)] * 7
        for j, prob, threshold, _ in samples:
            mass, *rest = rendered[j + 300]
            value = f"≈ {prob / 1e6:.6f}" if j else "1/2"
            assert mass == (value if j else "½")
            assert rest[:3] == [value] * 3
            expected = f"≈ {threshold / 1e6:.6f}".replace("-", "−") if j else "= 0"
            assert rest[3] == "b = z √(log 2) " + expected
            x = 336 + 0.72 * j
            assert rest[4:] == pytest.approx([x, 624-x, x])
    for index in (-100, 0, 100, 300):
        page.locator(f'[data-z="{index}"]').click()
        assert page.input_value("#z") == str(index)
    page.press("#z", "End")
    page.press("#z", "ArrowLeft")
    assert page.input_value("#z") == "299"
    page.press("#z", "Home")
    assert page.input_value("#z") == "-300"
    page.click("#reset-cut")
    assert (page.input_value("#z"), page.input_value("#prime")) == ("0", "11")


def test_gap(page):
    for prime in PRIMES:
        page.select_option("#place", label=str(prime))
        for mode, factor in [("p", prime), ("square", prime**2), ("three", 3), ("one", 1)]:
            page.select_option("#multiplier", value=mode)
            assert page.locator("#first-mass").inner_text() == "½"
            assert page.locator("#last-mass").inner_text() == ("0" if factor % prime == 0 else "½")
            assert page.locator("#gap-sum").inner_text() == (
                "1/2 − 0 = 1/2" if factor % prime == 0 else "1/2 − 1/2 = 0")
            expected_depth = int(factor % prime == 0) + int(factor % (prime**2) == 0)
            assert page.inner_text("#depth-count") == ["0 layers", "1 layer", "2 layers"][expected_depth]
            assert page.inner_text("#cost-test") == ["0 = 0", "1/2 = 1/2", "1/2 < 1"][expected_depth]
            assert page.inner_text("#lower-route") == f"{factor} ≡ {factor % prime} (mod {prime})"
            assert page.inner_text("#upper-route") == f"{factor}U = U over ℚ"
            cells = page.locator("#mod-rows td").all_text_contents()
            assert list(map(int, cells)) == [v for i in range(prime)
                                            for v in (i, factor*i, (factor*i) % prime)]
    page.select_option("#multiplier", "three")
    for prime in (3, 5, 3):
        page.select_option("#prime", str(prime))
        assert page.input_value("#multiplier") == "three"
        assert page.input_value("#place") == str(prime)
        assert page.inner_text("#cost-test") == ("1/2 = 1/2" if prime == 3 else "0 = 0")
    page.select_option("#place", "11")
    page.click("#reset-gap")
    assert (page.input_value("#place"), page.input_value("#multiplier")) == ("11", "p")


def test_overlaps(page):
    for key in ("same", "fresh"):
        page.select_option("#support", key)
        actual = page.evaluate("""()=>Array.from({length:601}, (_,i)=>{
          const z=document.querySelector("#z");
          z.value=i-300;
          z.dispatchEvent(new Event('input'));
          return [document.querySelector('#common-size').textContent, document.querySelector('#common-bar').value,
                  document.querySelector('#left-bar').value];
        })""")
        for (j, raw, _, half), (text, common, left) in zip(data("tails.csv"), actual, strict=True):
            expected = min(raw, 500000) / 1e6 if key == "same" else half / 1e7
            assert left == pytest.approx(raw / 1e6)
            assert common == expected
            if j == 0 or (key == "same" and j < 0):
                assert text == ("1/2" if key == "same" else "1/4")
            else:
                digits = 6 if key == "same" else 7
                assert text == f"≈ {expected:.{digits}f}"
    page.click('[data-overlap-z="100"]')
    assert page.inner_text("#mass") == "≈ 0.158655"
    assert page.inner_text("#common-size") == "≈ 0.0793276"
    page.click("#reset-overlap")
    assert page.inner_text("#common-size") == "1/4"
    for mark, reading in [(67, "≈ 0.251429"), (68, "≈ 0.248252")]:
        page.click(f'[data-z="{mark}"]')
        assert page.inner_text("#mass") == reading


def test_columns(page):
    for a in range(3):
        page.fill("#first", str(a))
        for b in range(3):
            page.fill("#second", str(b))
            n = 2**a * 3**b
            assert page.inner_text("#column-name") == f"[{n}]"
            for p, exponent in [("two", a), ("three", b)]:
                assert page.inner_text("#share-"+p) == str(Fraction(exponent,2))
                assert page.locator("#at-"+p).evaluate("e=>e.value") == exponent/2
            lhs = " + ".join(["0", f"½ log {p}", f"log {p}"][e] for e,p in ((a,2),(b,3)))
            rhs = f"½ log {n}" if n > 1 else "0"
            assert page.inner_text("#sum-result") == lhs + " = " + rhs
            assert page.inner_text("#bound-result") == "Bound = log 2" + (" + "+rhs if n > 1 else "")
    for n in (1,2,3,6,9):
        page.click(f'[data-column="{n}"]')
        assert page.inner_text("#column-name") == f"[{n}]"
    page.click("#reset-budget")
    assert (page.input_value("#first"), page.input_value("#second")) == ("1", "1")


def test_field(page):
    elements = ("0", "1", "θ", "θ²")
    sq = (0, 1, 3, 2)
    records = data("lines.csv")
    assert len(records) == 64
    for s, a, b, y, z, r, t in records:
        for name, index in [("slope", s), ("a", a), ("b", b)]:
            page.select_option("#"+name, index=index)
        assert page.inner_text("#generator") == f"(1, {elements[s]})"
        assert page.inner_text("#calc") == f"{elements[a]} + {elements[b]} × {elements[s]} = {elements[y]}"
        assert page.inner_text("#squared") == f"{elements[sq[a]]} + {elements[sq[b]]} × {elements[s]} = {elements[z]}"
        assert (page.inner_text("#rank"), page.inner_text("#rank-t")) == (f"Rank {r}", f"Rank {t}")
    page.click("#fixed")
    assert page.inner_text("#generator") == "(1, 1)"
    page.click("#zero")
    assert "zero row" in page.inner_text("#interpretation")
    page.click("#reset-field")
    assert (page.inner_text("#rank"), page.inner_text("#rank-t")) == ("Rank 0", "Rank 1")


def test_predictions(page):
    answers = {"cut": "3", "gap": "last", "overlap": "half", "budget": "yes", "field": "same"}
    buttons = page.locator("[data-guess]").all()
    assert len(buttons) == 11
    for button in buttons:
        which = button.get_attribute("data-guess")
        correct = button.get_attribute("data-answer") == answers[which]
        button.click()
        assert page.inner_text("#answer-" + which).startswith("Correct." if correct else "Incorrect.")
        assert button.evaluate("e=>getComputedStyle(e,'::before').content") == "none"
        page.click("#reset-" + which)
        assert page.text_content("#answer-" + which) == ""


def check_positions(page):
    return page.evaluate("""() => {
       const box = document.querySelector('.rail').getBoundingClientRect();
       const body = document.querySelector('main').getBoundingClientRect();
       return [box.x>=body.right-1,box.top>=0,box.bottom<=innerHeight,box.right<=innerWidth,
         document.documentElement.scrollWidth<=innerWidth, getComputedStyle(document.querySelector('.rail')).position=='fixed'];
    }""")


@pytest.mark.parametrize("width,height", [(280,640),(320,560),(390,844),(667,375),(760,840),
                                           (768,1024),(960,850),(1141,850),(1366,768),(1920,1080)])
def test_responsive_rail(page, width, height):
    page.set_viewport_size({"width": width, "height": height})
    page.evaluate("document.querySelectorAll('details').forEach(el=>el.open=true)")
    assert all(check_positions(page))
    if width <= 760:
        page.click(".rail button")
        assert page.locator(".rail.expanded").count() == 1
        page.keyboard.press("Escape")
        assert page.locator(".rail.expanded").count() == 0
    for link in page.locator(".rail a").all():
        target = link.get_attribute("href")
        link.click()
        assert page.url.endswith(target)
        page.wait_for_function("id=>document.querySelector('.rail a[aria-current]').hash===id", arg=target)
        page.wait_for_function("id=>{const r=document.querySelector(id).getBoundingClientRect();return r.top<innerHeight && r.bottom>0}", arg=target)
        assert all(check_positions(page))
    page.goto(READER.as_uri()+"#field")
    page.wait_for_url("**#field")
    page.locator(".skip").press("Enter")
    page.wait_for_url("**#main")
    assert page.locator("#main").evaluate("n => n === document.activeElement")
    assert page.url.endswith("#main")
    assert page.locator("#field").is_visible()


def test_no_script(browser, tmp_path):
    with browser.new_context(java_script_enabled=False, offline=True) as context:
        page = context.new_page()
        page.goto(READER.as_uri())
        assert "Static view" in page.inner_text("#static-book")
        assert "A (2, 5) and B (3, 6)" in page.inner_text("#static-book")
        assert page.is_visible("#origin-answer") and page.is_hidden("#origin-toggle")
        assert page.locator("#origin-answer span").all_text_contents() == ["1 + 0 = 1", "1 + 1 = 2"]
        assert "×27" in page.inner_text("#object .only-static")
        assert "5/8 separates" in page.inner_text("#grid-next")
        assert page.is_visible("#grid-example") and "A = 1/2 and B = 5/8" in page.inner_text("#grid-example")
        widths = page.locator("#plates rect").evaluate_all("rs => rs.map(r => r.width.baseVal.value)")
        assert widths == [180, 180, 180, 90, 90, 0]
        assert page.locator("#plates text").evaluate_all("""items => items.every(t => {
            const b = t.getBBox();
            return b.x >= 200 && b.x + b.width <= 460;
        })""")
        assert page.locator("main > section").first.get_attribute("id") == "object"
        assert page.locator(".rail a").first.get_attribute("href") == "#object"
        assert page.locator("#object-title").is_visible()
        assert not page.locator(".live:visible").count()
        assert page.locator("section details").count() == 5
        page.locator("#figure-guide summary").press("Enter")
        assert page.locator("#figure-guide p:visible").count() == 14
        assert "They first differ at 27" in page.inner_text("#figure-guide")
        assert page.locator('#figure-guide a[href^="absolute-shtuka-companion.pdf#page="]').count() == 14
        assert "With 3 bits the counts are 3, 3, 2" in page.inner_text("#thirds")
        assert page.inner_text("#mass") == "½"
        assert page.inner_text("#gap-sum") == "1/2 − 0 = 1/2"
        assert page.inner_text("#rank-t") == "Rank 1"
        page.click(".rail a[href='#budget']")
        assert page.url.endswith("#budget")

    # Scripting can be enabled while initialization never runs.
    static = tmp_path / "no-start.html"
    source = READER.read_text()
    assert source.count("<script>") >= 2
    static.write_text(source.replace("<script>", '<script type="text/plain">'))
    with browser.new_context(offline=True, viewport={"width": 320, "height": 780}) as context:
        page = context.new_page()
        page.goto(static.as_uri())
        assert page.is_visible("#static-book") and "×27" in page.inner_text("#static-book")
        assert page.is_visible("#origin-answer") and page.is_hidden("#origin-toggle")
        assert page.is_visible("#grid-example") and "5/8" in page.inner_text("#grid-example")
        assert not page.locator(".live:visible").count()
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
        assert page.locator("#plates text").evaluate_all(
            "items => items.every(t => t.getBBox().x + t.getBBox().width <= 460)")


def test_print_and_contrast(page):
    page.click("#gap summary")
    page.emulate_media(forced_colors="active")
    assert page.inner_text("#share-two") == "1/2" and page.inner_text("#share-three") == "1/2"
    page.emulate_media(forced_colors="none")
    for paper in ("A4", "Letter"):
        pdf = PdfReader(io.BytesIO(page.pdf(format=paper, print_background=True)))
        result = " ".join(" ".join(p.extract_text().split()) for p in pdf.pages)
        assert "1+0=1" in result.replace(" ", "") and "1+1=2" in result.replace(" ", "")
        for phrase in ("Standard normal readings", "illustration modulo", "Exact sums", "and its square", "rational space", "How much do two halves share?"):
            assert phrase in result
        assert page.locator("details[open]").count() == 1
        assert page.locator("#gap details[open]").count() == 1


def test_shared_state_and_back(page, tmp_path):
    page.fill("#z", "300")
    page.select_option("#prime", "7")
    assert page.input_value("#place") == "7"
    page.select_option("#place", "11")
    assert page.input_value("#prime") == "11"
    page.select_option("#multiplier", "one")
    page.fill("#first", "0")
    page.select_option("#support","same")
    page.select_option("#slope", index=1)
    page.select_option("#a", index=0)
    page.locator(".rail a[href='#gap']").click()
    assert page.inner_text("#mass") == "≈ 0.001350"
    assert page.inner_text("#gap-sum") == "1/2 − 1/2 = 0"
    page.locator("#layers").fill("4")
    page.locator("#power").fill("5")
    page.locator("#profile-size").fill("4")
    page.locator("#weight-a").fill("11")
    page.locator("#weight-b").fill("14")
    page.click("#next-shift")
    page.locator("#origin-toggle").press("Enter")
    other = tmp_path / "second.html"
    other.write_text("<title>Page two</title>")
    page.goto(other.as_uri())
    page.go_back()
    page.wait_for_function("document.querySelector('#upper-route').textContent.startsWith('1U')")
    assert page.is_visible("#origin-answer")
    assert [page.input_value("#"+key) for key in ("layers", "power", "profile-size", "weight-a", "weight-b")] == [
        "4", "5", "4", "11", "14"]
    assert page.inner_text("#depth-pair") == "4 and 5"
    assert page.inner_text("#factor-power").endswith("= 161051")
    assert "−1" in page.inner_text("#orbit-value")
    assert (page.input_value("#prime"), page.input_value("#place")) == ("11", "11")
    assert (page.input_value("#z"), page.inner_text("#mass")) == ("300", "≈ 0.001350")
    assert page.inner_text("#gap-sum") == "1/2 − 1/2 = 0"
    assert page.inner_text("#sum-result") == "0 + ½ log 3 = ½ log 3"
    assert page.inner_text("#calc") == "0 + 1 × 1 = 1"
    page.click("#reset-gap")
    assert page.inner_text("#gap-sum") == "1/2 − 0 = 1/2"
    assert (page.input_value("#prime"), page.input_value("#z")) == ("11", "300")
    assert page.inner_text("#common-size") == "≈ 0.001350"
    page.click("#reset-all")
    assert page.inner_text("#common-size") == "1/4"
    assert page.inner_text("#mass") == "½"
    assert page.inner_text("#sum-result") == "½ log 2 + ½ log 3 = ½ log 6"
    assert page.inner_text("#calc") == "θ + 1 × θ = 0"
    assert (page.input_value("#prime"), page.input_value("#place")) == ("3", "3")
    assert not page.locator('[data-guess][aria-pressed="true"]').count()


def test_definition_precedes_model_and_experiments(page):
    rail = page.locator(".rail a")
    order = rail.evaluate_all("links => links.map(a => a.hash.slice(1))")
    assert order[:2] == ["object", "cut"]
    assert order == page.locator("main > section, main > footer").evaluate_all(
        "nodes => nodes.map(n => n.id)")
    assert rail.locator("span").all_text_contents() == [f"{i:02}" for i in range(1, 13)]
    assert rail.first.get_attribute("aria-current") == "location"
    assert page.locator("main h1").inner_text().strip() == "Which data determine the object?"
    assert page.locator("#cut .kicker").first.inner_text().strip().startswith("02")
    assert page.locator("main").evaluate("""m => {
        const steps = ['#object-title', '.standfirst', '.origins', '.rank-question', '#atlas', '#cut'];
        return steps.every((sel, i) => !i || (m.querySelector(steps[i-1])
            .compareDocumentPosition(m.querySelector(sel)) & Node.DOCUMENT_POSITION_FOLLOWING));
    }""")
    for target in ("#cut", "#object"):
        page.locator(f'.rail a[href="{target}"]').click()
        page.wait_for_function("t=>document.querySelector('.rail a[aria-current]').hash===t", arg=target)
        assert page.locator(target).evaluate("node => node === document.activeElement")


def test_reader_can_start_without_law_numbers(page):
    opening = page.locator("#object").evaluate("""section=>Array.from(section.children)
        .filter(n=>!n.matches('#rules')).map(n=>n.innerText).join(' ')""")
    import re
    assert not re.search(r"\bA[1-6]\b", opening)
    results = page.locator("#results dt").all_inner_texts()
    assert len(results) == page.locator("#results dd").count() == 11
    assert {"Different realizations", "Unique comparison"} <= set(results)
    assert "unique rational vector space structure" in page.inner_text("#results")
    assert "Open direction." in page.inner_text("#results")
    assert "a surjection" in page.inner_text("#results")
    assert "remainder is zero" in opening and "Frobenius test" in opening
    page.locator('a[href="#rules"]').first.click()
    guide = page.locator("#rules")
    assert guide.is_visible() and page.url.endswith("#rules")
    items = guide.locator("li").all_inner_texts()
    assert len(items) == 6
    for i, text in enumerate(items, 1):
        assert f"(A{i})" in text
    assert "logarithm" in items[4]
    guide.locator('a[href="#budget"]').click()
    assert page.url.endswith("#budget")
    page.goto(READER.as_uri() + "#rules")
    page.reload()
    assert guide.is_visible() and guide.bounding_box()["y"] < 70


@pytest.mark.parametrize("width", [340, 1440])
def test_back_after_rule_link(page, width):
    page.set_viewport_size({"width": width, "height": 820})
    link = page.locator('#budget a[href="#rules"]')
    page.locator("#budget").evaluate("e => e.scrollIntoView()")
    link.focus()
    old = page.evaluate("scrollY")
    link.press("Enter")
    assert page.url.endswith("#rules")
    assert page.locator("#rules").bounding_box()["y"] < 70
    page.go_back()
    page.wait_for_function("y=>Math.abs(scrollY-y) < 3", arg=old)
    assert page.url == READER.as_uri()
    page.keyboard.press("Tab")
    assert page.evaluate("Math.abs(document.activeElement.getBoundingClientRect().top) < innerHeight")
    assert page.locator("#budget").evaluate("e=>e.contains(document.activeElement)")
    page.go_forward()
    page.wait_for_function("document.activeElement.id === 'rules'")
    assert page.url.endswith("#rules")
    page.keyboard.press("Tab")
    assert page.locator("#rules").evaluate("e=>e.contains(document.activeElement)")
    page.go_back()
    page.wait_for_function("e => document.activeElement === e", arg=link.element_handle())

@pytest.mark.parametrize("width", [340, 1366])
def test_shift_and_joint_rank(page, width):
    page.set_viewport_size({"width": width, "height": 800})
    page.click(".rail a[href='#motion']")
    assert page.locator(".joint-test svg").evaluate("""svg => {
        const end = svg.querySelector('path').getBoundingClientRect().right;
        return Array.from(svg.querySelectorAll('text')).every(n => {
            const r = n.getBoundingClientRect();
            return r.left > end && r.right <= svg.getBoundingClientRect().right;
        });
    }""")
    cells = page.locator(".orbit-row b")
    assert page.locator("#back-shift").is_disabled()
    for step in range(6):
        assert cells.all_text_contents() == ["●" if i == 5 - step else "0" for i in range(7)]
        if step < 5:
            page.click("#next-shift")
    assert page.locator("#next-shift").is_disabled()
    assert "beyond this window" in page.inner_text("#orbit-value")
    page.click("#back-shift")
    assert "−4" in page.inner_text("#orbit-value")
    assert page.text_content("#span-count") == "2"
    page.select_option("#third-line", "space")
    assert page.text_content("#span-count") == "3"
    assert "vertical axis" in page.inner_text("#span-reading")
    page.click("#reset-shift")
    assert page.text_content("#span-count") == "3"
    assert page.locator("#back-shift").is_disabled()
    page.click("#next-shift")
    page.click("#reset-all")
    assert page.text_content("#span-count") == "2"
    assert page.input_value("#third-line") == "plane"
    assert page.locator("#back-shift").is_disabled()
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")


def test_all_masks_and_local_profiles(page):
    page.click("#reset-mask")
    assert page.is_disabled("#swap")
    # A Gray code visits all 32 settings with one switch at a time.
    prev = 0
    for n in range(1, 32):
        mask = n ^ (n >> 1)
        i = (mask ^ prev).bit_length() - 1
        prime = str(PRIMES[i])
        page.click(f'[data-double="{prime}"]')
        assert page.input_value("#prime") == page.input_value("#place") == prime
        buttons = page.locator("[data-double]").evaluate_all(
            "buttons => buttons.map(b => b.getAttribute('aria-pressed') === 'true')")
        assert buttons == [bool(mask & (1 << j)) for j in range(5)]
        assert page.is_enabled("#swap") == buttons[i]
        assert ("misses" in page.inner_text("#onto-result")) == buttons[i]
        assert page.inner_text("#mean").endswith("= ½")
        if buttons[i]:
            page.click("#swap")
            assert page.inner_text("#piece-b") == "1"
            assert page.inner_text("#piece-a") == "0"
        prev = mask
    for i, prime in enumerate(PRIMES):
        page.click(f'[data-edit="{prime}"]')
        page.locator("#profile-size").fill(str(i))
    for i, prime in enumerate(PRIMES):
        page.select_option("#place", str(prime))
        assert page.locator("#kernel-bar").evaluate("m => m.value") == i / 4
        assert page.locator("#width-bar").evaluate("m => m.value") == 1 + i / 4
        assert page.input_value("#profile-size") == str(i)
        assert "rule out every chain" in page.inner_text("#bridge-result")
        for q in range(5):
            page.locator("#ring-cut").fill(str(q))
            expected = " × ".join(f"F({p})" for n,p in enumerate(PRIMES) if n > q)
            assert page.inner_text("#ring-product") == (expected or "One-element ring")
            assert ("no inverse" in page.inner_text("#ring-test")) == (i > q)
    page.click("#reset-profiles")
    assert page.inner_text("#width-size") == "1"
    assert page.locator('[data-double][aria-pressed="true"]').count() == 1
    page.click("#reset-all")
    assert page.locator('[data-double="3"][aria-pressed="true"]').count() == 1
    assert page.input_value("#prime") == "3"
    assert page.inner_text("#kernel-size") == "½"
    assert page.inner_text("#width-size") == "1½"
    assert page.inner_text("#piece") == "Left alone"


def test_depth_profiles(page):
    for prime in PRIMES:
        page.select_option("#depth-prime", str(prime))
        assert page.input_value("#prime") == page.input_value("#place") == str(prime)
        for d in range(1, 5):
            page.locator("#layers").fill(str(d))
            for n in range(1, 6):
                page.locator("#power").fill(str(n))
                assert page.inner_text("#factor-power").endswith("= " + str(prime**n))
                assert int(page.inner_text("#d-amount")) == min(d, n)
                assert int(page.inner_text("#e-amount")) == min(d + 1, n)
                assert ("smaller depth is certified" in page.inner_text("#depth-proof")) == (n > d)
                assert ("also certified" in page.inner_text("#depth-proof")) == (n > d + 1)
                assert ("differ by one" in page.inner_text("#depth-result")) == (n > d)
    page.click("#reset-depth")
    assert page.input_value("#layers") == page.input_value("#power") == "1"
    assert page.input_value("#prime") == "11"
    page.click("#reset-all")
    assert page.inner_text("#depth-result").startswith("Both kernels have size 1. Multiply by 9")


@pytest.mark.parametrize("width", [280, 760, 1410])
def test_structure_follows_the_experiments(page, width):
    page.set_viewport_size({"width": width, "height": 860})
    first = page.locator("#plates polygon").first
    angle = first.get_attribute("points")
    page.locator("#turn").press("Home")
    assert first.get_attribute("points") != angle
    page.click('[data-view="flat"]')
    assert page.is_hidden("#turn")
    assert "½" in page.inner_text("#atlas-reading")
    page.select_option("#atlas-prime", "11")
    page.select_option("#atlas-factor", "square")
    assert page.input_value("#multiplier") == "square"
    assert page.input_value("#depth-prime") == page.input_value("#prime") == "11"
    assert "121" in page.inner_text("#atlas-reading")
    assert "local cost is 1." in page.inner_text("#atlas-reading")
    page.select_option("#multiplier", "three")
    assert page.input_value("#atlas-factor") == "three"
    assert "Both orders agree" in page.inner_text("#atlas-reading")

    page.locator('[data-scene="mask"]').press("Enter")
    assert "One copy" in page.text_content("#plates")
    page.click("#atlas-double")
    assert page.locator('[data-double="11"]').get_attribute("aria-pressed") == "true"
    assert "Two copies" in page.text_content("#plates")
    page.click('[data-scene="profile"]')
    assert page.is_hidden("#grid-example") and page.is_hidden("#static-book")
    assert "entire local module" in page.inner_text(".atlas-key")
    assert "local kernel" in page.text_content("#structure-title")
    page.locator("#atlas-size").press("ArrowRight")
    assert page.inner_text("#kernel-size") == "¼"
    assert page.locator('[data-double="11"]').get_attribute("aria-pressed") == "true"
    page.locator("#profile-size").press("End")
    assert page.input_value("#atlas-size") == "4"
    assert page.inner_text("#atlas-request") == "1"
    for scene in ["profile", "mask", "loss"]:
        page.click(f'[data-scene="{scene}"]')
        assert all(check_positions(page))
        assert page.locator("#structure").evaluate("""s => {
          const box = s.getBoundingClientRect();
          return [...s.querySelectorAll('text,polygon')].every(el => {
            const r = el.getBoundingClientRect();
            return r.left >= box.left && r.right <= box.right && r.top >= box.top && r.bottom <= box.bottom;
          });
        }""")
    page.click("#reset-all")
    assert page.is_visible("#turn") and first.get_attribute("points") == angle
    assert page.input_value("#atlas-prime") == "3"
    assert page.input_value("#atlas-factor") == "p"
    assert page.input_value("#atlas-size") == "2"


def test_origin_indices(page):
    page.goto(READER.as_uri()+"#origin-test")
    toggle = page.locator("#origin-toggle")
    assert toggle.get_attribute("aria-expanded") == "false" and page.is_hidden("#origin-answer")
    assert page.locator("#origin-test .origin-given").first.locator("span").all_text_contents() == ["1", "1"]
    toggle.press("Enter")
    assert toggle.get_attribute("aria-expanded") == "true" and page.is_visible("#origin-answer")
    for value, width in ((0, "1"), (4, "2"), (3, "1¾")):
        page.fill("#profile-size", str(value))
        assert page.inner_text("#width-size") == width
    page.select_option("#depth-prime", "7")
    page.fill("#probes", "7 49")
    page.click("#probes-test")
    assert page.text_content("#probe-a") == "Depth 2"
    assert page.inner_text("#origin-test .kicker").lower().endswith("prime 3")
    assert page.locator("#origin-answer span").all_text_contents() == ["1 + 0 = 1", "1 + 1 = 2"]
    for width in (280, 320, 390, 960, 961, 1024, 1505):
        page.set_viewport_size({"width":width,"height":800})
        assert page.locator("#origin-test, .origin-given, .origin-given span").evaluate_all(
            "items => items.every(el => el.scrollWidth <= el.clientWidth + 1)")
    toggle.press("Space")
    assert page.is_hidden("#origin-answer")
    for action in ("#reset-profiles", "#reset-all"):
        toggle.press("Enter")
        page.click(action)
        assert toggle.get_attribute("aria-expanded") == "false" and page.is_hidden("#origin-answer")
    page.emulate_media(media="print")
    assert page.is_visible("#origin-answer") and page.is_hidden("#origin-toggle")


def test_notebooks(page):
    assert page.locator(".book-row .book-label").all_text_contents() == ["A Depth 2", "B Depth 4"]
    assert page.locator(".book-row").evaluate_all(
        "rows => rows.map(r => getComputedStyle(r).color)") == ["rgb(85, 54, 158)", "rgb(136, 55, 76)"]
    for n, (a, b) in enumerate([(1, 1), (2, 2), (2, 3), (2, 4), (2, 4)], 1):
        page.click(f"button[data-power='{n}']")
        assert page.inner_text("#book-answer").startswith(f"At ×{3**n} ")
        assert page.inner_text("#book-pairs") == f"Full pairs at ×{3**n} · A ({a}, {n+a}) · B ({b}, {n+b})"
        assert page.locator("button[data-power][aria-pressed=true]").count() == 1
        for label, k in zip("ab", (a, b)):
            assert page.inner_text("#read-" + label) == str(k)
            assert page.locator(f".book-{label} .filled").count() == k
    page.click("#reset-all")
    assert page.inner_text("#book-answer") == "At ×9 both kernels measure 2."


def test_dyadic_grids(page):
    # Read the visible cells, rather than inspecting JavaScript state.
    rows = page.evaluate("""() => {
      const byId = id => document.getElementById(id);
      const set = (id,i) => { byId(id).value = i; byId(id).dispatchEvent(new Event('input')) };
      const bits = id => Array.from(byId(id).cells).slice(1).map(c=>c.textContent).join('');
      const out = [];
      for (let n=1;n<=4;n++) {
        document.querySelector('button[data-level="'+n+'"]').click();
        for (let a=0;a<=16;a++) {
          set('weight-a',a);
          for (let b=0;b<=16;b++) {
            set('weight-b',b);
            out.push([n,a,b,bits('answers-a'),bits('answers-b'),byId('verdict').textContent,
                      byId('grid-reading').textContent, byId('grid-next').textContent]);
          }
        }
      }
      return out;
    }""")
    assert len(rows) == 4 * 17 * 17
    for n, a, b, a_bits, b_bits, verdict, reading, follow in rows:
        x, y = Fraction(a, 16), Fraction(b, 16)
        ticks = [Fraction(m, 2**n) for m in range(2**n + 1)]
        for w, bits in ((x, a_bits), (y, b_bits)):
            assert bits == "".join("●" if w < t else "○" for t in ticks)
        separate = [q for q in ticks if min(x, y) < q <= max(x, y)]
        if separate:
            assert verdict == f"First difference at {separate[0]}."
            assert ("equal to it" in reading) == (max(x, y) == separate[0])
        else:
            assert verdict == f"All {len(ticks)} answers agree."
            assert abs(x-y) < ticks[1]
            assert ("must equal 1" in reading) == (x == 1)
            if x != y:
                step = Fraction(follow.split()[1].rstrip("."))
                q = Fraction(follow.split()[4])
                assert step < ticks[1] and q % step == 0 and min(x,y) < q <= max(x,y)
    page.click("#reset-grid")
    assert page.inner_text("#verdict") == "All 5 answers agree."
    page.click("button[data-level='3']")
    assert page.inner_text("#verdict") == "First difference at 5/8."
    page.click("button[data-level='4']")
    assert page.inner_text("#verdict") == "First difference at 9/16."
    for width in (280, 320, 390, 768, 1024, 1440):
        page.set_viewport_size({"width": width, "height": 760})
        assert all(check_positions(page))
        assert page.locator("#ticks th span").evaluate_all("""cells => cells.length === 17 &&
          cells.every((node,i) => i===0 ||
            node.getBoundingClientRect().left >= cells[i-1].getBoundingClientRect().right - 1)""")


def test_build_new_pair_from_list(page):
    def rows():
        return [tr.locator("td").all_text_contents() for tr in page.locator("#probe-rows tr").all()]
    page.goto(READER.as_uri()+"#probe-list")
    assert rows() == [["2","0","(0, 0)","(0, 0)"], ["3","1","(1, 2)","(1, 2)"], ["18","2","(2, 4)","(2, 4)"]]
    page.click("#probes-test")
    assert rows()[-1] == ["27","3","(2, 5)","(3, 6)"]
    page.click("#probes-add")
    assert page.input_value("#probes") == "2 3 18 27"
    assert rows()[-1] == ["27","3","(3, 6)","(3, 6)"]
    page.click("#probes-test")
    assert rows()[-1] == ["81","4","(3, 7)","(4, 8)"]
    page.fill("#probes","12 45 81")
    page.click("#probes-test")
    assert rows()[-1] == ["243","5","(4, 9)","(5, 10)"]
    for p in PRIMES:
        page.select_option("#depth-prime",str(p))
        page.fill("#probes", f"-1, {-p**3} {p**3 * 2}")
        n = 4 if p == 2 else 3
        assert rows()[1] == [str(-p**3),"3","(3, 6)","(3, 6)"]
        assert page.text_content("#probe-a") == f"Depth {n}"
        page.click("#probes-test")
        assert rows()[-1] == [str(p**(n+1)),str(n+1), f"({n}, {2*n+1})",f"({n+1}, {2*n+2})"]
        page.fill("#probes","")
        assert page.text_content("#probe-a") == "Depth 1" and rows() == []
    page.select_option("#depth-prime","5")
    for entry in ("−125","-125"):
        page.fill("#probes",entry)
        assert rows() == [["-125","3","(3, 6)","(3, 6)"]]
        page.click("#probes-test")
        assert rows()[-1] == ["625","4","(3, 7)","(4, 8)"]
    for bad in ("0", "2.5", "abc", "2 3 0", "1000000001", "1 "*13):
        page.fill("#probes", bad)
        assert page.is_hidden("#probe-result") and not rows()
    page.click("#probes-reset")
    assert page.input_value("#probes") == "2 3 18" and page.input_value("#depth-prime") == "3"
    page.set_viewport_size({"width":320,"height":720})
    page.fill("#probes","-999999999 387420489")
    page.click("#probes-test")
    assert page.is_hidden("#probes-add")
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    page.click("#reset-depth")
    assert page.input_value("#probes") == "2 3 18" and len(rows()) == 3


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
        assert view.locator("header .mast .brand").inner_text().split()==["Absolute","Shtuka","Reader","Lab"]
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
