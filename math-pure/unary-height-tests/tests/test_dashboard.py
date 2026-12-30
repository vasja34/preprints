from fractions import Fraction
from io import BytesIO
from itertools import combinations, product
from math import ceil
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from unittest.mock import patch

from playwright.sync_api import sync_playwright
from pypdf import PdfReader
import pytest

ROOT = Path(__file__).resolve().parents[1]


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


DASHBOARD = (ROOT / "dashboard.html").as_uri()


@pytest.fixture
def page(browser):
    with browser.new_context(offline=True) as ctx:
        view = ctx.new_page()
        errors, requests = [], []
        view.on("pageerror", lambda err: errors.append(str(err)))
        view.on("console", lambda msg: errors.append(msg.text) if msg.type == "error" else None)
        view.on("request", lambda req: requests.append(req.url))
        view.goto(DASHBOARD)
        view.set_default_timeout(5000)
        assert view.locator("html.ready").count() == 1
        yield view
        assert not errors
        assert all(url.startswith("file:") for url in requests)


def tick(page):
    page.evaluate("new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(() => resolve(true))))")


def test_axis_route_and_browser_history(page):
    loc = page.locator
    assert "N says no. E says yes." in loc("#dot-replies").inner_text()
    loc('[data-axis="diagonal"]').press("Enter")
    assert loc("#north-extra").is_visible()
    assert loc("#north-count").inner_text() == "2 sums"
    loc('[data-axis="fibre"]').press("Space")
    assert "Refusal" in loc("#dot-replies").inner_text()
    assert loc("#north-count").inner_text() == "2 over zero"
    assert loc("#east-count").inner_text() == "1 over zero"
    assert loc(".band:visible").count() == 2
    loc('.rail a[href="#compare"]').click()
    tick(page)
    assert loc(".rail a[aria-current]").get_attribute("href") == "#compare"
    loc("#mesh").select_option("4")
    loc("#run").click()
    assert "position 3" in loc("#grid-result").inner_text()
    loc("#reveal").click()
    page.go_back()
    tick(page)
    assert loc("#key").is_hidden() and loc("#mesh").input_value() == "4"
    assert loc("#grid-table [data-slot]").count() == 54
    page.go_back()
    tick(page)
    assert loc("#grid-table [data-slot]").count() == 0
    page.go_back()
    tick(page)
    assert loc("#mesh").input_value() == "2"
    page.go_forward()
    tick(page)
    assert loc("#mesh").input_value() == "4"
    assert "Refusal" in loc("#dot-replies").inner_text()
    loc(".rail .reset").click()
    assert loc("#mesh").input_value() == "2"
    assert loc(".band:visible").count() == 0
    assert "survives" in loc("#dot-replies").inner_text()


def test_two_moves_and_order(page):
    loc = page.locator
    assert loc("#key").is_hidden() and loc("#keys").inner_text() == ""
    assert loc("#grid-table .unread").count() == 30
    loc('[data-pick="F"]').click()
    loc("#step").press("Enter")
    assert "F1 at −1 · A yes, B yes" in loc("#grid-result").inner_text()
    assert "unchecked" in loc("#grid-detail").inner_text()
    assert loc("#grid-table .unread").count() == 29
    assert loc('[data-pick="F"]').is_disabled()
    loc("#step").press("Enter")
    assert loc("#grid-result").inner_text() == "Refusal at position 2 · F1 at −1/2"
    assert "2 + 2 = 4 calls" in loc("#grid-detail").inner_text()
    assert "prediction holds" in loc("#grid-detail").inner_text()
    assert loc("#grid-table [data-slot='2'] .bit").all_inner_texts() == ["Y", "N"]
    loc("#run").click()
    assert "30 + 30 = 60 calls" in loc("#grid-detail").inner_text()
    assert "No interval" in loc("#grid-detail").inner_text()
    assert loc("#grid-table .refusal").count() == 1
    assert loc("#run").is_disabled() and loc("#step").is_disabled()
    assert loc("#grid-table .unread").count() == 0
    assert [row.locator(".bit.a").all_text_contents() for row in loc("#grid-table tbody tr").all()] == [
        list(row) for row in ["YYNNN", "YNNNN", "NNNNN", "NNNNN", "YYNNN", "YYNNN"]]
    loc("#reveal").click()
    assert [loc(s+" .zero").count() for s in (".a-side", ".b-side")] == [2, 4]
    assert "8 distinct sums × 2 framed zeros = 16." in loc(".a-side").inner_text()
    assert "4 distinct sums × 4 framed zeros = 16." in loc(".b-side").inner_text()
    assert "−1/4, −3/4" in loc(".a-side dl").inner_text()
    assert "−1/2, −1/2" in loc(".b-side dl").inner_text()
    assert "Δ = 0" in loc("#cost-result").inner_text()
    loc("#direction").select_option("BA")
    loc("#run").click()
    assert "All 30 positions pass" in loc("#grid-result").inner_text()
    loc("#mesh").select_option("4")
    loc("#run").click()
    assert "position 11 · F2 at −3/4" in loc("#grid-result").inner_text()
    loc("#order").select_option("x")
    assert "−1/2, −1/2" in loc(".a-side dl").inner_text()
    loc('[data-pick="G"]').click()
    loc("#run").click()
    assert "54 positions pass · Δ in [−1, 1/2]" in loc("#grid-result").inner_text()
    assert "prediction misses" in loc("#grid-detail").inner_text()
    loc("#clear").click()
    assert loc("#grid-table .unread").count() == 54
    assert loc("[data-pick][aria-pressed=true]").count() == 0


def test_sum_challenge_and_bisection(page):
    loc = page.locator
    loc("#reveal").click()
    loc("#challenge").click()
    assert page.url.endswith("#compare") and loc("#compare").evaluate("s=>s===document.activeElement")
    assert loc("#key").is_hidden() and loc("#order").is_hidden()
    assert loc("#word").input_value() == "sum" and loc("#direction").input_value() == "BA"
    loc("#run").click()
    assert "All 10 positions pass · Δ in [−1/2, 1/2]" in loc("#grid-result").inner_text()
    loc("#bisect").click()
    result = loc("#search-log")
    assert "Refusal on G1 at −3/4" in result.inner_text()
    assert "4 calls to B and 2 to A" in result.inner_text()
    assert loc(".search-table .refusal").inner_text() == "−3/4 · no"
    assert loc(".search-table .ask").all_inner_texts() == ["−1/2 no", "−3/4 yes"] * 2
    loc("#mesh").select_option("8")
    assert "Refusal on G1" in result.inner_text()  # the search does not use k
    assert loc("#grid-table .unread").count() == 34
    loc("#rounds").select_option("0")
    assert "Refusal" not in result.inner_text()
    loc("#bisect").click()
    assert "Prior bounds only · Δ in [−1, 1]" in result.inner_text()
    assert "0 calls to B and 0 to A" in result.inner_text()
    assert loc(".search-table tbody td:last-child").all_inner_texts() == ["Skip", "Skip"]
    loc("#rounds").select_option("6")
    loc("#word").select_option("pair")
    loc("#order").select_option("x")
    loc("#bisect").click()
    assert "Δ in [−1/16, 1/32]" in result.inner_text()
    assert "36 calls to B and 4 to A" in result.inner_text()
    loc("#reveal").click()
    assert "U extends outside V" in loc(".a-side").inner_text()
    assert "U lies in V" in loc(".b-side").inner_text()


def test_input_is_atomic_and_updates_every_protocol(page):
    loc = page.locator
    for control in ("run", "bisect", "layer-run", "reveal"):
        loc("#"+control).click()
    before = loc("#keys").inner_text()
    for invalid in ("0000", "011", "00000", "1000", "argh", " 111", ""):
        loc("#v2").fill(invalid)
        loc("#apply").click()
        assert "B." in loc("#edit-error").inner_text() and "Neither plane" in loc("#edit-error").inner_text()
        assert loc("#keys").inner_text() == before
        assert loc("#grid-table [data-slot]").count() == 30
    loc("#v1").fill("1110")
    loc("#v2").fill("0011")
    loc("#u1").fill("0000")
    loc("#apply").click()
    assert "A." in loc("#edit-error").inner_text()
    loc("#u1").fill("0100")
    loc("#divide").click()
    assert loc("#v1").input_value() == "1110"
    loc("#v2").press("Enter")
    assert loc("#key").is_hidden() and loc(".sheet-key").count() == 0
    assert "Custom sheets" in loc("#plan-note").inner_text()
    assert loc("#grid-table [data-slot], .search-table, #layer-table table").count() == 0
    assert loc("#layer-log").is_hidden()
    loc("#run").click()
    assert "position 6 · F2 at −1" in loc("#grid-result").inner_text()
    loc("#reveal").click()
    assert loc(".b-side .zero").count() == 1
    assert "16 distinct sums × 1 framed zero = 16." in loc(".b-side").inner_text()
    assert "0, −1" in loc(".b-side dl").inner_text()
    loc("#u1").fill("1101")
    loc("#cancel-edit").click()
    assert loc("#u1").input_value() == "0100" and loc("#edit-error").inner_text() == ""
    loc("#third").click()
    assert "Disjoint preset" in loc("#plan-note").inner_text()
    loc("#reveal").click()
    assert loc("#v1").input_value() == "0010" and loc("#v2").input_value() == "0001"
    loc("#preset").click()
    loc("#reveal").click()
    assert loc("#keys").inner_text() == before
    loc("#reveal").click()
    assert loc("#keys").inner_text() == ""


def test_layer_schedule_and_zero_fibre(page):
    loc = page.locator
    loc("#layer-run").click()
    assert "position 5 · F1·2 at 1/2" in loc("#layer-result").inner_text()
    assert "36 + 36 = 72 calls" in loc("#layer-detail").inner_text()
    assert "shift in the probe question is −1/2" in loc("#layer-detail").inner_text()
    assert loc("#layer-table .refusal").first.get_attribute("data-slot") == "5"
    loc("#mesh").select_option("8")
    assert loc("#layer-log").is_hidden()
    loc("#order").select_option("x")
    loc("#layer-run").click()
    assert "108 positions pass · Δ in [−1, 1/2]" in loc("#layer-result").inner_text()
    for c, split, other in [(2,"−3/2, −3/2","−2, −1"), (0,"−2, −1","−2, −1"),
                            (1,"−1, −2","−1, −2"), (3,"−1, −2","−1, −2")]:
        loc("#slope").select_option(str(c))
        assert loc("#divisions").is_hidden()
        loc("#divide").click()
        assert loc("#divisions .status").inner_text() == f"Coordinates first ({split}). Layers first ({other})."
        if c == 2:
            assert loc(".layer-table tbody tr").last.locator("td").all_inner_texts() == [
                "(0,0) (1,0)", "(0,0) (1,0)", "0, 1/2"]
        assert "Both total −3" in loc("#divisions").inner_text()


def test_measurements_pending_edits_and_depth_reset(page):
    loc = page.locator
    loc("#measure").click()
    assert "records tie" in loc("#ambient-reading").inner_text()
    assert "exponent 2" in loc("#ambient-reading").inner_text()
    assert loc("#scalar-reading dd").all_inner_texts() == ["−1 · no", "0 · yes"]
    loc("#squared").click()
    assert loc("#ambient-reading dd").all_inner_texts() == ["(1, 1)", "(2, 2)"]
    assert loc("#multiplier").input_value() == "4"
    loc("#threshold").select_option("-2")
    loc("#measure").click()
    assert "no (tie)" in loc("#scalar-reading").inner_text()
    loc("#prime").select_option("3")
    assert loc("#scalar-reading").is_hidden()
    loc("#reveal").click()  # unrelated changes must preserve edits
    assert loc("#prime").input_value() == "3" and loc("#ambient-reading").is_hidden()
    loc("#multiplier").fill("-2")
    loc("#multiplier").press("Enter")
    assert loc("#scalar-reading dd").all_inner_texts() == ["0 · yes", "−1 · no (tie)"]
    assert loc("#ambient-reading dd").all_inner_texts() == ["(0, 0)", "(0, 0)"]
    for bad in ("-0", "0", "1.0", "2.3", "", "1e5", "1000001", "-1000001"):
        loc("#multiplier").fill(bad)
        loc("#measure").click()
        assert "nonzero integer" in loc("#scalar-error").inner_text()
        assert loc("#ambient-reading").is_hidden() and loc("#scalar-reading").is_hidden()
    loc("#multiplier").fill("-1000000")
    loc("#prime").select_option("5")
    loc("#depth-a").select_option("0")
    loc("#depth-b").select_option("6")
    loc("#threshold").select_option("0")
    loc("#measure").click()
    assert "v = 6" in loc("#scalar-setup").inner_text()
    assert loc("#ambient-reading dd").all_inner_texts() == ["(0, 0)", "(6, 6)"]
    assert loc("#scalar-reading dd").all_inner_texts() == ["−1 · no", "0 · no (tie)"]
    loc("#depth-a").select_option("6")
    loc("#measure").click()
    assert "depths coincide" in loc("#ambient-reading").inner_text()
    loc("#initial-depth").click()
    assert loc("#ambient-reading").is_hidden() and loc("#scalar-error").inner_text() == ""
    assert loc("#multiplier").input_value() == "2"
    assert loc("#key").is_visible()  # restoring this experiment is local


def test_reveal_probes_and_reset_everything(page):
    loc = page.locator
    loc("#third").click()
    loc("#reveal").click()
    loc(".b-side summary").press("Enter")
    assert "Second residues" in loc(".b-side details").inner_text()
    assert "0 and 1" in loc(".b-side details").inner_text()
    assert "2222" in loc(".b-side details").inner_text()
    loc("#order").select_option("x")
    assert "0 and 1/2" in loc(".b-side details").inner_text()
    loc("#direction").select_option("BA")
    loc("#mesh").select_option("8")
    loc("#word").select_option("sum")
    loc("#slope").select_option("1")
    loc("#rounds").select_option("6")
    loc("#prime").select_option("7")
    loc("#depth-a").select_option("6")
    for control in ("run", "layer-run", "bisect", "divide", "squared"):
        loc("#"+control).click()
    loc("#u1").fill("1111")
    loc("#multiplier").fill("bad")
    loc(".rail .reset").click()
    for key, default in {"order":"z","mesh":"2","word":"pair","direction":"AB","slope":"2",
                         "rounds":"2","prime":"2","depth-a":"1","depth-b":"2","multiplier":"2"}.items():
        assert loc("#"+key).input_value() == default
    assert loc("#grid-table .unread").count() == 30
    assert loc("#keys").inner_text() == "" and loc(".search-table").count() == 0
    for key in ("layer-log", "ambient-reading", "divisions", "key"):
        assert loc("#"+key).is_hidden()
    loc("#reveal").click()
    assert loc("#u1").input_value() == "0100"
    assert loc("#v1").input_value() == "1000"
    assert loc("#keys details[open]").count() == 0


def test_destinations_and_tab_order(page):
    loc = page.locator
    ids = loc("[id]").evaluate_all("items=>items.map(el=>el.id)")
    assert len(set(ids)) == len(ids)
    page.keyboard.press("Tab")
    assert loc(".skip").evaluate("el=>document.activeElement===el")
    page.keyboard.press("Enter")
    assert page.url.endswith("#question")
    targets = [x.get_attribute("href") for x in loc("a[href]").all()]
    pdf = {p.name: len(PdfReader(p).pages) for p in ROOT.glob("*.pdf")}
    assert set(pdf) == {ROOT.name+".pdf", ROOT.name+"-companion.pdf"}
    for ref in targets:
        if ref.startswith(("https://orcid.org/", "mailto:")):
            continue
        if ref.startswith("#"):
            assert ref[1:] in ids
            continue
        path, _, fragment = ref.partition("#")
        assert (ROOT/path).resolve().is_relative_to(ROOT) and (ROOT/path).is_file(), ref
        if fragment:
            assert fragment.startswith("page=") and 1 <= int(fragment[5:]) <= pdf[path]
    for item in loc(".rail a").all():
        item.press("Enter")
        tick(page)
        assert page.url.endswith(item.get_attribute("href"))
        assert item.get_attribute("aria-current") == "location"
    assert not page.evaluate("performance.getEntriesByType('resource').some(e=>/^https?:/.test(e.name))")


@pytest.mark.parametrize("mode", ["disabled", "missing arithmetic", "late failure"])
def test_offline_pencil_exercises(browser, mode, tmp_path):
    with browser.new_context(java_script_enabled=mode != "disabled", offline=True) as ctx:
        url = DASHBOARD
        if mode == "missing arithmetic":
            source = (ROOT/"dashboard.html").read_text()
            start, end = source.index("<script>"), source.index("</script>") + len("</script>")
            copy = tmp_path/"interrupted.html"
            copy.write_text(source[:start]+source[end:])
            url = copy.as_uri()
        if mode == "late failure":
            ctx.add_init_script("""const lookup=document.getElementById.bind(document);
            document.getElementById=id=>{if (id==='scalar-setup') throw Error('Interrupted');
                return lookup(id);};""")
        view = ctx.new_page()
        view.goto(url)
        loc = view.locator
        assert loc("html.ready,.live:visible,.live-math:visible,.rail .reset:visible").count() == 0
        assert loc(".sheet:visible").count() >= 7
        assert "F1 at −1/2" in loc("#compare").inner_text()
        assert "sixteen outputs" in loc("#planes").inner_text()
        assert "A says yes" in loc("#search").inner_text()
        assert "(−3/2, −3/2)" in loc("#layers").inner_text()
        assert "multiplier 4" in loc("#depth").inner_text()
        loc('.rail a[href="#geometry"]').click()
        assert view.url.endswith("#geometry")
        assert "Still open" in loc("#geometry").inner_text()
        assert "Predict before counting" in print_text(view)


def print_text(view):
    data = BytesIO(view.pdf(prefer_css_page_size=True, print_background=True))
    return " ".join(" ".join(p.extract_text() for p in PdfReader(data).pages).split())


def test_printing_distinguishes_pencil_from_current_run(page):
    loc = page.locator
    loc("#direction").select_option("BA")
    loc("#mesh").select_option("8")
    loc("#rounds").select_option("6")
    for control in ("run", "bisect", "layer-run", "divide", "squared"):
        loc("#"+control).click()
    covered = print_text(page)
    assert "Your measurements" in covered and "Pencil game" in covered
    assert "Refusal at position 20" in covered
    assert "102 + 102 = 204 calls" in covered
    assert "108 + 108 = 216 calls" in covered
    assert "0100 and 0010" not in covered.split("Your measurements")[-1]
    assert "Run full grid" not in covered
    loc("#reveal").click()
    opened = print_text(page).split("Your measurements")[-1]
    assert "0100 and 0010" in opened and "1000 and 0100" in opened
    assert "Kernel and loss" in opened
    loc("#multiplier").fill("0")
    pending = print_text(page).split("Your measurements")[-1]
    assert "Unmeasured changes" in pending and "Kernel and loss" not in pending
    assert loc("#key").is_visible() and loc("#multiplier").input_value() == "0"


@pytest.mark.parametrize("width,height", [(390,844),(667,375),(280,640),(640,360)])
def test_touch_and_narrow_tables(browser, width, height):
    with browser.new_context(has_touch=True, viewport={"width":width, "height":height}, offline=True) as ctx:
        view = ctx.new_page()
        view.goto(DASHBOARD)
        loc = view.locator
        loc(".rail .labels").tap()
        loc('.rail a[href="#compare"]').tap()
        assert not loc(".rail.expanded").count()
        loc("#mesh").select_option("8")
        loc("#rounds").select_option("6")
        for control in ("run", "reveal", "bisect", "layer-run", "divide", "squared"):
            loc("#"+control).tap()
        assert loc("#grid-table [data-slot]").count() == 102
        assert loc("#layer-table [data-slot]").count() == 108
        assert loc("#grid-table .scroll").evaluate("s=>s.scrollWidth>s.clientWidth")
        assert view.evaluate("""() => {
          const edge=document.querySelector('.rail').getBoundingClientRect().left;
          return document.documentElement.scrollWidth<=innerWidth &&
            [...document.querySelectorAll('main *')].every(n=>n.closest('.scroll') ||
              n.getBoundingClientRect().right<edge+1);
        }""")
        loc(".rail .reset").tap()
        assert loc("#grid-table .unread").count() == 30


def test_directional_pass_is_not_equality(page):
    loc = page.locator
    loc("#reveal").click()
    for field, value in zip(("u1", "u2", "v1", "v2"), ("1111", "0011", "0001", "0010")):
        loc("#"+field).fill(value)
    loc("#apply").click()
    loc("#direction").select_option("BA")
    loc("#run").click()
    assert "Every B yes survives on A" in loc("#grid-detail").inner_text()
    assert loc("#grid-table [data-slot='6'] .bit").all_inner_texts() == ["N", "Y"]
    loc("#mesh").select_option("4")
    loc("#run").click()
    assert "F1 at −1/4" in loc("#grid-result").inner_text()
    loc("#order").select_option("x")
    loc("#run").click()
    assert loc("#grid-table .refusal").count() == 0
    assert "54 positions pass" in loc("#grid-result").inner_text()


def planes():
    # A plane has three nonzero vectors. Sort to remove its six ordered bases.
    return sorted({tuple(sorted((x, y, x ^ y))) for x, y in combinations(range(1, 16), 2)})


def test_browser_plane_family(page):
    for section in ("compare", "planes"):
        links = page.locator(f'#{section} a[href^="src/python/"]').evaluate_all(
            "items => items.map(item => item.getAttribute('href'))")
        assert {f"src/python/{name}.py" for name in ("compiler", "protocol", "reference")} <= set(links)
    triples = planes()
    assert len(triples) == 35
    bases = [[f"{x:04b}", f"{y:04b}"] for x, y, z in triples]
    data = page.evaluate("""bases=>{
        const h=heightLab, spec=h.plan("pair","z"), xFirst=h.plan("pair","x"), sum=h.plan("sum","z");
        const keys=bases.map(gens=>h.key(spec,gens));
        const readings=keys.map((entry,j)=>[entry.values,entry.rows,entry.overZero,entry.defect,
          entry.entries.map(set=>h.lifted(set).weights),h.key(xFirst,bases[j]).values,h.key(sum,bases[j]).values]);
        const first=bases.flatMap(A=>bases.map(B=>{
          const t=h.grid(spec,h.reader(spec,A),h.reader(spec,B),4);
          return t.first?.index ?? null;
        }));
        return {readings,first};
    }""", bases)
    values = []
    for triple, reading in zip(triples, data["readings"], strict=True):
        row, sums, zeros, excess, lifted, x_first, added = reading
        assert {tuple(sorted(line)) for line in sums} == {
            tuple(sorted(x ^ y for y in (0, *triple))) for x in (0, 8, 4, 12)}
        common = {0, 4, 8, 12}.intersection({0, *triple})
        assert set(zeros) == common
        r = len(common).bit_length() - 1
        # |U+V| is recovered here through the identity, without constructing the image.
        assert row == [-r, r - 4, -4, -4, 0, 0] and excess == 2-r
        assert lifted == [[0, n+4] for n in row]
        assert x_first == [-2,-2,-4,-4,0,0] and added == row[:2]
        values.append(row)
    # At mesh four every strict improvement in either of the two rows is seen.
    for (a,b), first in zip(product(values, repeat=2), data["first"], strict=True):
        assert first == next((i*9+v+5 for i,(u,v) in enumerate(zip(a,b)) if u>v), None)


def display(q):
    return str(q).replace("-", "−")


def test_exact_transcripts_against_rational_inequalities(page):
    # One representative for each possible overlap dimension, in increasing order.
    examples = [["0010", "0001"], ["0100", "0010"], ["1000", "0100"]]
    for kind, order in [("pair", "x"), ("pair", "z"), ("sum", "z")]:
        def heights(r):
            base = [-2,-2] if order == "x" else [-r,r-4]
            if kind == "pair":
                base += [-4,-4,0,0]
            return [Fraction(n, 4) for n in base]

        d,m = (2,4) if kind == "pair" else (1,1)
        cases = page.evaluate("""([word,order,bases])=>{
          const h=heightLab, spec=h.plan(word,order);
          return bases.flatMap(A=>bases.map(B=>{
            const grid=[false,true].flatMap(layers=>{
              const a=h.reader(spec,A,layers), b=h.reader(spec,B,layers);
              return h.range(8).map(j=>{
                const x=h.grid(spec,a,b,j+1,layers);
                return [x.calls.map(c=>2*Number(c.a)+Number(c.b)).join(""),x.first?.index??null,x.interval];
              });
            });
            const search=h.range(7).map(b=>h.bisect(spec,h.reader(spec,A),h.reader(spec,B),b));
            return {grid,search};
          }));
        }""", [kind,order,examples])
        for (r,s), case in zip(product(range(3), repeat=2), cases, strict=True):
            left, right = heights(r), heights(s)
            delta = sum(left[:d]) - sum(right[:d])
            for (via,k), (code,first,bounds) in zip(product((False,True),range(1,9)), case["grid"], strict=True):
                def bits(values):
                    units = [q for v in values for q in (0,v+1)] if via else values
                    return [Fraction(i,k)<h for h in units for i in range(0 if via else -k, k+1)]
                expected = "".join(str(2*a+b) for a,b in zip(bits(left),bits(right),strict=True))
                assert code == expected and first == (expected.find("2")+1 or None)
                radius = Fraction(2 if via else 1, k)
                assert bounds == (None if first else [display(-m*radius),display(d*radius)])
                if first is None:
                    assert -m*radius <= delta <= d*radius
            for b, transcript in enumerate(case["search"]):
                asked, rejected = 0, []
                for x,y,t in zip(left,right,transcript["rows"],strict=True):
                    # Largest successful dyadic tick with a floor at the prior endpoint.
                    def lower(n):
                        return max(Fraction(-1), Fraction(ceil(x * 2**n)-1, 2**n))
                    lo = lower(b)
                    assert t["lo"] == display(lo) and t["hi"] == display(lo+Fraction(1,2**b))
                    assert len(t["steps"]) == b
                    for j, step in enumerate(t["steps"]):
                        q = lower(j) + Fraction(1,2**(j+1))
                        assert step == {"q":display(q), "bit":q<x}
                    expected_reply = None if lo == -1 else lo<y
                    assert t["reply"] is expected_reply
                    asked += int(lo != -1)
                    if expected_reply is False:
                        rejected.append(t)
                assert (transcript["source"],transcript["target"]) == ((d+m)*b,asked)
                assert transcript.get("first") == (rejected[0] if rejected else None)
                assert transcript["interval"] == (None if rejected else [
                    display(Fraction(-m, 2**b)), display(Fraction(d, 2**b))])


def test_browser_valuation_by_divisibility(page):
    cases = [(p,t,a,b,q) for p,t,(a,b),q in product(
        (2,3,5,7),(-1000000,-49,-27,-8,-1,1,2,3,5,7,25,32,81,343,524288,1000000),
        ((0,6),(1,2),(4,4),(6,3)),(-2,-1,0))]
    results = page.evaluate("inputs=>inputs.map(row=>heightLab.scalar(...row))",cases)
    for (p,t,a,b,q),value in zip(cases,results,strict=True):
        v = max(j for j in range(21) if t % (p**j) == 0)
        image = -int(t%p==0)
        kernel = -int(t%p!=0)
        assert value == {"v":v,"sum":image,"cut":kernel,
                         "yes":[image>Fraction(q,2),kernel>Fraction(q,2)],
                         "records":[min(a,v),min(b,v)]}


@pytest.mark.parametrize("field", ["u1", "u2", "v1", "v2"])
def test_enter_applies_once_without_revealing(field, page):
    page.set_viewport_size({"width":390, "height":844})
    loc = page.locator
    loc("#run").click()
    loc("#reveal").click()
    for id_, value in zip(("u1","u2","v1","v2"), ("1110","1001","1101","1100")):
        loc("#"+id_).fill(value)
    loc("#"+field).press("Enter")
    tick(page)
    assert loc("#key").is_hidden() and loc("#keys").inner_text() == ""
    assert loc("#reveal").get_attribute("aria-expanded") == "false"
    assert "Custom sheets" in loc("#plan-note").inner_text()
    assert loc("#grid-table [data-slot]").count() == 0
    page.go_back()
    tick(page)
    assert loc("#key").is_visible() and loc("#u1").input_value() == "0100"
    assert "Original sheets" in loc("#plan-note").inner_text()
    assert "Refusal at position 2" in loc("#grid-result").inner_text()
    page.go_forward()
    tick(page)
    assert loc("#key").is_hidden() and loc("#grid-table [data-slot]").count() == 0
    loc("#reveal").click()
    assert loc("#u1").input_value() == "1110" and loc("#v2").input_value() == "1100"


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
