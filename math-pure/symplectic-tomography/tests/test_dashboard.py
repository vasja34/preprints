"""Run the shipped HTML locally in Chromium, including the no-script reading."""
from contextlib import contextmanager
import csv
from math import acos, atan2, pi, sqrt
import os
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory
from unittest.mock import patch

from playwright.sync_api import sync_playwright
from pypdf import PdfReader
import pytest

ROOT = Path(__file__).resolve().parents[1]
FILE = ROOT/"dashboard.html"
URL = FILE.as_uri()
ANCHORS = ["plane","budget","tie","sheets","four","decode","challenge","disk","tilt","workbench","ruler","fixed","limits","shtuka","read"]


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


@contextmanager
def reading(browser, width=1360, height=930, *, active=True, touch=False, anchor=""):
    context = browser.new_context(viewport={"width":width,"height":height},
                                  has_touch=touch, java_script_enabled=active, offline=True)
    page = context.new_page()
    page.set_default_timeout(6000)
    errors, requests = [], []
    page.on("pageerror",lambda err: errors.append(str(err)))
    page.on("console",lambda msg: errors.append(msg.text) if msg.type == "error" else None)
    page.on("request",lambda req: requests.append(req.url))
    try:
        page.goto(URL + ("#"+anchor if anchor else ""))
        if active:
            assert page.locator("html.enhanced").count() == 1
        yield page
        assert not errors
        assert all(url.split("#")[0] == URL for url in requests), requests
    finally:
        context.close()


@pytest.fixture()
def page(browser):
    with reading(browser) as tab:
        yield tab


def text(page, selector):
    return " ".join(page.locator(selector).inner_text().split())


def click(page, key, value):
    control = page.locator(f'[data-set="{key}"][data-v="{value}"]')
    control.click()
    assert control.get_attribute("aria-pressed") == "true"


def set_value(page, key, value):
    field = page.locator("#"+key)
    field.fill(str(value))
    assert int(field.input_value()) == value


def number(x):
    return str(x).removesuffix(".0").replace("-","−")


def test_changed_receipt(browser):
    with reading(browser) as tab:
        def trial(seq, expected):
            tab.locator("#energies").fill(seq)
            tab.locator("#receipt-form button.primary").click()
            result = text(tab, "#receipt-answer")
            for fragment in expected:
                assert fragment in result, (seq, fragment, result)
        assert tab.locator("#energies").input_value() == "1, 2, 5, 4, 6, 9"
        assert "B₁₂" not in text(tab, "#receipt-answer")
        trial("1, 2, 5, 4, 6, 9", ["B₁₂ = 1", "B₁₁² = −7", "7 or 3", "B₂₁ = 0 or −2"])
        trial("1, 2, 5, 7, 6, 11", ["B₁₂ = 2", "B₂₁ = 3 or −1", "s = 1", "B₁₁² = 4", "B₁₁² = −4", "12 or 4", "2 tables."])
        trial("1 2 5 3 6 11", ["One table. Stop", "B₁₁² = 0"])
        trial("1 2 5 2 6 11", ["No compatible table", "B₁₁² = −1", "B₁₁² = −9"])
        tab.go_back()
        assert "One table" in text(tab, "#receipt-answer")
        assert tab.locator("#energies").input_value() == "1 2 5 3 6 11"
        tab.go_forward()
        assert "No compatible" in text(tab, "#receipt-answer")
        trial("1 2 5 12 6 9", ["4 tables.", "19 or 7", "15 or 11"])
        trial("1 2 5 12 6 11", ["4 tables.", "19 or 7", "15 or 11"])
        trial("1 5 10 30 6 9", ["3 tables.", "39 or 23", "predicts 31."])
        trial("1 1 2 3 6 9", ["4 tables.", "does not separate"])
        assert "B₂₁ = 1 or 1" not in text(tab, "#receipt-answer")
        trial("2 3 3 7 5 1", ["3 tables.", "9 + 2√(3)", "predicts 9."])
        trial("2 7 7 3 10 12", ["2 tables.", "does not separate"])
        trial("2 2 4 6 3 1", ["4 tables.", "8 + 2√(7)", "does not separate"])
        trial("1 1 2 3 3 6", ["4 tables.", "does not separate"])
        trial("1 2 5 4 6 9", ["B₁₁² = −7", "7 or 3"])
        trial("1 1 2 1 1 2", ["One table.", "predicts 2."])
        trial("1 1 2 2 1 3", ["No real second column"])
        trial("1 2 5 5 6 9", ["√(2)"])
        trial("1 1 2 3 3 4", ["irrational root"])
        trial("1 1 4 4 6 9", ["positive determinant"])
        trial("1,,2,5,3,6,11", ["Use six"])
        trial("1 2 5", ["Use six"])
        trial("1 2 5 51 6 9", ["Use six"])
        tab.locator("#restore-energies").click()
        assert "Predict the number" in text(tab, "#receipt-answer")
        assert tab.locator("#energies").input_value() == "1, 2, 5, 4, 6, 9"
    with reading(browser, active=False) as tab:
        assert "two signs predict 12 and 4" in text(tab, "#new-receipt")
        assert not tab.locator("#receipt-form").is_visible()
        tab.locator("#new-receipt summary").click()
        assert "Δ(a e − u²) − a²" in text(tab, "#new-receipt")
        assert "requires rational roots" in text(tab, "#new-receipt")

def test_dial_and_all_budgets(page):
    assert not page.locator("#prediction").is_visible()
    for guess in (-1,1,2):
        click(page,"guess",guess)
        assert "Both tips fit" in text(page,"#prediction")
        for side, angle, turns in ((1,45,"3/8"),(-1,135,"1/8")):
            click(page,"side",side)
            assert str(angle)+"°" in page.locator("#compass").text_content()
            assert turns in text(page,"#dial-caption")
            assert str(180-angle)+"°" in text(page,"#dial-caption")
            length = page.locator("#compass path.heavy").evaluate("p=>p.getTotalLength()")
            assert abs(length/(2*pi*183) - (180-angle)/360) < .001
    for g in range(1,9):
        set_value(page,"size",g)
        d = g*(g+1)
        assert [int(t) for t in page.locator(".counts tbody td:nth-child(3)").all_text_contents()] == [d+1,d,g*g,d]
        answer = text(page,"#count-reading")
        assert f"d = g(g + 1) = {d}" in answer
        assert (f"{d+1} is optimal" if g<=4 else f"between {d+1} and {d+g}") in answer


def test_every_tie_and_presets(page):
    for k, p, t in (("plum",0,1),("sum",1,1),("flat",1,0)):
        page.locator(f'[data-preset="{k}"]').click()
        assert [page.locator("#"+key).input_value() for key in ("p","t")] == list(map(str,(p,t)))
    for p in range(-2,3):
        set_value(page,"p",p)
        for t in range(-2,3):
            set_value(page,"t",t)
            center = (-p/t or 0) if t else 0
            answer = text(page,"#tie-result")
            assert f"p = {number(p)}, t = {number(t)}" in answer
            assert all(f"b = {number(x)}" in answer for x in (center-1,center+1))
            energy = int((p+t*(center+1))**2+t*t)
            assert f"Q = {energy}." in answer
            assert ("ignores" in text(page,"#tie-why")) == (t==0)
            assert page.locator("#parabola .mark").count() == 2


def test_four_signs_and_reconstruction(page):
    for mag in (2,1):
        click(page,"mag",mag)
        pairs = [(i,j) for i in (1,-1) for j in (mag,-mag)]
        for k in (1,2):
            click(page,"walk",k)
            answers = [(1+s+k)**2+(2+k*u)**2+1+k*k for s,u in pairs]
            assert page.locator("#signs tbody td:nth-child(3)").all_text_contents() == list(map(str,answers))
            for i,(s,u) in enumerate(pairs):
                click(page,"pair",i)
                assert f"s = {number(s)}, u = {number(u)}, the answer is {answers[i]}." in text(page,"#walk-result")
                assert f"= {answers[i]} with k = {k}" in text(page,"#walk-equation")
                assert text(page,"#signs .selected td:last-child") == ("Tie" if answers.count(answers[i])>1 else "Unique")
                assert page.locator("#signs tr[aria-current=true]").count() == 1
                assert text(page,"#selected-hidden").endswith(("+ " if s>0 else "− ")+("+" if u>0 else "−"))
        for i,(s,u) in enumerate(pairs):
            click(page,"pair",i)
            click(page,"step",0)
            assert page.locator("#previous").is_disabled()
            C = 2+u*u
            assert page.locator("#matrix text").all_text_contents()[:4] == [
                number(s)+"/√3","1/√"+str(C),"?",number(u)+"/√"+str(C)]
            page.locator("#next").click()
            assert f"{C-1}/{C}" in text(page,"#decode-result")
            assert page.locator("#matrix text").all_text_contents()[:4] == [number(s)+"/√3","1","?",number(u)]
            page.locator("#next").click()
            assert page.locator("#matrix .guide").count() == 1
            assert page.locator("#matrix text").all_text_contents()[:4] == [number(s)+"/√3","1","1",number(u)]
            page.locator("#next").click()
            assert page.locator("#matrix text").all_text_contents()[:4] == [number(s),"1","1",number(u)]
            assert f"s + u = {number(s+u)}." in text(page,"#decode-result")
            assert page.locator("#next").is_disabled()
    page.locator("#previous").click()
    assert "Copy" in text(page,"#decode-result")


def test_disk_all_pairs(page):
    for m in range(-4,5):
        set_value(page,"m",m)
        for n in range(-4,5):
            set_value(page,"n",n)
            r = 25 - m*m - n*n
            result = text(page,"#disk-result")
            assert f"({m*m} + {n*n})/25 = {25-r}/25." in result
            if r > 0:
                assert f"remaining {r}/25" in result
                assert f"length of {'25' if r==1 else '25/'+str(r)}." in result
            elif r==0:
                assert "No finite" in result
            else:
                assert f"remainder {number(r)}/25 is negative" in result
            assert page.locator("#disk-result.bad").count() == int(r<=0)


def test_camera_preserves_math(page):
    for sample, snippet in (("inside","25/7"), ("rim","Zero remains"), ("outside","−7/25")):
        page.locator(f'[data-preset="{sample}"]').click()
        result = text(page,"#disk-result")
        assert snippet in result
        click(page,"space",1)
        assert page.locator("#camera").is_visible()
        for angle in (0,90,180,270,359,360):
            set_value(page,"camera",angle)
            assert text(page,"#disk-result") == result
            assert text(page,"#camera-out") == str(angle)+"°"
            markup = page.locator("#disk-plot").inner_html()
            assert "NaN" not in markup and "Infinity" not in markup
            assert page.locator("#disk-plot .mark").count() == int(sample=="inside")
        click(page,"space",0)
        assert not page.locator("#camera").is_visible()
        assert text(page,"#disk-result") == result
    page.locator('[data-preset="inside"]').click()
    click(page,"space",1)
    graph = page.locator("#disk-plot")
    graph.scroll_into_view_if_needed()
    box = graph.bounding_box()
    x, y = box["x"]+box["width"]/2, box["y"]+box["height"]/2
    old = graph.inner_html()
    page.mouse.move(x,y)
    page.mouse.down()
    page.mouse.move(x+85,y+15,steps=5)
    page.mouse.up()
    assert 0 < int(page.locator("#camera").input_value()) < 180
    assert graph.inner_html()!=old and "25/7" in text(page,"#disk-result")
    page.go_back()
    assert graph.inner_html()==old and text(page,"#camera-out")=="360°"
def test_units_ruler_and_limit(page):
    with (ROOT/"visualizations/units.csv").open() as data:
        for item in csv.DictReader(data):
            g = int(item["g"])
            click(page,"fixed",g)
            assert text(page,".bounds tr.selected").split() == [str(g),str(g*(g+1)+1),item["integer"],item["unit"]]
            assert item["unit"] in text(page,"#bound-result")
            set_value(page,"stretch",g)
            assert text(page,"#slope") == f"1/{g*g+1}"
            assert text(page,"#plum-tip") == ("(1, 1)" if g==1 else f"(1/{g}, 1/{g})")
            assert text(page,"#sum-tip") == ("(2, 1)" if g==1 else f"({g*g+1}/{g}, 1/{g})")
            overlap = (pi-atan2(1,g*g+1))/(2*pi)
            assert text(page,"#sum-arc") == f"≈ {overlap:.6f} turn"
    for b in range(1,101):
        set_value(page,"near",b)
        x,y = ((pi-acos(j/(j*j+1)**.5))/(2*pi) for j in (b,b+1))
        assert text(page,"#near-a") == f"≈ {x:.8f}"
        assert text(page,"#near-b") == f"≈ {y:.8f}"
        assert text(page,"#near-gap") == str((b+1)**2-b*b)
        assert f"{y-x:.8f}" in text(page,"#near-result")


def test_history_navigation_and_reset(page):
    def selected(selector):
        return page.locator(f'[data-set="{selector}"][aria-pressed="true"]').get_attribute("data-v")

    start = page.locator("main").inner_text()
    page.locator('.rail a[href="#four"]').click()
    click(page,"mag",1)
    click(page,"pair",1)
    assert "Two tables fit" in text(page,"#walk-result")
    page.locator('.rail a[href="#decode"]').click()
    click(page,"step",3)
    assert "s + u = 0." in text(page,"#decode-result")
    page.go_back()
    assert page.url.endswith("#decode") and selected("step")=="0" and selected("pair")=="1"
    page.go_back()
    assert page.url.endswith("#four") and selected("pair")=="1" and selected("mag")=="1"
    page.go_back()
    assert selected("pair")=="0"
    for _ in range(3):
        page.go_forward()
    assert selected("step")=="3" and selected("pair")=="1"
    page.locator('.rail a[href="#disk"]').click()
    page.locator('[data-preset="outside"]').click()
    click(page,"space",1)
    page.locator("#camera").press("Home")
    page.locator("#camera").press("ArrowRight")
    assert text(page,"#camera-out") == "1°"
    page.reload()
    assert text(page,"#camera-out")=="1°" and "negative" in text(page,"#disk-result")
    page.locator(".rail .reset").click()
    assert page.locator("main").inner_text() == start
    page.go_back()
    assert selected("step")=="3" and selected("mag")=="1" and selected("space")=="1"
    page.go_forward()
    assert selected("space")=="0"
    page.locator(".skip").focus()
    page.keyboard.press("Enter")
    assert page.url.endswith("#plane") and page.locator("#plane:focus").count()==1
    page.keyboard.press("Tab")
    page.keyboard.press("Space")
    assert selected("guess")=="-1"
    page.locator("#size").press("End")
    assert text(page,"#size-out")=="8"
    page.go_back()
    assert text(page,"#size-out")=="2"


@pytest.mark.parametrize("width,height",[(1440,965),(1110,820),(1020,780),(880,730),(812,375),
                                         (768,1000),(480,840),(390,844),(360,640),(320,562)])
def test_narrow_and_wide_navigation(browser,width,height):
    with reading(browser,width,height,touch=width<900,anchor="tie") as tab:
        assert tab.locator('nav.rail a[aria-current="location"]').get_attribute("href")=="#tie"
        assert tab.locator("nav.rail").evaluate("e=>getComputedStyle(e).position")=="fixed"
        assert tab.locator("html").evaluate("e=>e.scrollWidth<=e.clientWidth")
        assert tab.locator("table").evaluate_all("""nodes=>nodes.every(t=>
            t.getBoundingClientRect().right<=document.querySelector('.rail').getBoundingClientRect().left)""")
        assert tab.locator("nav.rail a").evaluate_all("links=>links.map(e=>e.hash.slice(1))")==ANCHORS
        dims = tab.locator("nav.rail").bounding_box()
        assert dims["x"] > .74*width and dims["y"] >= 0 and dims["y"]+dims["height"]<=height+.5
        toggle = tab.locator(".rail .labels")
        if width<=760:
            toggle.click()
            assert toggle.get_attribute("aria-expanded")=="true"
            tab.keyboard.press("Escape")
            assert toggle.get_attribute("aria-expanded")=="false"
            toggle.click()
            tab.locator(".rail a[href='#plane']").click()
            assert toggle.get_attribute("aria-expanded")=="false"
        else:
            assert not toggle.is_visible()
        for key in ANCHORS[1:] + ANCHORS[:1]:
            link = tab.locator(f".rail a[href='#{key}']")
            if width<900:
                link.tap()
            else:
                link.click()
            assert tab.url.endswith("#"+key)
            tab.wait_for_function("k=>document.querySelector('.rail [aria-current]')?.hash === '#'+k",arg=key)
            assert tab.locator("nav.rail").bounding_box()==dims
            assert tab.locator("#"+key).bounding_box()["y"]<height


def test_touch_and_keyboard_score_controls(browser):
    with reading(browser,390,844,touch=True,anchor="disk") as tab:
        plot = tab.locator("#disk-plot")
        plot.scroll_into_view_if_needed()
        rect = plot.bounding_box()
        x, y = rect["width"]*210/420, rect["height"]*191/385
        plot.tap(position={"x":x, "y":y})
        assert "At (0, 0)" in text(tab,"#disk-result")
        tab.locator("#m").press("End")
        tab.locator("#n").press("End")
        assert "−7/25" in text(tab,"#disk-result")
        tab.locator("#n").press("ArrowLeft")
        assert "Zero remains" in text(tab,"#disk-result")
        tab.locator('button[data-set="space"][data-v="1"]').tap()
        tab.locator("#camera").press("End")
        assert "Zero remains" in text(tab,"#disk-result")
        tab.locator(".reset").tap()
        assert "25/7" in text(tab,"#disk-result")


def test_no_script_fallback(browser):
    def shapes(tab):
        return tab.locator("svg[id]").evaluate_all("""nodes=>nodes.map(node=>[node.id,
          node.getAttribute("aria-label"),node.innerHTML.replace(/>\\s+</g,"><").trim()])""")

    with reading(browser) as tab:
        baseline = shapes(tab)
    with reading(browser,360,795,active=False) as tab:
        assert "Static reading" in text(tab,"#plane")
        assert len(baseline)==14 and shapes(tab)==baseline
        assert tab.locator("button:visible,input:visible").count()==0
        assert tab.locator(".rail a:visible").count()==len(ANCHORS)
        for key in ANCHORS:
            tab.locator(f'.rail a[href="#{key}"]').click()
            assert tab.url.endswith("#"+key)
        for sel, word in (("#prediction","Both"),("#cancel","−1"),("#clue-c","−1/√3"),("#walk-result","27"),("#disk-result","25/7"),
                          ("#tilt-reading","36/75"),("#slope","1/5"),("#bound-result","53873.933950"),("#near-gap","21")):
            assert word in text(tab,sel)
        assert tab.locator("html").evaluate("e=>e.scrollWidth<=e.clientWidth")


def test_print_describes_every_experiment(page,tmp_path):
    page.emulate_media(media="print")
    assert page.locator("nav:visible,button:visible,input:visible").count()==0
    path = tmp_path/"reading.pdf"
    page.pdf(path=path,prefer_css_page_size=True,print_background=True)
    doc = PdfReader(path)
    assert len(doc.pages)==len(ANCHORS)
    for sheet, phrase in zip(doc.pages,["arrow lean","whole table","second length","areas cancel","tables apart",
                                        "right column","the envelope","scores disagree","changing the axes","one table, two routes","ruler away","different bounds",
                                        "almost identical","two complete records","into the proof"], strict=True):
        words = re.sub(r"\s+", " ",sheet.extract_text())
        compact = re.sub(r"\s+","",words).lower()
        assert phrase.replace(" ","") in compact
        assert len(words)>465
        if phrase == "one table, two routes":
            for fragment in ("Bring six readings", "1,2,5,7,6,11", "12 and 4", "Stop before paying", "Compare the mixed decoder"):
                assert fragment.replace(" ", "").lower() in compact
def test_dial_regions(page):
    from math import cos, sin
    click(page,"guess",2)
    for side in (1,-1):
        click(page,"side",side)
        shared = []
        for i,name in enumerate("ABCDEFGH"):
            click(page,"slot",i)
            angle = (i+.5)*pi/4 - pi/2
            a, b = cos(angle)>0, side*cos(angle) + sin(angle)>0
            assert page.locator("#compass .sector-pin + text").text_content()==name
            node = page.locator(f'#slips [data-v="{i}"]')
            assert node.locator("i").all_text_contents()==["✓" if v else "·" for v in (a,b)]
            words = "blue " + ("yes" if a else "no") + ", plum " + ("yes" if b else "no")
            assert words in text(page,"#sector-reading") and words in node.get_attribute("aria-label")
            if a and b:
                shared.append(name)
        assert ", ".join(shared) in text(page,"#sector-reading")
        assert len(shared)==(3 if side==1 else 1)
    page.locator(".reset").click()
    assert not page.locator("#slips").is_visible()


def test_sheet_areas(page):
    for mag in (1,2):
        click(page,"mag",mag)
        for pair,(a,b) in enumerate(((1,mag),(1,-mag),(-1,mag),(-1,-mag))):
            click(page,"pair",pair)
            for r in (-1,0,1):
                click(page,"trial",r)
                totals = []
                for i,(x,y,v,w) in enumerate(((a,1,1,0),(r,0,b,1)),1):
                    caption = text(page,f"#sheet-{i}")
                    assert f"({number(x)}, {y})" in caption and f"({number(v)}, {w})" in caption
                    area = x*w-y*v
                    totals.append(area)
                    shape = page.locator(f"#page-{i}")
                    assert ("Signed area "+number(area)+".") in shape.get_attribute("aria-label")
                    assert shape.locator(".missing").count()==int(area==0)
                    # The parallelogram in screen coordinates has inverted vertical orientation.
                    if area:
                        vertices = shape.locator(".tint,.sea").evaluate(r"""el=>
                          el.getAttribute("d").match(/-?\d+(\.\d+)?/g).map(Number)""")
                        X, Y, U, V, _, _, W, Z = vertices
                        assert (U-X)*(Z-Y)-(V-Y)*(W-X) == -area*61**2
                assert "= "+number(sum(totals))+"." in text(page,"#cancel")
                assert page.locator("#cancel.bad").count()==int(r!=1)
            page.locator("#flip-s").click()
            assert f"s = {number(-a)}, u = {number(b)}" in text(page,"#walk-result")
            page.locator("#flip-u").click()
            assert f"s = {number(-a)}, u = {number(-b)}" in text(page,"#walk-result")


def solve(page,i,a,b):
    c = 2 + b*b
    assert f"Envelope {i} of 8"==text(page,"#card-name").capitalize()
    for key,v in zip("abc",[number(a)+"/√3","1/√"+str(c),number(b)+"/√"+str(c)],strict=True):
        assert text(page,"#clue-"+key)==v
    arrows = [(1,0,0,0),(0,1,0,0),(a,1,1,0),(1,b,0,1)]
    def dot(u,v):
        return sum(x*y for x,y in zip(u,v,strict=True))
    matrix = [number(dot(u,v)) for u in arrows for v in arrows]
    def walk(k):
        end = [dot(coords,(1,1,1,k)) for coords in zip(*arrows,strict=True)]
        return dot(end,end)
    buttons = page.locator("#challenge .possible button")
    for j,answer in enumerate((c,1,3,a+b,walk(2))):
        assert text(page,"#phase-name").capitalize()==f"Step {j+1} of 5"
        assert not page.locator("#inspect").is_visible()
        before = page.locator("#hidden-table tbody td").all_text_contents()
        choices = buttons.all_text_contents()
        assert len(choices)==len(set(choices))==4
        pos = choices.index(number(answer))
        for ix in range(4):
            if pos==ix:
                continue
            buttons.nth(ix).click()
            assert page.locator("#diagnosis.bad").count()==1 and len(text(page,"#diagnosis"))>20
            assert page.locator("#step-on").is_disabled()
            assert page.locator("#hidden-table tbody td").all_text_contents()==before
        buttons.nth(pos).click()
        assert page.locator("#diagnosis.bad").count()==0
        for cell,value in zip(page.locator("#hidden-table tbody td").all_text_contents(),matrix,strict=True):
            assert cell in (value,"?","h")
        if j<4:
            page.locator("#step-on").click()
    assert page.locator("#hidden-table tbody td").all_text_contents()==matrix
    assert text(page,"#phase-name").capitalize()=="Table complete"
    assert f"= {walk(2)}." in text(page,"#diagnosis")
    assert f"gives {walk(1)}." in text(page,"#lesson")
    page.locator("#inspect").click()
    assert page.url.endswith("#four") and "1 + s + k" in text(page,"#walk-equation")
    assert f"s = {number(a)}, u = {number(b)}, the answer is {walk(2)}." in text(page,"#walk-result")
    assert "−1 + 1 = 0" in text(page,"#cancel")
    assert "Close the left" in text(page,"#decode-result")
    page.go_back()
    assert page.url.endswith("#challenge")
    assert text(page,"#phase-name").capitalize()=="Table complete"
    assert not page.locator("#step-on").is_visible()


def test_all_envelopes(page):
    page.locator('.rail a[href="#challenge"]').click()
    for i,(a,b) in enumerate(((1,-1),(-1,1),(1,2),(-1,-2),(1,1),(1,-2),(-1,2),(-1,-1)),1):
        solve(page,i,a,b)
        page.locator("#another").click()
    assert text(page,"#card-name").capitalize()=="Envelope 1 of 8"
    assert text(page,"#phase-name").capitalize()=="Step 1 of 5"


def test_envelope_history_keyboard_and_touch(browser):
    with reading(browser,360,735,touch=True,anchor="challenge") as tab:
        tab.locator("#challenge .possible button").nth(2).tap()
        tab.locator("#step-on").press("Enter")
        assert text(tab,"#phase-name").capitalize()=="Step 2 of 5"
        assert tab.locator("#challenge [data-choice='0']:focus").count()==1
        tab.keyboard.press("Space")
        assert tab.locator("#diagnosis.bad").count()==1
        tab.reload()
        assert tab.locator("#diagnosis.bad").count()==1
        tab.locator("#step-back").tap()
        assert text(tab,"#phase-name").capitalize()=="Step 1 of 5"
        tab.go_back()
        assert text(tab,"#phase-name").capitalize()=="Step 2 of 5"
        tab.locator("#another").tap()
        tab.locator("#again").tap()
        assert text(tab,"#card-name").capitalize()=="Envelope 2 of 8"
        tab.locator(".reset").tap()
        assert text(tab,"#card-name").capitalize()=="Envelope 1 of 8"
def test_tilt_every_score_and_projection(page):
    def status(a, b):
        if a < b:
            return "It fits."
        if a == b:
            return "It lies on the excluded rim."
        return "It lies outside."

    def score(n):
        return number(n)+"/5" if n else "0"

    for setting in (0,1):
        click(page, "tilt", setting)
        angle = 90-30*setting
        for m in range(-4,5):
            set_value(page,"m",m)
            for n in range(-4,5):
                set_value(page,"n",n)
                # Resolve the two projections in orthogonal coordinates.
                # For the oblique trial use (2n-m)^2 instead of the expanded form.
                p,q = m/5,n/5
                v = (2*q-p)/sqrt(3) if setting else q
                a,b = m*m+n*n,3*m*m+(2*n-m)**2
                top,base = (b,75) if setting else (a,25)
                other,denom = (a,25) if setting else (b,75)
                assert p*p+v*v == pytest.approx(top/base)
                heading = (f"At {angle}° the pair ({score(m)}, {score(n)}) "
                           f"uses {top}/{base}. {status(top,base)}")
                expected = (f"{heading} At {150-angle}° the same pair uses "
                            f"{other}/{denom}. {status(other,denom)}")
                assert text(page, "#tilt-reading") == expected
                assert page.locator("#tilt-reading.bad").count()==int(top>=base)
                for graph,x,y in (("projections",180+88*p,178-88*v),
                                  ("ellipse",180+119*p,178-119*q)):
                    svg = page.locator("#"+graph)
                    assert heading in svg.get_attribute("aria-label")
                    mark = svg.locator("circle.fit,circle.reject")
                    assert mark.get_attribute("class")==("fit" if top<base else "reject")
                    assert float(mark.get_attribute("cx")) == pytest.approx(x,abs=.00051)
                    assert float(mark.get_attribute("cy")) == pytest.approx(y,abs=.00051)
        # The entire dashed rim is the image of a circle under the projection.
        d = page.locator("#ellipse path.edge").get_attribute("d")
        rim = re.findall(r"[ML]([-0-9.]+) ([-0-9.]+)",d)
        assert len(rim) == 181
        for x,y in rim:
            p,q = (float(x)-180)/119,(178-float(y))/119
            v = (2*q-p)/sqrt(3) if setting else q
            assert p*p+v*v == pytest.approx(1,abs=.00004)


def test_tilt_presets_share_grid_and_history(page):
    page.locator('.rail a[href="#tilt"]').click()
    initial = text(page, "#tilt-reading")
    for name,m,n,phrase in (("agree",4,4,"64/75"), ("opposed",3,-3,"108/75"),
                            ("edge",3,4,"excluded rim")):
        button = page.locator(f'[data-preset="{name}"]')
        button.click()
        assert button.get_attribute("aria-pressed")=="true"
        assert page.locator("#m").input_value()==str(m)
        assert page.locator("#n").input_value()==str(n)
        assert phrase in text(page, "#tilt-reading")
    before = text(page,"#disk-result")
    assert "No finite" in before
    click(page,"tilt",0)
    assert text(page,"#disk-result")==before
    assert text(page,"#tilt-reading").startswith("At 90°")
    page.go_back()
    assert text(page,"#tilt-reading").startswith("At 60°")
    page.go_back()
    assert "108/75" in text(page,"#tilt-reading")
    page.reload()
    assert "108/75" in text(page,"#tilt-reading")
    page.locator(".rail .reset").click()
    assert text(page,"#tilt-reading")==initial
def test_rank_curves(page):
    """Recompute every plotted knot from an independent normal CDF."""
    from statistics import NormalDist
    normal = NormalDist()
    page.locator(".rail a[href='#shtuka']").click()
    g = page.locator("#rank-plot")
    assert g.get_attribute("viewBox") == "0 0 464 306"
    paths = g.locator("path.line").evaluate_all("nodes=>nodes.map(n=>n.getAttribute('d'))")
    blue, plum = paths[-2:]
    for path, sigma in [(blue, 1), (plum, sqrt(2))]:
        knots = [tuple(map(float, pair)) for pair in re.findall(r"[ML]([0-9.]+) ([0-9.]+)", path)]
        assert len(knots) == 193
        for j,(x,y) in enumerate(knots):
            t = (j-96)/32
            assert abs(x-(243+63*t)) <= .000501
            assert abs(y-(59+184*normal.cdf(t/sigma))) <= .000501

    # Switching the lean or the prime must preserve both complete traces.
    for side in (-1,1):
        page.locator('[data-preset="rankLeft"]' if side<0 else '[data-preset="rankRight"]').click()
        assert page.locator("#rank-tip").text_content() == "b = "+number(side)
        for prime in (2,3,5):
            click(page,"prime",prime)
            samples=page.evaluate("""() => {
              const slider=document.getElementById('level');
              const word=id=>document.getElementById(id).textContent;
              return Array.from({length:25},(_,i)=>{
                slider.value=(i-12)/4;
                for (const e of ['input','change']) slider.dispatchEvent(new Event(e,{bubbles:true}));
                return [word('level-out'),word('rank-a'),word('rank-b'),word('rank-meter'),
                  word('rank-case'), [...document.querySelectorAll('#rank-plot circle')].map(el=>
                    [Number(el.getAttribute('cx')),Number(el.getAttribute('cy'))])];
              })
            }""")
            assert len(samples) == 25
            for j,(slider,a,b,bill,legend,dots) in enumerate(samples):
                t = (j-12)/4
                assert slider==number(t) and bill.endswith("· 0")
                assert legend==("Left" if side<0 else "Right")+f" lean · p = {prime}"
                assert len(dots)==2
                for (x,y), value, sigma, term in zip(dots,(a,b),(1,sqrt(2)),("","/√2"),strict=True):
                    r = normal.cdf(-t/sigma)
                    assert value == ("1/2" if not t else f"1 − Φ({number(t)}{term}) ≈ {r:.6f}")
                    assert abs(x-243-63*t)<.0006 and abs(y-243+184*r)<.0006
            assert paths == g.locator("path.line").evaluate_all("nodes=>nodes.map(n=>n.getAttribute('d'))")


def test_rank_procedure(page):
    """The strips have angular meaning independent of the answer label."""
    from math import cos, sin
    page.locator(".rail a[href='#shtuka']").click()
    step = page.locator("#rank-next")
    for guess in [2,1,3]:
        assert "Step 1 of 4" in page.locator("#rank-phase").text_content()
        step.click()
        assert step.is_disabled()
        assert text(page,"#rank-a")==text(page,"#rank-b")=="1/2"
        assert page.locator("#rank-plot rect.paint-teal").count()==0
        click(page,"forecast",guess)
        step.click()
        assert "Step 3 of 4" in page.locator("#rank-phase").text_content()
        assert text(page,"#rank-meter").endswith("· 0")
        assert "no number sent" in page.locator("#rank-plot").text_content()
        step.click()
        for side in [1,-1]:
            page.locator('[data-preset="rankLeft"]' if side<0 else '[data-preset="rankRight"]').click()
            hits = [[],[],[]]
            for i in range(8):
                angle = -pi/2+(i+.5)*pi/4
                x, y = cos(angle), sin(angle)
                for j,accept in enumerate([x>0,side*x+y>0,x>0 and side*x+y>0]):
                    if accept:
                        hits[j].append(i)
            for prime in (2,3,5):
                click(page,"prime",prime)
                for j,colour in enumerate(["blue","plum","teal"]):
                    xs=page.locator("#rank-plot rect.paint-"+colour).evaluate_all(
                        "els=>els.map(el=>Number(el.getAttribute('x')))")
                    assert xs==[20+53*i for i in hits[j]]
                n=len(hits[2])
                assert text(page,"#rank-meter").endswith("· 1")
                assert text(page,"#rank-b")==f"{n}/8"
                subscript = {2:"₂",3:"₃",5:"₅"}[prime]
                assert f"r{subscript}(U) = {n}/8" in page.locator("#rank-plot").text_content()
                assert f"Local rank at {prime} is {n}/8." in page.locator("#rank-plot").get_attribute("aria-label")
                assert page.locator("#rank-status.bad").count()==int(guess!=n)
                if guess==2:
                    assert "independence" in text(page,"#rank-status")
        step.click()


def test_rank_history_and_touch(browser):
    with reading(browser,390,844,touch=True,anchor="shtuka") as tab:
        tab.locator("#level").press("ArrowLeft")
        assert text(tab,"#level-out")=="0.75"
        tab.locator("[data-preset='rankLeft']").tap()
        tab.locator("[data-set=prime][data-v='5']").tap()
        step=tab.locator("#rank-next")
        step.tap()
        tab.locator("button[data-set=forecast][data-v='1']").focus()
        tab.keyboard.press("Enter")
        step.tap()
        step.tap()
        assert text(tab,"#rank-b")=="1/8"
        tab.go_back()
        assert tab.locator("#rank-phase").text_content()=="Step 3 of 4"
        tab.go_forward()
        tab.reload()
        assert text(tab,"#rank-b")=="1/8" and "5" in tab.locator("#rank-case").text_content()
        for _ in range(3):
            tab.locator("#rank-back").tap()
        assert text(tab,"#level-out")=="0.75"
        tab.locator("nav.rail a[href='#plane']").tap()
        tab.locator("button[data-set=guess][data-v='1']").tap()
        tab.locator("nav.rail a[href='#shtuka']").tap()
        assert tab.locator("#rank-tip").text_content() == "b = 1"
        assert tab.locator("[data-preset=rankRight]").get_attribute("aria-pressed")=="true"
        tab.locator(".rail .reset").tap()
        assert text(tab,"#level-out")=="1" and tab.locator("#rank-case").text_content()=="Right lean · p = 2"
def displayed_matrix(page, selector):
    rows = page.locator(selector+" tbody tr").evaluate_all(
        """rows=>rows.map(r=>[...r.cells].slice(1).map(td=>td.textContent))""")
    return [[int(entry.replace("−","-")) for entry in row] for row in rows]


def test_same_two_tips_for_each_third_walk(page):
    for p in range(-2,3):
        set_value(page,"p",p)
        for t in range(-2,3):
            set_value(page,"t",t)
            c = -p/t if t else 0
            pair = (c-1,c+1)
            before=text(page,"#tie-result")
            for third, shift in ((1,0),(2,1),(3,-1)):
                click(page,"third",third)
                assert text(page,"#tie-result") == before
                ledger = page.locator("#pair-ledger tr")
                assert ledger.first.locator("th").all_text_contents()[1:] == ["b = "+number(v) for v in pair]
                expected = [(z+shift)**2+1 for z in pair]
                assert list(map(float,ledger.last.locator("td").all_text_contents())) == expected
                assert page.locator("#third-result.bad").count()==int(expected[0]==expected[1])
                explanation=text(page,"#third-result")
                assert ("infinitely many tips" in explanation)==(t==0)
                if t==0:
                    assert "centre stayed" not in explanation
    page.locator('[data-preset="sum"]').click()
    click(page,"third",1)
    assert text(page,"#pair-ledger tbody tr:last-child").endswith("5 1")
    page.locator('[data-preset="plum"]').click()
    assert text(page,"#pair-ledger tbody tr:last-child").endswith("? ?")


def test_reconstructed_table_and_fresh_rank_cards(page):
    for case, lean in enumerate((1,-1,0)):
        click(page,"seal",case)
        assert ["3/8","1/8","1/4"][case] in text(page,"#sealed-rank")
        total=(1+lean)**2+1
        click(page,"sumGuess",2 if total!=2 else 5)
        assert page.locator("#seal-table").is_hidden()
        assert page.locator("#seal-reply.bad").count()==1
        click(page,"sumGuess",total)
        assert displayed_matrix(page,"#seal-table")==[[1,lean],[lean,lean*lean+1]]
        assert f"get {total}." in text(page,"#seal-reply")
    for m in (1,2):
        click(page,"mag",m)
        for pair, (a,b) in enumerate(((1,m),(1,-m),(-1,m),(-1,-m))):
            click(page,"pair",pair)
            click(page,"step",0)
            assert page.locator("#decoded-full").is_hidden()
            x = [[1,0,0,0],[0,1,0,0],[a,1,1,0],[1,b,0,1]]
            gram=[[sum(u*v for u,v in zip(i,j)) for j in x] for i in x]
            for i,j in [(0,2),(0,3),(1,3)]:
                cosine=gram[i][j]/sqrt(gram[i][i]*gram[j][j])
                assert f"{(pi-acos(cosine))/(2*pi):.6f}" in text(page,"#decoded-bill")
            click(page,"step",3)
            assert displayed_matrix(page,"#decode-table")==gram
            assert f"= {sum(map(sum,gram))}." in text(page,"#decode-test")
    page.locator(".reset").click()
    assert page.locator("#seal-table").is_hidden() and page.locator("#decoded-full").is_hidden()


@pytest.mark.parametrize("width", [1360,390])
def test_observer_gets_only_current_receipt(browser,width):
    with reading(browser,width,846,touch=width<550,anchor="workbench") as tab:
        transcripts = {}
        for case in (0,1):
            click(tab,"desk",case)
            results=[]
            for mixed in (0,1):
                if not mixed:
                    click(tab,"route",0)
                assert tab.locator("#bench-receipt dd").count()==6
                assert "Step 1 of 5" in tab.locator("#bench-phase").text_content()
                visible=[]
                for i,answer in enumerate([1,2,0,1,2-2*case] if mixed else [0,2,1,2,0]):
                    assert "6 " in tab.locator("#bench-bill").text_content()
                    panel=tab.locator("#bench-choices button")
                    panel.nth((answer+1)%3).click()
                    assert tab.locator("#bench-on").is_disabled()
                    assert tab.locator("#bench-feedback.bad").count()==1
                    panel.nth(answer).click()
                    assert tab.locator("#bench-on").is_enabled()
                    assert tab.locator("#bench-feedback.bad").count()==0
                    visible.append(text(tab,".bench-columns"))
                    tab.locator("#bench-on").click()
                transcripts[case,mixed]=visible
                assert tab.locator("#bench-receipt dd").count()==7-mixed
                assert tab.locator("#bench-phase").text_content()=="Table complete"
                assert tab.locator(".bench-head").evaluate("e=>e.getBoundingClientRect().top>=-1")
                result=displayed_matrix(tab,"#bench-table")
                results.append(result)
                k = 2*(1-case)
                assert result==[[1,1,k-1,1],[1,2,k-2,3],[k-1,k-2,4,k-4],[1,3,k-4,6]]
                assert f"square is {7-4*case}" in text(tab,"#bench-feedback")
                tab.locator("#bench-on").click()
                assert tab.locator(".bench-head").evaluate("e=>e.getBoundingClientRect().top>=-1")
            assert results[0]==results[1]
        assert transcripts[0,0]==transcripts[1,0]
        assert transcripts[0,1]!=transcripts[1,1]
        tab.go_back()
        assert tab.locator("#bench-phase").text_content()=="Table complete"
        assert tab.locator("#bench-bill").text_content()=="6 local ranks"
        tab.locator("#bench-back").click()
        assert tab.locator("#bench-phase").text_content()=="Step 5 of 5"
        tab.locator("#bench-retry").click()
        assert tab.locator("#bench-phase").text_content()=="Step 1 of 5"
        tab.locator(".reset").click()
        assert tab.locator("#bench-bill").text_content()=="6 squared lengths"
        assert tab.locator('[data-set="desk"][aria-pressed=true]').get_attribute("data-v")=="0"


def test_tilted_length_grid_and_all_seeds(page):
    from fractions import Fraction
    import json
    for angle in (0,1):
        click(page,"tilt",angle)
        # Resolve the two unit shadows into perpendicular components directly.
        for m in range(-4,5):
            set_value(page,"m",m)
            for n in range(-4,5):
                set_value(page,"n",n)
                val = Fraction(m*m,25) + (Fraction((2*n-m)**2,75) if angle else Fraction(n*n,25))
                msg=text(page,"#tilt-square")
                if val<1:
                    square=(Fraction(4,3) if angle else 1)/(1-val)
                    assert msg.endswith("= "+str(square)+".")
                else:
                    assert ("no room" if val==1 else "more than") in msg
    vectors=json.loads((ROOT/"tests/data/designs.json").read_text())["4"]
    for seed in range(1,8):
        click(page,"seed",seed)
        for spin in range(3):
            click(page,"spin",spin)
            number_in_list=seed+7*spin
            assert text(page,"#seed-values caption").endswith(f"walk {number_in_list}")
            current=[int(s.replace("−","-")) for s in page.locator("#seed-values tbody td:last-child").all_text_contents()]
            assert current==vectors[number_in_list-1]
            assert str(sum(x*x for x in current)) in text(page,"#seed-norm")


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
