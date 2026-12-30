import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from unittest.mock import patch

from playwright.sync_api import sync_playwright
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


def test_live_actions(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        errors = []
        page.on("pageerror", lambda e: errors.append(str(e)))
        page.goto((ROOT/"dashboard.html").as_uri())

        def el(key):
            return page.locator("#" + key)

        def has(key, phrase):
            return phrase in el(key).inner_text()

        def click(key):
            el(key).click()

        assert (ROOT/"visualizations/drawing.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
        assert has("selection", "2 + 2 + 1 + 1 = 6")
        click("cycle")
        assert has("selection", "2 + 2 + 2 + 2 = 8") and has("selection", "Over budget by 1")
        click("e12")
        assert has("selection", "1 + 1 + 2 + 2 = 6")
        assert el("e12").get_attribute("aria-pressed") == "false"
        click("clearSlips")
        assert has("selection", "0 + 0 + 0 + 0")
        click("given")
        assert has("cutStatus", "All 16 inequalities hold")
        assert has("cost", "Expected cost 3 of 3")
        assert has("delivered", "7/18") and has("delivered", "5/9")
        assert has("position", "answers of {1}")
        el("dial").press("End")
        assert has("position", "answers of {1, 2}")
        click("changeTicket")
        assert has("cost", "Expected cost 4 of 4")
        assert el("steps").locator("tr").first.inner_text().split() == ["2", "0", "3", "0"]
        click("tooCheap")
        assert has("cutStatus", "Group {1, 2} needs 5 − 1 = 4")
        assert not el("schedule").is_visible()
        assert el("choices").locator("tr").count() == 0 and el("noPlan").is_visible()
        click("repair")
        assert has("cost", "Expected cost 4 of 4")
        click("impossible")
        assert has("cutStatus", "Group {1, 2} needs 5 − 0 = 5")
        assert has("cutHint", "largest requirement is 6")
        click("repair")
        assert has("cost", "Expected cost 6 of 6")
        assert el("choices").locator("tr").count() == 1
        click("early")
        assert has("delivered", "1/3") and el("choices").locator("tr").count() == 1
        click("noRequest")
        assert el("steps").locator("tr").count() == 1
        assert el("steps").locator("tr").first.inner_text().split() == ["1", "3", "3", "1"]
        assert has("cost", "Expected cost 0 of 0") and has("choices", "None")
        click("noMore")
        assert has("stop", "Next entry 2 is after 1")
        assert has("joint", "Together A = 36, B = 36")
        assert has("bill", "Cost 25 of 56") and has("values", "1.29947")
        click("denser")
        assert has("bill", "Cost 32.50000 of 70")
        assert has("finalRoom", "one more with probability 1/6")
        assert has("values", "1.19429")
        click("firstRoom")
        assert has("values", "0.555556") and has("sizes", "Word 6 symbols")
        assert has("joint", "A = 5, B = 5. Common to all A = 1, B = 1")
        click("beyond")
        assert has("sizes", "Word 10626 symbols")
        el("k").press("End")
        assert has("newGain", "No pupil remains")
        el("n").press("Home")
        assert el("h").input_value() == "2" and el("k").input_value() == "4"
        el("share").press("Home")
        assert has("bill", "Cost 0 of 6") and has("finalRoom", "Send nothing")
        el("share").press("End")
        assert has("bill", "Cost 6 of 6")
        page.locator(".rail .reset").click()
        assert has("bill", "Cost 25 of 56") and has("selection", "2 + 2 + 1 + 1")
        el("budget").press("ArrowLeft")
        assert has("cutStatus", "Reject.")
        page.go_back()
        assert el("budget").input_value() == "6" and has("cost", "3 of 3")
        page.go_forward()
        assert has("cutStatus", "Reject.")
        page.reload()
        assert el("budget").input_value() == "5" and el("noPlan").is_visible()
        page.locator(".rail .reset").click()
        click("cycle")
        page.evaluate("window.dispatchEvent(new Event('beforeprint'))")
        assert "6 gains" in el("hits").text_content()
        page.evaluate("window.dispatchEvent(new Event('afterprint'))")
        assert "8 gains" in el("hits").text_content()
        assert not errors


def test_print_and_script_free(browser):
    for enabled in (False, True):
        with browser.new_context(offline=True, java_script_enabled=enabled) as ctx:
            page = ctx.new_page()
            page.goto((ROOT/"dashboard.html").as_uri())
            if enabled:
                page.emulate_media(media="print")
            assert page.locator("#picture-name").count() == 1
            assert page.locator("table").first.is_visible()
            assert not page.locator("#budget").is_visible()
            assert "7/18" in page.locator("main").inner_text()
            assert page.locator("#budget").input_value() == "6"


def test_every_lab_ticket_and_profile(browser):
    from fractions import Fraction as F
    import runpy
    reference = runpy.run_path(str(ROOT / "src/python/reference.py"))
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        page.goto((ROOT / "dashboard.html").as_uri())
        rows = page.evaluate("""() => {
          const rows=[];
          for(let i=0;i<2401;i++){
            const p=[343,49,7,1].map(d=>Math.floor(i/d)%7);
            const r=Schedules.plan(p,12);
            rows.push([r.worst.need,r.cost,...r.gain]);
          }
          for(let n=4;n<=12;n++)for(let h=2;h<=n-2;h++)for(let k=1;k<=n;k++){
            const r=Schedules.profile(n,h,k,8);
            rows.push([n,h,k,r.D,r.d,r.join,r.meet,r.B,r.price]);
          }
          return rows;
        }""")
        assert len(rows) == 2821
        for row in reference["cross_rows"]():
            if row[0] == "P":
                assert rows[row[1]] == list(row[2:])
            elif row[0] == "B":
                _, n, h, k, _, D, d, J, G, energy = row
                actual = rows[2401]
                del rows[2401]
                assert actual[:7] == [n, h, k, D, d, J, G]
                assert abs(actual[7] - energy/(27720*d)) < 1e-12
                price = reference["best_common"](n, h, F(2, 3))[1]
                assert abs(actual[8] - float(price)) < 1e-10
        assert len(rows) == 2401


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
