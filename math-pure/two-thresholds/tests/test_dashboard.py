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


def test_lamps(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        errors=[]
        page.on("pageerror",lambda e:errors.append(str(e)))
        page.goto((ROOT/"dashboard.html").as_uri())
        assert (ROOT/"visualizations/drawing.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
        def el(key):return page.locator("#"+key)
        def has(key,s):return s in el(key).inner_text()
        assert has("counts","2 lit") and has("score","28 of 36") and has("answer","Exact realization fails")
        el("board").locator("button").first.click()
        assert has("counts","fails")
        el("next").click()
        assert has("counts","legal")
        el("bad").click()
        assert has("rule","exactly two")
        el("off").click()
        assert has("rule","four cards")
        el("short").click()
        assert has("used","Only four")
        el("trade").click()
        assert has("score","24 of 36")
        el("six").fill("3")
        assert has("used","more than eight")
        el("best").click()
        el("enter").click()
        assert has("answer","Both") and has("sv","1/8")
        page.go_back()
        assert has("answer","fails")
        page.go_forward()
        page.reload()
        assert has("answer","Both")
        el("mirror").click()
        assert has("rv","1/8")
        el("r").fill("2520")
        assert has("sv","0") and has("charges","0.064546")
        el("corner").click()
        assert has("answer","Both") and has("charges","Street 0.000000")
        el("scalar").click()
        assert has("answer","No extra")
        el("linear").click()
        assert has("answer","Both")
        el("loss").click()
        assert has("charges","0.024198") and has("picked","above minimum")
        el("quarter").click()
        assert has("picked","Within")
        el("full").click()
        assert has("answer","Extra")
        el("switch").click()
        el("middle").click()
        assert has("picked","above minimum")
        page.locator(".rail .reset").click()
        assert has("counts","2 lit") and has("rv","3/4") and has("sv","0")
        assert not errors


def test_model(browser):
    from runpy import run_path
    from fractions import Fraction as F
    ref=run_path(str(ROOT/"src/python/reference.py"))
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        assert page.evaluate("()=>Streets.deck()")==[w for w in range(512) if ref["card"](w)]
        grid=[(u,v) for u in range(253) for v in range(253-u)]
        res=page.evaluate("g=>g.map(([r,s])=>Streets.area(r,s,252))",grid)
        assert res==[ref["zone"](x,y) for x,y in grid]
        prices=page.evaluate("()=>Array.from({length:2521},(_,r)=>Streets.price(r,0))")
        for k,pr in enumerate(prices):
            j,d=ref["prices"](k/2520,0)
            assert abs(pr["J"]-j)<1e-12 and abs(pr["D"]-d)<1e-12
        profiles=page.evaluate("()=>Array.from({length:57},(_,w)=>Array.from({length:253},(_,t)=>Streets.profile(w+196,0,t/252,252).value))")
        for w,line in enumerate(profiles,196):
            for t,value in enumerate(line):
                assert abs(float(ref["common"](F(w,252),F(t,252)))-value)<1e-12
        vals=page.evaluate("()=>[...Array(4).keys()].flatMap(i=>[...Array(9).keys()].map(j=>Streets.choose(i,j)))")
        assert max(v["total"] for v in vals if v["ok"])==28


def test_static(browser):
    for enabled in (False,True):
        with browser.new_context(offline=True,java_script_enabled=enabled) as ctx:
            page=ctx.new_page()
            page.goto((ROOT/"dashboard.html").as_uri())
            if enabled:page.emulate_media(media="print")
            assert page.locator("#picture-name").count()==1
            assert page.locator("table").is_visible()
            assert not page.locator("#six").is_visible()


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
