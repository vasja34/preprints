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


def test_dates(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        errors=[]
        page.on("pageerror",lambda e:errors.append(str(e)))
        page.goto((ROOT/"dashboard.html").as_uri())
        def el(key): return page.locator("#"+key)
        def has(key,s): return s in el(key).inner_text()
        assert (ROOT/"visualizations/drawing.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
        assert has("gap","0.0356874") and has("parity","00")
        el("two").click()
        assert has("parity","11")
        el("early").click()
        assert has("gap","0.0000000")
        el("moved").click()
        assert has("dates","0, 1, 3")
        el("day4").click()
        assert has("occurrences","words · 0")
        el("day2").click()
        assert has("occurrences","words · 0, 1")
        page.go_back()
        assert has("dates","0, 1, 3, 4")
        page.go_forward()
        page.reload()
        assert has("dates","0, 1, 2, 3, 4")
        el("all").click()
        assert has("occurrences","0, 1, 2, 3, 4")
        el("empty").click()
        assert has("dates","Empty")
        el("reversed").click()
        assert has("gap","0.0000000")
        el("heavy").click()
        assert has("delta","2.00")
        el("missing").click()
        assert has("delta","0.00")
        el("balanced").click()
        assert has("delta","1.50")
        el("low").click()
        assert has("pval","0.01")
        el("full").click()
        assert has("pval","1.00")
        el("large").click()
        assert has("rval","12")
        page.locator(".rail .reset").click()
        assert has("dates","0, 1, 3") and has("rval","3") and has("runT","0.5052632")
        assert not errors


def test_grid(browser):
    import runpy
    ref=runpy.run_path(str(ROOT/"src/python/reference.py"))
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        report=page.evaluate("()=>Array.from({length:256},(_,i)=>Dates.analyse(i))")
        for i,u in enumerate(report):
            days=[j for j in range(8) if i>>j&1]
            assert u["rows"]==days and u["heads"]==ref["origins"](days)
            for alt,k in zip([0,1],["d","t"]):
                exact=sum(ref["certificate"](days,alt)[0])
                assert abs(u[k]-float(exact))<1e-9
        x=page.evaluate("()=>Dates.thinning(1)")
        assert abs(x-report[255]["gap"]/8)<1e-11
        small=page.evaluate("()=>Dates.thinning(.00001)/1e-10")
        assert abs(small-(636/275-1200/527)*5/8)<1e-6
        for i,y in enumerate(page.evaluate("()=>Array.from({length:729},(_,i)=>Dates.water(i%9,Math.floor(i/9)%9,Math.floor(i/81)))")):
            assert y["delta"]==float(ref["correction"]([i%9,i//9%9,i//81]))


def test_static(browser):
    for enabled in (False,True):
        with browser.new_context(offline=True,java_script_enabled=enabled) as ctx:
            page=ctx.new_page()
            page.goto((ROOT/"dashboard.html").as_uri())
            if enabled:page.emulate_media(media="print")
            assert page.locator("#picture-name").count()==1
            assert page.locator("table").is_visible()
            assert not page.locator("#word").is_visible()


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
