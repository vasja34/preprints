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


def test_switches(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        errors=[]
        page.on("pageerror",lambda e:errors.append(str(e)))
        page.goto((ROOT/"dashboard.html").as_uri())
        def el(key): return page.locator("#"+key)
        def has(key,s): return s in el(key).inner_text()
        assert (ROOT/"visualizations/drawing.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
        assert has("running","−15") and has("answer","Only the ordinary")
        assert el("cards").locator("span").count()==48
        el("second").click()
        assert has("running","Total 0") and has("changes","56 of 112")
        el("reverse").click()
        assert has("running","failed at card 1")
        el("all").click()
        assert has("running","Total 0") and has("running","failed")
        el("base").click()
        assert has("changes","0 of 0")
        el("pass").click()
        assert has("changes","112 of 112") and has("changes","7/9")
        el("mix").click()
        assert has("short","3/4")
        el("edge").click()
        assert has("fraction","7/9") and has("answer","Both")
        page.go_back()
        assert has("fraction","7/12")
        page.go_forward()
        page.reload()
        assert has("fraction","7/9")
        el("max").click()
        assert has("short","2/9")
        el("bad").click()
        assert has("short","1/18")
        el("tied").click()
        assert has("balance","50.000%")
        el("tail").click()
        assert has("branches","central")
        el("unequal").click()
        assert has("moment","cancel")
        el("one").click()
        assert has("price","0.0000419231")
        el("gap").click()
        assert has("gapNote","strictly higher")
        page.locator(".rail .reset").click()
        assert has("running","−15") and has("fraction","5/6")
        assert not errors


def test_experiment_values(browser):
    import runpy
    ref=runpy.run_path(str(ROOT/"src/python/reference.py"))
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        trace=page.evaluate("()=>Switches.trace(0)")
        assert trace["cost"][-1]==112 and max(trace["total"])==0
        assert trace["total"][24]==0
        tests=page.evaluate("()=>Array.from({length:145},(_,i)=>Switches.target(i))")
        assert [t["pass"] for t in tests]==[i<=112 for i in range(145)]
        values=page.evaluate("()=>[80,90,100,110,120,130,134,140,150,160,170,180,190,200].map(Switches.walk)")
        for k,answer in zip((80,90,100,110,120,130,134,140,150,160,170,180,190,200),values):
            assert abs(answer["cost"]-ref["wrapped_cost"](k/100))<1e-10
        assert abs(values[6]["median"]-ref["median_test"](1.34)[2])<1e-10
        branches=page.evaluate("()=>Array.from({length:134},(_,i)=>Switches.branches(i/100))")
        import math
        for i,b in enumerate(branches):
            x,y,p=b["u"], b["v"], b["p"]
            assert abs(y*p-x*(1-p))<1e-12
            h=lambda z:math.erf(z/math.sqrt(2))
            assert abs(h(y)-h(x)-h(i/100))<1e-10


def test_static(browser):
    for enabled in (False,True):
        with browser.new_context(offline=True,java_script_enabled=enabled) as ctx:
            page=ctx.new_page()
            page.goto((ROOT/"dashboard.html").as_uri())
            if enabled:page.emulate_media(media="print")
            assert page.locator("#picture-name").count()==1
            assert page.locator("table").is_visible()
            assert not page.locator("#position").is_visible()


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
