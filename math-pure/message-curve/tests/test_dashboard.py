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


def test_experiments(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        errors=[]
        page.on("pageerror",lambda exc:errors.append(str(exc)))
        page.goto((ROOT/"dashboard.html").as_uri())
        assert (ROOT/"visualizations/drawing.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
        def get(i):return page.locator("#"+i)
        assert "8 and B earns 6" in get("price").inner_text()
        assert "112" in get("old").inner_text()
        get("budget").fill("5")
        assert "14 and B earns 15" in get("price").inner_text()
        get("same").click()
        assert "3 and B earns 3" in get("price").inner_text()
        assert get("slopesA").inner_text()[1:]==get("slopesB").inner_text()[1:]
        get("last").click()
        assert "4 and B earns 4" in get("price").inner_text()
        page.go_back()
        assert get("w2").input_value()=="1"
        page.go_forward()
        page.reload()
        assert get("w2").input_value()=="0"
        get("w1").fill("3")
        assert get("w1val").inner_text()=="3"
        get("start").click()
        assert "1 above" in get("countA").inner_text()
        assert "0 above" in get("countB").inner_text()
        get("at5").click()
        assert "3 above" in get("countB").inner_text()
        get("gap").fill("12")
        assert "0 above" in get("countA").inner_text()
        get("thresholds").click()
        assert "760/3" in get("compare").inner_text()
        assert "13, 13, 13, 10, 21, 21" in get("receipts").inner_text()
        get("weights").click()
        assert "248" in get("compare").inner_text()
        assert "3 · Product prediction 8" in get("nonrate").inner_text()
        get("expensive").click()
        assert "25/2" in get("nonrate").inner_text()
        assert "first three" in get("active").inner_text()
        page.locator(".rail .reset").click()
        assert get("gap").input_value()=="7"
        assert "8 and B earns 6" in get("price").inner_text()
        assert not errors


def test_curves_and_comparisons(browser):
    from fractions import Fraction as F
    from runpy import run_path
    from itertools import product
    calc=run_path(str(ROOT/"src/python/reference.py"))
    weights=list(product(range(5),repeat=4))
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        for i in range(2):
            records=page.evaluate("""([weights,room])=>weights.map(w=>{
               const p=privateCurve(room,w);
               return [p.curve,Array.from({length:13},(_,j)=>scanProbe(p,j))];
            })""",[weights,i])
            assert len(records)==625
            for w,(curve,rows) in zip(weights,records,strict=True):
                assert calc["polygon"](i,w)==curve
                for j,v in enumerate(rows):
                    assert [64*t for t in v["es"]]+[v["n"]]==calc["scan"](curve,j)
        for x in range(1,7):
            for y,v in enumerate(page.evaluate("x=>Array.from({length:6},(_,i)=>diamondRate(x,i+1))",x),1):
                k=max(F(x,3),F(y,2))
                z=max(x-k,0)
                assert 2*k*k+z*z==F(v["total"])
                assert F(v["prod"])==F(3*x*x+y*y,2)
                assert F(v["k"])==k and F(v["z"])==z


def test_static(browser):
    for enabled in (False,True):
        with browser.new_context(offline=True,java_script_enabled=enabled) as ctx:
            page=ctx.new_page()
            page.goto((ROOT/"dashboard.html").as_uri())
            if enabled:page.emulate_media(media="print")
            assert page.locator("#picture-name").count()==1
            assert page.locator("table").is_visible()
            assert not page.locator("#w1").is_visible()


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
