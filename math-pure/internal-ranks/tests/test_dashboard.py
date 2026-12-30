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


def test_play(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        errors=[]
        page.on("pageerror",lambda e:errors.append(str(e)))
        page.goto((ROOT/"dashboard.html").as_uri())
        assert (ROOT/"visualizations/drawing.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
        def el(key):return page.locator("#"+key)
        def has(key,s):return s in el(key).inner_text()
        assert has("partner","Card 5 ") and has("source","Card 28 ")
        el("again").click()
        assert has("partner","Card 28 ") and has("source","Card 5 ")
        page.go_back()
        assert has("source","Card 28 ")
        page.go_forward()
        page.reload()
        assert has("source","Card 5 ")
        el("fixed").click()
        assert has("check","stays")
        el("card").fill("63")
        assert has("source","Card 63 ")
        assert has("total","90 admissible") and has("balanced","independent")
        el("right").click()
        assert has("total","258 admissible") and has("balanced","fails")
        el("splitmask").click()
        assert has("balanced","independent")
        el("invert").click()
        assert has("balanced","independent")
        el("cells").locator("button").first.click()
        assert has("balanced","9 of 16") and has("witness","3/4")
        el("tiny").click()
        assert has("bounds","0.1212") and has("which","separate")
        el("b").fill("4")
        assert has("bounds","8.0000") and has("which","trivial")
        el("far").click()
        assert has("which","0.00100")
        assert has("interval","3.600 to 16.000")
        el("straight").click()
        assert has("interval","14.400")
        el("x0").fill("0")
        el("lambda").fill("9")
        assert has("interval","6.000 to 12.000")
        el("zero").click()
        assert has("blocks","coincide")
        page.locator(".rail .reset").click()
        assert has("source","Card 28 ") and has("balanced","independent") and has("interval","3.600")
        assert not errors


def test_exact(browser):
    from itertools import product
    from math import log2
    from runpy import run_path
    ref=run_path(str(ROOT/"src/python/reference.py"))
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        assert [ref["swap"](i,2,2) for i in range(64)]==page.evaluate("()=>Array.from({length:64},(_,i)=>Deck.exchange(i))")
        assert list(map(list,ref["masks"]()))==page.evaluate("()=>[Deck.masks(0),Deck.masks(1)]")
        vec=list(product(range(-2,3),repeat=4))
        vals=page.evaluate("a=>a.map(x=>Deck.grid(x,49))",vec)
        for x,v in zip(vec,vals,strict=True):
            t,w=ref["grid"](x)
            assert (t,w)==(v["t"],v["w"]) and v["hi"]==4*w and abs(v["lo"]-3.6*t)<1e-9
        a=list(product(range(2,33),[2,3,20,21,22,101,1001,10001]))
        vals=page.evaluate("a=>a.map(pair=>Deck.prices(...pair))",a)
        for (b,m),v in zip(a,vals,strict=True):
            lo=4/33 if (b,m)==(2,2) else 0
            if m>=21:
                e=10/(m-1)
                lo=max(0,4*(log2(b)+e*log2(e/(b-1))+(1-e)*log2(1-e)))
            assert abs(lo-v["lower"])<1e-9 and abs(4*log2(b)-v["upper"])<1e-9


def test_static(browser):
    for enabled in (False,True):
        with browser.new_context(offline=True,java_script_enabled=enabled) as ctx:
            page=ctx.new_page()
            page.goto((ROOT/"dashboard.html").as_uri())
            if enabled:page.emulate_media(media="print")
            assert page.locator("#picture-name").count()==1
            assert page.locator("table").is_visible()
            assert not page.locator("#card").is_visible()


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
