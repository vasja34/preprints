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
        def el(key):return page.locator("#"+key)
        def has(key,v):return v in el(key).inner_text()
        assert has("qall","1/42") and has("span","167/168") and has("pred","3/56")
        el("third").click()
        assert has("qall","1/1764") and has("kall","1/36")
        el("degree2").click()
        assert has("qall","1/4") and has("comparison","Excess 0.")
        page.go_back()
        assert has("qall","1/1764")
        page.go_forward()
        page.reload()
        assert has("qall","1/4") and el("degree2").get_attribute("aria-pressed")=="true"
        el("hundred").click()
        assert has("qall",str(2**99))
        el("degree7").click()
        assert has("qall",str(42**99))
        el("flat").click()
        assert has("pred","1/7")
        el("long").click()
        assert has("pred","1/28")
        el("none").click()
        assert has("pred","empty")
        el("l4").fill("3")
        assert has("pred","1/35")
        el("apart").click()
        assert has("first","1/4") and has("other","11/36")
        el("equal").click()
        assert has("verdict","Equal")
        assert has("gain","adds no precision")
        el("small").click()
        assert has("amount","0.01714") and has("gain","percentage")
        el("many").fill("2")
        assert has("mval","2")
        page.locator(".rail .reset").click()
        assert has("pred","3/56") and has("qall","1/42") and has("gain","adds no precision")
        assert not errors


def test_heights_and_coincidences(browser):
    from itertools import product
    from runpy import run_path
    from fractions import Fraction as F
    r=run_path(str(ROOT/"src/python/reference.py"))
    a=list(product(range(5),repeat=5))
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        for d in [2,7]:
            z=page.evaluate("([a,d])=>a.map(v=>Copies.weights(d,v))",[a,d])
            for p,t in zip(a,z,strict=True):
                n,u=r["distribution"](p)
                assert n==t["n"] and u==t["loss"]
                if n:assert F(t["rate"])==F(u,d*n*n)
                else:assert t["rate"] is None
            vals=page.evaluate("d=>Array.from({length:100},(_,i)=>Copies.view(d,i+1))",d)
            for n,m in enumerate(vals):
                assert F(m["r"])==F(1,42 if d==7 else 2)**n
                assert F(m["s"])==F(1,6 if d==7 else 2)**n
        v=page.evaluate("()=>Array.from({length:100},(_,i)=>Copies.toy(i+1))")
        for n,(x,y) in enumerate(v,1):
            assert F(x)==2*F(1,2)**n and F(y)==F(2,3)**n+2*F(1,6)**n


def test_static(browser):
    for enabled in (False,True):
        with browser.new_context(offline=True,java_script_enabled=enabled) as ctx:
            page=ctx.new_page()
            page.goto((ROOT/"dashboard.html").as_uri())
            if enabled:page.emulate_media(media="print")
            assert page.locator("#picture-name").count()==1
            assert page.locator("table").is_visible()
            assert not page.locator("#sites").is_visible()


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
