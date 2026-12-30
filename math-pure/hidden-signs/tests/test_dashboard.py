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
        def el(k): return page.locator("#"+k)
        def has(k,msg): return msg in el(k).inner_text()
        assert (ROOT/"visualizations/drawing.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
        assert has("miss","1 failed · DA") and has("cost","1/128")
        el("flipD").click()
        assert has("miss","CD")
        el("flipD").click()
        el("oddOff").click()
        assert has("cost","zero") and has("miss","All links") and has("mask","even")
        page.go_back()
        assert has("mask","odd")
        page.go_forward()
        page.reload()
        assert has("cost","zero")
        el("oddOn").click()
        assert has("mask","001") and has("freq","111 × 12")
        el("endDraw").click()
        el("reverseRows").click()
        assert has("ticketN","47 of 48")
        el("link").focus()
        page.keyboard.press("ArrowRight")
        assert has("mask","AB") and has("mask","even")
        el("startDraw").click()
        assert has("mask","101")
        assert has("bias","24/36")
        el("vertical").click()
        assert has("bias","−24/36") or has("bias","-24/36")
        el("clearMarks").click()
        assert has("energy","0 of 72")
        el("cell0").click()
        assert has("energy","16 of 72")
        el("easy").click()
        assert has("result","Excluded")
        el("tight").click()
        assert has("result","Open") and has("answer","13 or 14")
        el("more").click()
        assert has("answer","45 or 46") and has("result","Sufficient")
        page.locator(".rail .reset").click()
        assert has("answer","8 rows") and has("mask","001") and has("energy","72 of 72")
        assert not errors


def test_grid(browser):
    import runpy
    ref=runpy.run_path(str(ROOT/"src/python/reference.py"))
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        for i,u in enumerate(page.evaluate("()=>Array.from({length:512},(_,j)=>Network.board(j))")):
            assert (u["energy"],u["reply"],u["same"])==ref["trial"](i)
        for odd in [0,1]:
            d=page.evaluate("(k)=>Network.draws(k)",odd)
            assert len(d)==48
            for i,u in enumerate(d):
                q=tuple(int(x,2) for x in u["q"])
                for j,v in enumerate(q):
                    assert v.bit_count()%2==(odd and j==0)
                if odd:assert q==list(ref["square"]())[i]
            for j in range(4):
                assert sorted([sum(u["q"][j]==format(i,"03b") for u in d) for i in range(8)])==[0]*4+[12]*4
        for m,out in enumerate(page.evaluate("()=>Array.from({length:45},(_,j)=>Network.bounds(j+2))"),2):
            assert max(abs(out[k]-float(v)) for k,v in zip(["lower","all","upper"],ref["bounds"](m)))<1e-13


def test_static(browser):
    for enabled in (False,True):
        with browser.new_context(offline=True,java_script_enabled=enabled) as ctx:
            page=ctx.new_page()
            page.goto((ROOT/"dashboard.html").as_uri())
            if enabled:page.emulate_media(media="print")
            assert page.locator("#picture-name").count()==1
            assert page.locator("table").is_visible()
            assert not page.locator("#ticket").is_visible()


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
