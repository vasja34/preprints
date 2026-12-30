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
        page=ctx.new_page()
        errors=[]
        page.on("pageerror",lambda e:errors.append(str(e)))
        page.goto((ROOT/"dashboard.html").as_uri())
        def el(k): return page.locator("#"+k)
        def has(k,msg): return msg in el(k).inner_text()
        assert (ROOT/"visualizations/drawing.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
        assert has("arrayA","Total 1/2") and has("arrayB","Total 1/2")
        el("shift").click()
        assert has("atfirst","1, 0, 1/2") and has("arrayA","Total 5/8") and has("sameI","Same")
        el("three").press("End")
        assert has("arrayB","Total 11/16")
        el("tern").click()
        assert has("arrayA","Total 2/3") and has("sameI","Different")
        el("match").click()
        assert has("arrayA","Total 1/3") and has("sameI","Same")
        page.go_back()
        assert has("sameI","Different")
        page.go_forward()
        page.reload()
        assert has("sameI","Same")
        assert has("coverAt","0, 1")
        el("slant").click()
        assert has("bandAt","Even weight 1/2, odd weight 1.")
        el("negative").click()
        assert has("coverAt","−1") or has("coverAt","-1")
        assert has("scaleAt","Mass 1/64, depth 4096") and has("guarantee","24")
        el("less").click()
        assert has("guarantee","12")
        el("backUp").click()
        assert has("guarantee","24") and has("scaleAt","8192")
        el("absence").click()
        assert has("guarantee","No positive")
        el("log").press("End")
        assert has("hatAt","Chosen j = 5")
        assert has("stages","0, 1, 1, 1, 1, 1, 1")
        el("persistent").click()
        assert has("stages","6, 1, 1, 1, 1, 1, 1")
        el("halt").click()
        assert has("stages","2, 1, 1, 0, 0, 0, 0")
        el("thirds").click()
        assert has("optimum","2/3")
        el("massD").press("End")
        assert has("optimum","No probability")
        el("hybrid").click()
        assert has("optimum","1/4")
        el("full").click()
        assert has("optimum","error 0.")
        assert has("chanceNow","1/64") and has("costNow","4/3")
        el("near").click()
        assert has("chanceNow","1/512")
        el("trials").press("Home")
        assert has("chanceNow","trials · 1.")
        assert has("testHere","gives 1/16") and has("sameGain","1/32")
        el("moreGain").click()
        assert has("testHere","gives 1.")
        el("later").click()
        assert has("testHere","gives 1/4096")
        page.locator(".rail .reset").click()
        assert has("arrayA","Total 1/2") and has("optimum","1/2") and has("guarantee","24")
        assert not errors



def test_print_and_script_free(browser):
    for enabled in (False,True):
        with browser.new_context(offline=True,java_script_enabled=enabled) as ctx:
            page=ctx.new_page()
            page.goto((ROOT/"dashboard.html").as_uri())
            if enabled:page.emulate_media(media="print")
            assert page.locator("#picture-name").count()==1
            assert page.locator("table").first.is_visible()
            assert not page.locator("#prefix").is_visible()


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
