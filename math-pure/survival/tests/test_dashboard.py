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
        assert has("histories","Early 0, late 0")
        assert has("joint","2 for the two dials")
        el("see").click()
        assert has("histories","Early 1, late 0")
        assert el("lampGrid").locator("span.chosen").count()==2
        assert has("directGap","Gap 1/8.") and has("separateGap","Gap 1/128.")
        assert has("pairCount","needs 23 pairs. Depth 3 needs 17")
        el("bestDepth").click()
        assert has("directGap","Gap 1/6.") and has("separateGap","Gap 1/96.")
        assert el("gapRows").locator(".topSignal.atDepth").count()==1
        el("loopFive").click()
        assert has("loopCheck","2 gives 4 − 1 = 3") and has("loopCheck","8 gives 2 − 0 = 2")
        el("loopSix").click()
        assert has("loopCheck","2 gives 5 − 2 = 3") and has("loopCheck","8 gives 3 − 0 = 3")
        el("twoWays").click()
        assert has("directGap","Gap 1/16.")
        el("waitSix").click()
        assert has("directGap","Gap 1/8.")
        el("allEqual").click()
        assert el("gapRows").locator(".topSignal").count()==3
        el("atJoint").click()
        assert has("settingsJoint","36, 37, 80") and has("whySettings","710/711")
        el("pastJoint").click()
        assert has("settingsJoint","36, 37, 72, 80") and has("whySettings","3/2")
        el("atGraph").click()
        assert has("settingsGraph","36, 37, 80")
        el("pastGraph").click()
        assert has("settingsGraph","36, 37, 72, 80")
        el("noWait").click()
        assert has("settingsJoint","36, 72, 80") and has("settingsGraph","36, 72, 80")
        el("halfway").click()
        assert has("directGap","selected share the probability is 1/12")
        assert has("splitValue","share 1/2")
        assert has("splitValue","gives 1 so far")
        el("noGap").click()
        assert has("chosen","delays are equal")
        assert has("pairCount","No finite number")
        assert has("levelChange","Total distance 0")
        el("offset").press("End")
        assert has("chosen","K exceeds h")
        el("finish").click()
        assert has("histories","Early 3, late 3")
        el("gone").click()
        assert has("disappear","All traces vanish")
        el("first").click()
        assert has("disappear","comes at 1")
        el("twice").click()
        assert has("fixedHost","4 distinct answers")
        assert has("select","clipped second")
        assert has("errorTotal","error 0.")
        el("preferHalf").click()
        assert has("select","midpoint")
        assert has("errorTotal","error 1/2.")
        el("emptyCase").click()
        assert has("selected","empty")
        assert has("twoCuts","R − z in P′") and has("twoCuts","qu − b in H′")
        assert has("coefficient","Maximum 70/24. Bound 77/24")
        el("leftmost").click()
        assert has("coefficient","Maximum 72/24. Bound 80/24")
        el("rightmost").click()
        assert has("coefficient","Maximum 68/24. Bound 74/24")
        el("dense").click()
        assert has("meanLoss","11/16")
        assert has("uniform","0.7619")
        el("blank").click()
        assert has("meanLoss","Zero rule error 0.")
        el("sparse").click()
        assert has("meanLoss","Sign rule error 5/6")
        el("further").click()
        assert has("twoProfiles","255/769")
        assert has("twoTotals","255/1024")
        page.locator(".rail .reset").click()
        assert el("far").input_value()=="3"
        el("depth").focus()
        el("depth").press("ArrowRight")
        assert el("depth").input_value()=="2"
        page.go_back()
        assert el("depth").input_value()=="1"
        assert not errors



def test_print_and_script_free(browser):
    for enabled in (False,True):
        with browser.new_context(offline=True,java_script_enabled=enabled) as ctx:
            page=ctx.new_page()
            page.goto((ROOT/"dashboard.html").as_uri())
            if enabled:page.emulate_media(media="print")
            assert page.locator("#picture-name").count()==1
            assert page.locator("table").first.is_visible()
            assert not page.locator("#height").is_visible()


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
