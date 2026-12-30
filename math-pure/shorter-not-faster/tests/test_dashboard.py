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
    cache = Path(os.getenv("XDG_CACHE_HOME") or Path.home() / ".cache")
    if len(os.fsencode(cache)) > 45:
        cache = Path.home() / ".cache"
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


def test_shorter_not_faster_lab(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        errors = []
        page.on("pageerror", lambda e: errors.append(str(e)))
        page.goto((ROOT / "dashboard.html").as_uri())
        page.set_default_timeout(4000)
        read = lambda sel: page.locator("#" + sel).text_content()

        # 1. Opening prediction hides reveal until clicked
        assert "1,040" not in read("answer")
        assert page.locator("#betReveal").get_attribute("visibility") == "hidden"
        page.locator("#betShorter").click()
        assert "1,040" in read("answer")
        assert page.locator("#betReveal").get_attribute("visibility") == "visible"
        page.locator("#betBothFail").click()
        assert read("answer").startswith("Spot on!")
        page.locator("#betReset").click()
        assert page.locator("#betReveal").get_attribute("visibility") == "hidden"

        # 2. Cost inversion, depth peak, and paired churn
        assert "1,040" in read("costReadout") and "SLOWER" in read("costReadout")
        assert "EXACT UNIQUE PEAK" in read("depthReadout")
        assert "236 / 512 (46.09%)" in read("pairedReadout")
        page.locator("#pairedSelect").select_option("q_p_20k_84")
        assert "72 / 1,024" in read("pairedReadout") and "union = 605" in read("pairedReadout")

        # 3. Width-3 root bracket
        assert "w ∈ [14, 17)" in read("bracketReadout") and "{2, 3}" in read("bracketReadout")
        page.locator("#bracketPresets button[data-d='7']").click()
        assert "unique bucket {2}" in read("bracketReadout")

        # 4. Clock support & directed monotone window
        assert "NEVER returns" in read("clockReadout") and "12 / 60" in read("clockReadout")
        page.locator("#clockX").fill("15")
        page.locator("#clockX").dispatch_event("input")
        assert "RETURNS at tick t = 12" in read("clockReadout")
        assert "first hit at j = 2" in read("winReadout")
        page.locator("#winK").fill("7")
        page.locator("#winK").dispatch_event("input")
        assert "first hit at j = 4" in read("winReadout")

        # 5. ECM replay, 4-valued DFT, and 3D Walsh Parseval
        assert "k = 797" in read("ecmReadout") and "3,497,844,512,629" in read("ecmReadout")
        assert "DC f̂(0) = 10" in read("dftReadout")
        page.locator("#dftSelect").select_option("77")
        assert "DC f̂(0) = 16" in read("dftReadout")
        assert "8 × 173 = 31² + 423 = 1384" in read("walshReadout")
        page.locator("#walshConst").click()
        assert "8 × 32 = 16² + 0 = 256" in read("walshReadout")

        assert not errors
        page.emulate_media(media="print")
        assert not page.locator("#betShorter").is_visible()
        assert page.locator("#costReadout").is_visible()


@pytest.mark.parametrize("active", [True, False])
def test_static_lesson(browser, active):
    with browser.new_context(offline=True, java_script_enabled=active) as ctx:
        view = ctx.new_page()
        if active:
            view.add_init_script("History.prototype.replaceState=()=>{throw Error('forced initialization failure')}")
        view.goto((ROOT / "dashboard.html").as_uri())
        assert not view.locator("#betShorter").is_visible()
        assert view.locator("#question .fallback").is_visible()
        assert "1,040" in view.locator("#question .fallback").inner_text()
        assert view.locator("#signal .fallback").is_visible()
        assert view.locator(".mast nav a").count() == 3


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
