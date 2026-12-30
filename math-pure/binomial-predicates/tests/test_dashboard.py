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


def test_binomial_predicates_lab(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        errors = []
        page.on("pageerror", lambda e: errors.append(str(e)))
        page.goto((ROOT / "dashboard.html").as_uri())
        page.set_default_timeout(4000)
        read = lambda sel: page.locator("#" + sel).text_content()

        # 1. Opening bet hides answer until user chooses
        assert "only 85 collapses" not in read("answer").lower()
        assert page.locator("#betReveal").get_attribute("visibility") == "hidden"
        page.locator("#bet35").click()
        assert "only 85 collapses" in read("answer").lower()
        assert page.locator("#betReveal").get_attribute("visibility") == "visible"
        page.locator("#bet85").click()
        assert read("answer").startswith("Yes")
        page.locator("#betReset").click()
        assert page.locator("#betReveal").get_attribute("visibility") == "hidden"

        # 2. Safe staircase & unsafe boundary skip on N = 85 and free input N = 91
        page.locator("#presets button[data-n='85']").click()
        assert "N = 85" in read("stairSummary")
        assert "C(85, 5) ≡ 18" in read("stairSummary")
        page.locator("#tryUnsafe").click()
        assert "SILENT COLLAPSE" in read("stairStatus")
        assert page.locator("#unsafeMsg").is_visible()
        assert "Rejected unsafe skip to k = 10" in read("unsafeMsg")
        assert page.locator("#stairRows tr").count() == 11

        # Fresh user input N = 91 = 7 * 13 (p = 7, q = 13 in (7, 14) -> survives at 2p = 14)
        page.locator("#inputN").fill("91")
        page.locator("#inputN").dispatch_event("change")
        assert "N = 91" in read("stairSummary") and "p* = 7" in read("stairSummary")
        page.locator("#tryUnsafe").click()
        assert "survives" in read("stairStatus")

        # 3. Sharp factoring vs baseline & step traversal
        assert "35 = 5 × 7 · 8 sharp queries (cap 10) · direct tariff 40" == read("factorHeadline")
        assert page.locator("#factorRows tr").count() == 8
        page.locator("#stepNext").click()
        assert read("stepDetail").startswith("Step 2 on J = 35: query k = 7")
        page.locator("#stepPrev").click()
        assert read("stepDetail").startswith("Step 1 on J = 35: query k = 3")
        page.locator("#fac243").click()
        assert "243 = 3 × 3 × 3 × 3 × 3 · 10 sharp queries" in read("factorHeadline")
        assert "saves 5 queries" in read("factorCompare")

        # 4. Receiver packing gap (M = 3, d = 2 -> 1/2 < 2/3)
        assert "2/3" in read("packFormula") and "1/2" in read("packFormula")
        assert "Strict packing gap" in read("packExplain")
        page.locator("#branchesM").fill("4")
        page.locator("#branchesM").dispatch_event("input")
        assert "Exact match" in read("packExplain")
        page.locator("#packReset").click()
        assert "Strict packing gap" in read("packExplain")

        # 5. Walsh-Hadamard 9-bit recovery (default 20/7 and changed vector (-4, 3, 0))
        assert "20/7" in read("walshTarget") and "(2, 1, -1)" in read("walshTarget")
        assert "100 · 010 · 101" in read("walshCode")
        assert page.locator("#walshRows tr").count() == 3
        page.locator("#selE2").select_option("-4")
        page.locator("#selE5").select_option("3")
        page.locator("#selE7").select_option("0")
        assert "recovered (-4, 3, 0)" in read("walshTarget")
        page.locator("#walsh20_7").click()
        assert "20/7" in read("walshTarget")

        assert not errors
        page.emulate_media(media="print")
        assert not page.locator("#bet35").is_visible()
        assert page.locator("#stairSummary").is_visible()


@pytest.mark.parametrize("active", [True, False])
def test_static_lesson(browser, active):
    with browser.new_context(offline=True, java_script_enabled=active) as ctx:
        view = ctx.new_page()
        if active:
            view.add_init_script("History.prototype.replaceState=()=>{throw Error('forced initialization failure')}")
        view.goto((ROOT / "dashboard.html").as_uri())
        assert not view.locator("#bet35").is_visible()
        assert view.locator("#question .fallback").is_visible()
        assert "Only 85 collapses" in view.locator("#question .fallback").inner_text()
        assert view.locator("#packing .fallback").is_visible()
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
