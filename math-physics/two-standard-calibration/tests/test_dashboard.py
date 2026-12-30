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


def test_clock(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        errors=[]
        page.on("pageerror",lambda e:errors.append(str(e)))
        page.goto((ROOT/"dashboard.html").as_uri())
        page.set_default_timeout(4000)
        read=lambda sel:page.locator("#"+sel).text_content()
        assert "0.2426" not in read("answer")
        page.locator("#after").click()
        assert "before A" in read("answer")
        assert page.locator("#marker").get_attribute("visibility")=="visible"
        page.locator("#before").click()
        assert read("answer").startswith("Yes")
        page.locator("#ratio").select_option("rational")
        assert "twice and three" in read("armReply")
        page.locator(".paths-in a").first.click()
        for i in [1,0,2,3,4]:
            page.locator("#choices button").nth(i).click()
            assert read("feedback").startswith("Yes.") == (i in (0,2))
            assert "0.242641" in read("feedback")
        assert read("pair")=="(p, q) = (7, 5) · 10 queries · cap 13"
        assert "0.332641" in read("exact")
        assert "3√2 − 4" in read("exact")
        assert "0.55" in read("coarse")
        assert "beyond" in read("reading")
        assert page.locator("#rows tr").count()==10
        page.locator("#next").click()
        assert read("reading").startswith("Query 9 ")
        page.locator("#prev").click()
        assert read("reading").startswith("Query 8 ")
        page.locator("#tolerance").select_option("50")
        assert "0.70" in read("coarse")
        page.locator("#tolerance").select_option("16")
        assert "(3, 2) · 3 queries" in read("pair")
        assert "1.375" in read("coarse")
        assert "0.710786" in read("exact")
        page.go_back()
        assert "0.70" in read("coarse")
        page.go_forward()
        assert "1.375" in read("coarse")
        page.locator(".rail a").last.click()
        page.go_back()
        assert "1.375" in read("coarse")
        page.locator("#restore").click()
        page.locator("#clock").select_option("fast")
        assert read("decision").startswith("Rejected at query 1.")
        page.locator("#tolerance").select_option("50")
        assert read("decision").startswith("Rejected at query 2.")
        page.locator("#tolerance").select_option("25")
        assert "(7, 5)" in read("pair") and read("decision").startswith("Pass.")
        page.locator("#arm").select_option("2")
        assert "1.914214" in read("waveResult") and "residual 0" in read("waveResult")
        page.locator("#late").click()
        assert "-0.063452" in read("waveResult") and page.locator("#arm").is_disabled()
        page.locator("#early").click()
        assert "residual 0" in read("waveResult") and page.locator("#arm").is_enabled()
        page.locator("#reset").click()
        page.locator("#budget").press("ArrowLeft")
        assert "(3, 2)" in read("pair")
        page.locator("#budget").press("Home")
        assert "1 query" in read("pair")
        page.locator("#tolerance").select_option("0")
        page.locator("#budget").press("End")
        assert "(41, 29) · 68 queries" in read("pair")
        assert not errors
        page.emulate_media(media="print")
        assert not page.locator("#before").is_visible()
        assert page.locator("#coarse").is_visible()


@pytest.mark.parametrize("active",[True,False])
def test_static_lesson(browser, active):
    with browser.new_context(offline=True,java_script_enabled=active) as ctx:
        view=ctx.new_page()
        if active:
            view.add_init_script("History.prototype.replaceState=()=>{throw Error('forced initialization failure')}")
        view.goto((ROOT/"dashboard.html").as_uri())
        assert not view.locator("#before").is_visible()
        assert view.locator("#gap .fallback").is_visible()
        assert "0.242641" in view.locator("#gap .fallback").inner_text()
        assert "0.55" in view.locator("#coarse").inner_text()
        assert view.locator(".mast nav a").count()==3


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
