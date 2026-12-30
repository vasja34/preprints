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


def open_lab(ctx):
    page=ctx.new_page()
    page.set_default_timeout(3400)
    page.goto((ROOT / "dashboard.html").as_uri())
    return page


def test_swap_and_tag(browser):
    with browser.new_context(offline=True) as ctx:
        page=open_lab(ctx)
        assert "1 of 3" in page.inner_text("#answer")
        assert page.locator("#trials .keep").count()==2
        page.click("#switch")
        assert "Scale 2 receives budget 2" in page.inner_text("#answer")
        assert "3 lists with 1 pick" in page.inner_text("#purchase")
        page.click("#tag")
        assert page.locator("#trials .keep").count()==1
        assert "3, 1, 2" in page.inner_text("#trials .keep")
        page.click("#bad")
        assert "No order" in page.inner_text("#outcome")
        page.go_back()
        assert "Only the current" in page.inner_text("#outcome")
        page.go_forward()
        assert "No order" in page.inner_text("#outcome")
        page.click("#reset")
        assert page.locator("#trials .keep").count()==2
        assert "Scale 1" in page.inner_text("#answer")


def test_free_input(browser):
    from math import comb
    with browser.new_context(offline=True,viewport=dict(width=360,height=780)) as ctx:
        page=open_lab(ctx)
        def choose(*v):
            for id,val in zip("abcd",v,strict=True):
                page.fill("#"+id,str(val))
            page.locator("#entry button").click()
        choose(4,4,5,2)
        assert "increasing" in page.inner_text("#error")
        choose(2,4,5,2)
        assert "4, 8, 10" in page.inner_text("#lists")
        assert "16, 20, 40" in page.inner_text("#lists")
        assert page.inner_text("#counts .keep td:last-child")==str(comb(20,4))
        page.click("#again")
        assert page.inner_text("#counts .keep td:last-child")==str(comb(18,2))
        choose(10,11,12,4)
        assert str(comb(540,12)) in page.inner_text("#counts")
        assert page.evaluate("document.documentElement.scrollWidth<=innerWidth")


def test_gap_and_limits(browser):
    with browser.new_context(offline=True) as ctx:
        page=open_lab(ctx)
        page.click("#shrink")
        assert "4.99 to 5.01" in page.inner_text("#boundText")
        assert "too high" in page.inner_text("#boundText")
        page.locator("#gap").press("End")
        assert "4.80 to 5.20" in page.inner_text("#boundText")
        assert "67/64" in page.inner_text("#mean")
        page.locator("#rows").press("End")
        assert "260/256" in page.inner_text("#mean")
        page.click("#finite")
        assert "258/256" in page.inner_text("#mean")
        assert page.locator("#dots rect").count()==2
        page.locator("#bands").press("End")
        assert page.locator("#bandsPlot circle").count()==36
        assert "1/36" in page.inner_text("#resolution")
        page.click(".rail .reset")
        assert page.locator("#bandsPlot circle").count()==8
        assert page.locator("#dots rect").count()==3
        assert "4.90 to 5.10" in page.inner_text("#boundText")
        page.emulate_media(media="print")
        assert not page.locator("#switch").is_visible()
        assert page.locator("#answer").is_visible()


@pytest.mark.parametrize("broken",[False,True])
def test_fallback(browser,tmp_path,broken):
    text=(ROOT/"dashboard.html").read_text()
    if broken:
        text=text.replace("const start = Object.freeze","const unavailable = Object.freeze")
    f=tmp_path/"reader.html"
    f.write_text(text)
    with browser.new_context(offline=True,java_script_enabled=broken) as ctx:
        page=ctx.new_page()
        page.goto(f.as_uri())
        assert not page.locator("#switch").is_visible()
        assert "1 of 3" in page.inner_text("#answer")
        assert page.locator("#trials tr").count()==6
        assert "4.99" in page.inner_text("#bracket")
        assert page.locator("#dots circle").count()==61
        assert page.locator("#dots rect").count()==3
        assert page.locator("#bandsPlot circle").count()==page.locator("#bandsPlot rect").count()==8
        assert "opposite answers" in page.inner_text("#result")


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
        assert view.locator("header .mast .brand").inner_text().split()==["Splitting","and","Observation","Reader","Lab"]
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
