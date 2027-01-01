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


def test_reader(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        errors=[]
        page.on("pageerror", lambda exc: errors.append(str(exc)))
        page.goto((ROOT/"dashboard.html").as_uri())
        answer, result = page.locator("#answer"),page.locator("#result")
        for card, label in enumerate(["None of these", "Motion 1","Motion a","Motion b","Motion c"]):
            page.locator(f"[data-card='{card}']").press("Enter")
            assert label in answer.inner_text()
            assert page.locator("td.pass").count()==(3 if card else 0)
        page.locator("[data-prime='173']").click()
        assert "Three positions" in result.inner_text()
        page.locator(".paths-in a").last.click()
        page.go_back()
        assert "Three positions" in result.inner_text()
        page.go_back()
        assert "Four positions" in result.inner_text()
        page.go_forward()
        assert "Three positions" in result.inner_text()
        for p, expected in ((11,"2² ≡ -7"),(19,"9² ≡ 5"),(43,"6² ≡ -7"),(283,"Three positions"),
                            (29,"11² ≡ 5"),(187,"11 × 17"),(17,"outside"),(7,"Enter"),(1000001,"Enter"),
                            ("3.5","Enter"),("","Enter"),("-13","Enter"),("3e2","Enter"),(999983,"outside")):
            page.fill("#value",str(p))
            assert "positions" not in result.inner_text()
            page.press("#value","Enter")
            assert expected in result.inner_text(),(p,result.inner_text())
        page.locator("#again").click()
        assert "Motion 1" in answer.inner_text() and "4² ≡ 3" in result.inner_text()
        page.emulate_media(media="print")
        assert not page.locator("#again").is_visible()
        assert all(fig.is_visible() for fig in page.locator("figure").all())
        assert not errors,errors


@pytest.mark.parametrize("enabled",[True,False])
def test_static_reader(browser,enabled):
    with browser.new_context(offline=True,java_script_enabled=enabled) as ctx:
        page=ctx.new_page()
        if enabled:
            page.add_init_script("Object.defineProperty(window, 'squareTests', {value:undefined,configurable:false})")
        page.goto((ROOT/"dashboard.html").as_uri())
        assert not page.locator("#check").is_visible()
        assert "11 × 17" in page.locator("#prime").inner_text()
        assert "identity" in page.locator("#filter").inner_text()
        assert page.locator("figure svg").count()==3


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
