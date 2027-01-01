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


def test_pair_design(browser):
    with browser.new_context(offline=True) as ctx:
        p=ctx.new_page()
        errors=[]
        p.on("pageerror", lambda e: errors.append(str(e)))
        p.on("console", lambda m: errors.append(m.text) if m.type=="error" else None)
        p.goto((ROOT/"dashboard.html").as_uri())
        assert "Choose a plan" in p.inner_text("#answer")
        p.locator("#wide").press("Enter")
        assert "tie remains" in p.inner_text("#answer")
        assert "AB 4, DE 2" in p.inner_text("#witness")
        assert p.locator("#pools .fail").count()==1
        assert p.locator("#pools tbody td:nth-child(3)").all_inner_texts()==["4","2","2","0"]
        p.click("#close")
        assert "All three" in p.inner_text("#answer")
        assert "separates" in p.inner_text("#outcome")
        assert "Minimum 1 " in p.inner_text("#bill")
        p.go_back()
        assert p.input_value("#pairs")=="AB DE"
        p.go_forward()
        assert p.input_value("#pairs")=="AB AC"
        p.locator(".paths-in a").first.click()
        p.go_back()
        assert "Minimum 1 " in p.inner_text("#bill")
        p.fill("#other","1")
        p.locator("#other").press("Enter")
        assert "Minimum 6 " in p.inner_text("#bill")
        assert "path cost 12" in p.inner_text("#bill")
        p.click("#six")
        assert "AB 4, CD" in p.inner_text("#witness")
        p.locator('#choices [aria-label="AB"]').press("Space")
        assert p.evaluate("document.activeElement.textContent")=="AB"
        p.locator('#choices [aria-label="AC"]').press("Enter")
        assert "separates" in p.inner_text("#outcome")
        p.click("#unique")
        assert "+∞" in p.inner_text("#bill")
        p.click("#reset")
        assert "Minimum 0 " in p.inner_text("#bill")
        p.click("#wide")
        p.locator('#choices [aria-label="DE"]').click()
        assert "tie remains" not in p.inner_text("#answer")
        p.locator('#choices [aria-label="AC"]').click()
        assert "All three" in p.inner_text("#answer")
        assert p.get_attribute("#close","aria-pressed")=="true"
        assert p.get_attribute("#wide","aria-pressed")=="false"
        assert not errors


def test_input_and_print(browser):
    with browser.new_context(offline=True,has_touch=True,viewport={"width":360,"height":780}) as ctx:
        p=ctx.new_page()
        p.goto((ROOT/"dashboard.html").as_uri())
        for d,q,msg in [("0","","No equal-depth"), ("1 2 2","AC CA","separates"),
                        ("","", "Invalid depth"),("2 2 2","","Impossible profile"),
                        ("1 1","AA","Invalid pair"),("1 1","AC","Invalid pair"),
                        ("1 1","","separates"),("2 2 3 3 3 3","CD CE AC","separates"),
                        ("3 3 3 3 3 3 3 3","","tie is possible"),
                        ("2 "*13,"","Unsupported size")]:
            p.fill("#depths",d)
            p.fill("#pairs",q)
            p.tap("#run")
            assert msg in p.inner_text("#outcome")+p.inner_text("#pools")
        p.fill("#depths","3 "*8)
        p.tap("#empty")
        assert "28 of 28" in p.inner_text("#outcome")
        assert "Space 2 holds D" in p.inner_text("#witness")
        p.fill("#price","-1")
        p.tap("#quote")
        assert "Unsupported price" in p.inner_text("#bill")
        p.tap("#five")
        p.evaluate("document.body.style.zoom=2")
        assert p.locator("#answer").is_visible()
        p.emulate_media(media="print")
        assert p.locator("#pools").is_visible() and not p.locator("#run").is_visible()
    with browser.new_context(offline=True,java_script_enabled=False) as ctx:
        p=ctx.new_page()
        p.goto((ROOT/"dashboard.html").as_uri())
        assert not p.locator("#wide").is_visible()
        assert "four pool totals" in p.inner_text("#bench")
        assert "one space" in p.inner_text("#exchange")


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
