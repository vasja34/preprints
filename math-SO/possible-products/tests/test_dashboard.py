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


def opened(ctx):
    p=ctx.new_page()
    p.set_default_timeout(3500)
    p.goto((ROOT/"dashboard.html").as_uri())
    return p


def test_triangle_and_history(browser):
    with browser.new_context(offline=True) as ctx:
        p=opened(ctx)
        def check(pattern):
            bits=[int(x) for x in pattern]
            got=[int(p.locator("#card"+str(k)).text_content()[-1]) for k in range(3)]
            assert got==bits
            assert sum(bits)%2==0
            for i,b in enumerate(bits):
                assert (p.locator("#edge"+str(i)).get_attribute("stroke-dasharray")=="none")== (b==0)
        check("101")
        p.locator("#l1").press("Enter")
        check("000")
        p.locator(".paths-in a").first.click()
        p.locator("#double").click()
        assert "1, 0, 1" in p.locator("#machine").inner_text()
        p.locator("#named").click()
        assert "0, 0, 0" in p.locator("#machine").inner_text()
        p.go_back()
        assert "1, 0, 1" in p.locator("#machine").inner_text()
        p.go_forward()
        assert "0, 0, 0" in p.locator("#machine").inner_text()
        p.locator("#named").click()
        p.locator("#only").click()
        assert "1, 0, 0" in p.locator("#machine").inner_text()
        p.locator(".reset").click()
        check("101")
        assert "Single" in p.locator("#machine").inner_text()
        for n in range(8):
            bits=[(n>>i)&1 for i in range(3)]
            for i,b in enumerate(bits):
                k=p.locator("#l"+str(i))
                if (k.get_attribute("aria-pressed")=="true") != bool(b):
                    k.click()
            target="".join(str(bits[i]^bits[j]) for i,j in [(0,1),(0,2),(1,2)])
            check(target)
            p.locator("#all").click()
            check(target)


def test_new_settings(browser):
    with browser.new_context(offline=True) as ctx:
        p=opened(ctx)
        def at(k,value):
            assert value in p.locator("#"+k).inner_text()
        at("build","0, 6, 9, 1, 4, 2")
        p.locator("#short").click()
        at("build","too short")
        p.locator("#other").click()
        at("build","0, 4, -6, 1, 3")
        p.locator("#bad").click()
        at("build","Neither")
        for k,v in dict(x=7,y=5,z=2,loose=5,coeff=-4).items():
            p.locator("#"+k).select_option(str(v))
        at("build","0, -8, 20, 1, -3, 2, -2, 3")
        p.locator("#head").click()
        at("walk","Start on at 4 · return off")
        p.locator("#missing").click()
        at("walk","path")
        assert p.locator("#walk tbody tr").count()==3
        p.locator("#lines .back").click()
        p.locator("#sw").click()
        at("walk","constant lighting")
        at("build","0, -8, 20")
        p.locator("#start").select_option("-3")
        at("carry","-3 → 7 → 3 → -1")
        p.locator("#light").select_option("7")
        assert "on" in p.locator("#carry tbody tr").nth(1).inner_text()
        at("width","Width 10")
        p.locator("#scale").click()
        at("width","Width 6")
        p.locator("#d").select_option("3")
        at("width","Width 0")
        p.locator("#equal").click()
        at("width","Width 4")
        p.locator("#v").select_option("3")
        at("width","Check the order")
        for k,expected in [("same","left square fails"),("different","right square fails"),("hiddenCard","covered")]:
            p.locator("#"+k).click()
            at("squares",expected)
        p.locator(".reset").click()
        at("width","Width 10")
        at("build","0, 6, 9, 1, 4, 2")
        at("walk","Contradiction")
        p.emulate_media(media="print")
        assert not p.locator(".reset").is_visible() and p.locator("#build").is_visible()
        assert all(p.locator("#"+k).is_visible() for k in ["answer","machine","walk","carry","width","squares"])


def test_static_and_failed_start(browser):
    for js in [False,True]:
        with browser.new_context(offline=True,java_script_enabled=js) as ctx:
            if js:
                ctx.add_init_script("history.replaceState=()=>{throw Error('initialization unavailable')}")
            p=opened(ctx)
            assert not p.locator("#l1").is_visible()
            assert not p.locator(".reset").is_visible()
            assert "0, 6, 9, 1, 4, 2" in p.locator("#build").inner_text()
            assert "Any five" in p.locator("#squares").inner_text()
            assert "Zero changes" not in p.locator("#answer").inner_text()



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
