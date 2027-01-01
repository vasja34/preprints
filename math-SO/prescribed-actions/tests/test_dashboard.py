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


def test_request_and_history(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        errors = []
        page.on("pageerror", lambda err: errors.append(str(err)))
        page.goto((ROOT/"dashboard.html").as_uri())
        assert page.locator("#trade").inner_text().startswith("Swap allowed")
        page.locator("#shape").select_option("Balanced")
        assert page.locator("#trade").inner_text().startswith("Swap blocked")
        assert "row 2, column 1" in page.locator("#commute").inner_text() or "row 1, column 2" in page.locator("#commute").inner_text()
        page.go_back()
        assert page.locator("#shape").input_value() == "Comb"
        page.go_forward()
        assert page.locator("#shape").input_value() == "Balanced"
        page.locator("#question .back").click()
        page.locator("#order").select_option("BAAB")
        assert "Circles 2 + 3 = 5" in page.locator("#totals").inner_text()
        assert "at depth 1" in page.locator("#sketch desc").text_content()
        page.locator("#map").select_option("Custom")
        page.locator("#m1").select_option("0")
        page.locator("#m3").select_option("1")
        assert "lifts" in page.locator("#commute").inner_text()
        page.locator(".paths-in a").first.click()
        assert page.url.endswith("#code")
        page.go_back()
        assert page.locator("#order").input_value()=="BAAB"
        page.locator(".rail .reset").click()
        assert page.locator("#order").input_value()=="ABAB"
        assert page.locator("#map").input_value()=="Swap"
        assert not errors


def test_controls(browser):
    with browser.new_context(offline=True) as ctx:
        p = ctx.new_page()
        p.goto((ROOT/"dashboard.html").as_uri())
        choose = lambda name,x: p.locator("#"+name).select_option(str(x))
        text = lambda name: p.locator("#"+name).inner_text()
        choose("steps",9)
        choose("p",8)
        choose("h",8)
        assert "34 + 55 = 89" in text("ruler") and "256 + 256 = 512" in text("ruler")
        assert "512 bins" in text("bins")
        choose("offset","One step lower")
        assert "1 + 1/16 and 1 + 1/32" in text("depths")
        choose("weight",1)
        assert "counts agree" in text("same")
        choose("copies",1)
        assert "4 instead of 1" in text("chain")
        values = lambda: p.locator("#coeff td").all_text_contents()
        for order, expected in enumerate([[0,-1,6,-20],[0,0,-1,7],[0,0,0,-1]],1):
            choose("degree",order)
            assert [int(v.replace("−","-")) for v in values()]==expected
        for key,x in [("degree",2),("extra",1),("radix",4),("mod",9),("actual",1),("want",5)]:
            choose(key,x)
        assert values()[-1]=="8"
        assert "1 × 1 + 1 × 4 = 5" in text("digits")
        assert "1 − 5 ≡ 5" in text("new")
        p.locator("#switch .back").click()
        assert "1 × 1 + 2 × 3 = 7" in text("digits")
        assert "4 instead of 1" in text("chain")
        for case, size in [("256 · Double",248),("973 · Distinct",305)]:
            choose("sample",case)
            assert str(size) in text("which")
            for profile,count in [("14 / 3",16384),("7 / 4",8192),("8 / 4",4096),("14 / 9",4096)]:
                choose("profile",profile)
                assert str(count) in text("precision")
                assert p.locator("#survive").get_attribute("value")==str(count)
                assert ("coincide" in text("verdict"))==(count==4096)
        choose("order","BAAB")
        choose("profile","7 / 4")
        p.locator(".rail .reset").click()
        state = lambda: [p.locator("#"+x).input_value() for x in ("order","steps","profile")]
        assert state() == ["ABAB","6","8 / 4"]
        p.go_back()
        assert state() == ["BAAB","9","7 / 4"]
        p.go_forward()
        assert state() == ["ABAB","6","8 / 4"]
        p.go_back()
        p.emulate_media(media="print")
        assert not p.locator("#copies").is_visible()
        assert "4 instead of 1" in text("chain")
        assert p.locator("#depths").is_visible()


@pytest.mark.parametrize("failure",["disabled","initialization"])
def test_unavailable(browser, failure):
    with browser.new_context(offline=True,java_script_enabled=failure!="disabled") as ctx:
        page=ctx.new_page()
        if failure=="initialization":
            page.add_init_script("Object.defineProperty(Object,'keys',{value:()=>{throw Error('simulated failure')}})")
        page.goto((ROOT/"dashboard.html").as_uri())
        assert not page.locator("#shape").is_visible()
        assert "Squares 2 + 3 = 5" in page.locator("#totals").inner_text()
        assert "7 − 7 ≡ 0" in page.locator("#new").inner_text()
        assert "4096 candidates" in page.locator("#precision").inner_text()
        assert page.locator("main section").count()==6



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
