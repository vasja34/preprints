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


def test_readings(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        errors=[]
        page.on("pageerror",lambda exc: errors.append(str(exc)))
        page.goto((ROOT/"dashboard.html").as_uri())
        assert page.locator("#test").is_visible()
        def read(k):
            return page.locator("#"+k).inner_text()
        assert "18 and 10" in read("answer")
        page.locator("#paid").press("ArrowRight")
        assert "10 and 0" in read("answer")
        page.click("#reset")
        assert "18 and 10" in read("answer")
        page.locator(".paths-in a").first.click()
        page.click("#other")
        assert "B = 33" in read("result")
        page.go_back()
        assert "B = 53" in read("result")
        page.go_forward()
        assert "B = 33" in read("result")
        page.fill("#slots","3")
        assert not page.locator("#decoded").is_visible()
        page.press("#slots","Enter")
        assert "B = 75" in read("result")
        for key,claim in [("offset","A = 7, W = 7"),("unseen","A = 5, W = 5")]:
            page.click("#"+key)
            assert claim in read("result") and "B = 13" in read("result")
        page.click("#bad")
        assert "Inconsistent bin 3" in read("notice")
        assert not page.locator("#decoded").is_visible()
        page.fill("#bins","1,2,0,0,4")
        page.click("#test")
        assert "B = 17" in read("result")
        page.fill("#bins","1,2,0")
        page.click("#test")
        assert "display needs" in read("notice")
        page.click("#clear")
        page.press("#power","Home")
        assert "4k/R² = 16/4" in read("slow")
        page.click("#base")
        assert "2048/11449" in read("fast")
        page.select_option("#sense", "-1")
        assert "(1, −2)" in read("motion")
        page.click("#straight")
        page.press("#goal","End")
        assert "144 in 10" in read("fib")
        page.click("#seeds")
        assert "13 in 5" in read("fib")
        page.check("#repair")
        assert "4/81" in read("depth")
        page.press("#stage","End")
        assert "4/531441" in read("depth")
        page.click("#restart")
        assert "324" in read("depth")
        for link in page.locator(".rail a").all():
            link.click()
            assert page.url.endswith(link.get_attribute("href"))
        page.emulate_media(media="print")
        assert not page.locator(".rail").is_visible()
        assert page.locator("#decoded").is_visible()
        assert not errors


def test_static_and_blocked(browser):
    for enabled in [True,False]:
        with browser.new_context(offline=True,java_script_enabled=enabled,viewport={"width":390,"height":844}) as ctx:
            view=ctx.new_page()
            if enabled:
                view.add_init_script("window.BigInt=undefined")
            view.goto((ROOT/"dashboard.html").as_uri())
            assert not view.locator("#test").is_visible()
            assert "53 slips" in view.locator("#question").inner_text()
            assert "B = 53" in view.locator("#decoded").inner_text()
            assert view.locator(".rail a").count()==7
            assert view.locator("#board").is_visible()


def test_new_inputs(browser):
    import sys
    sys.path.insert(0,str(ROOT/"src/python"))
    import reference
    with browser.new_context(offline=True,viewport={"width":390,"height":844},has_touch=True) as ctx:
        view=ctx.new_page()
        view.goto((ROOT/"dashboard.html").as_uri())
        view.tap("#other")
        for r in range(1,6):
            for u in (1,3,r*r+1):
                for t in (0,1):
                    _,_,_,h=reference.window(t,u,r)
                    a,w,d,_=reference.decode(h,r)
                    b=reference.power_sum(h,8)
                    view.fill("#bins",",".join(map(str,h)))
                    view.fill("#slots","8")
                    view.press("#slots","Enter")
                    value=view.inner_text("#result")
                    assert f"A = {a}, W = {w}, D = {d}." in value and f"B = {b} " in value
                    assert view.evaluate("document.documentElement.scrollWidth<=innerWidth")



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


def test_birth_chapter(browser):
    with browser.new_context(offline=True, viewport={"width":390, "height":844}) as ctx:
        page = ctx.new_page()
        errors = []
        page.on("pageerror", lambda exc: errors.append(str(exc)))
        page.goto((ROOT / "dashboard.html").as_uri())
        page.click('.paths-in a[href="#birth"]')

        def stop(i):
            page.click(f'[data-scene="{i}"]')
            assert page.locator(".journey article:visible").count() == 1
            assert page.locator(f'[data-scene="{i}"]').get_attribute("aria-pressed") == "true"
            assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")

        read = page.inner_text
        stop(0)
        assert "2 pieces · balance 0" == read("#chipTotal")
        page.click("#pairUp")
        assert "1 piece · balance 0" == read("#chipTotal")
        page.click("#extra")
        assert "balance +2" in read("#chipTotal")
        page.check("#flip")
        assert "balance −2" in read("#chipTotal")
        page.click("#nextScene")
        for value in ["i", "−1", "−i", "+1"]:
            page.click("#advance")
            assert read("#quarterRead").endswith("· "+value)
        page.click("#rewind")
        page.select_option("#turnWay", "-1")
        assert "new second" in read("#turnRule") and "→ −i → −1 → i" in read("#turnTrack")
        assert page.input_value("#sense") == "-1"
        stop(2)
        assert "5 leaves" in read("#leafRead")
        page.select_option("#targetLeaves", "1000000")
        assert "29 steps" in read("#inverseRead")
        page.press("#generation", "End")
        assert "17,711" in read("#leafRead")
        page.check("#repeatChild")
        assert "20 steps" in read("#inverseRead") and "1,048,576" in read("#leafRead")
        stop(3)
        assert "29 of 49" in read("#gridRead")
        page.click('[data-radius="16"]')
        assert "4.00 steps (9 rows)" in read("#shareScale")
        assert "256" in read("#shareScale") and "one step (3 rows)" in read("#shareScale")
        page.click('[data-radius="3"]')
        page.click('[data-radius="16"]')
        assert "4.00 steps (9 rows)" in read("#shareScale")
        assert "256" in read("#shareScale") and "one step (3 rows)" in read("#shareScale")
        page.click('[data-radius="3"]')
        page.press("#radius", "ArrowRight")
        page.press("#radius", "ArrowRight")
        assert "81 of 121" in read("#gridRead") and "D = 7," in read("#diagRead")
        page.click('[data-radius="1000"]')
        assert "3,141,549" in read("#gridRead") and "9869.33" in read("#countTest")
        stop(4)
        assert page.locator("#marketArt rect").count() == 169
        assert "89 of 169" in read("#shareRead")
        page.select_option("#people", "3")
        assert "B = 4197. All lists = 24389." == page.text_content("#shopExact")
        page.check("#individual")
        assert "B = 24389" in page.text_content("#shopExact")
        page.uncheck("#individual")
        page.select_option("#people", "128")
        stop(5)
        assert page.input_value("#lawPeople") == "128"
        page.check("#splitLaw")
        page.select_option("#lawPeople", "2")
        assert "|x² − y²|" in read("#lawRead") and "1.250605" in read("#lawCompare")
        assert "113 of 289" in page.text_content("#lawExact")
        assert page.input_value("#people") == "2"
        stop(6)
        assert "radius is 81" in read("#worldScale")
        page.check("#widen")
        assert page.is_checked("#repair") and "1/9" in read("#worldScale")
        page.press("#worldStep", "End")
        assert "1/729" in read("#worldScale") and "4/531441" in read("#depth")
        page.click("#nextScene")
        assert "balance −2" in read("#chipTotal")
        page.click("#startOver")
        assert "2 pieces · balance 0" == read("#chipTotal")
        assert page.input_value("#stage") == "2" and not page.is_checked("#repair")
        page.go_back()
        assert "balance −2" in read("#chipTotal")
        page.go_forward()
        assert "balance 0" in read("#chipTotal")
        page.emulate_media(media="print")
        assert page.locator(".journey article:visible").count() == 7
        assert not page.locator("#startOver").is_visible()
        assert not errors


def test_printed_examples_without_scripts(browser):
    with browser.new_context(offline=True, java_script_enabled=False, viewport={"width":320,"height":700}) as ctx:
        page = ctx.new_page()
        page.goto((ROOT / "dashboard.html").as_uri()+"#birth")
        assert page.locator(".journey article:visible").count() == 7
        assert page.locator(".journey svg[aria-label]:visible").count() == 7
        assert "Step 2 of 4" in page.get_attribute("#turnArt svg", "aria-label")
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
        assert "A²/(kR²)" in page.inner_text("#twins")
