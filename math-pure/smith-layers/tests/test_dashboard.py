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


def lab(page):
    page.goto((ROOT/"dashboard.html").as_uri())
    assert page.locator("html.ready").count()==1
    return page.locator


def test_hidden_digit_and_history(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        loc=lab(page)
        assert loc("#short").text_content()==loc("#long").text_content()=="·0"
        loc("#reveal").click()
        assert loc("#short").text_content()=="00" and loc("#long").text_content()=="10"
        loc("#tick").press("ArrowRight")
        assert loc("#long").text_content()=="11"
        page.go_back()
        assert loc("#tick").input_value()=="3"
        page.go_back()
        assert loc("#long").text_content()=="·0"
        page.go_forward()
        assert loc("#long").text_content()=="10"


def test_prefix_and_tie(browser):
    with browser.new_context(offline=True) as ctx:
        p=ctx.new_page()
        loc=lab(p)
        def gains():
            return loc("#profile tr").nth(3).locator("td").all_text_contents()
        assert gains()==["3","1","0"]
        loc("#delay").click()
        assert gains()==["0","1","0"]
        loc("#reverse").click()
        assert gains()==["0","0","0"]
        loc("#xs").fill("2,0,3")
        loc("#ys").fill("5,2,1")
        loc("#depth").fill("4")
        loc("#apply").click()
        assert gains()==["1"]*4
        assert "minimum check 4 · eventual length 5" in loc("#profile").inner_text()
        loc("#ys").fill("3,,4")
        loc("#apply").click()
        assert "Rejected" in loc("#issue").inner_text()
        assert loc("#ys").input_value()=="5,2,1"
        loc("#depth").fill("0")
        loc("#apply").click()
        assert "prefix 0" in loc("#profile").inner_text()
        loc("#restore").click()
        assert gains()==["3","1","0"]


def test_column_arithmetic(browser):
    with browser.new_context(offline=True) as ctx:
        p=ctx.new_page()
        loc=lab(p)
        def column():
            return loc("#elimination tr").last.locator("td").all_text_contents()
        assert column()==["0","5","35","9"]
        loc("#whole").click()
        assert "Rejected" in loc("#elimination").inner_text()
        assert column()[0]=="-5"
        loc("#weight").fill("4")
        loc("#missing").fill("3")
        loc("#inside").click()
        assert column()==["0","18","24","63"]
        loc("#required").fill("3")
        loc("#inside").click()
        assert "restored" in loc("#pivotIssue").inner_text()
        assert loc("#required").input_value()=="1"
        loc("#pivotReset").click()
        assert column()==["0","5","35","9"]


def test_multiple_primes_and_free_directions(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        loc=lab(page)
        def factors():
            return loc("#factors").inner_text()
        assert "index 250" in factors()
        assert loc("#factors tr").nth(1).locator("td").all_text_contents()==["597","594","596","597","597"]
        loc("#prime").select_option("2")
        assert "first loss 1 · length 1" in factors()
        loc("#mode").select_option("pairs")
        loc("#prime").select_option("3")
        assert "index 2250" in factors() and "first loss 1 · length 2" in factors()
        assert loc("#factors tr").last.locator("td").all_text_contents()==["0","173","346","518"]
        loc("#mode").select_option("scaled")
        loc("#power").fill("4")
        loc("#power").press("Tab")
        assert "index 182250" in factors() and "first loss 1 · length 6" in factors()
        loc("#reset").click()
        assert "index 250" in factors()
        page.go_back()
        assert "index 182250" in factors()
        page.emulate_media(media="print")
        assert not loc("#power").is_visible()
        assert loc("#factors").is_visible()


@pytest.mark.parametrize("fault",["disabled","startup"])
def test_static_worked_path(browser,fault):
    with browser.new_context(offline=True,java_script_enabled=fault!="disabled") as ctx:
        page=ctx.new_page()
        if fault=="startup":
            page.add_init_script("Object.defineProperty(history,'replaceState',{value(){throw Error('test')}})")
        page.goto((ROOT/"dashboard.html").as_uri())
        assert not page.locator("#reveal").is_visible()
        assert "00 and 10" in page.locator("#question").inner_text()
        assert "4 − 4 = 0" in page.locator("#pivot").inner_text() or "Cleared" in page.locator("#pivot").inner_text()
        assert "250" in page.locator("#smith").inner_text()
        assert page.locator(".rail a").count()==5
        assert "With controls enabled, Reset lists" in page.locator("#limits").inner_text()
        assert not page.locator("#restore").is_visible()
        page.locator('#limits a[href="#layers"]').click()
        assert page.url.endswith("#layers")
        profile = page.locator("#profile")
        if fault == "disabled":
            assert "gains are 3, 1, 0" in profile.inner_text()
            assert "prefix is 4" in profile.inner_text()
        else:
            # The worked table is rendered before history initialization.
            assert profile.locator("tr").nth(3).locator("td").all_text_contents() == ["3","1","0"]
            assert "prefix 4" in profile.inner_text()


@pytest.mark.parametrize("width,height", [(1200,820), (390,844), (320,680)])
def test_direct_graph_and_reset_route(browser, width, height):
    with browser.new_context(offline=True, viewport={"width":width,"height":height}) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri()+"#graph")
        page.wait_for_function("document.documentElement.classList.contains('ready')")
        loc=page.locator
        slope=loc("#slope").bounding_box()
        assert 0<=slope["y"] and slope["y"]+slope["height"]<=height
        assert loc("#graphReading").evaluate("x=>x.scrollWidth<=x.clientWidth")
        if width<600:
            sticky=loc("#graphReading tr").nth(1).locator("th")
            before=sticky.bounding_box()["x"]
            body=loc("#graphReading .table-scroll")
            assert body.evaluate("x=>{x.scrollLeft=x.scrollWidth; return x.scrollLeft>0}")
            assert abs(sticky.bounding_box()["x"]-before)<1.1
        loc("#delay").click()
        loc('#limits a[href="#layers"]').click()
        loc("#restore").click()
        assert [loc("#"+q).input_value() for q in ("xs","ys","depth")]==["0,0,0","1,1,2","3"]
        assert loc("#profile tr").nth(3).locator("td").all_text_contents()==["3","1","0"]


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


def test_marked_graph(browser):
    with browser.new_context(offline=True, viewport={"width":390,"height":844}) as ctx:
        page=ctx.new_page()
        loc=lab(page)
        def rows():
            return [loc("#graphReading tr").nth(i).locator("td").all_text_contents() for i in (1,2)]
        def submit(k,n):
            loc("#slope").fill(str(k))
            loc("#floor").fill(str(n))
            loc("#measure").click()
        submit(3,2)
        assert rows()==[["3","45","87","129"],["1","43","85","127"]]
        maximum=lambda: loc("#graphReading .maximum").inner_text()
        assert "87 at five" in maximum() and "85 at two" in maximum()
        assert "attains both" in maximum()
        submit(9,0)
        assert rows()==[["3","45","0","381"],["1","43","0","379"]]
        assert "0 at five" in maximum() and "0 at two" in maximum()
        submit(0,1)
        assert "Rejected" in loc("#graphIssue").inner_text()
        assert loc("#slope").input_value()=="9"
        page.go_back()
        assert rows()[0][-1]=="129"
        loc("#graphReset").click()
        assert rows()[1][-1]=="43"
        submit(1,2)
        assert "falls short by 42" in maximum() and "Try k = 2" in maximum()
        submit(2,2)
        assert "attains both" in maximum() and rows()[0][-2:]==["87","87"]
        submit(12,14)
        assert "591 at five" in maximum() and "589 at two" in maximum()
        assert "falls short by 84" in maximum() and "beyond this control" in maximum()
        assert rows()[0][-2:]==["507","507"]
        assert page.evaluate("document.documentElement.scrollWidth<=innerWidth")
