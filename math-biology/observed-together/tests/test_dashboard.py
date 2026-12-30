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


def lab(ctx):
    view = ctx.new_page()
    view.goto((ROOT/"dashboard.html").as_uri())
    return view


def test_field_and_links(browser):
    with browser.new_context(offline=True) as ctx:
        view = lab(ctx)
        nodes = view.locator
        view.set_viewport_size({"width":375,"height":800})
        view.get_by_role("button",name="Labels",exact=True).click()
        view.get_by_role("button",name="Close",exact=True).click()
        view.set_viewport_size({"width":1300,"height":800})
        def text(s): return nodes("#"+s).inner_text()
        nodes("#separate").click()
        assert "in 4 cells" in text("answer")
        nodes("#together").click()
        assert "in 0 cells" in text("answer")
        view.go_back()
        assert "in 4 cells" in text("answer")
        view.go_forward()
        nodes("#a").press("ArrowRight")
        nodes("#separate").click()
        assert "from 1 to 2" in text("answer") and "in 3 cells" in text("answer")
        nodes("#a").press("ArrowRight")
        assert "forced at 2" in text("answer")
        nodes(".paths-in a").first.click()
        nodes("#swap").click()
        nodes("#lines").click()
        assert "G ─── C" in text("strands") and "travels with T" in text("phaseOut")
        nodes(".rail a").last.click()
        view.go_back()
        assert "travels with T" in text("phaseOut")
        nodes(".reset").click()
        assert "in 2 cells" in text("answer") and "travels with C" in text("phaseOut")


def test_two_prices(browser):
    with browser.new_context(offline=True) as ctx:
        view = lab(ctx)
        def txt(s): return view.locator("#"+s).inner_text()
        assert "TTA L → TAT Y → ATT I" in txt("paths")
        view.click("#turn")
        assert "step 1" in txt("pathOut")
        view.select_option("#two", "TTA")
        assert "All three" in txt("pathOut")
        view.click("#standard")
        view.select_option("#one", "TAG")
        assert "TAG *" in txt("paths")
        view.select_option("#code","15")
        assert "TAG Q" in txt("paths")
        for _ in range(3):
            view.click("#shift")
            assert "agree" in txt("comparison")
        view.check("#p2")
        assert "distinguishes" in txt("comparison") and "64 of 64" in txt("guarantee")
        view.click("#rectangle")
        assert "agree" in txt("comparison") and "cycle remains" in txt("guarantee")
        view.check("#p1")
        assert "CV SA" in txt("bins") and "CA SV" in txt("bins")
        assert "Pair 1 distinguishes" in txt("comparison")
        assert "64 of 64" in txt("guarantee")
        wrong = view.evaluate("""() => {
          let wrong = [];
          const box = id => document.getElementById(id);
          for(const item of Array.from(box('table').options)) {
            box('table').value=item.value;
            box('table').dispatchEvent(new Event("change"));
            for(let mask=0; mask<8; mask++) {
              const price = [6,15,27,28].includes(+item.value)?2:1;
              [0,1,2].forEach(i=>box("p"+i).checked=Boolean(mask&(1<<i)));
              box("p0").dispatchEvent(new Event("change"));
              const expected = [0,1,2].filter(i=>mask&(1<<i)).length>=price;
              if (box("guarantee").textContent.includes("64 of 64")!==expected)
                 wrong.push([item.value,mask]);
            }
          }
          return wrong;
        }""")
        assert wrong == []


def test_steps_and_new_counts(browser):
    with browser.new_context(offline=True,viewport={"width":390,"height":844}) as ctx:
        v = lab(ctx)
        out = v.locator("#progress")
        v.click("#next")
        assert "I forces 1 on TTA. LY falls from 3 to 2" in out.inner_text()
        for _ in range(3):
            v.click("#next")
        assert "A falls from 2 to 1" in out.inner_text()
        v.click("#prev")
        assert "V forces 2" in out.inner_text()
        for preset, values in [("eight","1, 2, 2, 1, 1, 1"),("changed","2, 1, 2, 1, 1, 1"),
                               ("nine","1, 3, 1, 1, 1, 2"),("failed","Impossible at CTA")]:
            v.click("#"+preset)
            v.click("#solve")
            assert values in out.inner_text()
        v.click("#again")
        for i,x in enumerate([3,4,3,1,2,1,4,2]):
            v.fill("#bin"+str(i), str(x))
        v.click("#solve")
        assert "1, 2, 1, 3, 1, 2" in out.inner_text()
        v.fill("#bin6","2")
        assert "different totals" in out.inner_text()
        v.fill("#bin7","4")
        v.click("#solve")
        assert "Impossible at CTG. LC needs 3 but A has only 2" in out.inner_text()
        for invalid in ["","1.2","100","-2"]:
            v.fill("#bin7",invalid)
            assert "Outside this exercise" in out.inner_text()
        v.click(".reset")
        assert v.locator("#bin7").input_value()=="1"
        v.emulate_media(media="print")
        assert not v.locator("#next").is_visible()
        assert v.locator("#edges").is_visible()


@pytest.mark.parametrize("js", [True,False])
def test_static_reading_after_missing_data(browser,js):
    # Exercise a missing data script separately from the fully scriptless version.
    with browser.new_context(offline=True,java_script_enabled=js) as ctx:
        page = ctx.new_page()
        markup = (ROOT/"dashboard.html").read_text()
        data = (ROOT/"visualizations/tables.js").read_text()
        assert data.strip() in markup
        page.set_content(markup.replace(data.strip(),""))
        assert not page.locator("#solve").is_visible()
        assert "I and T force" in page.locator("#recover").inner_text()
        assert "Four copies" in page.locator("#mixtures").inner_text()
        assert page.locator("#field svg").is_visible()
        assert page.locator("#phase").is_visible()

