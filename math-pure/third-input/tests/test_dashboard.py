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


def test_trials(browser):
    with browser.new_context(offline=True) as ctx:
        p=ctx.new_page()
        errors=[]
        p.on("pageerror",lambda x:errors.append(str(x)))
        p.goto((ROOT/"dashboard.html").as_uri())
        text=lambda k:p.locator("#"+k).inner_text()
        assert "Permitted by B, D, E" in text("answer") and "7 of 7" in text("summary")
        p.select_option("#repair","0")
        assert "outside" in text("answer")
        p.go_back()
        assert "Permitted" in text("answer")
        p.go_forward()
        assert "outside" in text("answer")
        for target,count in (("320",7),("1",2),("0",7)):
            p.select_option("#target",target)
            assert str(count)+" of 7" in text("summary")
            for l in range(1,8):
                p.select_option("#mask",str(l))
                if p.is_disabled("#solve"):
                    assert "No repair" in text("answer")
                else:
                    p.click("#solve")
                    p.click("#copy")
                    assert "Both cards match" in text("built")
        p.click("#clear")
        assert "triple matches" in text("built")
        p.click("#strips button:nth-child(2)")
        assert "triple fails" in text("built")
        p.click("#reset")
        for k in range(1,8):
            p.select_option("#eight",str(k))
            assert "Both sets agree" in text("compare")
        p.click("#basis")
        assert "128 outputs" in text("compare") and "64 in common" in text("compare")
        p.click("#restart")
        assert "Both sets agree" in text("compare")
        p.emulate_media(media="print")
        assert not p.locator("#solve").is_visible()
        assert p.locator("#answer").is_visible()
        assert p.pdf(format="A4").startswith(b"%PDF")
        assert not errors


@pytest.mark.parametrize("state",["active","stalled","off"])
def test_worksheet(browser,state):
    with browser.new_context(offline=True,java_script_enabled=state!="off",
                             has_touch=True,viewport={"width":360,"height":770}) as c:
        p=c.new_page()
        if state=="stalled":
            p.add_init_script("Object.defineProperty(window,'history',{get(){throw Error('stalled')}})")
        p.goto((ROOT/"dashboard.html").as_uri())
        assert p.locator("#rows tr").count()==7
        assert p.locator("#answer").is_visible()
        assert p.locator("#solve").is_visible()==(state=="active")
        for width,height in [(320,660),(740,360),(980,600),(1505,960)]:
            p.set_viewport_size({"width":width,"height":height})
            assert p.evaluate("document.documentElement.scrollWidth<=innerWidth+1")
        if state=="active":
            p.tap("#rotate")
            assert p.input_value("#mask")=="1"
            # Browser zoom halves the CSS viewport at a fixed device width.
            p.set_viewport_size({"width":752,"height":480})
            session=c.new_cdp_session(p)
            session.send("Emulation.setPageScaleFactor",{"pageScaleFactor":2})
            assert p.evaluate("visualViewport.scale")==2
            assert p.evaluate("document.documentElement.scrollWidth<=innerWidth+1")


def test_invalid_table():
    import importlib.util
    path=ROOT/"src/python/reference.py"
    spec=importlib.util.spec_from_file_location("reader_reference",path)
    reader=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    with TemporaryDirectory() as t:
        p=Path(t)/"broken.csv"
        p.write_text((ROOT/"tests/fixtures/p2_rules.csv").read_text().replace("0,0,4","0,0,7",1))
        with pytest.raises(AssertionError):
            reader.readback(p,reader.inputs('p2')[2],11)
        with pytest.raises(AssertionError):
            reader.readback(ROOT/"tests/fixtures/p2_rules.csv",reader.inputs('p2')[2],12)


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
