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


def test_cut_set(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        errors=[]
        page.on("pageerror",lambda err:errors.append(str(err)))
        page.goto((ROOT/"dashboard.html").as_uri())
        assert (ROOT/"visualizations/drawing.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
        def get(sel):return page.locator("#"+sel)
        assert "13/192" in get("cov").inner_text() and "beats" in get("verdict").inner_text()
        get("one").click()
        assert "inconclusive" in get("verdict").inner_text()
        get("unequal").click()
        assert "224" in get("units").inner_text()
        page.go_back()
        assert "512" in get("units").inner_text()
        page.go_forward()
        assert "224" in get("units").inner_text()
        get("cut14").click()
        assert "512" in get("units").inner_text()
        get("fine").click()
        assert "2.50000" in get("bits").inner_text()
        get("boundary").click()
        assert "zero" in get("strict").inner_text()
        get("middle").click()
        assert "1/128" in get("strict").inner_text()
        get("start").fill("15")
        assert "15/16" in get("mass").inner_text()
        assert not get("cut15").is_visible()
        page.locator(".rail .reset").click()
        assert "1.50000" in get("bits").inner_text()
        assert "Contradiction" in get("reason").inner_text()
        get("power").fill("1")
        assert "inconclusive" in get("reason").inner_text()
        assert not errors


def test_each_grid(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        actual=page.evaluate("""() => {
          const out=[];
          for (let mask=1;mask<32768;mask++){
            let j=1;
            while(!(mask & (1<<(j-1))))j++;
            let t=commonGrid(j,mask,40,8);
            out.push([j,t.n,Math.max(...t.widths),t.cubes,t.floor,t.col,t.forced]);
          }
          return out;
        }""")
        from runpy import run_path
        ref=run_path(str(ROOT/"src/python/reference.py"))["certificate"]
        assert len(actual)==32767
        for index,row in enumerate(actual,1):
            assert tuple(row)==ref(index)[1:]


def test_probes(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        values=page.evaluate("""() => {
          const out=[];
          for(let j=1;j<16;j++)for(let k=0;k<=64;k++) {
            const x=commonGrid(j,2048,k,8);
            out.push([x.gap,x.scale]);
          }
          return out;
        }""")
        from fractions import Fraction
        for n,(num,den) in enumerate(values):
            p=Fraction(n//65+1,16)
            line=Fraction(n%65,64)
            ends=sorted({p,max(p,Fraction(3,4)),1})
            if line < p: expected=line-line*line/p
            elif line in ends: expected=0
            else:
                a=max(x for x in ends if x<line)
                b=min(x for x in ends if x>line)
                expected=(line-a)*(b-line)/2
            assert Fraction(num,den)==expected


def test_static(browser):
    for enabled in (False,True):
        with browser.new_context(offline=True,java_script_enabled=enabled) as ctx:
            page=ctx.new_page()
            page.goto((ROOT/"dashboard.html").as_uri())
            if enabled:page.emulate_media(media="print")
            assert page.locator("#picture-name").count()==1
            assert page.locator("table").is_visible()
            assert not page.locator("#start").is_visible()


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
