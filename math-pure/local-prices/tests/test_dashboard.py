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


def test_experiments(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        errors=[]
        page.on("pageerror",lambda exc:errors.append(str(exc)))
        page.goto((ROOT/"dashboard.html").as_uri())
        assert (ROOT/"visualizations/drawing.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
        def get(i):return page.locator("#"+i)
        assert "4/5" in get("why").inner_text()
        assert "12/5" in get("price").inner_text()
        get("tilt").click()
        assert "Lowest" in get("result").inner_text()
        get("height").fill("12")
        assert "cheaper" in get("result").inner_text()
        get("outside").click()
        get("flat").click()
        assert "5/4" in get("why").inner_text()
        get("v4").click()
        assert "7/5" in get("why").inner_text()
        get("v3").click()
        assert "Lowest" in get("result").inner_text()
        page.go_back()
        assert "7/5" in get("why").inner_text()
        page.go_forward()
        page.reload()
        assert "Lowest" in get("result").inner_text()
        get("line").fill("17")
        assert "α², α², 1" in get("l4").inner_text()
        assert "54/65" in get("gcost").inner_text()
        get("five").click()
        assert "24/25" in get("gcost").inner_text()
        get("thirteen").click()
        assert "1/2600" in get("qgap").inner_text()
        get("rank").fill("1")
        assert get("extra").input_value()=="1"
        get("extra").fill("0")
        assert "1/2" in get("qvalue").inner_text()
        page.locator(".rail .reset").click()
        assert "54/65" in get("gcost").inner_text()
        assert "4/5" in get("why").inner_text()
        assert not errors


def test_certificates(browser):
    from runpy import run_path
    from fractions import Fraction as F
    calc=run_path(str(ROOT/"src/python/reference.py"))
    spaces=list(calc["subspaces"]())
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        for key in range(18):
            h=calc["histogram"](key,spaces)
            front=page.evaluate("k=>maximalRows(k)",key)
            for u in range(6):
                points=[m for d,*m in h if d==u]
                expected=sorted("".join(map(str,x)) for x in points if not any(
                    y!=x and all(a<=b for a,b in zip(x,y)) for y in points))
                assert front[u]==expected
            values=page.evaluate("""k=>Array.from({length:35},(_,i)=>
                priceFor(k,Math.floor(i/7),8+i%7))""",key)
            optimum=F(5,12) if key<2 else F(2,5)
            for i,r in enumerate(values):
                v,rem=divmod(i,7)
                s=8+rem
                y=[F(s,20)]*2+[F(20-s,30)]*3
                norm=sum(t*t for t in y)/2
                feasible=all(F(sum(m)+(m[v-1] if v else 0),5 if v else 4)<=sum(y[:u]) for u,*m in h)
                assert (feasible,feasible and norm==optimum)==(r["valid"],r["optimal"])
                assert [str(t) for t in (norm,optimum,1/optimum,1/optimum-1)]==[r[k] for k in ("rho","min","rate","cost")]
        for d in range(1,26):
            for k,row in enumerate(page.evaluate("d=>Array.from({length:d+1},(_,k)=>graphFor(d,k))",d)):
                a,b,g=calc["bounds"](d,2*d+k)
                assert row==list(map(str,[a,b,g,a-F(d,2*d+k)]))


def test_static(browser):
    for enabled in (False,True):
        with browser.new_context(offline=True,java_script_enabled=enabled) as ctx:
            page=ctx.new_page()
            page.goto((ROOT/"dashboard.html").as_uri())
            if enabled:page.emulate_media(media="print")
            assert page.locator("#picture-name").count()==1
            assert page.locator("table").is_visible()
            assert not page.locator("#height").is_visible()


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
