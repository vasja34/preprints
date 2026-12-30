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


def test_live_actions(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        errors = []
        page.on("pageerror", lambda e: errors.append(str(e)))
        page.goto((ROOT/"dashboard.html").as_uri())

        def el(key):
            return page.locator("#" + key)

        def has(key, phrase):
            return phrase in el(key).inner_text()

        def click(key):
            el(key).click()

        assert (ROOT/"visualizations/drawing.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
        assert has("seen", "F, F, P, P. Failed pairs 1")
        click("face1")
        assert has("seen", "P, P, P, P. Failed pairs 0")
        click("face6")
        el("order").press("End")
        assert has("seen", "P, F, F, F. Failed pairs 3")
        assert has("best", "1/6") and has("best", "One fifth is impossible")
        click("six")
        assert has("best", "1/8") and has("moment", "15/4")
        click("five")
        assert el("dieLaw").locator("tr").last.inner_text().split() == ["4", "0"]
        click("changed")
        assert has("best", "23/128")
        assert has("charges", "0.00758523") and has("chanceCharges", "0.00360789")
        assert has("decision", "Separated.")
        ordinary = el("chanceCharges").inner_text()
        click("tighter")
        assert has("charges", "0.00369853") and el("chanceCharges").inner_text() == ordinary
        click("failed")
        assert has("charges", "1548.28") and has("decision", "Inconclusive.")
        assert has("bounds", "lower bound ≈ 0.")
        click("restored")
        assert has("charges", "0.82251") and has("bounds", "0.17749")
        assert has("decision", "Separated.") and el("chanceCharges").inner_text() == ordinary
        assert has("command", "certify 256 4 0.4 24 18.75 18.20")
        marked = el("charges").inner_text()
        el("depth").press("End")
        assert el("charges").inner_text() == marked and el("chanceCharges").inner_text() != ordinary
        el("local").press("End")
        assert has("decision", "Inconclusive.")
        assert has("windowValue", "21/64") and has("windowValue", "203/512")
        assert has("difference", "35/512") and has("tvDist","11/32")
        assert has("tvEvent","1, 3") and has("bitTotal","000") and has("limitText","0.63212")
        click("swapped")
        assert has("bitTotal","111") and has("maskWhich","Only the shuffle")
        click("diagonal")
        assert has("bitTotal","000") and has("maskWhich","A plane")
        click("onlyTwo")
        assert has("maskWhich","Neither rule")
        click("plane")
        el("pick3").press("Space")
        el("pick4").press("Enter")
        assert has("bitTotal","111")
        click("easier")
        assert has("limitText","0.12658")
        click("middle")
        click("four")
        assert has("windowValue", "Minimum 1379/4096, maximum 707/2048")
        assert has("difference", "upper endpoint") and has("tvEvent","0, 2, 4")
        click("all")
        assert has("difference", "Width 0") and has("tvDist","events = 0.")
        el("size").press("Home")
        assert el("degree").input_value() == "4"
        assert has("threshold", "Remainders 3, 1, 0, 0")
        assert has("newTotal", "= 10 against 11")
        click("tie")
        assert has("threshold", "Remainders 0, 0, 0, 0")
        assert has("after", "4 + 0 = 4")
        assert el("after").locator("i").first.evaluate("e=>e.style.width") == "50%"
        click("empty")
        assert has("newTotal", "= 0 against 0")
        assert has("circuitValue", "1/8 and 1/8")
        click("nothing")
        assert has("circuitValue", "0 and 0")
        click("larger")
        assert has("circuitValue", "1/9 and 2/9")
        el("h").press("End")
        assert el("n").input_value() == "14" and has("sharp", "One basis")
        page.locator(".rail .reset").click()
        assert has("circuitValue", "1/8 and 1/8") and has("charges", "0.00758523")
        assert el("w").get_attribute("aria-describedby") == "wRead"
        el("w").press("ArrowLeft")
        assert el("w").input_value() == "1899"
        page.go_back()
        assert el("w").input_value() == "1900"
        page.go_forward()
        page.reload()
        assert el("w").input_value() == "1899" and has("wRead", "−18.99")
        assert not errors


def test_print_and_script_free(browser):
    for enabled in (False, True):
        with browser.new_context(offline=True, java_script_enabled=enabled) as ctx:
            page = ctx.new_page()
            page.goto((ROOT/"dashboard.html").as_uri())
            if enabled:
                page.emulate_media(media="print")
            assert page.locator("#picture-name").count() == 1
            assert page.locator("table").first.is_visible()
            assert not page.locator("#lights").is_visible()
            assert "1/5" in page.locator("main").inner_text()
            assert page.locator("#lights").input_value() == "4"


def test_all_shuffles_and_all_integer_inputs(browser):
    from fractions import Fraction as F
    from itertools import combinations
    import runpy
    ref = runpy.run_path(str(ROOT / "src/python/reference.py"))
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        page.goto((ROOT / "dashboard.html").as_uri())
        dice, lights, laws, trees = page.evaluate("""() => {
            const dice=[],lights=[],laws=[],trees=[];
            for(let f=1;f<=6;f++)for(let k=0;k<24;k++)dice.push(Bounds.die(f,k));
            for(let n=2;n<=16;n++)for(let s=1;s<8;s++) {
              const r=Bounds.game(n,s);
              lights.push([n,s,r.k,r.den,r.low,r.mid,r.high]);
            }
            for(let n=4;n<=12;n++)for(let h=3;h<=Math.min(7,n);h++)for(const d of [n,2*n]){
              const r=Bounds.laws(n,h,d);
              laws.push([n,h,d,r.den,r.early,r.late]);
            }
            for(let h=2;h<=14;h++)for(let n=h;n<=32;n++){
              const r=Bounds.tree(h,n);
              trees.push([h,n,r.j,r.lower,r.upper]);
            }
            return [dice,lights,laws,trees];
        }""")
        assert len(dice) == 144 and sum(r.count("F")==0 for r in dice) == 24
        for i in range(4):
            assert sum(r[i]=="F" for r in dice) == 72
        for i, j in combinations(range(4), 2):
            assert sum(r[i]==r[j]=="F" for r in dice) == 36
        for n, s, k, den, a, b, c in lights:
            assert ref["failures"](n, F(s, 8)) == {0:F(a,den), k:F(b,den), k+1:F(c,den)}
        for n, h, d, den, a, b in laws:
            assert ref["counts"](n, h, F(1,d)) == tuple([F(x,den) for x in row] for row in (a,b))
        for h, n, j, a, b in trees:
            assert ref["tree"](h,n) == (j,F(*a),F(*b))


def test_all_labelled_cube_patterns_and_level_grid(browser):
    import runpy
    import math
    from fractions import Fraction as F
    rows = runpy.run_path(str(ROOT/"src/python/reference.py"))["cube"]()
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        cubes = page.evaluate("() => Array.from({length:256},(_,m)=>Bounds.cube(m))")
        for mask, c in enumerate(cubes):
            assert (F(c["first"]), F(c["second"])) == rows[mask]
            assert c["size"] == mask.bit_count()
        profile = page.evaluate("() => Array.from({length:61},(_,j)=>Bounds.gap((j-20)/10))")
        assert all(abs(y - (1-math.exp(-math.exp((20-j)/10)))) < 1e-14 for j,y in enumerate(profile))
        assert all(left > right for left, right in zip(profile,profile[1:]))


def test_reference_grid_against_outward_intervals(browser):
    """F depends only on h,w. P depends only on d. Check every combination."""
    from fractions import Fraction as F
    import runpy
    cert = runpy.run_path(str(ROOT / "src/python/reference.py"))["certify"]
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        page.goto((ROOT / "dashboard.html").as_uri())
        left, right = page.evaluate("""() => {
          const left=[],right=[];
          for(let h=3;h<=6;h++)for(let w=1850;w<=1920;w++)
            left.push([h,w,Bounds.proof(h,w/100,18.2)]);
          for(let d=1800;d<=1840;d++)right.push([d,Bounds.proof(3,19,d/100)]);
          return [left,right];
        }""")
    def compare(h, w, d, floating):
        vals = cert(256, h, "0.4", 24, F(w, 100), F(d, 100))
        assert set(vals) == set(floating)
        eps = F(1, 10**10)
        for key, val in vals.items():
            assert val.lo*(1-eps) <= F(floating[key]) <= val.hi*(1+eps)
        return vals
    ps = [(compare(3,1900,d,r)["P"],r["P"]) for d,r in right]
    for h,w,row in left:
        f = compare(h,w,1820,row)["F"]
        for p, fp in ps:
            assert f.hi+p.hi < 1 or f.lo+p.lo >= 1
            assert (1-row["F"]-fp > 1e-10) == (f.hi+p.hi < 1)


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
