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


def test_strips_and_auxiliary(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        page.goto((ROOT / "dashboard.html").as_uri())
        assert page.locator("html.ready").count() == 1
        assert page.locator("#firstB").get_attribute("width") == "280"
        assert "1/24" in page.locator("#lossProof").inner_text()
        page.locator("#move").click()
        assert "19 + 5 + 24 + 24 = 72" in page.locator("#paperCount").inner_text()
        assert "19" in page.locator("#stripsDesc").text_content()
        page.locator("#cover").press("End")
        assert page.locator("#firstB").get_attribute("width") == "0"
        assert page.locator("#move").is_disabled()
        page.locator("#resetPaper").click()
        page.locator("#cover").press("ArrowLeft")
        assert "now match" in page.locator("#paperCount").inner_text()
        page.locator(".paths-in a").first.click()
        page.locator("#tryHalf").click()
        assert "ties A" in page.locator("#lossProof").inner_text()
        page.locator("#aux").fill("1/4")
        assert "5/32" in page.locator("#lossProof").inner_text()
        assert "1/32" in page.locator("#lossProof").inner_text()
        assert page.locator("#parPoint").get_attribute("cx") == "112"
        page.locator("#aux").fill("0.9")
        assert "replacing" in page.locator("#lossProof").inner_text()
        for invalid in ("", "0", "3/0", "1", "-1", "NaN"):
            page.locator("#aux").fill(invalid)
            assert page.locator("#parPoint").get_attribute("visibility") == "hidden"
            assert page.locator("#aux").get_attribute("aria-invalid") == "true"
        page.locator("#best").click()
        assert "1/18" in page.locator("#lossProof").inner_text()
        assert page.locator("#parPoint").get_attribute("visibility") is None


def test_query_decoder_and_its_limits(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        errors = []
        page.on("pageerror", lambda e: errors.append(str(e)))
        page.goto((ROOT / "dashboard.html").as_uri())
        text = lambda k: page.locator("#" + k).inner_text()
        assert "43/1536" in text("separation")
        assert "407 of 408" in text("count")
        assert text("ab") == "[895/512, 2813/1536]"
        assert text("ba") == "[119/64, 15/8]"
        assert "Only AB" in text("decision") and "231/128" in text("decision")
        for button in ("equal", "shallow", "omit", "size", "late"):
            page.locator("#" + button).click()
            assert "hides the order" in text("count")
            assert text("ab") == text("ba")
            assert page.locator("#signal").is_disabled()
            assert "No rate" in text("prediction")
            if button == "late":
                assert "Remaining rows YZ" in text("suffix")
            if button == "shallow":
                assert text("ab") == "1"
        page.locator("#height").select_option("3")
        page.locator("#reveal").click()
        assert "611 of 612" in text("count")
        assert "reported sum 359/128" in text("decision").lower()
        assert "Modulo 27" in text("divisibility")
        for mark in "XYZ":
            page.locator("#" + mark).uncheck()
        assert page.locator("#to").input_value() == "2"
        assert text("ab") == "2"
        page.locator("#from").select_option("0")
        page.locator("#to").select_option("0")
        assert text("ba") == "0"
        page.locator("#restore").click()
        page.locator("#bad").click()
        assert "Reject" in text("decision")
        page.locator("#tie").click()
        assert "No uniform guarantee" in text("decision")
        assert "No rate" in text("prediction")
        page.locator("#signal").fill("237.5")
        page.locator("#error").fill("21.4999999999")
        assert "Reject" in text("decision")
        page.locator("#signal").fill("237.5000000001")
        assert "Only AB" in text("decision")
        page.locator("#signal").fill("237.4999999999")
        assert "Only BA" in text("decision")
        assert "rate two" in text("prediction")
        page.locator("#signal").fill("1/0")
        assert "denominator" in text("decision")
        page.locator("#example").click()
        assert "Only AB" in text("decision")
        page.locator(".rail .reset").click()
        assert "407 of 408" in text("count") and "231/128" in text("decision")
        assert not errors


def test_mask_changes(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        page.goto((ROOT / "dashboard.html").as_uri())
        lines = page.locator(".mask-row")
        assert lines.count() == 3
        assert "Extra loss 64" in lines.nth(0).inner_text()
        assert "Extra loss 1 " in lines.nth(1).inner_text()
        assert "Extra loss 64" in lines.nth(2).inner_text()
        page.locator("#hideSite").click()
        assert not page.locator("#site").is_visible()
        page.locator("#guess").fill("3")
        page.locator("#check").click()
        assert "Correct. Binary 010" in page.locator("#found").inner_text()
        page.locator("#hideSite").click()
        page.locator("#n").select_option("8")
        assert lines.count() == 3
        page.locator("#n").select_option("9")
        page.locator("#site").select_option("9")
        page.locator("#copies").select_option("6")
        assert lines.count() == 4
        assert "Extra loss 3 " in lines.nth(0).inner_text()
        assert "Extra loss 192 " in lines.nth(1).inner_text()
        page.locator("#guess").fill("8")
        page.locator("#guess").press("Enter")
        assert "position 9" in page.locator("#found").inner_text()
        page.locator("#n").select_option("1")
        assert lines.count() == 0
        page.locator("#guess").fill("1")
        page.locator("#check").click()
        assert "label is empty" in page.locator("#found").inner_text()
        page.locator("#five").click()
        assert lines.count() == 3 and page.locator("#site").input_value() == "3"


def test_history_and_fallback(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        page.goto((ROOT / "dashboard.html").as_uri())
        page.locator("#move").click()
        page.locator(".paths-in a").first.click()
        page.locator("#tryHalf").click()
        assert "ties A" in page.locator("#lossProof").inner_text()
        page.go_back()
        assert "1/24" in page.locator("#lossProof").inner_text()
        assert page.locator("#countB").text_content() == "19"
        page.go_forward()
        page.reload()
        assert "ties A" in page.locator("#lossProof").inner_text()
        page.locator(".rail .reset").click()
        assert page.locator("#countB").text_content() == "20"
        page.go_back()
        assert page.locator("#countB").text_content() == "19"
    for disabled in (True, False):
        with browser.new_context(offline=True, java_script_enabled=not disabled) as ctx:
            page = ctx.new_page()
            if not disabled:
                # Simulate missing arithmetic support during initialization.
                page.add_init_script("window.BigInt = () => {throw Error('unavailable')}")
            page.goto((ROOT / "dashboard.html").as_uri())
            assert page.locator("html.ready").count() == 0
            assert not page.locator("#move").is_visible()
            assert page.locator("#address .fallback").is_visible()
            assert "1 − t" in page.locator("#address").inner_text()
            assert "230 fits neither" in page.locator("#decision").inner_text()
            assert "010" in page.locator("#search").inner_text()
            assert page.locator(".rail a").count() == 8
            page.emulate_media(media="print")
            assert not page.locator(".rail").is_visible()
            assert page.locator("#stripsTitle").count() == 1


# Reader Lab layout checks
@pytest.mark.parametrize("active", [True, False])
def test_reader_lab_header_and_index(browser, active):
    """Exercise the actual masthead and index, including wrapping and no scripts."""
    sizes = [(1505,882),(1366,768),(1141,768),(1024,768),(900,390),(820,900),(790,880),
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
              return [Math.abs(mast.bottom-title.bottom),line("header .mast"),line(".rail-title"),
                      main.right<=rail.left, rail.right<=innerWidth+0.5, rail.bottom<=innerHeight+0.5,
                      document.documentElement.scrollWidth<=innerWidth, Math.abs(mast.left-main.left)<1];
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


def test_every_browser_sum_and_mask(browser):
    """All combinations at two top depths against the symbolic Python result."""
    from fractions import Fraction as F
    import sys
    sys.path.insert(0, str(ROOT / "src/python"))
    import reference as r
    inputs, expected = [], []
    for h in (2,3):
        for a in r.addresses(h):
            for den in (2,8):
                inputs.append(dict(h=h,den=den,panel=a.panel,k=a.k,i=a.i,j=a.j))
                bounds = [r.pool(h,a,order,den==8).bounds() for order in ("AB","BA")]
                expected.append([[int(x*1536) for x in b] for b in bounds])
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        page.goto((ROOT / "dashboard.html").as_uri())
        results = page.evaluate("""inputs => inputs.map(s => {
          const x=experiment.result(s); return [x.ab,x.ba];
        })""",inputs)
        assert len(results) == 1020 and results == expected
        sites = [dict(h=3,n=n,site=i+1,d=d)
                 for n in range(1,17) for i in range(n) for d in range(4,7)]
        results = page.evaluate("ss=>ss.map(s=>experiment.masks(s))", sites)
        for s,reply in zip(sites,results,strict=True):
            n, h, d = s["n"], s["h"], s["d"]
            sums = []
            for m, row in zip(r.masks(n),reply["rows"],strict=True):
                assert m == {i for i,x in enumerate(row["raised"]) if x}
                assert r.reference(h,n,len(m)) == F(row["F"],1536)
                expected_diff = d-3 if s["site"]-1 in m else 64*d-192
                assert row["residual"] == row["F"]-row["S"] == expected_diff
                sums.append(F(row["S"],1536))
            assert r.identify(h,n,sums)+1 == reply["position"] == s["site"]


def test_shared_picture():
    svg = (ROOT/"visualizations/strips.svg").read_text().strip()
    assert (ROOT/"dashboard.html").read_text().count(svg) == 1
    assert "(visualizations/strips.svg)" in (ROOT/"README.md").read_text()


def test_threshold_limits_and_counts(browser):
    """Exact decisions and the ten per-word weights, including both recipes."""
    from fractions import Fraction as F
    from math import lcm
    import sys
    sys.path.insert(0, str(ROOT / "src/python"))
    import flags
    inputs = [
        ("1/8","0"), ("1/8","43/3072"), ("1/8","0.01399"), ("1/4","0"),
        ("0.233","0"), ("0.234","0"), ("1/3","0"), ("0.4","0"),
        ("1/2","0"), ("0.0000000000000000000001","1/96"),
        ("0.2330890740341175123456","1/987654321"),
    ]
    inputs.extend((str(p), "0") for p in sorted({
        F(a,b) for b in range(2,32) for a in range(1,b//2+1)
    }))
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        page.goto((ROOT / "dashboard.html").as_uri())
        results = page.evaluate("""xs=>xs.map(([p,e])=>{
          const u = experiment.threshold(p,e);
          return [String(u.t),String(u.gap),u.safe,u.counts,String(u.total),String(u.midpoint)];
        })""",inputs)
        for (mass,error),(target,gap,safe,counts,total,midpoint) in zip(inputs,results,strict=True):
            p = F(mass)
            t,g,guarantee = flags.parameters(p,F(error))
            assert (F(target),F(gap),safe) == (t,g,guarantee)
            assert F(midpoint) == (p**3+F(1,6)+t+F(1,8))/2
            atoms = flags.flags(p)
            assert int(total) == lcm(*(w.denominator for w in atoms.values()))
            for word,weight in atoms.items():
                assert F(int(counts[3-word.count(0)][word.count(2)]),int(total)) == weight


def test_scale_moves_and_resets(browser):
    for live in [False, True]:
        with browser.new_context(offline=True, java_script_enabled=live) as ctx:
            page = ctx.new_page()
            errors = []
            page.on("pageerror",lambda exc: errors.append(exc))
            page.goto((ROOT / "dashboard.html").as_uri()+"#scale")
            text = lambda name: page.locator("#"+name).inner_text()
            assert text("squares") == "576" and "35/192" in text("scaleProof")
            assert page.locator(".weights td:not(:empty)").all_text_contents() == [
                "48","49","47","0","23","2","24","12","1","33"]
            if not live:
                assert not page.locator("#leftCut").is_visible()
                continue
            page.locator('[data-mass="0.233"]').click()
            assert "Guaranteed" in text("safeDecision")
            page.locator('[data-mass="0.234"]').click()
            assert "No guarantee" in text("safeDecision")
            page.locator('[data-error="43/3072"]').click()
            assert "475/3072" in text("safeDecision")
            page.locator("#allowance").fill("0")
            assert "Guaranteed" in text("safeDecision")
            assert "259/1536" in text("scaleProof") and "9/64" in text("scaleProof")
            page.locator("#allowance").fill("1/8")
            assert "above the graph" in text("safeDecision")
            for field,value in [("allowance","-1"),("leftCut","2/3"),("leftCut","1/0"),("leftCut","")]:
                page.locator("#"+field).fill(value)
                assert not page.locator("#wordTable").is_visible()
                assert page.locator("#"+field).get_attribute("aria-invalid") == "true"
            page.locator('[data-mass="1/4"]').click()
            assert page.locator("#wordTable").is_visible()
            page.locator("#leftCut").fill("0.0000000000000000000001")
            for w in (1366,760,390,280):
                page.set_viewport_size({"width":w,"height":700})
                assert page.evaluate("document.documentElement.scrollWidth<=innerWidth")
            page.locator(".rail .reset").click()
            assert text("squares") == "576" and "Only AB" in text("decision")
            assert not errors


def test_all_thirteen_lines(browser):
    """An incidence check independent of the browser's base-three arithmetic."""
    from itertools import product
    choices = {(a,b,c) for a,b,c in product(range(3),repeat=3)
               if next((v for v in (a,b,c) if v),0)==1}
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri()+"#lines")
        assert page.locator(".plane .onLine").count()==3
        assert page.locator("#thirdLine option").count()==len(choices)==13
        values = set(page.locator("#thirdLine option").evaluate_all("xs=>xs.map(x=>+x.value)"))
        assert values == {a+3*b+9*c for a,b,c in choices}
        accepted = []
        for a,b,c in sorted(choices):
            v = a+3*b+9*c
            page.locator("#thirdLine").select_option(str(v))
            case = page.evaluate("n=>experiment.lineTest(n)",v)
            assert case["sum"] == 3+bool(b)
            assert case["xz"] == 1+(b==c==0)
            assert case["yz"] == 1+(a==b==0)
            assert case["rz"] == int(a==b)
            assert case["aux"] == 1+(b==0)
            assert case["inPlane"]==sorted({(i*a)%3+9*((i*c)%3) for i in range(3) if not i*b%3})
            assert page.locator(".plane .onLine").count()==len(case["inPlane"])
            assert ("Pass." in page.locator("#lineAnswer").inner_text())==case["valid"]
            if case["valid"]:
                accepted.append((a,b,c))
        assert accepted==[(1,0,1),(1,0,2)]
        page.locator("#outside").click()
        assert "11/12" in page.locator("#lineAnswer").inner_text()
        page.locator("#repeatLine").click()
        assert "a pair" in page.locator("#lineAnswer").inner_text()
        page.locator("#tilt").click()
        assert "5/6" in page.locator("#lineAnswer").inner_text()
        page.go_back()
        assert page.locator("#thirdLine").input_value()=="1"
        page.locator(".rail .reset").click()
        assert page.locator("#thirdLine").input_value()=="10"
