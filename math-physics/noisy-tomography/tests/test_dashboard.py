import os
from fractions import Fraction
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



@pytest.fixture
def lab(browser):
    with browser.new_context(offline=True, viewport={"width":1280, "height":900}) as ctx:
        p=ctx.new_page()
        p.set_default_timeout(4000)
        errors=[]
        p.on("pageerror",lambda err: errors.append(str(err)))
        p.on("request",lambda req: errors.append(req.url) if not req.url.startswith("file:") else None)
        p.goto((ROOT/"dashboard.html").as_uri())
        assert p.locator("html.ready").count()==1
        yield p
        assert errors==[]


def test_swap_navigation_and_reset(lab):
    p=lab
    p.click("#ten")
    assert p.text_content("#readA").split()==["A","29.95"]
    assert "×200" in p.inner_text("#gain")
    p.click("#flip")
    assert p.text_content("#gapA")=="1/10" and p.text_content("#fitA")=="10"
    p.click(".paths-in a:first-child")
    p.go_back()
    assert p.text_content("#fitA")=="10"
    p.go_back()
    assert p.text_content("#fitA")=="20"
    p.go_forward()
    assert p.text_content("#fitA")=="10"
    p.reload()
    assert p.text_content("#fitA")=="10"
    p.locator("#scale").press("ArrowRight")
    assert "×242" in p.inner_text("#gain")
    p.click(".rail .reset")
    assert p.input_value("#scale")=="1" and p.text_content("#fitA")=="2"


def test_dial_halves_and_correction(lab):
    p=lab
    assert "7/6" in p.inner_text("#shortcut")
    p.click("#next")
    assert "P = -3/2" in p.inner_text("#entries") and "Move right" in p.inner_text("#decision")
    assert p.locator("#retained").get_attribute("d")=="M180 14H352"
    p.click("#next")
    assert "44/23" in p.inner_text("#decision") and "(5/2, 15/4]" in p.inner_text("#bracket")
    p.click("#prev")
    assert "(5/2, 5]" in p.inner_text("#bracket")
    p.click("#forty")
    assert "0.64957196" in p.inner_text("#trial")
    p.click("#one")
    assert "Last eigenvalues" in p.inner_text("#eig")
    p.click("#more"); p.click("#longer")
    assert "step 526" in p.inner_text("#record") and "0.64957196" in p.inner_text("#table")
    assert "0.64957196" in p.inner_text("#pure")
    p.click("#backStep")
    assert "step 525" in p.inner_text("#record")
    p.select_option("#lam","2")
    assert "step 0" in p.inner_text("#record") and "≤ 2" in p.inner_text("#record")
    p.click("#defaultIter")
    p.click('[data-raw="1"]')
    p.click("#next");p.click("#next")
    assert " = m. Keep left" in p.inner_text("#decision")
    assert "(2, 0, 1)" in p.inner_text("#trial")
    p.click('[data-raw="2"]')
    assert "3 + 1 = 4" in p.inner_text("#shortcut")
    p.click('[data-raw="3"]')
    assert "zero or negative" in p.inner_text("#shortcut")
    assert "-0.33333333" in p.inner_text("#trial")
    p.click("#forty")
    p.click("#rewind")
    assert "(0, 1]" in p.inner_text("#bracket")


def test_fresh_inputs_and_invalid_cases(lab):
    p=lab
    for i,x in enumerate(("11.875","47/4","12")):
        p.fill("#raw"+str(i),x)
    assert "8 + 4 = 12" in p.inner_text("#shortcut")
    p.click("#forty")
    # Twelve is not a grid point for U = 13. The trial is approximate.
    bracket=p.inner_text("#bracket").split("(")[1].split("]")[0]
    low,top=map(Fraction,bracket.split(", "))
    assert low<12<=top and top-low==Fraction(13,2**40)
    a,c,b=map(float,p.inner_text("#trial").split("≈ (")[1].split(")")[0].split(", "))
    assert (a,b)==(8,4) and -1e-9<c<0
    for x in ("3/0","101","2e-3","--2","","1.2345678","2/1000000"):
        p.fill("#raw2",x)
        assert p.is_hidden("#dialResult") and p.is_disabled("#next") and p.is_disabled("#one")
        assert "invalid" in p.inner_text("#shortcut")
    p.fill("#raw2","13")
    assert "nonzero" in p.inner_text("#shortcut")
    p.click("#one")
    p.fill("#raw2","12")
    assert "step 0" in p.inner_text("#record")
    p.fill("#raw2","9")
    p.press("#raw2","Tab")
    p.fill("#raw2","7")
    p.go_back()
    assert p.input_value("#raw2")=="9"
    p.fill("#raw2","8")
    p.go_back()
    assert p.input_value("#raw2")=="9"


def test_reports_before_truth_and_edited_crossing(lab):
    p=lab
    assert "(2, 81/128, 32/9)" in p.inner_text("#estimates")
    assert p.inner_text("#audit")=="" and p.is_hidden("#audit")
    p.click("#reveal")
    assert "0.00049" in p.inner_text("#audit")
    p.fill("#report1","191")
    assert p.is_hidden("#audit") and "9/8" in p.inner_text("#crossing")
    p.click("#reveal")
    assert "violate" in p.inner_text("#audit")
    p.click("#originalRanks")
    p.fill("#report3","190")
    assert p.is_disabled("#send") and "No H" in p.inner_text("#crossing")
    p.fill("#report3","532")
    assert "whole thousandths" in p.inner_text("#crossing")
    p.click("#originalRanks")
    p.select_option("#which","2")
    assert "k = 1" in p.inner_text("#crossing")
    p.click("#eraseCross")
    assert p.is_disabled("#send")
    p.click("#originalRanks")
    p.click("#send")
    assert p.url.endswith("#dial")
    assert [p.input_value("#raw"+str(i)) for i in range(3)]==["2","81/128","32/9"]
    p.click("#forty")
    assert "0.47388637" in p.inner_text("#trial")
    p.click("#eraseCross")
    assert "0.47388637" in p.inner_text("#trial")
    p.click(".rail .reset")
    assert p.input_value("#raw2")=="4" and p.is_enabled("#send")


def test_equality_and_numeric_guard(lab):
    p=lab
    assert "finite search" in p.inner_text("#boundary")
    assert "0.161337" in p.inner_text("#cutoff")
    p.click("#equal")
    assert "exactly" in p.inner_text("#boundary") and p.is_disabled("#epsilon")
    p.select_option("#factor","3")
    assert "exactly" in p.inner_text("#boundary")
    p.click("#tooLoud")
    assert "finite search" in p.inner_text("#boundary")
    p.select_option("#factor","2")
    assert "No universal" in p.inner_text("#boundary")
    p.fill("#epsilon","0.08066864")
    assert "Too close" in p.inner_text("#boundary")
    p.fill("#epsilon","0."+"0"*324+"1")
    assert "outside the numerical range" in p.inner_text("#boundary")
    p.fill("#epsilon","0")
    assert "One exact" in p.inner_text("#boundary")
    p.fill("#epsilon","-1")
    assert "Enter" in p.inner_text("#boundary")
    p.click("#noiseReset")
    assert p.input_value("#epsilon")=="0.03125"


def test_interval_table_cannot_be_rounded_or_truncated(lab):
    p=lab
    assert "Critical." in p.inner_text("#testPenalty")
    p.click("#changeUnits")
    assert "Below" in p.inner_text("#testPenalty")
    for row in (ROOT/"src/data/thresholds.tsv").read_text().splitlines()[1:]:
        g,units,low,high=row.split("\t")
        p.select_option("#modes",g)
        p.select_option("#unitsChoice",units)
        for x,expected in [(low,"Critical." if low=="1" else "Inside"),(high,"Above"),("0","Below")]:
            p.fill("#penalty",x)
            assert p.input_value("#penalty")==x
            assert expected in p.inner_text("#testPenalty")
        p.click("#safe")
        assert "Above" in p.inner_text("#testPenalty")
    p.fill("#penalty","1/0")
    assert "Enter" in p.inner_text("#testPenalty")
    p.click("#resetUnit")
    assert "Critical." in p.inner_text("#testPenalty")


@pytest.mark.parametrize("kind",["disabled","broken","print"])
def test_static_worksheet(browser,kind):
    with browser.new_context(offline=True,java_script_enabled=kind!="disabled") as ctx:
        p=ctx.new_page()
        if kind=="broken":
            # Simulate a lost arithmetic dependency during initialization.
            p.add_init_script("Object.defineProperty(window, 'BigInt', {value:undefined})")
        p.goto((ROOT/"dashboard.html").as_uri())
        if kind=="print":
            p.emulate_media(media="print")
        else:
            assert p.locator("html.ready").count()==0
        assert p.is_hidden("#flip") and p.is_hidden("#one") and p.is_hidden("#send")
        assert "29.95" in p.inner_text("#question")
        assert "44/23" in p.inner_text("#dial")
        assert "271, 324" in p.inner_text("#cuts")
        assert "countably many" in p.inner_text("#limit")
        assert p.is_visible("#guide h2")


def test_mobile_largest_fractions_and_keys(lab):
    p=lab
    p.set_viewport_size({"width":320,"height":640})
    for i,x in enumerate(("-111100/111113","111114/111119","999997/100003")):
        p.fill("#raw"+str(i),x)
    p.click("#forty")
    for _ in range(24):
        p.press("#next","Enter")
    assert p.is_disabled("#next") and "64 / 64" in p.inner_text("#depth")
    assert p.evaluate("document.documentElement.scrollWidth<=innerWidth")
    p.click("#rewind")
    assert not p.is_disabled("#next")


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
