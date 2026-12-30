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


@pytest.fixture
def lab(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        problems=[]
        page.set_default_timeout(5000)
        page.on("pageerror",lambda e:problems.append(str(e)))
        page.on("request",lambda r:problems.append(r.url) if not r.url.startswith("file:") else None)
        page.goto((ROOT/"dashboard.html").as_uri())
        assert page.locator("html.ready").count()==1
        yield page
        assert not problems


def test_first_match_and_navigation(lab):
    from math import sqrt
    p=lab
    assert p.inner_text("#opening-d")==f"{sqrt(2-sqrt(2)):.6f}"
    assert p.inner_text("#opening-f")==f"{1/sqrt(2):.6f}"
    p.click("[data-opening=sine]")
    assert p.inner_text("#opening-f")=="0.876029"
    assert p.locator("#bars rect").count()==9
    p.click(".paths-in a[href='#copies']")
    p.click("#larger")
    p.click(".rail a[href='#match']")
    p.click("[data-match=new]")
    assert "0.948683" in p.inner_text("#match-answer")
    for action,top,n,weights in [
            (p.go_back,"0.876029","4096","4/5, 3/5"),
            (p.go_back,"0.876029","4096","4/5, 3/5"),
            (p.go_back,"0.876029","256","4/5, 3/5"),
            (p.go_back,"0.876029","256","4/5, 3/5"),
            (p.go_back,"0.707107","256","4/5, 3/5"),
            (p.go_forward,"0.876029","256","4/5, 3/5")]:
        action()
        assert p.inner_text("#opening-f")==top
        assert p.input_value("#size")==n
        assert p.input_value("#weights")==weights
    p.reload()
    assert p.inner_text("#opening-f")=="0.876029"
    p.click(".rail .reset")
    assert p.inner_text("#opening-f")=="0.707107"


def test_joint_decision(lab):
    from math import asin,pi,sqrt
    p=lab
    assert "0.196335" in p.inner_text("#biased")
    assert p.inner_text("#bound")=="0.241887" and "open" in p.text_content("#decision")
    p.click("#larger")
    assert "0.150542" in p.inner_text("#biased")
    assert p.inner_text("#bound")=="0.187080" and p.text_content("#decision")=="Within tolerance"
    p.select_option("#size","65536")
    assert p.text_content("#d2")=="0.151735" and p.text_content("#d3")=="0.238177"
    p.select_option("#shape","flat")
    p.select_option("#columns","1")
    d=sqrt(2-2/sqrt(3))
    assert p.text_content("#d3")==f"{d:.6f}"
    assert p.inner_text("#bound")==f"{asin(d/2)/pi:.6f}"
    p.select_option("#tolerance","0.30")
    assert float(p.locator("#cut").get_attribute("d")[1:].split()[0])<310
    p.select_option("#size","16")
    p.select_option("#shape","shell")
    row=(ROOT/"tests/data/shells.csv").read_text().splitlines()[1].split(",")
    for q,col in [(2,3),(3,4)]:
        assert p.text_content(f"#d{q}")==f"{float(row[col]):.6f}"
    p.select_option("#shape","harmonic")
    w=[1/sqrt(i) for i in range(1,17)]
    f=sum(x*w[i//3] for i,x in enumerate(w))/sqrt(3)/sum(x*x for x in w)
    assert p.text_content("#d3")==f"{sqrt(2-2*f):.6f}"
    p.click("[data-reset=copy]")
    assert p.inner_text("#bound")=="0.241887"


def test_labelled_match(lab):
    from math import sqrt
    p=lab
    assert p.locator("#rows tr:nth-child(2) td:nth-child(3)").inner_text()=="B1 0.519615"
    assert p.inner_text("#match-answer").endswith(f"{2-sqrt(3):.6f}")
    p.click("[data-match=tie]")
    assert "A2 and B1 tie" in p.inner_text("#swap")
    p.click("[data-match=equal]")
    assert f"{28/(25*sqrt(2)):.6f}" in p.inner_text("#match-answer")
    p.click("[data-match=bad]")
    assert "negative" in p.inner_text("#match-error") and not p.is_visible("#matches")
    p.fill("#weights","1")
    p.fill("#input-areas","1/4, 3/4, 0")
    p.fill("#areas","0.75, .25")
    p.press("#areas","Enter")
    assert p.is_visible("#matches") and p.locator("#rows tr").count()==3
    assert "distance 0.000000" in p.inner_text("#match-answer")
    p.fill("#weights","0, 0, 0, 1")
    p.fill("#input-areas","0, 0, 0, 1")
    assert p.locator("#rows tr").count()==16
    assert "A1" in p.inner_text("#order")
    for invalid in ["1/0","1e999,1","0.1","1,","1,0,0,0,0","NaN","1e-999,1","1/2/2","0x1","-1, 2",""]:
        p.fill("#areas",invalid)
        assert p.is_visible("#match-error") and not p.is_visible("#matches"), invalid
    p.click("[data-reset=match]")
    assert p.is_visible("#matches")
    p.fill("#weights","0.8, 0.8")
    assert "squared sides" in p.inner_text("#match-error")
    p.click(".rail .reset")
    assert p.input_value("#weights")=="4/5, 3/5" and p.is_visible("#matches")


def test_allocation_and_completion(lab):
    from math import log,pi
    p=lab
    v=.75*(1+pi/1024*log(3))
    assert p.inner_text("#xa")==f"{v:.6f}"
    assert p.inner_text("#da")==f"{v-.75*(pi/512)**2*log(3):.6f}"
    assert "0.791198" in p.inner_text("#proposal")
    p.click("#rare")
    assert "Rejected" in p.inner_text("#warning")
    assert p.locator("#trial-a").get_attribute("width")=="0"
    assert float(p.inner_text("#db"))>0
    p.click("#halves")
    assert p.inner_text("#xa")==p.inner_text("#db")=="0.500000"
    p.click("[data-reset=alloc]")
    p.click("#crest")
    assert p.inner_text("#xa")=="0.750000" and p.inner_text("#da")!="0.750000"
    p.click("#edge")
    assert p.inner_text("#xa")==p.inner_text("#da")=="0.750000"
    p.press("#position","ArrowLeft")
    assert "t = 509.75" in p.inner_text("#cap-rule")
    p.click("#taper")
    assert "D = 1.5" in p.inner_text("#cap-rule")
    assert p.inner_text("#xa")=="0.999015" and p.inner_text("#da")=="0.999045"
    p.fill("#minor","0")
    assert p.is_visible("#alloc-error") and not p.is_visible("#allocation-output")
    p.click("[data-reset=alloc]")
    p.fill("#minor","1/3")
    p.press("#minor","Enter")
    assert "0.636514" in p.inner_text("#h-values")
    assert p.locator("#added span").all_text_contents()==[f"{x:.6f}" for x in (1/6,1/12,1/3,1/6)]
    p.click("#excess")
    assert "column" in p.inner_text("#cell-error") and not p.is_visible("#cell-output")
    p.click("#filled")
    assert "Add nothing" in p.inner_text("#completion")
    p.fill("#m01","1/4")
    assert "row" in p.inner_text("#cell-error")
    p.click("[data-reset=cells]")
    p.fill("#m00","1/4")
    p.press("#m00","Enter")
    assert p.locator("#completed span").first.inner_text()=="0.625000"
    p.click(".rail .reset")
    assert p.input_value("#minor")=="1/4"
    p.go_back()
    assert p.input_value("#minor")=="1/3"
    assert p.locator("#completed span").first.inner_text()=="0.625000"


def test_equal_entropy(lab):
    p=lab
    assert "0.108523" in p.inner_text("#gap-answer")
    p.click("#balance")
    assert abs(float(p.input_value("#major"))-.772907804781)<1e-11
    assert "below" in p.inner_text("#gap-answer") and "0.110220" in p.inner_text("#gap-answer")
    assert float(p.inner_text("#first").split()[-1])>0
    p.press("#major","Home")
    assert p.inner_text("#first").endswith("0.000000")
    p.press("#major","End")
    assert "target entropy 0.000000" in p.inner_text("#entropy")
    p.click("[data-reset=gap]")
    assert "0.108523" in p.inner_text("#gap-answer")


@pytest.mark.parametrize("mode",["disabled","interrupted","active"])
def test_fallback_and_print(browser,mode):
    import io
    from pypdf import PdfReader
    with browser.new_context(offline=True,java_script_enabled=mode!="disabled") as ctx:
        p=ctx.new_page()
        if mode=="interrupted":
            p.add_init_script("window.structuredClone = () => {throw new Error('interrupted startup')}")
        p.goto((ROOT/"dashboard.html").as_uri())
        assert p.is_visible("#larger")==(mode=="active")
        for selector,expected in {"#opening-f":"0.707107","#bound":"0.241887","#rows":"0.160000",
                    "#h-values":"0.736562","#xa":"0.752528","#da":"0.752497",
                    "#completion":"0.666667","#gap-answer":"0.108523"}.items():
            assert expected in p.inner_text(selector)
        p.emulate_media(media="print")
        assert not p.locator(".rail").is_visible()
        assert not p.locator("#position").is_visible()
        pdf=PdfReader(io.BytesIO(p.pdf(prefer_css_page_size=True)))
        doc=" ".join(page.extract_text() for page in pdf.pages)
        for word in ("0.187080","0.752528","0.110220","0.666667","0.241887"):
            assert word in doc
        assert all(len(page.extract_text().strip())>200 for page in pdf.pages)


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

def test_exact_rounding_and_power_comparison(lab):
    p=lab
    p.click("[data-match=difficult]")
    assert "A2 and B1 tie at 0.268800" in p.inner_text("#swap")
    assert "A2" in p.locator("#rows tr").nth(1).locator("td").nth(2).inner_text()
    assert "0.109333" in p.inner_text("#power-answer")
    assert "0.000250" in p.inner_text("#bias-answer")
    p.select_option("#slots","4096")
    assert "0.042392" in p.inner_text("#power-answer")
    assert "0.053858" in p.inner_text("#power-answer")
    p.select_option("#slots","16")
    p.select_option("#bias","0.00001")
    assert "ratio 4.0000" in p.inner_text("#bias-answer")
    p.click("[data-reset=powers]")
    assert p.input_value("#bias")=="0.001"
    p.go_back()
    assert p.input_value("#bias")=="0.00001"
