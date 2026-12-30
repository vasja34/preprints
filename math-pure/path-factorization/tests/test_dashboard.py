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


def test_three_faces(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        errors = []
        page.on("pageerror", lambda error: errors.append(str(error)))
        page.goto((ROOT/"dashboard.html").as_uri())
        answer = page.locator("#answer")
        select = page.locator("#mode")
        assert "strictly longer" in answer.inner_text()
        assert page.locator("#oneFace").get_attribute("fill") == "none"
        select.select_option("parity")
        assert page.locator("#faceLabel").text_content()=="filled"
        assert page.locator("#rankTime").text_content()=="1"
        select.select_option("independent")
        assert page.locator("#rankTime").text_content()=="2"
        assert page.locator("#oneTime").text_content()=="2"
        for nav in (lambda: page.locator(".paths-in a").first.click(),page.go_back,page.go_forward):
            nav()
            assert page.locator("#oneTime").text_content()=="2"
        page.go_back()
        page.go_back()
        assert page.locator("#rankTime").text_content()=="1"
        page.locator(".rail .reset").click()
        assert "strictly longer" in answer.inner_text()
        assert not errors
        assert (ROOT/"visualizations/triangle.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()


def test_free_table(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri()+"#table")
        for tag in range(16):
            rule = f"{tag:04b}"
            for i,b in enumerate(rule):
                button = page.locator("#b"+str(i))
                if button.inner_text()!=b:
                    button.click()
                assert button.get_attribute("aria-pressed")==str(b=="1").lower()
            msg = page.locator("#truth").inner_text()
            assert msg.startswith(rule)
            assert ("keeps both" in msg)==(tag in (0,6,9,15))
            for axis,label in enumerate("uv"):
                counts = [sum(x=="1" and f"{j:02b}"[axis]==str(bit) for j,x in enumerate(rule))
                          for bit in range(2)]
                assert page.locator("#"+label+"Count").inner_text() == (
                    f"D = 1 occurs in {counts[0]}/4 with {label.upper()} = 0 and {counts[1]}/4 with {label.upper()} = 1.")
        page.locator("#break").click()
        assert "both U and V" in page.locator("#truth").inner_text()


def test_witnesses_and_ranks(browser):
    from decimal import Decimal
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri()+"#branch")
        def get(name):
            return page.locator("#"+name)
        get("six").click()
        assert "no positive" in get("lower").inner_text()
        assert "0.0024" in get("upper").inner_text()
        get("seven").click()
        assert "0.0001125" in get("lower").inner_text()
        assert "508" in get("extra").inner_text()
        get("reveal").click()
        assert "independent of m" in get("extra").inner_text()
        def run(data):
            page.evaluate("""d=>{for(const [id,v] of Object.entries(d)){
              const a=document.getElementById(id); a.value=v; a.dispatchEvent(new Event('input'));
            }}""",data)
        for k in (25,31,41,42,43,50):
            for m in (2,5,6,7,8,12):
                run(dict(m=m,k=k))
                gain = Decimal("0.48") / 2**m * ((Decimal("0.50")-Decimal(k)/100)*m/2-Decimal("0.25"))
                msg = get("lower").inner_text()
                if k>42:
                    assert "other construction" in msg
                elif gain<=0:
                    assert "no positive" in msg
                else:
                    assert f"{gain.normalize():f}." in msg
        for y in range(9):
            for a in (-1,0,1):
                for b in (-1,0,1):
                    run(dict(yy=y,ey=a,ep=b))
                    assert ("Keep" in get("decision").inner_text()) == (2*(y+a)>=8+b)
        for btn,expected in (("far","3/8 < 7/8"),("near","5/8 ≥ 9/8"),("tie","4/8 ≥ 8/8")):
            get(btn).click()
            assert expected in get("decision").inner_text()
        page.emulate_media(media="print")
        assert not get("mode").is_visible()
        assert get("print1").is_visible()
        assert get("decision").is_visible()


def test_no_scripts(browser):
    with browser.new_context(offline=True, java_script_enabled=False) as ctx:
        page = ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        assert not page.locator("#mode").is_visible()
        assert page.locator("#print1").is_visible()
        assert "strictly longer" in page.locator("#answer").inner_text()
        assert "0.0001125" in page.locator("#lower").inner_text()
        assert "5/8 ≥ 9/8" in page.locator("#decision").inner_text()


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
