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


def test_box(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        errors=[]
        page.on("pageerror",lambda err:errors.append(str(err)))
        page.goto((ROOT/"dashboard.html").as_uri())
        assert (ROOT/"visualizations/drawing.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
        def get(sel):return page.locator("#"+sel)
        assert "−1" in get("answer").inner_text()
        get("patch").click()
        assert "empty" in get("answer").inner_text()
        get("flat").click()
        assert "passes" in get("answer").inner_text()
        page.go_back()
        assert "empty" in get("answer").inner_text()
        page.go_forward()
        assert get("v0").input_value()=="512"
        page.locator(".paths-in a").first.click()
        page.go_back()
        assert get("v0").input_value()=="512"
        page.locator(".rail .reset").click()
        assert get("v0").input_value()=="514"
        for i in range(8):
            orig=int(get(f"v{i}").input_value())
            get(f"v{i}").fill(str(orig+1))
            get(f"v{i}").press("Tab")
            assert ("Mass 0/" if i in (1,2,4,7) else "Mass −2/") in get("handtext").inner_text()
            get("example").click()
        for bad in ("", "4097","-1","2.5"):
            get("v4").fill(bad)
            get("v4").press("Tab")
            assert get("v4").input_value()=="576"
            assert "rejected" in get("handtext").inner_text()
        assert not errors


def test_all_prices(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        def get(sel):return page.locator("#"+sel)
        for mask in range(8):
            for i,name in enumerate("xyz"):
                get(name).set_checked(bool(mask & (4>>i)))
            best=8>>mask.bit_count()
            assert get("price").inner_text().endswith(f" {best}/32768")
            for paid in range(0,101,5):
                get("pay").evaluate("(n,p)=>{n.value=p;n.dispatchEvent(new Event('input'))}", paid)
                assert ("negative" in get("done").inner_text())==(paid<100)
                assert float(get("spent").inner_text().split()[2])==best*paid/100
                val=float(get("cells").inner_text().split()[2][:-1].replace("−","-"))
                assert val==(paid-100)/100
        page.locator(".rail .reset").click()
        assert "3.5" in get("cells").inner_text()


def test_noise_and_scales(browser):
    from statistics import NormalDist
    normal=NormalDist()
    a,c=normal.inv_cdf(3/8),normal.inv_cdf(9/16)
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        def get(sel):return page.locator("#"+sel)
        for b,word in (("difficult","fails"),("critical","close"),("easy","passes")):
            get(b).click()
            assert word in get("sign").inner_text()
        for digit in (980000,985000,990000,994000,996721,999000,999999):
            get("retain").evaluate("(n,p)=>{n.value=p;n.dispatchEvent(new Event('input'))}",digit)
            words=get("maxb").inner_text().split()
            m,b=float(words[3][:-1]),float(words[6][:-1])
            sd=(1-digit/1e6)**.5
            def value(v):
                return 16*normal.cdf((c-v)/sd)-24*normal.cdf(-v/sd)+8*normal.cdf((a-v)/sd)
            assert abs(b-value(m))<.00006
            assert all(value(i/1000)<b+.00006 for i in range(-250,301))
        assert "−384" in get("accuracy").inner_text()
        get("halves").press("ArrowRight")
        assert "−1536" in get("accuracy").inner_text()
        page.emulate_media(media="print")
        assert get("print1").is_visible()
        assert not get("pay").is_visible()


def test_static_and_failure(browser):
    with browser.new_context(offline=True,java_script_enabled=False) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        assert not page.locator("#pay").is_visible()
        assert page.locator("#print1").is_visible()
        assert "Impossible" in page.locator("#answer").inner_text()
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.add_init_script("history.replaceState=()=>{throw Error('injected failure')}")
        page.goto((ROOT/"dashboard.html").as_uri())
        assert page.locator("#print1").is_visible()
        assert not page.locator("#pay").is_visible()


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
