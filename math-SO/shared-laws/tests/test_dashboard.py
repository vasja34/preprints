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


def opened(ctx):
    p=ctx.new_page()
    p.set_default_timeout(3500)
    p.goto((ROOT/"dashboard.html").as_uri())
    return p


def test_strip_trial_and_history(browser):
    with browser.new_context(offline=True) as ctx:
        p=opened(ctx)
        for n in range(1,16):
            p.select_option("#piece", str(n))
            assert p.inner_text("#answer")==f'{15%n} left. The strip says {"no" if 15%n else "yes"}. Oddness says {"yes" if n%2 else "no"}.'
            assert f"with {15%n} left" in p.locator("#strip svg").get_attribute("aria-label")
        p.click("#seven")
        assert "1 left" in p.inner_text("#answer")
        p.go_back()
        assert p.input_value("#piece")=="15"
        p.go_forward()
        assert p.input_value("#piece")=="7"
        p.click("#question .back")
        assert p.input_value("#piece")=="5"
        p.select_option("#d","5")
        assert "missed" in p.inner_text("#square")
        p.click("#solve")
        assert p.input_value("#u")=="3" and "accepted" in p.inner_text("#square")
        p.select_option("#u","0")
        assert "rejects" in p.inner_text("#square")
        p.select_option("#d","7")
        assert p.locator("#solve").is_disabled()
        p.select_option("#h","14")
        p.click("#solve")
        assert "accepted" in p.inner_text("#square")
        assert p.input_value("#u")=="2"


def test_separator(browser):
    from math import prod
    with browser.new_context(offline=True) as ctx:
        p=opened(ctx)
        p.click("#fresh")
        assert "remainder 6" in p.inner_text("#moving")
        p.select_option("#slope","4")
        assert "X = 2145 and Y = 8580" in p.inner_text("#moving")
        for d in range(1,32):
            p.select_option("#length",str(d))
            if d%2==0:
                assert "Blocked" in p.inner_text("#moving") and p.locator("#find").is_disabled()
            else:
                p.click("#find")
                t=int(p.input_value("#slope"))
                assert 0<=t<2*d and prod(t*t-c for c in (2,3,6,5,10))%(8*d)==0
                assert "Fit." in p.inner_text("#moving")
        p.select_option("#slope","61")
        assert str(prod(61**2-c for c in (2,3,6,5,10))) in p.inner_text("#moving")
        for t in range(32):
            p.select_option("#factor", str(t))
            assert "Total 3." in p.inner_text("#dots")
            mark4=prod(t*t-c for c in (2,3,6,5,10))**2//32
            assert str(mark4) in p.inner_text("#four") and mark4%4==2
            counts=[int(i[-1]) for i in p.locator("#dots tbody tr").last.locator("td").all_text_contents()[1:]]
            assert counts==([0,1,0,2,0] if t%2 else [1,0,1,0,1])
        p.click("#even")
        assert p.input_value("#factor")=="4"


def test_cost_profiles_orders(browser):
    from math import lcm
    with browser.new_context(offline=True) as ctx:
        p=opened(ctx)
        for n in range(1,20):
            p.select_option("#end",str(n))
            odds=set(range(1,n+1,2))
            kept={i for i in odds if not any(j>i and j%i==0 for j in odds)}
            rows=p.locator("#price tbody tr")
            assert rows.nth(0).locator("td").nth(1).inner_text()==str(int(n!=1))
            if n>1:
                assert str(lcm(*odds)) in rows.nth(0).inner_text()
            assert rows.nth(1).locator("td").nth(1).inner_text()==str(len(kept))
        p.click("#extend")
        assert p.input_value("#end")=="9"
        p.select_option("#a","5")
        assert "coincide" in p.inner_text("#joint")
        p.select_option("#c","11")
        assert "different setting" in p.inner_text("#joint")
        p.click("#unit")
        assert p.locator("#joint tbody tr").first.locator("td").all_text_contents()==["1","yes","yes","yes"]
        assert "Negate N(6)" in p.inner_text("#orders") and "Negate P(2)" in p.inner_text("#orders")
        p.click("#swap")
        assert "N(6)" in p.inner_text("#orders") and "Negate" not in p.inner_text("#orders")
        p.select_option("#s","3")
        p.select_option("#v","5")
        p.select_option("#t","1")
        p.select_option("#w","1")
        assert "Negate P(1)" in p.inner_text("#orders")
        p.click(".reset")
        assert "Source {6, 10}" in p.inner_text("#orders")
        assert p.input_value("#end")=="5" and p.input_value("#minimum")=="2"
        p.emulate_media(media="print")
        assert not p.locator(".reset").is_visible()
        assert all(p.locator("#"+k).is_visible() for k in ["answer","square","moving","dots","price","joint","orders"])


def test_static_and_failed_start(browser):
    for js in [False,True]:
        with browser.new_context(offline=True,java_script_enabled=js) as ctx:
            if js:
                ctx.add_init_script("history.replaceState=()=>{throw Error('initialization unavailable')}")
            p=opened(ctx)
            assert not p.locator("#seven").is_visible()
            assert not p.locator(".reset").is_visible()
            assert "4050" in p.inner_text("#four") and "check every target" in p.inner_text("#proof")
            assert "−1800" in p.inner_text("#moving")
            assert "three" in p.inner_text("#signs")
            assert "mark at 15" in p.inner_text("#price") and "two marks 3 and 5" in p.inner_text("#price")
            assert "2 divides 6 and 10" in p.inner_text("#orders")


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
