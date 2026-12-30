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


DASHBOARD = (ROOT / "dashboard.html").as_uri()


@pytest.fixture
def page(browser):
    with browser.new_context(offline=True) as ctx:
        p = ctx.new_page()
        errors = []
        p.on("pageerror", lambda e: errors.append(str(e)))
        p.on("console", lambda m: errors.append(m.text) if m.type in {"warning","error"} else None)
        p.on("request", lambda r: errors.append(r.url) if not r.url.startswith("file:") else None)
        p.goto(DASHBOARD)
        assert p.locator("html.ready").count() == 1
        yield p
        assert not errors


def press(p, name):
    p.locator(f'[data-action="{name}"]').click(timeout=3200)


def test_ticket_counts_and_history(page):
    p = page
    assert p.locator("#chance0").text_content() == "3/64"
    assert p.locator("#chance1").text_content() == "1/64"
    assert (ROOT/"visualizations/tickets.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
    press(p, "fair")
    assert [p.locator("#chance"+str(j)).text_content() for j in (0,1)] == ["8/64"]*2
    p.locator(".paths-in a").first.click()
    assert p.url.endswith("#pairs")
    p.select_option("#level","4")
    assert "0 of 256" in p.inner_text("#pairScan")
    p.locator('.rail a[href="#ranks"]').click()
    press(p,"changeB")
    assert "Mixed 0" in p.inner_text("#readings")
    p.go_back()
    assert p.input_value("#slot1") == "5"
    p.go_back()
    assert p.url.endswith("#pairs") and p.input_value("#level")=="4"
    p.go_back()
    assert p.input_value("#level")=="8" and p.input_value("#coin")=="2"
    p.go_back()
    assert p.url==DASHBOARD and p.input_value("#coin")=="2"
    p.go_back()
    assert p.input_value("#coin")=="1" and p.text_content("#chance0")=="3/64"
    p.go_forward()
    assert p.text_content("#chance0")=="8/64"
    p.reload()
    assert p.input_value("#coin")=="2"
    p.locator(".rail .reset").click()
    p.select_option("#start","7")
    p.select_option("#end","2")
    press(p,"tick")
    assert p.input_value("#start")=="0" and p.text_content("#trip0")=="000→011"
    assert p.text_content("#chance0")=="3/64"
    p.locator("#question [data-action=reset]").press("Enter")
    assert p.text_content("#trip0")=="000→101"


def test_full_scans_and_changing_trip(page):
    p = page
    assert "384 of 4096" in p.inner_text("#pairScan") and "0 of 64" in p.inner_text("#pairScan")
    assert "8 → 0" in p.inner_text("#together")
    press(p,"second")
    p.select_option("#twoCoin","1")
    assert "3 → 0" in p.inner_text("#together")
    p.select_option("#pj","1")
    p.select_option("#pb","2")
    assert "3 → 9" in p.inner_text("#together")
    p.select_option("#level","4")
    assert max(int(p.input_value("#"+i)) for i in ("pi","pa","pj","pb")) < 4
    assert "32 of 4096" in p.inner_text("#mapScan")
    assert "Different products" in p.inner_text("#arrays")
    p.select_option("#map","F")
    assert "Products tie" in p.inner_text("#arrays")
    assert "384 of 4096" in p.inner_text("#mapScan")
    for m in "IDMUT":
        p.select_option("#map",m)
        assert "0 of 4096" in p.inner_text("#mapScan")
        assert ("Excluded" in p.inner_text("#mapScan")) == (m=="T")
    p.select_option("#column","0")
    assert "T(0000)" in p.inner_text("#arrays")


def test_carries_and_window_order(page):
    p=page
    for pref in range(4):
        p.select_option("#prefix",str(pref))
        press(p,"next")
        assert "Step 1 of" in p.inner_text("#route")
        press(p,"prev")
        press(p,"finish")
        expect = list(range(8))
        i = pref*2
        expect[i],expect[i+1] = i+1,i
        assert p.locator("#route .strip b").all_text_contents()==[f"{x:03b}" for x in expect]
    p.select_option("#board","9")
    p.select_option("#follow","6")
    press(p,"finish")
    assert p.locator("#route tbody tr td code").all_text_contents()==["20","22","00"]
    assert p.locator("#route .strip b").all_text_contents()==["10","01","02","20","11","12","00","21","22"]
    p.select_option("#follow","8")
    p.select_option("#board","8")
    assert p.input_value("#follow")=="0"


def test_ranks_and_four_boxes(page):
    from math import erfc, log, sqrt
    p = page
    assert "0.05164037" in p.inner_text("#readings")
    assert "0.12182127" in p.inner_text("#readings")
    assert "Mixed 1/8" in p.inner_text("#readings")
    press(p,"changeB")
    assert "Mixed 0" in p.inner_text("#readings") and "Uniform 1/8" in p.inner_text("#readings")
    for m in (2,3,8,9):
        p.select_option("#size",str(m))
        for i, val in enumerate([1,1,0,0]):
            p.select_option("#slot"+str(i),str(val))
        for t in (0,1,2):
            p.select_option("#threshold",str(t))
            readings=p.inner_text("#readings")
            for s in (1,2):
                cells=[1]*s + ([m-s] if s<m else [])
                entropy=-sum(n/m*log(n/m) for n in cells)
                assert f"{erfc(t/sqrt(2*entropy))/2:.8f}" in readings
            assert ("No rank decoder" in readings)==(m==2 or t==0)
            # The lower eight-word instrument deliberately keeps its own threshold.
            assert "high, high, low, low" in p.inner_text("#bucket")
            assert "same rank" not in p.inner_text("#bucket")
    p.select_option("#threshold","1")
    p.select_option("#prime","7")
    for key in ("ai","bj","ij","ab"):
        p.select_option("#omit",key)
        assert "Hiding "+key in p.inner_text("#omission")
    for i,x in enumerate("2727"):
        p.select_option("#slot"+str(i),x)
    assert "Identity 1" in p.inner_text("#readings")
    p.select_option("#slot3","2")
    assert "Uniform 1/9" in p.inner_text("#readings")
    assert "12 boxes" in p.inner_text("#bucket")
    for m in "IDMUFHB":
        p.select_option("#rankMap",m)
        assert ("one common product" in p.inner_text("#bucket"))==(m in "IDMU")


def test_hidden_and_trap(page):
    p=page
    for i,name in enumerate(["Identity","Dephasing","Mixed","Uniform"]):
        p.evaluate(f"Math.random = () => {(i+.5)/4}")
        press(p,"deal")
        assert "revealed" not in p.inner_text("#fork")
        press(p,"first")
        press(p,"left" if i<2 else "right")
        assert "Under the promise — "+name+"." in p.inner_text("#fork") or (
            "Under the promise — "+name+"\n" in p.inner_text("#fork"))
        press(p,"reveal")
        assert "Device revealed — "+name in p.inner_text("#fork")
    press(p,"trap")
    press(p,"first")
    press(p,"right")
    assert "Under the promise — Mixed" in p.inner_text("#fork")
    press(p,"left")
    assert "No listed" in p.inner_text("#fork")
    assert "All three entries are known" in p.inner_text("#fork")
    assert "other branch" not in p.inner_text("#fork")
    press(p,"reveal")
    assert "Fair flip" in p.inner_text("#fork")


def test_binary_twin_and_reset(page):
    p = page
    assert "14 reads · 6" in p.inner_text("#coverage")
    assert "0101" in p.inner_text("#coverage") and "1/4" in p.inner_text("#coverage")
    press(p,"seven")
    assert "Minimum" in p.inner_text("#coverage")
    for i,q in enumerate(("0100","0101","0110","0111","1100","1111","1101")):
        p.uncheck("#q"+q)
        assert "Missed groups — "+str(i+1) in p.inner_text("#coverage")
        p.check("#q"+q)
    press(p,"sheet")
    assert "Missed groups — 3" in p.inner_text("#coverage")
    p.uncheck("#q1010")
    p.check("#q0110")
    assert "Minimum" in p.inner_text("#coverage")
    press(p,"clear")
    assert p.locator(".groups input:checked").count()==0
    p.go_back()
    assert p.locator(".groups input:checked").count()==7 and "Minimum" in p.inner_text("#coverage")
    p.locator(".rail .reset").press("Enter")
    assert p.locator(".groups input:checked").count()==14


def test_boundary_and_print(page):
    p=page
    assert "Separate coins retain 1/4" in p.inner_text("#share")
    p.select_option("#w2","1")
    assert "Separate coins retain 1/2" in p.inner_text("#share")
    for power, match in [(0,"Exact passage"),(20,"Outside"),(26,"Stability bound applies")]:
        p.select_option("#lambda",str(power))
        assert match in p.inner_text("#bound")
    p.select_option("#coin","3")
    press(p,"seven")
    p.emulate_media(media="print")
    assert not p.is_visible(".rail") and not p.is_visible("#coin")
    assert "9/64" in p.inner_text("#answer")
    assert "Minimum" in p.inner_text("#coverage") and p.is_visible("#bound")
    assert p.is_visible("#ticketChart")


@pytest.mark.parametrize("mode", ["off", "history", "integrity"])
def test_static_cases(browser,mode):
    with browser.new_context(offline=True, java_script_enabled=mode!="off") as ctx:
        p=ctx.new_page()
        if mode=="history":
            p.add_init_script("history.replaceState=()=>{throw Error('history unavailable')}")
        if mode=="integrity":
            source=(ROOT/"dashboard.html").read_text()
            changed=source.replace("const ClockMath =", "const alteredObject =",1)
            assert source!=changed
            p.set_content(changed)
        else:
            p.goto(DASHBOARD)
        assert not p.is_visible("#start") and p.is_visible("#fallback")
        assert "3/64" in p.inner_text("#question")
        assert "384 fail" in p.inner_text("#pairs")
        assert "0.05164037" in p.inner_text("#ranks")
        assert p.is_visible("#ticketChart") and len(p.locator("main section").all())==9
        p.emulate_media(media="print")
        assert not p.is_visible(".live") and p.is_visible("#fallback")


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
