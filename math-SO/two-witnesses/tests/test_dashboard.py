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


def test_guarantees_cards_history(browser):
    with browser.new_context(offline=True) as ctx:
        p=opened(ctx)
        for n,who in [(1,"Source and Right"),(2,"Source and Left"),(3,"Only the source")]:
            p.select_option("#order",str(n))
            assert who in p.inner_text("#answer")
            assert who in p.locator("#drawing svg").get_attribute("aria-label")
        p.go_back()
        assert p.input_value("#order")=="2"
        p.go_forward()
        p.select_option("#first","2")
        p.select_option("#second","-1")
        assert "(−162, 81)" in p.inner_text("#paths")
        p.click("#double")
        assert "multiples of 6" in p.inner_text("#paths")
        p.select_option("#second","0")
        assert "Only (0, 0)" in p.inner_text("#paths")
        p.click(".reset")
        assert "Card (1, 0)" in p.inner_text("#paths")


def test_conjugation_on_the_entire_menu(browser):
    with browser.new_context(offline=True) as ctx:
        p=opened(ctx)
        assert "285" in p.inner_text("#transport") and "216" in p.inner_text("#transport")
        p.click("#plain")
        assert "unchanged" in p.inner_text("#transport")
        p.click("#claim")
        assert "Right takes" in p.inner_text("#transport")
        p.click('#move .back')
        assert p.input_value("#gap")=="0"
        # Exhaust every selected triple. Scalar shifts do not affect the choice.
        assert p.evaluate("""()=>{
            let n=0;
            const pick=(id,v)=>{const e=document.getElementById(id);e.value=String(v);e.onchange();};
            for(let g=-2;g<=2;g+=1){pick("gap",g);
             for(let q=-3;q<=3;q++){pick("block",q);
              for(let z=-5;z<=5;z++){pick("low",z);
                let t=document.getElementById("transport").textContent;
                if(!(z%3?t.includes("Both pass.") && t.includes("det = 1"):t.includes("Left takes"))) return -1;
                n++;
              }}}
            return n;
        }""")==385
        p.select_option("#req","81")
        assert "Yes." in p.inner_text("#refusal")
        p.select_option("#side","2")
        assert "at least five" in p.inner_text("#refusal")


def test_cutoffs_and_transfer(browser):
    import csv
    with browser.new_context(offline=True) as ctx:
        p=opened(ctx)
        p.click("#try4")
        assert "729" in p.inner_text("#plot") and "54" in p.inner_text("#plot")
        p.select_option("#height","3")
        assert "729" not in p.inner_text("#plot") and "54" in p.inner_text("#plot")
        p.select_option("#prime","11")
        p.select_option("#height","6")
        p.select_option("#right","6")
        p.select_option("#left","6")
        assert str(11**12) in p.inner_text("#plot")
        p.select_option("#height","1")
        assert p.input_value("#left")==p.input_value("#right")=="1"
        p.go_back()
        assert p.input_value("#left")=="6"
        p.click(".reset")
        assert "0111 · 0011 · 0001" in p.inner_text("#orders")
        p.click("#swap")
        assert p.input_value("#source")=="12"
        with (ROOT/"src/data/comparisons.csv").open() as f:
            expected=[r[1:] for r in csv.reader(f) if r[0]=="27"]
        assert len(expected)==961
        # Compare the exact four verdicts for every ordered pair, including ties.
        assert p.evaluate("""cases=>{
            for(const [s,t,a,b,c] of cases){
               for(const [id,x] of [["source",s],["rivals",t]]){
                 const e=document.getElementById(id);
                 if(e.value!==x){e.value=x;e.onchange();}
               }
               if(!document.getElementById('orders').textContent.includes([a,b,c].join(' · ')))return [s,t];
            }return [];
        }""",expected)==[]


def test_static_print_failure_and_narrowest_view(browser):
    for mode in ("off","broken","live"):
        with browser.new_context(offline=True,java_script_enabled=mode!="off",viewport={"width":320,"height":790}) as ctx:
            if mode=="broken":
                ctx.add_init_script("history.replaceState=()=>{throw Error('initialization unavailable')}")
            p=opened(ctx)
            assert p.locator("#order").is_visible()==(mode=="live")
            assert "216" in p.inner_text("#transport") and "0001" in p.inner_text("#orders")
            if mode=="live":
                p.click("#claim")
                p.select_option("#height","6")
                p.select_option("#prime","11")
                p.select_option("#right","6")
                p.click('.rail a[href="#compare"]')
                assert p.url.endswith("#compare")
                assert p.input_value("#right")=="6"
            assert p.evaluate("document.documentElement.scrollWidth<=innerWidth")
            p.emulate_media(media="print")
            assert not p.locator(".reset").is_visible()
            assert all(p.locator("#"+k).is_visible() for k in ["drawing","answer","paths","transport","refusal","plot","orders"])
