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


def open_lab(ctx):
    p=ctx.new_page()
    p.set_default_timeout(4000)
    p.goto((ROOT/"dashboard.html").as_uri())
    return p


def test_linked_experiments_and_history(browser):
    with browser.new_context(offline=True) as ctx:
        p=open_lab(ctx)
        get=lambda id:p.locator("#"+id).inner_text()
        assert p.locator("html.ready").count()==1
        assert "3/3 = 1" in get("decision") and "8 joint" in get("fibres")
        p.locator("#whole").click()
        assert "1, 3." in get("decision") and "2/3" in get("decision")
        p.locator("#card button").first.click()
        assert "10 / 00 → 01 / 11" in get("transition")
        p.locator(".paths-in a").first.click()
        assert "10 / 00" in get("word")
        p.locator("#sphereDiag").click()
        assert "16 joint" in get("fibres") and "6/3" in get("decision")
        p.locator("#x").select_option(index=3)
        assert "x = 11" in get("word")
        p.go_back()
        assert "x = 10" in get("word") and "16 joint" in get("fibres")
        p.go_back()
        assert "8 joint" in get("fibres") and "2/3" in get("decision")
        p.go_forward()
        assert "16 joint" in get("fibres")
        p.locator(".rail .reset").click()
        assert "00 / 00 → 10 / 00" in get("transition")
        assert "8 joint" in get("fibres") and "3/3" in get("decision")
        p.go_back()
        assert "10 / 00" in get("word") and "16 joint" in get("fibres")
        p.reload()
        assert "16 joint" in get("fibres")


def test_deck_against_six_questions(browser):
    with browser.new_context(offline=True) as ctx:
        p=open_lab(ctx)
        # Enumerate the deck and all patterns. Check the live SVG, both cards and the distance.
        values=p.evaluate("""() => {
          const set = (id,n) => {
            const buttons=[...document.querySelectorAll('#'+id+' button')];
            buttons.forEach((b,i)=>{if(Number(b.textContent)!==((n>>i)&1)) b.click();});
          };
          const get=id=>document.getElementById(id).textContent;
          const out=[];
          for (let i=0;i<16;i++) {
            set('card',i);
            for (let j=0;j<16;j++) {
              set('move',j);
              out.push([i,j,get('transition'),get('decision'),get('fibres'),
                 [...document.querySelectorAll('#sign-map text[id^=vote-]')].map(x=>x.textContent).join('')]);
            }
          }
          return out;
        }""")
        assert len(values)==256
        # The four cell toggles independently give these columns.
        columns=[0b110010, 0b000110, 0b010001, 0b001101]
        def answer(a):
            s=0
            for bit,v in enumerate(columns):
                if a>>bit&1:
                    s^=v
            return f"{s:06b}"
        legal={1,2,3,4,5,8,10,12,15}
        for a,t,transition,decision,fibres,changes in values:
            assert f"{answer(a)} → {answer(a^t)}" in transition
            assert changes==answer(t) and f"{changes.count('1')}/3" in decision
            assert ("Legal rectangle" in decision)==(t in legal)
            assert fibres.startswith(f"{4 if t==0 else 8 if t in legal else 16} joint")


def test_sign_budget_and_independent_row_patterns(browser):
    with browser.new_context(offline=True) as ctx:
        p=open_lab(ctx)
        info=lambda key:p.locator("#"+key).inner_text()
        assert "4 − 1 − 2 + 2" in info("probeEq")
        for k,count,threshold,ratio in [(1,1,1,"1"),(3,28,10,"14/5"),(4,120,36,"10/3"),(2,6,3,"2")]:
            p.locator("#order").select_option(label=str(k))
            assert p.locator("#testGrid button").count()==k*k
            assert p.locator("#probeTable tr").count()==(1<<k)-1
            assert f"= {threshold} change" in info("probeEq")
            assert f"{count}/{threshold} = {ratio}" in info("cutoff")
            p.locator("#testClear").click()
            assert "0 changes" in info("probeEq") and "No minimum" in info("cutoff")
            p.locator("#testGrid button").first.press("Space")
            assert f"= {threshold} change" in info("probeEq")
            p.locator("#testId").click()
            assert f"= {count} change" in info("probeEq")
            assert ("preserves" in info("testText"))==(k%2==0)
        p.locator("#order").select_option(label="4")
        p.locator("#testGrid button").nth(1).click()
        assert "n₀ = 8 · fixed n₁ = 2" in info("nullities")
        assert "36 changes" in info("probeEq")
        p.go_back()
        assert p.locator("#testGrid button").nth(1).get_attribute("aria-pressed")=="false"


def test_strict_threshold_and_bad_input(browser):
    with browser.new_context(offline=True) as ctx:
        p=open_lab(ctx)
        result=p.locator("#limitResult")
        assert "Equality" in result.inner_text()
        p.locator("#radius").fill("3")
        p.locator("#denom").fill("2")
        p.locator("#boundary").click()
        assert "Equality" in result.inner_text() and "Partner² = 18" in result.inner_text()
        assert p.locator("#side").input_value()=="72"
        pos=p.locator("#shortTip").get_attribute("cx")
        p.locator("#enough").click()
        assert p.locator("#side").input_value()=="73" and "strictly below" in result.inner_text()
        assert float(p.locator("#shortTip").get_attribute("cx"))<float(pos)
        p.locator("#side").fill("0")
        assert "cannot use" in result.inner_text() and not p.locator("#limitGraphic").is_visible()
        p.locator("#denom").fill("0")
        assert p.locator("#enough").is_disabled()
        p.locator("#scaleReset").click()
        assert p.locator("#limitGraphic").is_visible() and "Equality" in result.inner_text()


def test_signed_paths_and_exact_errors(browser):
    with browser.new_context(offline=True) as ctx:
        p=open_lab(ctx)
        value=lambda:p.locator("#axesAnswer").inner_text()
        reveal=p.locator("#reveal")
        assert "Predict" in value()
        reveal.click()
        assert "On the plane at (3, 4)" in value()
        for key,meaning in [("liftCase","16 = 4. Outside"),("badCase","Pair 1"),("freshCase","(-2, 5)")]:
            p.locator("#"+key).click()
            assert "Predict" in value()
            reveal.click()
            assert meaning in value()
        p.locator("#d4").fill("39")
        reveal.click()
        assert "Pair 2" in value()
        p.locator("#d1").fill("-1")
        assert reveal.is_disabled() and "whole squared" in value()
        for i,entry in enumerate([0,0,2,1,1]):
            p.locator("#d"+str(i)).fill(str(entry))
        reveal.click()
        assert "negative" in value()
        p.locator(".rail .reset").click()
        assert "Predict" in value()


def test_certificate_votes(browser):
    with browser.new_context(offline=True) as ctx:
        p=open_lab(ctx)
        value=lambda id:p.locator("#"+id).inner_text()
        for n in ("1","2","7"):
            p.locator("#vector").select_option(label=n)
            for shift in range(3):
                p.locator("#direction").select_option(index=shift)
                assert "10 votes" in value("rowTotal")
                assert "70, 70, 70" in value("checkLong") and "35/18" in value("listResult")
        assert value("shortCase")=="Partner hits 0, 0, 0. The row sum 8 covers 6 × 0 = 0."
        assert p.locator("#shortTable tbody tr").count()==7
        assert p.locator("#shortTable tbody tr > :last-child").all_inner_texts()==list("2200220")
        p.locator("#transpose").click()
        assert value("shortCase")=="Partner hits 1, 1, 0. The row sum 8 falls short of 6 × 2 = 12."
        assert "62, 62, 62" in value("checkLong") and "6 violations" in value("checkShort")
        assert "Rejected" in value("listResult")
        p.go_back()
        assert "covers" in value("shortCase")
        assert "43 ties" in value("checkShort") and "35/18" in value("listResult")
        assert "55/24" in value("costFour") and "Largest numerator 96" in value("capFour")
        p.locator("#objective").select_option(index=1)
        exact=value("costFour")
        assert exact.count("265/116")==2 and "Largest numerator 696" in value("capFour")
        p.locator("#objective").select_option(index=2)
        assert exact==value("costFour") and "60 short moves fail" in value("capFour")
        assert "726 > 696" in value("capFour")
        p.go_back()
        assert "Accepted" in value("capFour") and exact==value("costFour")
        p.locator(".rail .reset").click()
        assert "55/24" in value("costFour")
        p.locator("#familyReset").click()
        assert "X(1) = 2" in value("listInput")


@pytest.mark.parametrize("mode",["disabled","missing_data","print"])
def test_written_route(browser,mode):
    with browser.new_context(offline=True,java_script_enabled=mode!="disabled") as ctx:
        p=ctx.new_page()
        if mode=="missing_data":
            # Simulate a data script blocked during initialization by the content policy.
            html=(ROOT/"dashboard.html").read_text()
            p.set_content(html.replace("const CARDS =", "const BLOCKED_DATA =",1))
        else:
            p.goto((ROOT/"dashboard.html").as_uri())
        if mode=="print":
            p.locator("#pair").click()
            p.emulate_media(media="print")
            assert not p.locator(".rail").is_visible()
            assert "6/3" in p.locator("#decision").inner_text()
        else:
            assert p.locator("html.ready").count()==0
            assert "3/3" in p.locator("#decision").inner_text()
            assert p.locator(".static-note").is_visible()
            assert "Both sums vanish" in p.locator("#axesAnswer").inner_text()
        assert not p.locator("#card").is_visible()
        for key in ("sign-map","probeEq","listResult","limitResult"):
            assert p.locator("#"+key).is_visible()


def test_self_contained_figure():
    asset=(ROOT/"visualizations/signs.svg").read_text().strip()
    assert asset in (ROOT/"dashboard.html").read_text()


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
