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


def test_steps(browser):
    with browser.new_context(offline=True) as ctx:
        view=ctx.new_page()
        errors=[]
        view.on("pageerror",lambda e:errors.append(str(e)))
        view.goto((ROOT/"dashboard.html").as_uri())
        view.set_default_timeout(2500)
        at=lambda key:view.locator("#"+key)
        text=lambda key:at(key).inner_text()
        at("one").click()
        at("cross").click()
        assert "fails" in text("answer") and "CE" not in text("gapsLeft")
        assert "1 extra" in text("total")
        assert "1979 of 2016 pairs settled · 37 undecided" == text("pairCount")
        view.go_back()
        assert "Both" in text("answer") and text("total").startswith("254 ")
        view.go_forward()
        assert "fails" in text("answer")
        at("noGap").click()
        assert text("total").startswith("1 partition ")
        assert "2016 of 2016 pairs settled · 0 undecided" == text("pairCount")
        at("allGap").click()
        assert "254" in text("total") and "Both" in text("answer")
        assert "1975 of 2016 pairs settled · 41 undecided" == text("pairCount")
        for key,n in [("standard",30),("common",31),("promise",6)]:
            at("goal").select_option(key)
            at("least").click()
            assert f"{n} of {n}" in text("covered") and "Minimum" in text("covered")
        for case, expect in [("1 2 4 16 20","[48 49]"),("1,3,27,16,63,49","Minimum"),("0 99","Enter")]:
            at("maskText").fill(case)
            at("testSet").click()
            assert expect in text("covered")
        at("read").click()
        assert "suggests mask 2" in text("round") and "Selected mask 1" in text("round")
        assert "TGA ≠ TGG" in text("pair") and "30 agreements" in text("bits")
        assert "1, 6, 10, 25, 29, 30" in text("survive")
        for _ in range(3):
            at("advice").click()
        assert "4 rows paid" in text("round") and "representative 1." in text("round")
        at("source").select_option("9")
        at("mask").select_option("1")
        at("read").click()
        assert "TGA = TGG" in text("pair") and "30 agreements" in text("bits")
        at("restart").click()
        at("mask").select_option("63")
        at("read").click()
        assert "hand" in text("round") and "all five agree" in text("hardFive")
        assert "4 paired" in text("profile")
        at("code").select_option("4")
        assert "2 paired" in text("profile")
        for prefix, expected in [("AT","3 paired"),("AX","Enter"),("TT AT","4 paired")]:
            at("prefix").fill(prefix)
            at("apply").click()
            assert expected in text("profile")
        assert "(FI, LI)" in text("directed")
        at("code").select_option("2")
        at("prefix").fill(" ".join(a+b for a in "TCAG" for b in "TCAG"))
        at("apply").click()
        assert "2 paired" in text("profile")
        for record,expected in [("0101",[32,32,15,47]),("0011",[30,31,2,45]),("0110",[30,32,15,46]),("0123",[0]*4)]:
            at("record").select_option(record)
            for j,n in enumerate(expected):
                at("site").select_option(str(j))
                assert f"· {n} errors" in text("errors")
        view.locator(".reset").click()
        assert "2 errors" in text("errors") and "Entry 1" in text("profile") and "0 rows" in text("round")
        assert "Minimum reached" in text("covered")
        view.emulate_media(media="print")
        assert "Catalogue only · masks 1 2 4 16 20 48" in text("submitted")
        assert not at("read").is_visible() and at("total").is_visible()
        assert not errors


def test_strategy_for_every_table(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        values=page.evaluate("""() => {
          const ids=Array.from(document.querySelector("#source").options,o=>o.value);
          return ids.map(id=>{
            const s=document.querySelector("#source"),b=document.querySelector("#advice");
            s.value=id; s.dispatchEvent(new Event("change"));
            let n=0;
            while(!b.disabled && n<5){b.click();n++}
            return [+id,n,document.querySelector("#round").textContent];
          })
        }""")
        assert len(values)==27
        for i,n,result in values:
            assert 1<=n<=4 and "representative "+str({11:1,28:27}.get(i,i))+"." in result


def test_static_without_data(browser):
    # Broken first script mimics a blocked or incomplete local data block.
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        html=(ROOT/"dashboard.html").read_text()
        page.set_content(html.replace("const bioTables =", "const disabledData ="))
        assert page.locator("#answer").is_visible() and "254" in page.locator("#total").inner_text()
        assert not page.locator("#read").is_visible()
        page.emulate_media(media="print")
        assert "45" in page.locator("#errors").inner_text()
        assert "TG C C * W" == " ".join(page.locator("#matrix tbody").inner_text().split())

