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


def test_deck(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        errors=[]
        page.on('pageerror',lambda exc:errors.append(str(exc)))
        page.goto((ROOT/"dashboard.html").as_uri())
        answer=page.locator("#answer")
        assert "No single" in answer.inner_text()
        hits=[]
        for i in range(4):
            for j in range(4):
                page.locator("#east").select_option(index=i)
                page.locator("#north").select_option(index=j)
                if "Yes." in answer.inner_text():
                    hits.append((i,j))
        assert hits==[(0,0),(1,2),(2,3),(3,1)]
        page.locator("#reset").click()
        assert "No single" in answer.inner_text()
        page.locator('#north').select_option('N')
        assert "Yes." in answer.inner_text()
        page.locator('.paths-in a').first.click()
        assert page.url.endswith("#plane")
        page.go_back()
        assert 'Yes.' in answer.inner_text()
        page.go_back()
        assert 'No single' in answer.inner_text()
        page.go_forward()
        assert 'Yes.' in answer.inner_text()
        page.locator("#reset").focus()
        page.keyboard.press('Enter')
        assert "No single" in answer.inner_text()
        for i,value in enumerate(['0','E','D','N']):
            page.locator("#press").select_option(index=i)
            assert page.locator("#twice").text_content()==value
        page.locator("#swap").click()
        assert " = 9." in page.locator("#depth").inner_text()
        page.locator("#sign").click()
        assert " = 4." in page.locator("#length").inner_text()
        assert page.locator("#press option").last.inner_text()=="Shift twice"
        page.locator("#reset").click()
        assert " = 9." in page.locator("#depth").inner_text()
        assert " = 4." in page.locator("#length").inner_text()
        assert page.locator("#press").evaluate("e => e.selectedIndex")==3
        page.locator(".reset").click()
        assert 'Balanced' in page.locator("#depth").inner_text()
        assert " = 8." in page.locator("#length").inner_text()
        assert not errors


def test_witness(browser):
    from math import gcd
    import re
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        output=page.locator("#route")
        page.locator("#double").click()
        assert "Neither" in output.inner_text()
        for x,y,u,v in [(2,3,1,0),(6,-9,15,12),(-7,13,-11,0),(0,-2,4,10),
                         (12,0,0,12),(-8,4,3,-4),(999,-998,999,-999),(0,0,0,0),(0,0,7,1)]:
            for k,z in zip("xyuv",(x,y,u,v),strict=True):
                page.locator("#"+k).fill(str(z))
            msg=output.inner_text()
            if not gcd(x,y):
                assert ("Both" in msg)==(u==v==0)
            elif u%gcd(x,y) or v%gcd(x,y):
                assert "Neither" in msg
            else:
                a,b,c,d=map(int,re.findall(r'-?\d+',msg.split('Use rows')[1].split('Check')[0]))
                assert (a*x+b*y,c*x+d*y)==(u,v)
                assert (b-c)%2==0 and (a-c-d)%2==0
        for bad in ["1000","-1000","","2.5"]:
            page.locator("#x").fill(bad)
            assert "calculator limit" in output.inner_text()
            assert page.locator("#double").is_disabled()


def test_decisions(browser):
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        page.set_viewport_size({"width":320,"height":720})
        for i,(s,t,record,known) in enumerate([(0,None,'both','no'),(0,None,'both','yes'),
            (0,None,'yes','yes'),(1,1,'no','no'),(0,None,'both','yes'),(1,6,'no','no'),
            (1,1,'both','no'),(1,1,'both','yes')]):
            page.locator("#model").select_option(index=i)
            name=page.locator("#chosen").inner_text()
            assert name==page.locator("#model option").nth(i).inner_text()
            if i in (5,6):
                assert name.startswith("z = "+("0" if i==5 else "y"))
                assert page.evaluate("document.body.scrollWidth<=window.innerWidth")
            assert page.locator("#dots .chips").first.locator(".kept").count()==s
            if t is not None:
                assert page.locator("#dots .chips").last.locator(".kept").count()==t
            assert page.locator("#verdict").inner_text().endswith(
                 f"Record → {record}. Chosen ring → {known}.")
        page.emulate_media(media="print")
        assert page.locator("#chosen").is_visible()
        assert not page.locator("#reset").is_visible()
        assert all(node.is_visible() for node in page.locator("section").all())
        assert page.pdf().startswith(b"%PDF")


@pytest.mark.parametrize("scripts",[False,True])
def test_fallback(browser,scripts):
    with browser.new_context(offline=True, java_script_enabled=scripts) as ctx:
        page=ctx.new_page()
        if scripts:
            page.add_init_script("History.prototype.replaceState=()=>{throw Error('initialization stopped')}")
        page.goto((ROOT/"dashboard.html").as_uri())
        assert not page.locator("#east").is_visible()
        assert not page.locator('.reset').is_visible()
        assert "No single" in page.locator("#answer").inner_text()
        assert page.locator("section").count()==7 and page.locator("#lines tbody tr").count()==8
        assert page.locator("#trees svg").is_visible()
        assert page.locator("#signs").is_visible()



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
