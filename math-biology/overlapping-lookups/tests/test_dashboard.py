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

def test_puzzle_and_decoder(browser):
    with browser.new_context(offline=True) as ctx:
        p=ctx.new_page()
        p.set_default_timeout(2200)
        errors=[]
        p.on("pageerror",lambda err: errors.append(str(err)))
        p.goto((ROOT/"dashboard.html").as_uri())
        p.click("#guessG")
        assert "Yes." in p.inner_text("#answer") and p.text_content("#x12")=="G"
        p.select_option("#second","P")
        p.click("#guessG")
        assert "fails" in p.inner_text("#answer") and p.text_content("#x22")=="C"
        p.go_back()
        assert p.text_content("#x22")=="·"
        p.go_forward()
        assert p.text_content("#x22")=="C"
        for y,t in [("SA","AGCA"),("SV","AGTT"),("SP","TCCG"),("RGGG","CGGGGC"),
                    ("*D","TGAT"),("*K","TAAG"),("S","AGT"),("SL*D","TCTGAC")]:
            p.fill("#record",y.lower())
            p.press("#record","Enter")
            assert t in p.inner_text("#solutions")
        for y,msg in [("SG","Impossible pair"),("ERA","Impossible triple"),("?","Enter"),("","Enter")]:
            p.fill("#record",y)
            p.click("#read")
            assert msg in p.inner_text("#found") and not p.inner_text("#solutions")
        p.click('button[data-report="RGGG"]')
        assert "8 spellings" in p.inner_text("#found")
        p.click(".reset")
        assert p.input_value("#record")=="SA" and p.text_content("#x22")=="·"
        assert not errors


def test_join_gap_and_sources(browser):
    with browser.new_context(offline=True) as ctx:
        p=ctx.new_page()
        p.goto((ROOT/"dashboard.html").as_uri())
        assert "TCTGAT" in p.inner_text("#joined")
        p.select_option("#table","12")
        assert p.inner_text(".chosen")=="×" and "No word" in p.inner_text("#joined")
        p.select_option("#tail","AA")
        assert p.inner_text(".chosen")=="CTAA" and "No word" in p.inner_text("#joined")
        p.select_option("#start","T")
        assert p.inner_text(".chosen")=="TTAA"
        assert "N·L" in p.inner_text("#aligned")
        p.check("#flanks")
        assert "Space 6" in p.inner_text("#gapOut")
        p.uncheck("#missing")
        assert "NTL" in p.inner_text("#aligned") and "NIL" in p.inner_text("#aligned")
        for law in ("uniform","phase"):
            p.select_option("#law",law)
            for m in range(2,11):
                p.locator("#width").fill(str(m))
                bits="1.637829" if law=="uniform" else "0.250000" if m==2 else "0.000000"
                assert p.inner_text("#bits").startswith(bits)
                assert p.locator("meter").evaluate_all("ms=>ms.reduce((a,b)=>a+b.value,0)")==(
                    8 if law=="phase" else 4**(m+2))
        p.emulate_media(media="print")
        assert "Width 10." in p.inner_text("#bits") and "TTAACTGA" in p.inner_text("#bits")
        assert "Table 12" in p.inner_text("#pairOut")
        assert p.locator(".chosen").evaluate("n=>getComputedStyle(n).color")=="rgb(35, 31, 54)"
        p.emulate_media(media="screen")
        p.select_option("#law","uniform")
        p.locator("#width").fill("1")
        assert p.inner_text("#bits").startswith("1.781861")


def test_four_marks_and_periods(browser):
    with browser.new_context(offline=True) as ctx:
        p=ctx.new_page()
        p.goto((ROOT/"dashboard.html").as_uri())
        assert "is G" in p.inner_text("#decoded")
        p.click("#other")
        assert "is A" in p.inner_text("#decoded")
        p.fill("#dna","AGTTTA")
        p.click("#decode")
        p.click("#other")
        assert p.input_value("#dna")=="AGTGTA"
        assert "is G" in p.inner_text("#decoded")
        p.fill("#dna","ACTNAA")
        p.click("#decode")
        assert "Enter" in p.inner_text("#marks")
        for word in ["TCCTTT","CGATTA","TTGACA","CTAGTT","AGGGGT","TTTTTT","TCTGAT"]:
            p.fill("#dna",word)
            p.press("#dna","Enter")
            assert "is "+word[3]+"." in p.inner_text("#decoded")
        for m in [4,3,2]:
            p.select_option("#count",str(m))
            for policy in ("keep","free","split"):
                p.select_option("#policy",policy)
                actual=p.inner_text("#audit")
                if m<4 and policy=="keep":
                    assert "No fixed" in actual
                else:
                    cost=4+(4-m)*(2 if policy=="split" else 1)
                    assert f"{cost} groups. Space {m} works" in actual
        for i in [1,5,4,3,2]:
            p.click("#shift")
            assert f"Space {i} differs" in p.inner_text("#period")
            a,b=p.inner_text("#cycle").splitlines()
            assert a[-5:]==b[-5:] and a[:5]!=b[:5]
        p.click("#origin")
        assert "02203" in p.inner_text("#cycle")


def test_static_and_print(browser):
    with browser.new_context(offline=True,java_script_enabled=False) as ctx:
        p=ctx.new_page()
        p.goto((ROOT/"dashboard.html").as_uri())
        assert "AGC ends" in p.inner_text("main")
        assert p.locator("main section").count()==6
        for term in ["AGCT","CTGA","AACTA","1.637829","TCTGAT","02203"]:
            assert term in p.inner_text("main")
        p.emulate_media(media="print")
        assert p.locator("button:visible").count()==0
        assert p.locator("#corner").is_visible()


def test_reveal_intervening_starts_in_either_order(browser):
    with browser.new_context(offline=True) as ctx:
        page = ctx.new_page()
        page.set_default_timeout(3000)
        page.goto((ROOT/"dashboard.html").as_uri())
        def candidates(count, sequence):
            assert str(count)+" possible word" in page.inner_text("#evidenceCount")
            assert sequence in page.inner_text("#forced")
            return set(page.inner_text("#evidenceWords").split(" · "))
        assert len(candidates(6, "···ATG")) == 6
        page.check("#seeH")
        assert candidates(2, "··CATG") == {"TCCATG", "AGCATG"}
        page.select_option("#middleReply", "A")
        assert candidates(1, "AGCATG") == {"AGCATG"}
        page.select_option("#middleReply", "P")
        assert candidates(1, "TCCATG") == {"TCCATG"}
        page.go_back()
        assert candidates(1, "AGCATG") == {"AGCATG"}
        page.click("#clearEvidence")
        assert len(candidates(6, "···ATG")) == 6
        for reply, dna in (("A", "AGCATG"), ("P", "TCCATG")):
            page.select_option("#middleReply", reply)
            assert not page.is_checked("#seeH")
            assert candidates(1, dna) == {dna}
            page.click('[data-report="S'+reply+'HM"]')
            assert page.inner_text("#solutions") == dna
        page.click('[data-report="R'+"G"*9+'"]')
        assert set(page.inner_text("#solutions").split(" · ")) == {
            a+"G"*10+d for a in "AC" for d in "TCAG"}
        page.click(".reset")
        assert len(candidates(6, "···ATG")) == 6



def test_extended_interval_and_reset(browser):
    with browser.new_context(offline=True, viewport={"width": 360, "height": 800}) as ctx:
        page = ctx.new_page()
        page.set_default_timeout(3000)
        page.goto((ROOT/"dashboard.html").as_uri())
        page.click('[data-report="KR'+"G"*9+'V*"]')
        core = "A"+"G"*10+"T"
        assert "3 extended words · 1 original fragment · "+core in page.inner_text("#extendedWords")
        assert set(page.inner_text("#solutions").split(" · ")) == {
            "A"+core+tail for tail in ("AA", "AG", "GA")}
        for tail in ("AA", "AG", "GA"):
            assert "A ["+core+"] "+tail in page.inner_text("#recover")
        page.go_back()
        assert "Cross off" in page.inner_text("#extendedWords")
        page.go_forward()
        assert core in page.inner_text("#extendedWords")
        page.click(".reset")
        assert "Cross off" in page.inner_text("#extendedWords")

