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
def page(browser):
    with browser.new_context(offline=True) as ctx:
        current = ctx.new_page()
        current.set_default_timeout(4800)
        errors, network = [], []
        current.on("pageerror", lambda e: errors.append(str(e)))
        current.on("request", lambda r: network.append(r.url))
        current.goto((ROOT/"dashboard.html").as_uri())
        assert current.locator("html.ready").count() == 1
        yield current
        assert not errors
        assert set(network) == {(ROOT/"dashboard.html").as_uri()}


def test_first_guess_navigation_and_reset(page):
    assert not page.is_visible("#reveal")
    page.locator("#guesses button").nth(2).press("Enter")
    assert "You chose 11" in page.inner_text("#answer")
    assert "1, 1, 1, 1, 6" in page.inner_text("#answer")
    assert page.locator("#counterView circle").count() == 10
    assert page.locator('#counterView circle[fill="none"]').count() == 5
    page.click("#move")
    assert "1, 1, 6, 1, 1" in page.inner_text("#answer")
    assert "0, 0, 5, 0" in page.get_attribute("#counterView svg","aria-label")
    page.locator(".paths-in a").first.click()
    page.go_back()
    assert "1, 1, 6, 1, 1" in page.inner_text("#answer")
    page.go_back()
    assert "You chose 11" in page.inner_text("#answer")
    page.go_forward()
    assert "1, 1, 6, 1, 1" in page.inner_text("#answer")
    page.click("#again")
    page.locator("#guesses button").last.click()
    assert "Right." in page.inner_text("#answer")
    page.click(".reset")
    assert not page.is_visible("#reveal")
    assert page.locator("#counterView circle").count() == 5


def guided(page,name):
    page.click('[data-preset="'+name+'"]')
    page.click("#predict button")
    page.click("#exercise")
    page.click("#locate button")
    assert page.is_visible("#trialBox")
    assert not page.inner_text("#checked")
    assert not page.is_enabled("#compareX")


@pytest.mark.parametrize("name,reply,answer",[
    ("first","158=41 350=41","(1, 1)"),
    ("second","145=41 814=41","(42, 83)"),
    ("last","1=-5 3=5 6=-5 11=-5 12=5 16=-5","(11, 16)"),
    ("odd","3=-10 6=5 7=-25 28=-10 31=-5 32=-25 56=-5 57=-25 78=-5 81=5 82=-25","(31, 61)"),
    ("sharp","584=43 1291=43","(63, 169)")])
def test_recovery(page,name,reply,answer):
    guided(page,name)
    assert page.inner_text("#record")==reply
    assert page.locator(".matrix").count()==2
    if name=="odd":
        assert "unique mean" in page.inner_text("#readings")
        assert "106" in page.locator(".matrix .hot").all_inner_texts()
        assert page.locator(".matrix .tied").count()>=2
    if name=="last":
        assert "0 (ref.)" in page.locator(".matrix .hot").all_inner_texts()
    if name=="second":
        assert "19401" in page.inner_text("#equations")
        assert "825" in page.inner_text("#equations")
    page.click("#verify")
    assert page.inner_text("#checked .result")=="(A, B) = "+answer
    page.click("#compareX")
    if name in ("first","second"):
        assert "All 1,681 x counts agree." in page.inner_text("#compareResult")
    page.click("#tamper")
    assert not page.inner_text("#checked")
    assert not page.inner_text("#compareResult")
    page.click("#locate button")
    page.click("#verify")
    assert "Rejected" in page.inner_text("#checked")
    assert not page.is_enabled("#compareX")
    page.click("#undoTamper")
    assert page.inner_text("#record")==reply
    assert not page.is_visible("#trialBox")


def test_refusal_and_repair(page):
    guided(page,"broken")
    page.click("#verify")
    assert "exponent 12" in page.inner_text("#checked")
    page.click("#manual summary")
    page.click("#copy")
    assert page.input_value("#custom")=="3=5 11=5 12=5"
    page.fill("#custom","3=5 11=5 17=5")
    page.click("#manualForm button[type=submit]")
    page.click("#locate button")
    page.click("#verify")
    assert "(16, 21)" in page.inner_text("#checked")
    page.click("#manual summary")
    page.fill("#custom","3=5 3=5")
    page.click("#manualForm button[type=submit]")
    assert "Repeated" in page.inner_text("#acquisitionError")
    assert not page.is_visible("#recordBox")
    assert not page.inner_text("#checked")
    page.fill("#custom","")
    page.click("#manualForm button[type=submit]")
    page.click("#locate button")
    assert "Rejected" in page.inner_text("#heightStatus")
    assert not page.is_visible("#trialBox")
    page.click('[data-preset=blocked]')
    page.click("#predict button")
    assert "No nonzero slope" in page.inner_text("#chosenRows")
    assert not page.is_visible("#source")


def test_fresh_hand_record_and_hidden_reference(page):
    page.fill("#prediction","13")
    page.click("#predict button")
    assert "agrees" in page.inner_text("#chosenRows")
    page.click("#manual summary")
    data=" ".join(f"{22+41*j}=-41" for j in range(40))+" 896=41"
    page.fill("#custom",data)
    page.click("#manualForm button[type=submit]")
    page.fill("#heightGuess","1662")
    page.click("#locate button")
    assert "You found" in page.inner_text("#heightStatus")
    assert "Heights 1662 and 896" in page.inner_text("#heightStatus")
    page.click("#verify")
    assert "(1, 370)" in page.inner_text("#checked")


def test_free_depth_and_history(page):
    page.fill("#depth","3")
    assert not page.is_visible("#choice")
    page.fill("#slope","54")
    page.click("#design button[type=submit]")
    page.click("#predict button")
    assert not page.is_visible("#exercise")
    page.click("#make summary")
    page.fill("#liftA","1682")
    page.fill("#liftB","83")
    page.click("#makeForm button")
    assert page.input_value("#liftA")==page.input_value("#liftB")==""
    page.click("#locate button")
    page.click("#verify")
    assert "(1682, 83)" in page.inner_text("#checked")
    page.click("#random")
    reply=page.inner_text("#record")
    assert not page.inner_text("#checked")
    page.click("#locate button")
    page.click("#verify")
    final=page.inner_text("#checked")
    assert "Verified all" in final
    page.click(".reset")
    assert not page.inner_text("#checked")
    page.go_back()
    assert page.inner_text("#record")==reply
    assert page.inner_text("#checked")==final
    page.go_forward()
    assert not page.is_visible("#recordBox")
    assert page.input_value("#depth")=="2"


def test_two_signs_at_horizontal_tangent(page):
    for key,value in [("prime","5"),("coeffA","3"),("coeffB","0"),("slope","0")]:
        page.fill("#"+key,value)
    page.click("#design button[type=submit]")
    page.click("#predict button")
    assert page.locator("#chosenRows tbody tr").count()==4
    page.click("#markList summary")
    assert page.locator("#scanList tbody tr").first.locator("td").all_inner_texts()==["0","2, 3","Yes"]


def test_invalid_guess_does_not_lock_reset_or_new_run(page):
    page.fill("#prediction","oops")
    page.click("#predict button")
    assert page.locator("#prediction").evaluate("n=>!n.validity.valid")
    page.click(".reset")
    page.click("#predict button")
    assert page.locator("#prediction").evaluate("n=>n.validity.valid")
    page.click("#exercise")
    page.fill("#heightGuess","half")
    page.click("#locate button")
    assert page.locator("#heightGuess").evaluate("n=>!n.validity.valid")
    guided(page,"odd")
    assert page.locator("#heightGuess").evaluate("n=>n.validity.valid")
    page.click("#verify")
    assert "(31, 61)" in page.inner_text("#checked")


def test_input_errors(page):
    for key,value,message in [("prime","21","prime"),("depth","5","Lab limit"),
                              ("coeffB","-1","residues"),("slope","xx","whole number")]:
        page.click("#restore")
        page.fill("#"+key,value)
        page.click("#design button[type=submit]")
        assert message in page.inner_text("#designStatus")
        assert not page.is_visible("#source")
        assert not page.is_visible("#grid")
    page.click("#restore")
    page.fill("#coeffA","0")
    page.fill("#coeffB","0")
    page.click("#design button[type=submit]")
    assert "Singular" in page.inner_text("#designStatus")


def test_zero_boundary_census_and_phase(page):
    assert "no point" in page.inner_text("#zeroAnswer")
    page.select_option("#zeroChoice","4")
    assert "9 and 16" in page.inner_text("#zeroAnswer")
    assert "0 nonzero" in page.inner_text("#zeroAnswer")
    assert page.locator("#directions option").count()==1406
    for key,b,slope in [(1,1082,3),(38,1082,3),(3,268,1),(1369,9,1),(1370,9,1)]:
        page.select_option("#directions",str(key))
        assert f"(37, {b})" in page.inner_text("#collision")
        assert " 0 counts differ" in page.inner_text("#collision")
        assert f"slope {slope}" in page.inner_text("#crosscheck")
        lines=page.text_content("#lists").splitlines()
        assert len(lines[1].split())==1369 and lines[1]==lines[-1]
    assert "minimum is 2 " in page.inner_text("#fieldCounts")
    page.select_option("#fieldChoice","37")
    assert "minimum is 0" in page.inner_text("#fieldCounts")
    page.click('[data-preset="sharp"]')
    page.click("#predict button")
    assert "15, 28" in page.inner_text("#useful")
    page.click("#half")
    assert "Tie" in page.inner_text("#distances")
    assert page.inner_text("#distances").count("0.087980")==2
    page.click("#inside")
    assert "First reply" in page.inner_text("#distances")
    page.locator("#sample").press("End")
    assert "0.175960" in page.inner_text("#distances")
    assert "Second reply" in page.inner_text("#distances")
    before=page.inner_text("#turned")
    page.click("#rotate")
    assert "391 and 199" in page.inner_text("#turned")
    assert page.inner_text("#turned").split("Length")[1]==before.split("Length")[1]


def test_mobile_after_free_run(page):
    page.set_viewport_size({"width":320,"height":700})
    guided(page,"odd")
    page.click("#verify")
    for w in [280,320,360,420,580,760,761,1024,1440]:
        page.set_viewport_size({"width":w,"height":740})
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth"),w
        assert "(31, 61)" in page.inner_text("#checked")
    page.emulate_media(media="print")
    assert not page.is_visible("#trialBox")
    assert page.is_visible("#reveal")
    assert page.is_visible("#recover .paper")


@pytest.mark.parametrize("failure",["static","missing table"])
def test_paper_route(browser,failure):
    with browser.new_context(offline=True,java_script_enabled=failure!="static") as ctx:
        pg=ctx.new_page()
        file=ROOT/"dashboard.html"
        if failure=="static":
            pg.goto(file.as_uri())
        else:
            # Removing the first script also preserves the digest of the second.
            source=file.read_text()
            pg.set_content(source[:source.index("<script>")]+source[source.index("</script>")+9:])
        assert not pg.is_visible("#predict")
        assert pg.is_visible("#offline")
        assert pg.is_visible("#reveal")
        assert "No strip is empty" in pg.inner_text("#reveal")
        assert "(42, 83)" in pg.inner_text("#recover .paper")
        assert pg.locator(".rail a").count()==8


def test_ruler_predictions_and_history(page):
    page.set_viewport_size({"width": 320, "height": 740})
    page.goto((ROOT/"dashboard.html").as_uri()+"#ruler")
    assert not page.is_visible("#tipResults")
    page.click('#tipForm button[value="max"]')
    assert "overturned" in page.inner_text("#tipStatus")
    assert "(1600, 206)" in page.inner_text("#tipResult")
    assert "0.270203" in page.inner_text("#tipTable")
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    page.click("#tipTen")
    assert not page.is_visible("#tipResults")
    page.click('#tipForm button[value="max"]')
    assert "confirmed" in page.inner_text("#tipStatus")
    assert "(206, 1026)" in page.inner_text("#tipResult")
    page.click("#tipNear")
    page.click('#tipForm button[value="min"]')
    assert "(124, 821)" in page.inner_text("#tipResult")
    assert "below" in page.inner_text("#tipResult")
    page.fill("#tipX","3")
    assert not page.is_visible("#tipResults")
    page.fill("#tipY","4")
    page.press("#tipY","Enter")
    assert "(42, 1272)" in page.inner_text("#tipResult")
    page.go_back()
    assert "(124, 821)" in page.inner_text("#tipResult")
    page.go_forward()
    assert "(42, 1272)" in page.inner_text("#tipResult")
    page.fill("#tipX","6.2701827")
    page.fill("#tipY","0")
    page.press("#tipY","Enter")
    assert page.inner_text("#tipTable").count("1.170110")==2
    assert "indistinguishable" in page.inner_text("#tipStatus")
    page.fill("#tipX","0")
    page.press("#tipY","Enter")
    assert "indistinguishable" in page.inner_text("#tipStatus")
    page.click(".reset")
    assert page.input_value("#tipX")=="5" and not page.is_visible("#tipResults")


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
