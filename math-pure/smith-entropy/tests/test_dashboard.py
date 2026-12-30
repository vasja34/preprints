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


DASHBOARD = (ROOT/"dashboard.html").as_uri()


@pytest.fixture
def page(browser):
    with browser.new_context(offline=True) as ctx:
        view = ctx.new_page()
        view.set_default_timeout(4000)
        issues = []
        view.on('pageerror', lambda x: issues.append(str(x)))
        view.on('console', lambda x: issues.append(x.text) if x.type in ('warning','error') else None)
        view.on('request', lambda x: issues.append(x.url) if not x.url.startswith('file:') else None)
        view.goto(DASHBOARD)
        assert view.locator('html.ready').count() == 1
        yield view
        assert not issues


def set_values(page, **data):
    for field, value in data.items():
        el = page.locator('#'+field.replace('_','-'))
        if el.evaluate("e=>e.localName")== 'select':
            el.select_option(str(value))
        else:
            el.fill(str(value))
            el.press('Tab')


def test_first_choice_and_history(page):
    assert "4, 8, 12, 16" in page.inner_text("#answer")
    page.click("#no")
    assert "4, 12." in page.inner_text("#answer")
    assert page.locator("[data-candidate]:not(.dim)").count()==2
    page.click("#yes")
    assert "Only 12 fits" in page.inner_text("#answer")
    page.locator(".paths-in a").first.click()
    assert page.url.endswith("#rise")
    page.go_back()
    assert "Only 12 fits" in page.inner_text("#answer")
    page.go_back()
    assert "4, 12." in page.inner_text("#answer")
    assert page.input_value("#ask")=="3"
    page.go_forward()
    assert "Only 12 fits" in page.inner_text("#answer")
    page.click("#yes")
    assert "No number fits" in page.inner_text("#answer")
    page.click("#undo")
    assert "Only 12 fits" in page.inner_text("#answer")
    page.click('[data-reset="question"]')
    set_values(page, ask=16)
    page.locator("#yes").press("Space")
    assert not page.is_visible("#pencil")
    page.locator("#explain").press("Enter")
    assert page.is_visible("#pencil") and page.get_attribute("#explain","aria-expanded")=="true"
    assert "Only 16 fits" in page.inner_text("#answer")
    assert page.locator('[data-candidate="16"]').is_visible()


def test_budget_boundary_and_bars(page):
    from math import log
    assert "Equality · cap 16" in page.inner_text("#budget")
    assert page.get_attribute("#cost-bar","width")==page.get_attribute("#limit-bar","width")
    page.click("#rise-fail")
    assert "Fails on the diagonal" in page.inner_text("#budget")
    page.click("#rise-change")
    assert "Pass · cap 45" in page.inner_text("#budget")
    assert "17 × 16 < 729" in page.inner_text("#budget")
    expected = log(17)/3 / (2*(log(3)-2/3*log(2)))
    ratio = float(page.get_attribute("#cost-bar","width"))/float(page.get_attribute("#limit-bar","width"))
    assert abs(ratio-expected)<1e-12
    set_values(page,p=1,q=3,order=256)
    assert "Fails on the diagonal · cap 89" in page.inner_text("#budget")
    set_values(page,p=8,q=8,order=1)
    assert "cap 4294967296" in page.inner_text("#budget")
    assert float(page.get_attribute("#cost-bar","width"))==0
    set_values(page,order=0)
    assert "Check this input" in page.inner_text("#budget")
    assert not page.locator("#cost-bar").count()


def test_reverse_incomplete_and_signed(page):
    assert page.inner_text("#choice .readout").endswith("= 4")
    set_values(page,cols="1,1",d=17)
    assert "diagonal fails" in page.inner_text("#choice")
    from math import log
    assert f"Cost {log(17)/2:.6f}, transport price {2*log(2):.6f}" in page.inner_text("#choice")
    page.click('[data-reset="flags"]')
    page.click("#reverse")
    assert page.inner_text("#choice .readout").endswith("= 1")
    page.click("#short")
    assert "Incomplete list" in page.inner_text("#choice")
    page.click("#signed")
    assert "1 + 4 = 5" in page.inner_text("#choice")
    assert "1 + 2 = 3" in page.inner_text("#choice")
    assert page.inner_text("#choice .readout").endswith("= 324")
    assert page.locator("#choice table").last.locator("td").all_inner_texts()==[
        "1/10","2/5","1/6","1/3","11/15","4/15","1","1"]
    assert page.locator("#choice td.both").count()==4
    set_values(page,cols="1,1,2 | 2,−1,1")
    assert page.inner_text("#choice .readout").endswith("= 324")
    set_values(page,cols="2,1,1 | 1,-2,2",left_dim=1,right_dim=2,d=5)
    assert page.inner_text("#choice .readout").endswith("= 180")
    assert "3/10" in page.inner_text("#choice")
    set_values(page,rows="V",cols="")
    assert page.inner_text("#choice .readout").endswith("= 1")
    set_values(page,rows="0")
    assert "Incomplete list" in page.inner_text("#choice")
    set_values(page,cols="2 | 3")
    assert page.inner_text("#choice .readout").endswith("= 8")
    for cols in ("1 | 2,3", "1 | 9", "0|0|0|0|1", "3.5", "<img>"):
        set_values(page,cols=cols)
        assert "Check this input" in page.inner_text("#choice")
        assert not page.locator("#choice .readout").count()


def test_split_and_multiplication_by_zero(page):
    assert "2 × 2 = 4" in page.inner_text("#readings")
    assert "4 × 1 = 4" in page.inner_text("#readings")
    assert page.locator(".states .first .killed").count()==2
    assert page.locator(".states .second .killed").count()==4
    page.click("#erase")
    assert "first readings agree" in page.inner_text("#readings")
    page.click("#zero")
    assert "36 × 1 = 36" in page.inner_text("#readings")
    set_values(page,mult=6,d1=24,d2=4)
    assert "12 × 8 = 96" in page.inner_text("#readings")
    set_values(page,d2=5)
    assert "must divide" in page.inner_text("#readings")
    set_values(page,d1=256,d2=256)
    assert "diagonal fails" in page.inner_text("#readings")

def test_corners_blind_spots_and_invalid_answers(page):
    show=lambda: page.inner_text("#completion")
    assert "4 possible groups" in show()
    assert page.locator("#completion .hole").all_text_contents()==["8","3"]
    page.click("#deny")
    assert "2 possible groups" in show() and "12" in show()
    page.click("#third")
    assert "Unique completion" in show() and "order 12" in show()
    page.click("#point")
    assert "order 16" in show() and "covered" in show()
    page.click("#clash")
    assert "deeper reply" in show()
    page.click("#dual")
    assert "12 × 6" in show()
    set_values(page,b=80,record="4=1 3=2")
    assert "3 possible groups" in show()
    assert page.locator("#completion .list").last.locator("span").all_text_contents()==[
        '12 × 3','12 × 6','24 × 3']
    set_values(page,record="4=1 3=2 2=1 8=0")
    assert "Unique completion" in show() and "12 × 3" in show()
    for record in ("2=1 2=2","8=1 4=0","6=1","5=3","81=1","8=2 3=1","-3=2","2=1 x"):
        set_values(page,record=record)
        assert "Check this input" in show(),record
    late_conflict = "2=1 3=0 4=0 5=0 7=0 9=0 " + "".join(
        f"{p}=0 " for p in range(11,600) if all(p%i for i in range(2,p))) + "1009=0 8=1"
    assert len(late_conflict) == 643 and len(late_conflict.split()) == 113
    set_values(page,b=16,r=1,record=late_conflict)
    assert page.input_value("#record") == late_conflict and "deeper reply" in show()
    long_record = "2=1 " * 160 + "2=0"
    set_values(page,record=long_record)
    assert page.input_value('#record') == long_record and "disagree" in show()
    set_values(page,b=16,r=1,record="4=0\n8=1")
    assert "deeper" in show()
    set_values(page,b=1,record="81=0")
    assert "Unique completion" in show()
    set_values(page,record="")
    assert "order 1" in show()


def test_hidden_strategy_and_reset(page):
    def reply_rows():
        return page.locator("#queries tbody tr").evaluate_all("rs=>rs.map(r=>[...r.cells].map(c=>+c.textContent))")
    assert not reply_rows()
    for i,expect in enumerate(([2,1,2,8],[4,1,2,4],[8,0,1,4],[3,1,3,1])):
        page.click("#step")
        assert reply_rows()[i]==expect
    assert page.is_disabled("#step") and "Recovered sizes 12" in page.inner_text("#queries")
    page.click("#back-step")
    assert "Next power 3" in page.inner_text("#queries")
    page.click("#worst")
    page.click("#finish")
    assert [r[0] for r in reply_rows()]==[2,3,5,7,11,13]
    page.click("#back-step")
    assert "Next power 13" in page.inner_text("#queries")
    set_values(page,bound=256,rank=2)
    page.click("#deal")
    assert "402 compatible" in page.inner_text("#queries")
    page.click("#finish")
    assert "Recovered sizes" in page.inner_text("#queries")
    assert len(reply_rows())<=54
    page.click("#worst")
    page.click("#finish")
    assert len(reply_rows())==54
    set_values(page,bound=1)
    assert "Replies used 0" in page.inner_text("#queries") and page.is_disabled("#step")
    set_values(page,bound=0)
    assert page.is_disabled("#finish")
    page.click(".rail .reset")
    assert "Next power 2" in page.inner_text("#queries")
    assert page.input_value("#rank")=="1" and page.input_value("#bound")=="16"


def test_full_model_on_every_small_profile(page):
    # The callback can be called once per move and only for the recorded power.
    result=page.evaluate("""() => {
      const m=SmithModel;
      return [[1,1],[8,2],[16,1],[45,1],[256,2]].map(([b,r])=>{
        let longest=0, fixed=0;
        const choices=m.candidates(b,r);
        for(const ds of choices) {
          const seen=[];
          const v=m.follow(b,r,999,u=>{seen.push(u);return m.answer(ds,u)});
          if(!v.done || String(v.inferred.ds)!==String(ds) ||
              String(v.transcript.map(t=>t.u))!==String(seen) || new Set(seen).size!==seen.length)
            throw Error(ds);
          fixed=v.fixed; longest=Math.max(longest,seen.length);
        }
        return [choices.length,longest,fixed];
      });
    }""")
    assert result==[[1,0,0],[10,4,6],[16,6,10],[45,14,21],[402,54,70]]


def test_depth_versus_prime_and_arithmetic_scope(page):
    show=lambda: page.inner_text("#loss")
    assert "7744, 4" in show() and "30976" in show()
    assert float(page.get_attribute("#seen","width"))==65.5
    assert float(page.get_attribute("#omitted","width"))==65.5
    page.click("#deep")
    assert "65536" in show()
    page.click("#double")
    assert "Total 32/16" in show()
    assert float(page.get_attribute("#seen","width"))==262/16
    page.click("#moving")
    assert 17**7 <= 4**16 < 17**8
    assert "7 factors of 17" in show() and str(17**7) in show()
    set_values(page,shape="1,1,0",length4=4)
    assert 17**3 <= 2**16 < 17**4
    assert "3 factors of 17" in show() and str(2**16*17**3) in show()
    set_values(page,n=12,cut=4,shape="2,1,1",length4=5,bits=7)
    assert "13/12" in show() and "425984" in show()
    page.click("#bad-loss")
    assert "already exceed" in show()
    set_values(page,shape="1,2,1")
    assert "cannot increase" in show()
    set_values(page,n=64,cut=128,shape="0,0,0",length4=8,bits=8)
    assert str(2**128) in show() and "Total 128/64" in show()
    assert page.is_disabled("#double")
    set_values(page,bits=6)
    assert "more bits" in show()
    set_values(page,n=7)
    assert "divisible by four" in show()
    for v,word in [('bound','Proved'),('value','undetermined'),('match','conditional'),('all','open')]:
        set_values(page,claim=v)
        assert word in page.inner_text('#deduce')
    page.click(".rail .reset")
    assert "7744, 4" in show() and "Proved" in page.inner_text('#deduce')

def test_touch_print_and_colour(page, browser):
    page.click("#signed")
    def colour(selector,prop="color"):
        return page.locator(selector).first.evaluate("(e,prop)=>getComputedStyle(e)[prop]",prop)
    assert colour("#choice .first")=="rgb(85, 54, 158)"
    assert colour("#choice .second")=="rgb(138, 54, 92)"
    assert colour("#choice .both")=="rgb(80, 85, 158)"
    assert colour("#omitted","strokeDasharray")!="none"
    assert colour("#seen","fill")=="rgb(85, 54, 158)"
    assert colour(".first-instrument","backgroundColor")=="rgb(246, 244, 252)"
    assert colour(".first-instrument svg [data-candidate='12'] rect:last-of-type","fill")=="rgb(138, 54, 92)"
    assert colour(".states .first .killed","borderBottomStyle")=="solid"
    assert colour(".states .second .killed","borderBottomStyle")=="double"
    assert (ROOT/'visualizations/divisors.svg').read_text().strip() in (ROOT/'dashboard.html').read_text()
    page.emulate_media(media="print")
    assert not page.is_visible("#signed") and not page.is_visible(".rail")
    assert "11/15" in page.inner_text("#choice") and "30976" in page.inner_text("#loss")
    with browser.new_context(offline=True, has_touch=True, is_mobile=True,
                             viewport={"width":390,"height":844}) as ctx:
        phone=ctx.new_page()
        phone.goto(DASHBOARD)
        phone.tap("#no")
        assert "4, 12." in phone.inner_text("#answer")
        phone.tap(".labels")
        phone.tap('.rail a[href="#flags"]')
        phone.tap("#signed")
        assert "11/15" in phone.inner_text("#choice")
        phone.set_viewport_size({"width":740,"height":350})
        phone.tap("#reverse")
        assert phone.evaluate("document.documentElement.scrollWidth <= innerWidth")
        phone.tap(".reset")
        assert phone.input_value("#rows")=="UW"
    page.emulate_media(media="screen")
    page.evaluate("document.documentElement.style.fontSize='200%'")
    for width in (320,790,1030,1505):
        page.set_viewport_size({"width":width,"height":905})
        assert page.evaluate("document.documentElement.scrollWidth<=innerWidth"), width


@pytest.mark.parametrize("mode",["off","history","integrity","clone","denied","resize","midway"])
def test_static_cases(browser, mode):
    with browser.new_context(offline=True,java_script_enabled=mode!="off") as ctx:
        v=ctx.new_page()
        errors=[]
        v.on('pageerror',lambda err:errors.append(str(err)))
        if mode=="clone":
            v.add_init_script("window.structuredClone=undefined")
        if mode=="denied":
            v.add_init_script("window.structuredClone=()=>{throw Error('disabled')}")
        if mode=="resize":
            v.add_init_script("window.ResizeObserver=undefined")
        if mode=="midway":
            v.add_init_script("""const original=Object.getOwnPropertyDescriptor(Element.prototype,'innerHTML');
                let fail=true;
                Object.defineProperty(Element.prototype,'innerHTML',{...original,set(s){
                    if(fail && this.id=='loss'){fail=false;throw Error('failed after earlier panels');}
                    original.set.call(this,s);
                }});""")
        if mode=="history":
            v.add_init_script("history.replaceState=()=>{throw Error('history unavailable')}")
        if mode=="integrity":
            text=(ROOT/"dashboard.html").read_text()
            changed=text.replace("const SmithModel =", "const AlteredModel =",1)
            assert changed!=text
            v.set_content(changed)
        else:
            v.goto(DASHBOARD)
        assert not v.locator("html.ready").count() and not v.is_visible("#no")
        assert v.locator("main section").count()==8
        for id,case in [('answer','4, 8, 12 and 16'),('budget','729/16'),('choice','11/15'),
                        ('readings','2 × 2'),('completion','force'),('queries','2 × 2 × 3'),
                        ('loss','30976'),('deduce','undetermined')]:
            assert case in v.inner_text('#'+id),(mode,id)
        v.emulate_media(media='print')
        assert not v.is_visible(".live") and v.is_visible("#choice")
        assert not errors,errors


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
