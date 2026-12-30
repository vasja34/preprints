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
from fractions import Fraction as F
from importlib.util import spec_from_file_location, module_from_spec
from io import BytesIO
from itertools import product
import re

from pypdf import PdfReader

spec = spec_from_file_location("field_checks", ROOT/"src/python/reference.py")
ref = module_from_spec(spec)
spec.loader.exec_module(ref)


@pytest.fixture
def page(browser):
    with browser.new_context(offline=True) as context:
        view=context.new_page()
        view.set_default_timeout(4500)
        errors=[]
        view.on("pageerror",lambda error:errors.append(str(error)))
        view.on("console",lambda message:errors.append(message.text)
                if message.type in ("error","warning") else None)
        view.goto((ROOT/"dashboard.html").as_uri())
        assert view.locator("html.ready").count()==1
        yield view
        assert not errors


def read(view,selector):
    return view.locator(selector).inner_text()


def change(view, id_, x):
    view.locator("#"+id_).evaluate("""(input,v)=>{
      input.value=String(v);
      for(const t of ["input","change"]) input.dispatchEvent(new Event(t,{bubbles:true}));
    }""",x)


def f(x):
    return str(x).replace("-","−")


def test_trace_history_keyboard_and_reset(page):
    assert "Missing fraction = 1/2" in read(page,"#answer")
    page.locator("#single").press("Enter")
    assert page.locator("#next").get_attribute("visibility")=="hidden"
    page.locator("#flat").click()
    assert "fraction = 0" in read(page,"#answer")
    page.locator(".paths-in a").first.click()
    assert page.url.endswith("#depth")
    page.locator("#nine").click()
    assert "r = 0." in read(page,"#rank")
    page.go_back()
    assert "r = 1/2" in read(page,"#rank")
    page.go_back()
    assert "fraction = 0" in read(page,"#answer")
    page.go_back()
    assert "one square high" in read(page,"#answer")
    page.go_forward()
    assert "fraction = 0" in read(page,"#answer")
    page.locator(".rail .reset").click()
    assert "fraction = 1/2" in read(page,"#answer")


def test_finite_outputs_table_and_bad_second_column(page):
    page.locator("#swap").click()
    assert "short of 1/2 by 1/4" in read(page,"#mistake")
    page.locator("#nine").click()
    page.locator("#swap").click()
    assert "happens to work" in read(page,"#mistake")
    for p,h,a in [(7,3,49),(5,4,25),(3,4,81),(2,4,6),(7,4,8),(2,1,90)]:
        change(page,"prime",p)
        change(page,"digits",h)
        change(page,"factor",a)
        rank=F(max(h-ref.valuation(a,p),0),h)
        assert "r = "+f(rank)+"." in read(page,"#rank")
        assert page.locator("#places span.off").count()==h*(1-rank)
        x=(1-rank)/4
        assert page.locator("#signs td").all_text_contents()==list(map(f,[x,F(1,2)-x,F(1,2)-x,x]))
        assert f"Variance of Y + D = {f(2-2*rank)}." in read(page,"#contrast")


def test_two_laws_tie_and_recover(page):
    assert page.locator("#reports td").all_text_contents()==[
      "1/4","1/8","0","1/8","4","1/2","1/2","1/4","0","1/4","1","1/4","3/4","3/8","1/4","1/8","2","1/4"]
    assert read(page,"#back")=="Centered scores 4, 0, −1, −3."
    page.locator("#shift").click()
    assert page.locator("#card0").input_value()=="2"
    assert read(page,"#back")=="Centered scores 4, 0, −1, −3."
    page.locator("#changed").click()
    assert read(page,"#back")=="Centered scores 3, 1, −1, −3."
    assert page.locator("#sweep td").all_text_contents()[:3]==["1","1","1"]
    page.locator("#ties").click()
    assert page.locator("#reports tr").nth(1).locator("td").all_text_contents()[-2:]==["0","0"]
    page.locator("#constant").click()
    assert "Zero calibration" in read(page,"#forecast")
    page.locator("#reveal").click()
    assert "price = 1/2" in read(page,"#forecast")
    page.locator("#original").click()
    page.locator("#nine").click()
    page.locator("#scope").select_option("window")
    assert "No inverse" in read(page,"#back")
    assert page.locator("#sweep td").all_text_contents()==["0"]*3+["—"]*3


def test_free_scores_and_window_independently(page):
    page.locator("#scope").select_option("window")
    for xs,p,h,a in (([-12,1,-3,24],7,3,49),([5,4,4,-6],2,4,6),([3,1,3,2],5,4,25)):
        for i,x in enumerate(xs):
            change(page,"card"+str(i),x)
        change(page,"prime",p)
        change(page,"digits",h)
        change(page,"factor",a)
        rank=F(max(h-ref.valuation(a,p),0),h)
        assert read(page,"#back")=="Centered scores "+", ".join(
            f(x-F(sum(xs),4)) for x in sorted(xs,reverse=True))+"."
        for s in (1,2,3):
            change(page,"slots",s)
            assert read(page,"#total").endswith(" = "+f(ref.price(xs,s,rank))+".")
            top,u,v=ref.sector_reports(s,rank)
            for i in range(1,4):
                row=page.locator("#reports tr").nth(i-1).locator("td").all_text_contents()
                assert row[:4]==list(map(f,(top[i],u[i],v[i],top[i]-u[i]-v[i])))
            assert read(page,"#rectangle tr:last-child td:last-child")=="?"
            page.locator("#reveal").click()
            assert read(page,"#forecast").endswith("price = "+f(ref.price([-3,-1,0,4],s,rank))+".")
    old=read(page,"#total")
    for x in ("","3.5","-13","25"):
        page.locator("#card1").fill(x)
        assert read(page,"#total")==old
        assert "last valid" in read(page,"#card-error")
    page.locator("#card1").fill("24")
    assert page.locator("#shift").is_disabled()
    assert "last valid" not in read(page,"#card-error")


def test_hidden_trial(page):
    page.evaluate("""() => {
      const save=Math.random;
      let i=0;
      try {
        Math.random=()=>[0,.5,.75,.99][i++%4];
        document.getElementById("blind").click();
      } finally { Math.random=save; }
    }""")
    assert "relative" in read(page,"#deal")
    assert page.locator("#sweep td").all_text_contents()[3:]==["?"]*3
    assert "Try your answer" in read(page,"#back")
    page.locator("#uncover").click()
    assert "−6, 0, 3, 6" in read(page,"#deal")
    assert "21/4, 9/4, −3/4, −27/4" in read(page,"#back")
    page.locator("#release").click()
    assert "4, 0, −1, −3" in read(page,"#back")


def test_thinning_and_change_of_probes(page):
    assert "5/32" in read(page,"#signal") and "1/16" in read(page,"#common")
    page.locator("#erase-law").click()
    assert "5/32" in read(page,"#signal") and read(page,"#common").endswith("= 0.")
    assert "constant" in read(page,"#diagnosis")
    page.locator("#restore-law").click()
    page.locator("#chord").uncheck()
    assert "p⁴" in read(page,"#loops") and "1/16" in read(page,"#signal")
    page.locator("#chord").check()
    page.locator("[data-edge='0']").click()
    assert "No negative" in read(page,"#loops")
    page.locator("[data-edge='4']").click()
    assert "2p³" in read(page,"#loops")
    change(page,"keep",3)
    assert "gap is "+f(ref.response(16,F(3,10)))+"." in read(page,"#signal")
    # Compare all sign settings against the elimination of actual matrices.
    results=page.evaluate("""() => [false,true].flatMap(c=>Array.from({length:32},(_,s)=>{
      const {scale,numerator}=crossings.loops(s,c,7); return crossings.q(numerator/scale,scale);
    }))""")
    assert results==[f(ref.response(n,F(7,10),c)) for c in (False,True) for n in range(32)]
    change(page,"keep",0)
    assert "No edge survives" in read(page,"#diagnosis")


def test_homology_requires_a_complex(page):
    assert "4 − 1 − 0 = 3" in read(page,"#homology")
    page.locator("#paper-chain").click()
    assert page.locator("#chains td").all_text_contents()==["1","1","1/2","0","2","1"]
    assert read(page,"#homology").endswith("= 3.")
    page.locator(".rail .reset").click()
    before=read(page,"#chains")
    page.locator("#broken").check()
    assert "No integer complex" in read(page,"#homology")
    assert read(page,"#chains")==before and "27t" in read(page,"#composite")
    page.locator("#broken").uncheck()
    for p,h,a,b in ((7,3,49,7**2),(5,4,25,1),(3,4,27,6),(2,3,8,2)):
        for name,value in (("prime",p),("digits",h),("factor",a),("other",b)):
            change(page,name,value)
        lost=sum(min(h,ref.valuation(x,p)) for x in (a,b))
        assert read(page,"#homology").endswith(" = "+str(lost)+".")


def test_witness_endpoints_and_six_pairs(page):
    for i in range(10):
        change(page,"budget",i)
        for id_,boundary in (("dyad",6),("triad",4)):
            path=page.locator("#"+id_+" path")
            assert (path.get_attribute("stroke")!="none")==(i>=4)
            assert (path.get_attribute("fill")!="none")==(i>=boundary)
    assert read(page,"#within")=="4" and read(page,"#across")=="5"
    page.locator("[data-point='3']").click()
    assert read(page,"#cut").endswith("= 4.")
    page.locator("#balanced").click()
    assert read(page,"#cut").endswith("= 0.")
    counts=page.evaluate("() => Array.from({length:64},(_,i)=>crossings.cutCounts(i))")
    for n,row in enumerate(counts):
        a,b=(n&7).bit_count(),(n>>3).bit_count()
        assert row["across"]-row["within"]==(a-b)**2
    for k in range(2,9):
        change(page,"order",k)
        assert "is "+f(F(k*2**(k-1),2**k-1))+"." in read(page,"#stretch")


@pytest.mark.parametrize("mode",["no-script","failed-init"])
def test_static_fallback(browser,mode):
    with browser.new_context(offline=True,java_script_enabled=mode!="no-script") as ctx:
        p=ctx.new_page()
        if mode=="no-script":
            p.goto((ROOT/"dashboard.html").as_uri())
        else:
            # Simulate a missing data dependency. The second script remains valid.
            raw=(ROOT/"dashboard.html").read_text()
            assert raw.count("<script>")==2
            p.set_content(re.sub(r"<script>.*?</script>","",raw,flags=re.S,count=1))
        assert p.locator("html.ready").count()==0
        assert all(not elem.is_visible() for elem in p.locator(".live").all())
        for node,part in [("#answer","1/2"),("#rank","1/2"),("#total","= 1."),("#back","−3."),
                          ("#forecast","1/2"),("#signal","5/32"),("#homology","= 3."),
                          ("#comparison","5/12"),("#stretch","12/7"),("#common","1/16")]:
            assert part in read(p,node)
        assert p.locator("section").count()==9


def test_print_uses_changed_values(page):
    change(page,"factor",7)
    page.locator("#changed").click()
    page.locator("#erase-law").click()
    page.locator("#reveal").click()
    page.emulate_media(media="print")
    assert page.locator(".live:visible").count()==0
    slides=PdfReader(BytesIO(page.pdf(format="A4",print_background=True,prefer_css_page_size=True)))
    pages=[" ".join(p.extract_text().split()) for p in slides.pages]
    assert len(pages)==9 and all(len(s)>400 for s in pages)
    assert "modulo 9" in pages[1] and "7" in pages[1]
    assert "3, 3, 3, 3" in pages[2]
    assert "constant law" in pages[-1] and "ORCID" in pages[-1]


def test_offline_grid(page):
    # Every admissible window multiplied by extremal card gaps, and each
    # network against these calibration factors, has a reduced display.
    ranks=sorted({F(h-v,h) for h in range(1,5) for v in range(0,h+1)})
    cards=list(product((-12,1,24),repeat=4))
    rows=page.evaluate("""([ranks,decks])=>{
       const {q,reports,sweep}=crossings;
       return ranks.flatMap(r=>decks.map(d=>{
          const a=sweep(d,r);
          return [a.prices.map(x=>q(x)),a.shape?.map(x=>q(x))||null,
              [1,2,3].map(s=>reports(d,s,r).terms.flat().map(x=>q(x)).length)];
       }));
    }""",[[float(r) for r in ranks],cards])
    for (r,d),(costs,shape,lengths) in zip(product(ranks,cards),rows,strict=True):
        assert costs==[f(ref.price(d,i,r)) for i in (1,2,3)]
        assert lengths==[18,18,18]
        assert shape==([f(x-F(sum(d),4)) for x in sorted(d,reverse=True)] if r else None)


def test_zoom_back_to_cycle_signs(page):
    assert page.locator("#read-signs td").all_text_contents()==[
        "DA","8/5","6/5","ABCD","−","AC","8/5","6/5","ABC","−"]
    for chord in (False,True):
        page.locator("#chord").set_checked(chord)
        for n in range(1<<(4+chord)):
            labels=page.evaluate("""n=>{
              const bit=history.state.fieldView.minus;
              for(let i=0;i<5;++i) {
                if((bit^n)&(1<<i))document.querySelector('[data-edge="'+i+'"]').click();
              }
              return [...document.querySelectorAll('#read-signs tr')].map(row=>
                  [...row.cells].map(cell=>cell.textContent));
            }""",n)
            for row,mask in zip(labels,[15,23] if chord else [15],strict=True):
                d=ref.rank_gap(n,mask)
                assert row[1:3]==[f(F(2*(3+d),5)),"6/5"]
                assert row[-1]==("−" if d else "+")
            before=read(page,"#read-signs")
            page.locator("#switch-a").click()
            assert read(page,"#read-signs")==before
    page.locator("#erase-law").click()
    assert page.locator("#read-signs tr td:last-child").all_text_contents()==["unknown","unknown"]
