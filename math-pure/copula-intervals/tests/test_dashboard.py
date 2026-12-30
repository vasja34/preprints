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


def test_no_scripts_and_failed_start(browser):
    for mode in ("disabled", "failed"):
        with browser.new_context(offline=True, java_script_enabled=mode=="failed") as ctx:
            if mode=="failed":
                ctx.add_init_script("history.replaceState=()=>{ throw Error('simulated history failure') }")
            view=ctx.new_page()
            errors=[]
            view.on("pageerror",lambda e: errors.append(str(e)))
            view.goto((ROOT/"dashboard.html").as_uri())
            if mode=="failed":
                assert errors and "simulated history failure" in errors[0],errors
            assert view.locator(".live:visible").count()==0
            assert view.locator(".fallback").is_visible()
            assert view.locator("svg.figure").first.locator("*").count()>3
            assert view.locator(".proof").first.is_visible()
            assert all(view.locator(a.get_attribute("href")).count()==1 for a in view.locator(".rail a").all())
            view.emulate_media(media="print")
            assert view.locator(".rail").is_hidden()
            assert view.locator("svg.figure").first.is_visible()


def test_keyboard_reset_and_links(browser):
    with browser.new_context(offline=True) as ctx:
        view=ctx.new_page()
        errors=[]
        view.on("pageerror",lambda e: errors.append(str(e)))
        view.goto((ROOT/"dashboard.html").as_uri())
        view.set_viewport_size(dict(width=390,height=844))
        primary=view.locator("button.primary")
        ans=view.locator("#answer")
        original=ans.inner_text()
        primary.press("Enter")
        changed=ans.inner_text()
        assert changed!=original
        view.locator(".paths-in a").first.click()
        assert "#" in view.url
        view.go_back()
        assert ans.inner_text()==changed
        view.go_back()
        assert ans.inner_text()==original
        view.go_forward()
        assert ans.inner_text()==changed
        view.reload()
        assert ans.inner_text()==changed
        view.locator("[data-reset]").last.press("Space")
        assert ans.inner_text()==original
        assert not errors
        view.emulate_media(media="print")
        assert view.locator(".live:visible").count()==0
        assert ans.is_visible() and view.locator(".proof").first.is_visible()

def test_permutations_repair_and_payment(browser):
    from itertools import permutations
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        el=lambda key:page.locator("#"+key)
        assert el("search").inner_text().startswith("2 of 2")
        el("seven").click()
        assert "0 of 5040" in el("search").inner_text()
        assert "(2 + 1)/2 = 3/2" in el("answer").inner_text()
        for bad in ("1123456", "", "12", "a123456"):
            el("wordA").fill(bad)
            assert "invalid" in el("search").inner_text() and el("rooks").is_hidden()
        for a,b in [("3412","1423"),("31425","24531"),("12345678","12345678")]:
            el("wordA").fill(a)
            el("wordB").fill(b)
            n=len(a)
            if a==b:
                assert el("search").inner_text().startswith("1 of 40320")
            else:
                def h(w):
                    return [sum(int(p)<=j for p in w[:i]) for j in range(1,n) for i in range(1,n)]
                mid=[x+y for x,y in zip(h(a),h(b),strict=True)]
                ok=sum(all(abs(m-2*v)<=1 for m,v in zip(mid,h(w),strict=True))
                       for w in permutations(sorted(a)))
                assert el("search").inner_text().startswith(str(ok)+" of ")
        page.locator("[data-reset]").first.click()
        cases=el("allow").locator("option").all()
        assert len(cases)==21
        for option in cases:
            token=option.get_attribute("value")
            el("allow").select_option(token)
            failed=token in ("", "+34", "-52", "+43", "-25")
            assert ("0 of 5040" in el("repairOut").inner_text().split(". ")[1][:9])==failed
            assert bool(el("repairBoard").locator("rect").count())==failed
            if token=="+34":
                assert el("failures").inner_text()=="52 gives 1 below 2."
        edges="03 01 34 45 56 35 16 12 02 26 04".split()
        plans=[]
        for i in range(6):
            el("plan").select_option(str(i))
            w=el("payOut").inner_text().split("(")[1][:11]
            plans.append(w)
            assert el("triple").inner_text().endswith("= 1/2.")
            assert all(sum(int(z) for e,z in zip(edges,w,strict=True) if v in e)==2 for v in "0123456")
            assert "sum to 1" in el("cancel").inner_text()
        assert all(max(col)=="2" for col in zip(*plans,strict=True))


def test_scale_and_selected_coordinates(browser):
    from fractions import Fraction
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        el=lambda key:page.locator("#"+key)
        for r,d,a,k in [(5,2,1,1),(12,7,3,3),(7,99,98,4),(8,5,2,10)]:
            for key,val in zip(("length","denom","numer","scale"),(r,d,a,k),strict=True):
                el(key).fill(str(val))
            for hide in (1,2,r):
                el("hide").fill(str(hide))
                got=el("slice").inner_text()
                vec=list(map(Fraction,got.split("(")[1].split(")")[0].split(", ")))
                assert sum(vec)==k*(2+Fraction(a,d)) and len(vec)==r
                assert all(0<=v<=k and (i==hide or v.denominator==1) for i,v in enumerate(vec,1))
                assert ("whole board exists" in got)==(k%d==0)
            el("lift").click()
            assert "whole board exists" in el("slice").inner_text()
        el("numer").fill("2")
        el("denom").fill("4")
        assert "reduced" in el("slice").inner_text() and not el("pool").inner_text()


def test_joint_choices(browser):
    from itertools import product
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        el=lambda key:page.locator("#"+key)
        el("other").click()
        assert "Showing t = 0" in el("jointOut").inner_text()
        el("off").click()
        assert el("other").is_disabled()
        el("y").fill("2")
        assert el("jointWeights").is_hidden()
        assert "No common t" in el("jointOut").inner_text()
        for invalid in ("", "00 00", "21"):
            el("allowed").fill(invalid)
            assert "distinct" in el("jointOut").inner_text()
        trials=[]
        expected=[]
        for k in range(1,5):
            for mask in range(1,16):
                words=" ".join(f"{j:02b}" for j in range(4) if mask>>j&1)
                feasible={}
                for row in product(range(k+1),repeat=4):
                    if sum(row)==k and all(not v or mask>>j&1 for j,v in enumerate(row)):
                        a,b,c,d=row
                        feasible.setdefault((c+d,b+d),[]).append(d)
                for x,y in product(range(k+1),repeat=2):
                    trials.append([k,x,y,words])
                    expected.append(feasible.get((x,y)))
        got=page.evaluate("""trials=>trials.map(row=>{
          ["k","x","y","allowed"].forEach((id,j)=>document.getElementById(id).value=row[j]);
          document.getElementById("allowed").dispatchEvent(new Event("input"));
          return document.getElementById("jointOut").textContent;
        })""",trials)
        for result,answers in zip(got,expected,strict=True):
            if answers:
                assert f"range {min(answers)} to {max(answers)}." in result
            else:
                assert result.endswith("No common t exists.")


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
