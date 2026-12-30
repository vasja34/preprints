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

def test_groups_and_support(browser):
    from itertools import product
    from fractions import Fraction
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        el=lambda key:page.locator("#"+key)
        assert "4/5" in el("answer").inner_text()
        el("move").click()
        assert " = 0." in el("answer").inner_text() and "1/10" in el("trade").inner_text()
        el("seven").click()
        assert "4/7" in el("countsOut").inner_text()
        el("ten").click()
        assert "2/5" in el("countsOut").inner_text()
        el("defect").click()
        assert el("countsOut").inner_text().endswith("= 0.")
        assert el("sizes").inner_text().endswith("is 6.")
        el("c12").fill("2")
        assert el("countsOut").inner_text().endswith("= 1.")
        assert el("sizes").inner_text().endswith("is 8.")
        el("bad").click()
        assert "3 exceed 2 slots" in el("countsOut").inner_text()
        assert el("groups").is_hidden() and not el("sizes").inner_text()
        for bad in ("", "-1", "0.5", "100"):
            el("c11").fill(bad)
            assert "Enter six" in el("countsOut").inner_text()
        size_order=list(product(range(3),repeat=6))
        answers=page.evaluate("""sheets=>sheets.map(sheet=>{
          const xs=document.querySelectorAll("#counts input");
          xs.forEach((x,i)=>x.value=String(sheet[i]));
          xs[0].dispatchEvent(new Event("input"));
          return [document.getElementById("countsOut").textContent,
                  document.getElementById("sizes").textContent];
        })""",size_order)
        for counts,(response,placement) in zip(size_order,answers,strict=True):
            a,b,c,d,e,f=counts
            if not sum(counts) or f<c+e:
                assert not placement
                continue
            # Assign the b children independently to either type of parent.
            pairs=[r for r in range(e+1) if any(0<=b-i-2*r<=e-r for i in range(d+1))]
            if not pairs:
                assert "Impossible" in response and not placement
            else:
                assert response.endswith("= "+str(Fraction(4*min(pairs),sum(counts)))+".")
                den=min(n for n in range(1,2*sum(counts)+1)
                        if all((n*v)%(2*sum(counts))==0 for v in counts))
                assert placement.endswith("is "+str(den)+".")
        page.locator("[data-reset]").first.click()
        pins={p.get_attribute("value"):int(p.inner_text().split(" = ")[1])
              for p in el("erase").locator("option").all()[1:]}
        assert len(pins)==14
        for deleted in pins:
            el("erase").select_option(deleted)
            word=el("pinCheck").inner_text().split()[1]
            assert sorted(word)==list("1234567")
            assert {site for site,value in pins.items()
                    if sum(ch<=site[1] for ch in word[:int(site[0])])!=value}=={deleted}
            assert el("board").locator("circle").count()==14
        el("erase").select_option("")
        assert "14 outcomes" in el("pinOut").inner_text()
        assert el("board").locator("circle").count()==7


def test_distance_to_optimum(browser):
    from fractions import Fraction as Q
    with browser.new_context(offline=True) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        el=lambda key:page.locator("#"+key)
        assert "which tends to zero" in el("stability").inner_text()
        assert el("packLine").get_by_text("Packed draws").evaluate("e => e.getBBox().x > 40")
        def check(k):
            share=Q(8*k,8*k+2)
            p=Q(1,2)/share
            gap=p-Q(1,2)
            assert 1-p+p*(1-share) == Q(1,2)
            assert "including its share inside P" in el("packWhy").inner_text()
            transport=Q(1,2)*(1-share)+gap*share
            assert "chance "+str(p)+"." in el("packOut").inner_text()
            assert "is "+str(share)+"." in el("packOut").inner_text()
            assert el("packCost").inner_text()==f"Total variation = {p}. Transport distance = {transport}. Distance divided by excess = {transport/gap}."
            square=el("packLine").locator("rect")
            assert abs((float(square.get_attribute("x"))+7-34)/262-float(share))<1e-9
            assert str(share) in el("packLine").get_attribute("aria-label")
        check(1)
        el("packTen").click()
        check(10)
        page.go_back()
        check(1)
        page.go_forward()
        check(10)
        for k in (2,23,1000):
            el("copies").fill(str(k))
            check(k)
        for v in ("", "0","-1","1.5","1001"):
            el("copies").fill(v)
            assert el("packGraphic").is_hidden()
            assert not el("packCost").inner_text() and not el("packWhy").inner_text()
        page.locator("#stability [data-reset]").click()
        check(1)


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
