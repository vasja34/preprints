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


@pytest.fixture(scope='module')
def example():
    import importlib.util
    spec = importlib.util.spec_from_file_location('reference', ROOT/'src/python/reference.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.fixture
def lab(browser):
    with browser.new_context(offline=True) as context:
        page=context.new_page()
        errors=[]
        page.on("pageerror",lambda e:errors.append(str(e)))
        page.on("request",lambda r:errors.append(r.url) if r.url.startswith(('http:', 'https:')) else None)
        page.goto((ROOT/"dashboard.html").as_uri())
        page.wait_for_selector('html.ready')
        yield page
        assert not errors


def set_fields(lab, **values):
    lab.evaluate("""data => {
        for(const [id,val] of Object.entries(data)) document.getElementById(id).value = val;
        document.getElementById(Object.keys(data)[0]).dispatchEvent(new Event('input'));
    }""",values)


def cells(lab,id):
    return lab.locator('#'+id+' tbody tr').evaluate_all(
        "rows=>rows.map(r=>Array.from(r.cells,c=>c.textContent))")


def test_ticket_counts_and_rejection(lab, example):
    from fractions import Fraction as F
    from itertools import product
    lab.locator('#first').select_option('3')
    assert '3/18 = 1/6' in lab.inner_text('#answer')
    assert lab.locator('#trays circle').count() == (1+2+2+1+2+3)*3
    lab.click('[data-section=question]')
    assert lab.locator('#trays circle').count() == 11
    lab.click('#changed')
    assert '3/8' in lab.inner_text('#weights')
    lab.click('#other')
    assert 'At (0, -2, -1)' in lab.inner_text('#countAnswer')
    assert '3/16' in lab.inner_text('#countAnswer')
    lab.click('#reject')
    assert 'Impossible' in lab.inner_text('#weights') and '-1/12' in lab.inner_text('#weights')
    assert not cells(lab,'cutTable') and lab.locator('#ticketBars *').count()==0
    assert lab.locator('#countAnswer').get_attribute('data-error')=='true'
    lab.click('[data-section=tickets]')
    lab.click('[data-section=counts]')
    for u in [F(0),F(1,12),F(1,8),F(11,127)]:
        set_fields(lab,num=u.numerator,den=u.denominator)
        bars=lab.locator('#ticketBars text').all_text_contents()
        assert list(map(F,bars[1:6:2]))==list(example.ladder(u))
        def q(x):
            if x<0: return 1-q(-x)
            return [F(1,2),F(1,4),u,F(0)][min(x,3)]
        triples=list(product(range(-3,4),repeat=3))
        values=lab.evaluate("""triples=>triples.map(([c,a,b])=>{
            const x=document.getElementById("cCut");
            x.value=c;
            document.getElementById("aCut").value=a;
            document.getElementById("bCut").value=b;
            x.dispatchEvent(new Event('input'));
            return Array.from(document.querySelectorAll("#cutTable tbody tr"),r=>r.cells[3].textContent);
        })""",triples)
        for triple, shares in zip(triples,values,strict=True):
            assert sum(map(F,shares))==example.flat(triple,q)


def test_outward_grid_and_queries(lab,example):
    from fractions import Fraction as F
    import json
    data=(ROOT/'visualizations/tables.js').read_text().splitlines()
    boxes,tails=[json.loads(line.split(' = ')[1][:-1]) for line in data]
    assert len(boxes)==len(tails)==21
    def atan(d,n):
        return sum(F((-1)**k,d**(2*k+1)*(2*k+1)) for k in range(n+1))
    lo=16*atan(5,17)-4*atan(239,6)
    hi=16*atan(5,16)-4*atan(239,7)
    a,b=F(398942280401432,10**15),F(398942280401433,10**15)
    assert 2*hi*a*a<1<2*lo*b*b
    for i,(l,r) in enumerate(boxes):
        assert 0<=r-l<=1 and l<=tails[i]*10**9<=r
        if i<=14:
            x=F(i,2)
            assert F(l,10**9)<=F(1,2)-b*example.primitive(128,x)
            assert F(1,2)-a*example.primitive(129,x)<=F(r,10**9)
        else:
            assert [l,r]==boxes[14]==[0,1]  # monotonicity on [7, infinity)
    lab.click('#noisy')
    assert '0.0123' in lab.inner_text('#gridAnswer')
    lab.click('[data-section=grid]')
    for n in range(1,11):
        for h in (1,2):
            for eps in (0,1000,10000):
                set_fields(lab,target=n,pitch=h,tol=eps)
                rows=cells(lab,'chainTable')
                plan=example.plan(n)
                if n==1:
                    assert rows[0][0]=='None'
                else:
                    assert len(rows)==len(plan)
                    for row,(p,q) in zip(rows,plan,strict=True):
                        assert list(map(F,row[1:]))==[F(i*h,2) for i in (n-p-q,p-n,q-n)]
                msg=lab.inner_text('#gridAnswer')
                bounds=msg.split('[')[1].split(']')[0].split(', ')
                j=len(plan)
                lower=2*n*max(0,boxes[(n-1)*h][0]-j*boxes[n*h][1]-6000*eps*(j+1))
                upper=min(10**9,2*n*boxes[(n-1)*h][1]-2*(n-1)*boxes[n*h][0])
                assert 0<=lower<=upper and [10**9*F(v) for v in bounds]==[lower,upper]


def test_window_segment(lab,example):
    from math import erfc,sqrt
    import re
    for h in (1,2):
        q=[erfc(i*h/(2*sqrt(2)))/2 for i in range(4)]
        x,y,z=(q[i]-q[i+1] for i in range(3))
        end=max(0,y+z-x,2*z-y)
        for j in range(11):
            set_fields(lab,sample=h,move=j)
            v=(end+(z-end)*j/10) if j<10 else z
            expected=example.weights([x,y,z],v)
            rows=cells(lab,'lawTable')
            assert [int(r[1]) for r in rows]==[2,2,4,4,4,4,6]
            assert [float(r[2]) for r in rows]==pytest.approx(expected,abs=5.01e-7)
            msg=lab.inner_text('#windowAnswer')
            assert [float(x) for x in re.findall('≈ ([0-9]+[.][0-9]+)',msg)]==pytest.approx(
                [sum(expected[2:]),expected[-1],sum(expected[3:6])],abs=5.01e-7)
            assert msg.endswith('= 6.' if h==1 else '= 4.')
            ring=lab.locator('#front circle')
            assert float(ring.get_attribute('cx'))==pytest.approx(310-j*21.8)
            assert float(ring.get_attribute('cy'))==pytest.approx(177-j*14.3)
    lab.click('[data-section=window]')
    lab.click('#regular')
    assert lab.input_value('#move')=='10'
    assert 'probability ≈ 0.000000' in lab.inner_text('#windowAnswer')


def test_phase_sharing(lab,example):
    from fractions import Fraction as F
    assert '1/24' in lab.inner_text('#phaseAnswer')
    assert cells(lab,'phaseTable')==[['9, 8, 8','1/2','1','1'],['9, 7, 7','1/2','-1','0']]
    lab.click('#separate')
    assert len(cells(lab,'phaseTable'))==3
    lab.click('[data-section=phases]')
    for m in (3,6,9,12):
        for cuts in [(-12,-6,-6),(-12,-6,-5),(-4*m,0,4*m),(48,-48,-48),(-3,-9,9),
                     (-4*m+5,-2,-3),(-1,-5,-9),(0,0,0),(-1,-1,-1),(-29,-10,-7)]:
            set_fields(lab,cells=m,posC=cuts[0],posA=cuts[1],posB=cuts[2])
            rows=cells(lab,'phaseTable')
            assert sum(F(r[1]) for r in rows)==1
            for counts,prob,raw,clip in rows:
                assert int(raw)==sum(map(int,counts.split(', ')))-4*m
                assert int(clip)==max(0,int(raw)) and F(prob)>0
            mean=lambda i: sum(F(r[1])*int(r[i]) for r in rows)
            gap=F(example.excess(m,cuts),64)
            adjacent=F(example.excess(m+3,cuts),64)
            assert mean(3)-max(0,mean(2))==gap and gap*adjacent==0
            msg=lab.inner_text('#phaseAnswer')
            assert f'Excess = {gap} in counts, {gap/(2*m)} as a fraction' in msg
            assert f'the excess is {adjacent} in counts' in msg


def test_rounded_bounds(lab):
    from fractions import Fraction as F
    from math import sqrt,isqrt,exp,pi
    peak=6*sqrt(3)*exp(-1.5)/sqrt(2*pi)
    for d in [6,7,11,12,17,23,24,29,30,53,54,60,6000,96648,96653,96654,600000,1000000]:
        set_fields(lab,cap=d)
        m=3*(d//6)
        k=isqrt(d//6)
        j=m-3*(k-1)
        f=F(d*d,3*(m*m-4))
        g=F(d*d,2*j*(j-2))*(F(2,3)-F(k-1,96*k))
        values=cells(lab,'budgetTable')
        assert [r[1] for r in values]==[str(2*m),str(2*m) if j==m else f'{2*j} to {2*m}']
        for row,value,limit in zip(values,[f,g],[4/3,21/16],strict=True):
            assert float(row[2])==pytest.approx(peak*value,abs=5.01e-7)
            assert float(row[3])==pytest.approx(peak*limit,abs=5.01e-7)
        expected='Mixing gives' if g<f else ('single resolution gives' if f<g else 'agree')
        assert expected in lab.inner_text('#capAnswer')
    lab.click('[data-section=budget]')
    assert lab.input_value('#cap')=='6000'
    lab.click('#larger')
    assert 'Mixing gives' in lab.inner_text('#capAnswer')


def test_placement_against_power_series(lab):
    from math import gamma,sqrt,fsum,factorial,erfc
    # Integrate sqrt(x) exp(-x²/4) by its power series. Normalize by the gamma integral.
    def share(x):
        assert 0<=x<5
        return fsum((-x*x/4)**k*x**1.5/(factorial(k)*(2*k+1.5))
                    for k in range(50))/(sqrt(2)*gamma(.75))
    def level(p):
        if not p: return 0
        x=0
        for i in range(1,42):
            y=x+5*2**(-i)
            if share(y)<p: x=y
        return x
    def q(x):
        return erfc(x/sqrt(2))/2
    lab.click('#moveMass')
    assert lab.input_value('#transfer')=='25'
    lab.click('[data-section=placement]')
    for n,pct in [(2,0),(2,80),(5,15),(6,0),(6,25),(14,41),(31,0),(32,1),(32,80)]:
        set_fields(lab,levels=n,transfer=pct)
        p=pct/100
        x=[level(p+(1-p)*i/n) if i else 0 for i in range(n)]
        terms=[q(a)-2*q(b)+q(2*b-a) for a,b in zip(x,x[1:])]+[q(x[-1])]
        shares=[p+(1-p)/n]+[(1-p)/n]*(n-1)
        rows=cells(lab,'levelTable')
        heights=lab.locator('#massBars rect').evaluate_all('rs=>rs.map(r=>Number(r.getAttribute("height")))')
        assert len(rows)==n
        assert [float(r[1]) for r in rows]==pytest.approx(x,abs=6e-6)
        assert [float(r[2]) for r in rows]==pytest.approx(shares,abs=5.01e-7)
        assert [float(r[3]) for r in rows]==pytest.approx(terms,abs=6e-7)
        assert [v/sum(heights) for v in heights]==pytest.approx(shares,abs=1e-12)
        message=lab.inner_text('#designAnswer')
        assert float(message.split('≈ ')[1].split('. ')[0])==pytest.approx(sum(terms),abs=6e-7)
        assert float(message.split('≈ ')[2].split('. ')[0])==pytest.approx(n*sum(terms),abs=6e-6)
        assert float(message.split('= ')[-1].rstrip('.'))==pytest.approx((n-1)*p*p,abs=1e-12)


def test_missing_and_bad_inputs(lab):
    for name,value,answer,plot in [
        ('num',-1,'weights','ticketBars'),('den',0,'weights','cutTable'),
        ('cCut',2.5,'countAnswer','cutTable'),('aCut',-4,'countAnswer','cutTable'),
        ('bCut','','countAnswer','cutTable'),('target','1e0','gridAnswer','chainTable'),
        ('tol',10001,'gridAnswer','chainTable'),('move',11,'windowAnswer','front'),
        ('posB',-49,'phaseAnswer','phaseTable'),('posA',49,'phaseAnswer','phaseTable'),
        ('posC',1.5,'phaseAnswer','phaseTable'),('cap',5,'capAnswer','budgetTable'),
        ('cap',1000001,'capAnswer','budgetTable'),('transfer',81,'designAnswer','levelTable'),
        ('levels',33,'designAnswer','massBars')]:
        old=lab.input_value('#'+name)
        set_fields(lab,**{name:value})
        assert lab.locator('#'+answer).get_attribute('data-error')=='true'
        assert lab.locator('#'+plot+' *').count()==0
        set_fields(lab,**{name:old})
        assert lab.locator('[data-error=true]').count()==0
        assert lab.locator('#'+plot+' *').count()>0


def test_diagrams_and_small_screen(lab):
    for width in [320,390,769,1150,1505]:
        lab.set_viewport_size(dict(width=width,height=740))
        for n in (1,3):
            set_fields(lab,first=n,levels=32,transfer=80,num=103,den=999)
            assert lab.evaluate('document.body.scrollWidth <= innerWidth')
            for g in lab.locator('svg.figure').all():
                assert g.get_attribute('aria-label') and g.is_visible()
                assert g.evaluate("""s=>{
                    const v=s.viewBox.baseVal;
                    const boxes=Array.from(s.querySelectorAll('text'),t=>t.getBBox());
                    return boxes.every((a,i)=>a.x>=-1 && a.y>=-2 && a.x+a.width<=v.width+1 &&
                        a.y+a.height<=v.height+2 && boxes.slice(i+1).every(b=>
                            a.x>=b.x+b.width || b.x>=a.x+a.width ||
                            a.y>=b.y+b.height || b.y>=a.y+a.height));
                }"""),g.get_attribute('id')


def test_changed_parameters_survive_print(lab):
    from io import BytesIO
    from pypdf import PdfReader
    set_fields(lab,cells=9,posC=-18,posA=-9,posB=-9,levels=13,transfer=37)
    lab.emulate_media(media="print")
    assert not lab.locator(".live:visible").count()
    pages=PdfReader(BytesIO(lab.pdf(format='A4'))).pages
    plain=''.join(''.join(pg.extract_text() for pg in pages).split())
    for item in ['m=9,quarter-cellinputs(-18,-9,-9)', 'Excess=3/8incounts,1/48',
                 'n=13,moved37%', '1.6428']:
        assert item in plain,item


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
