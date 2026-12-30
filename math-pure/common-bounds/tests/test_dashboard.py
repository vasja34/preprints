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


def test_all_cut_pairs(lab,example):
    answers=lab.evaluate("""() => {
      const results = [], x = document.querySelector('#cutX'), y = document.querySelector('#cutY');
      for (let i=0;i<=16;i++)for(let j=0;j<=16;j++) {
        x.value=i; y.value=j; x.dispatchEvent(new Event('input'));
        results.push([i,j,document.querySelector('#answer').textContent]);
      }
      return results;
    }""")
    assert len(answers)==289
    for i,j,answer in answers:
        _,p=example.regime(example.F(i,16),example.F(j,16))
        assert answer.startswith("One page" if p else "Many pages"), (i,j,answer)
        if p:
            assert 'exponent '+str(p)+'.' in answer
        if "about " in answer:
            number=answer.split("about ")[1].split('. ')[0]
            assert abs(float(number)-example.quadratic(i/16,j/16)) < 5.01e-8
    for selector,phrase in [('sixteenth','5/256'),('edge','1/3'),('solid','2/9'),('hollow','3/8')]:
        lab.locator('#'+selector).click()
        assert phrase in lab.inner_text('#answer')
    assert 'Every legal page' in lab.inner_text('#marginNote')


def test_chords_and_cross_corner(lab,example):
    assert '6 × 2/3 = 4' in lab.inner_text('#carried')
    lab.locator('#quarter').click()
    assert '4 × 1/2 = 2' in lab.inner_text('#carried')
    lab.locator('#impossible').click()
    assert 'Impossible' in lab.inner_text('#carried')
    set_fields(lab,px=6,py=10,surplus=0)
    assert '0 at the center' in lab.inner_text('#carried')
    for a,b,n in [(1,4,1),(1,4,2),(1,2,2),(3,10,7),(1,24,10),(11,23,10)]:
        set_fields(lab,sTop=a,sBot=b,visits=n)
        q=example.F(a,b)
        rows=example.contacts(q,n)
        assert cells(lab,'turns')==[[str(q*i/n),str(c),str(m),str(v)] for i,(m,c,v) in enumerate(rows,1)]
        assert str((4/q-1)/3)+' units' in lab.inner_text('#price')
    lab.locator('#changed').click()
    assert '16/7' in lab.inner_text('#price') and '7/3 units' in lab.inner_text('#price')
    lab.locator('#second').click()
    assert '24/5' in lab.inner_text('#price')


def test_matching_ends(lab,example):
    F=example.F
    for i in range(3):
        for w in range(3,8):
            h=F(1,2**w)
            set_fields(lab,style=i,width=w)
            p,q=example.changes(h,i!=0)
            expected=zip(p.data(),q.data(),strict=True)
            rows=cells(lab,'seam')
            assert [row[1:] for row in rows[:3]]==[[str(a),str(b)] for a,b in expected]
            cost=p.data()[0]+(p.data()[1]/8 if i==1 else 0)
            assert rows[3][1:]==[str(cost),str(q.witness())]
            assert ('2/3','1/3','2/9')[i] in lab.inner_text('#rateOut')


def test_inverse_trace(lab,example):
    assert 'falls short of' in lab.inner_text('#rule')
    lab.locator('#start').click()
    assert 'Step 1 ' in lab.inner_text('#decision')
    lab.locator('#advance').click()
    assert 'Step 2 ' in lab.inner_text('#decision')
    for j in range(1,5):
        z=example.F(j,16)
        for den in (252,4092,65532):
            for up in (False,True):
                set_fields(lab,place=j,den=den,direction=int(up),steps=10)
                (lo,hi), actual=example.decode(z,example.F(1,den),10,
                    lambda x,y: example.rounded_arm(x,y,den,up))
                expected=[[str(t),str(l),str(r),'Accept' if t==b else 'Reject',str(a),str(b)]
                          for t,l,r,a,b in actual]
                assert cells(lab,'readbacks')==expected
                assert f'[{lo}, {hi}]' in lab.inner_text('#certificate')
    lab.locator('#short').click()
    assert '767/4096' in lab.inner_text('#rule')


def test_phases_and_sampling(lab,example):
    F=example.F
    for raw in ([0,4,16,36,64],[0,5,16,36,64],[-8,-4,8,28,56],
                [2,3,15,36,62],[-11,42,58,-3,80],[0,7,14,35,64]):
        set_fields(lab,**{'g'+str(i):v for i,v in enumerate(raw)})
        data=[F(x,64) for x in raw]
        eps=max(abs(x-F(i*i,16)) for i,x in enumerate(data))
        start=example.initial(4,data)
        rows=example.sweep(start)
        z=example.recover(4,data,eps,1)
        for i,grid in enumerate([start,rows,z.table]):
            assert [r[1:] for r in cells(lab,'grid'+str(i))]==[
                [str(64*x) for x in r[1:4]] for r in grid[1:4]]
        assert 'σ = '+str(z.sigma)+'.' in lab.inner_text('#gridOut')
        lo,hi=z.interval(F(1,2),F(1,2))
        assert f'[{lo}, {hi}]' in lab.inner_text('#gridOut')
        if eps>F(1,8):
            assert 'exceeds 1/8' in lab.inner_text('#allocation')
            continue
        split=example.second_batch(data,eps)[2]
        assert ', '.join(map(str,split))+' pieces' in lab.inner_text('#allocation')
    lab.locator('#clean').click()
    old=cells(lab,'grid2')
    lab.locator('#noisy').click()
    assert cells(lab,'grid2')==old
    lab.locator('#break').click()
    assert 'sweeps -1/8' in lab.inner_text('#gridOut')


def test_missing_and_bad_data(lab):
    for field,value,status,table in [('cutX','17','answer','map'),('px','','carried','travel'),
                                 ('sTop','3','price','chord'),('steps','0','certificate','readbacks'),
                                 ('g2','-17','gridOut','grids')]:
        lab.locator('#'+field).fill(value)
        assert lab.locator('#'+status).get_attribute('data-error')=='true'
        assert lab.locator('#'+table+' *').count()==0
        lab.locator('[data-reset]').last.click()
        assert lab.locator('#'+table+' *').count()>0
        assert lab.locator('[data-error=true]').count()==0
    for w in [320,390,760,1024,1505]:
        lab.set_viewport_size({'width':w,'height':900})
        lab.evaluate("document.querySelectorAll('details').forEach(d=>d.open=true)")
        assert lab.evaluate("document.documentElement.scrollWidth") <= w
    ids=lab.locator('[id]').evaluate_all('els=>els.map(e=>e.id)')
    assert all(ids) and len(ids)==len(set(ids))
    for href in lab.locator('a[href]').evaluate_all("els=>els.map(e=>e.getAttribute('href'))"):
        if '#' in href and href.startswith('#'):
            assert href[1:] in ids
        if href.startswith('common-bounds') and (ROOT/'common-bounds.pdf').is_file():
            name,_,page=href.partition('#page=')
            assert (ROOT/name).is_file()
            if page:
                from pypdf import PdfReader
                assert 1<=int(page)<=len(PdfReader(ROOT/name).pages)


def test_two_bounds(lab):
    outputs=lab.evaluate("""() => {
      const answers=[], x=document.getElementById('sixCost'), y=document.getElementById('fourCost');
      for(let i=0;i<=30;i++)for(let j=0;j<=30;j++){
        x.value=i/2; y.value=j/2; x.dispatchEvent(new Event('input'));
        const p=document.querySelector('#balance circle:last-child');
        answers.push([i,j,document.getElementById('bill').textContent,document.getElementById('exchange').textContent,
          +p.getAttribute('cx'),+p.getAttribute('cy')]);
      }
      return answers;
    }""")
    allowed=[]
    assert len(outputs)==31**2
    for i,j,text,action,x,y in outputs:
        assert x==66+6*i and y==211-6*j
        # Count in 1/512 units so that the half steps are integers.
        u,v=2+i,32+j
        valid=64-u<=v
        assert text.startswith('Attainable.' if valid else 'Impossible.')
        assert f'Entries {u/2:g} and {v/2:g}. Mass {(u+v-64)/2:g}.' in text
        assert f'Total increase {(i+j)/2:g}. Larger increase {max(i,j)/2:g}.' in text
        if valid:
            allowed.append((i,j))
            assert f'[{v/2:g}, {(256-v)/2:g}]' in action
            if u<32:
                assert f'[{u/2:g}, {(64-u)/2:g}]' in action
            else:
                assert 'Skip the first exchange' in action
        else:
            assert 'overlap' in action
    assert len(allowed)==496
    assert sum(i+j==30 for i,j in allowed)==31
    assert [(i,j) for i,j in allowed if max(i,j)<=15]==[(15,15)]
    for name,outcome in [('noExtra','Mass -15.'),('keepOne','1 and 31.'),('keepOther','16 and 16.'),('shareBoth','8.5 and 23.5.')]:
        lab.locator('#'+name).click()
        assert outcome in lab.inner_text('#bill')
    for value in ['','0.25','-0.5','16']:
        lab.locator('#sixCost').fill(value)
        assert lab.locator('#balance *').count()==0
        assert 'half units' in lab.inner_text('#bill')
        assert lab.inner_text('#exchange')==''
    lab.locator('#shareBoth').click()
    assert '23.5, 104.5' in lab.inner_text('#exchange')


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
