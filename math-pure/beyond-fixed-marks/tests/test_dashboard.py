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
    errors = []
    with browser.new_context(offline=True, viewport={"width": 1300, "height": 800}) as ctx:
        view = ctx.new_page()
        view.set_default_timeout(4500)
        view.on("pageerror", lambda exc: errors.append(str(exc)))
        view.on("request", lambda req: errors.append(req.url) if not req.url.startswith("file:") else None)
        view.goto((ROOT/"dashboard.html").as_uri())
        assert view.locator("html.ready").count() == 1
        yield view
        assert not errors


def action(box, name):
    return box.locator(f'[data-do="{name}"]')


def set_values(box, **inputs):
    for key, value in inputs.items():
        f = box.locator(f'[name="{key}"]')
        if key in ("guess", "mode"):
            # The label “1” belongs to value "0" in the window experiment.
            index = f.locator(f'option[value="{value}"]').evaluate("o=>o.index")
            f.select_option(index=index)
            assert f.input_value() == str(value)
        else:
            f.fill(str(value))


def bench(page, name):
    return page.locator("#" + name + " .bench")


def run(box, guess, **inputs):
    set_values(box, **inputs, guess=guess)
    action(box, "run").click()
    return box.locator(".result")


def rows(result, i=0):
    return result.locator("table").nth(i).locator("tbody tr").evaluate_all(
        """rs=>rs.map(r=>[...r.cells].map(c=>{
          const value=c.querySelector("details .evidence");
          return (value||c).textContent.trim();
        }))""")


def check_answer(box, yes=True):
    message = box.locator(".status").inner_text().split(".")[0]
    assert message.startswith("Your " if yes else "Check your ")
    assert message.endswith("prediction agrees" if yes else "prediction")


def test_first_overlap_and_history(page):
    root = page.locator("#question")
    assert not root.locator(".hand").is_visible()
    assert root.locator(".start-board svg").count() == 1
    assert (ROOT/"visualizations/halves.svg").read_text().strip() in (ROOT/"dashboard.html").read_text()
    for guess, note in [("0", "Reject this placement"), ("1/2", "Reject the repeat"), ("1/4", "Yes.")]:
        root.locator(f'[data-gap="{guess}"]').press("Enter")
        assert note in root.locator("#gap-note").inner_text()
        assert root.locator("[aria-pressed=true]").get_attribute("data-gap") == guess
        assert root.locator(".start-board svg").is_visible()
        assert root.locator("svg:visible").count() == 1
    action(root, "undo").click()
    assert "repeat" in root.locator("#gap-note").inner_text()
    action(root, "redo").click()
    assert "Yes." in root.locator("#gap-note").inner_text()
    for destination in ["cut", "menu"]:
        page.locator(f'.rail a[href="#{destination}"]').click()
        assert page.url.endswith("#"+destination)
    page.go_back()
    assert page.url.endswith("#cut")
    page.go_forward()
    assert page.url.endswith("#menu")
    assert "Yes." in root.locator("#gap-note").inner_text()
    action(root, "reset").click()
    assert not root.locator(".hand").is_visible() and action(root, "undo").is_disabled()
    assert root.locator(".start-board svg").get_attribute("viewBox") == "0 0 406 184"
    assert page.evaluate("new Set([...document.querySelectorAll('[id]')].map(e=>e.id)).size === document.querySelectorAll('[id]').length")


def test_unknown_piece_inference_and_undo(page):
    board = page.locator(".challenge")
    ask = lambda i: board.locator(f"[data-query='{i}']")
    bet = lambda i: board.locator(f"[data-bet='{i}']")
    message = board.locator(".decision")
    assert bet(1).is_disabled()
    ask(0).click()
    bet(1).click()
    assert "Too early" in message.inner_text() and "1/2" not in message.inner_text()
    bet(3).click()
    assert message.inner_text().startswith("Correct.") and "above" in message.inner_text()
    ask(1).click()
    bet(1).click()
    assert "1/2" in message.inner_text() and "spent 2" in message.inner_text()
    action(board, "undo").click()
    assert "1/2" not in message.inner_text() and bet(1).is_enabled()
    action(board, "redo").click()
    for value, pos in [("4/9",0), ("2/3",2), ("1/1",2), ("0/1",0), ("2/4",1)]:
        action(board, "next").click()
        assert "unasked" in board.locator(".readings").inner_text()
        assert not any(x in message.inner_text() for x in ["1/2", "4/9", "2/3", "2/4"])
        ask(int(pos != 0)).click()
        if pos == 1:
            bet(3).click()
            assert "Correct." in message.inner_text()
            ask(0).click()
        bet(pos).click()
        assert "Correct." in message.inner_text() and value in message.inner_text()
        assert "spent "+str(1+(pos==1)) in message.inner_text()
    action(board,"reset").click()
    assert action(board,"undo").is_disabled()
    assert "Piece 1 of 6" in board.locator(".readings").inner_text()


def test_both_schedules(page):
    from fractions import Fraction as Q
    from math import ceil
    box = bench(page, "cut")
    for cut, rank in [("1/2","1/2"),("2/3","2/3"),("1/3","1/2"),("4/7","1/2"),
                      ("1/4","1/4"),("2/5","0"),("2/5","1")]:
        r, c = Q(rank), Q(cut)
        truth = (r>=c)+(r>c)
        result = run(box, truth, c=cut, r=rank, k=2)
        check_answer(box)
        data = rows(result)
        assert len(data)==4
        for i, rule in enumerate(["W","S"]):
            gap, leaves = Q(1), 0
            for k in [1,2]:
                width, count = k*k+i*k, ceil(c**(-k*k))
                leaves += width*count
                gap *= (1-r**width)**count
                assert data[2*i+k-1] == [rule+" · "+str(k),str(width),str(count),str(leaves),
                                          str(count*r**width),str(gap)]
                if k==1:
                    bar = result.locator(f'[data-gap-rule="{rule}"]')
                    assert abs(float(bar.get_attribute("width"))/248-float(gap)) <= 1.01e-6
    result = run(box, 3, c="1/100",r="3/4",k=4)
    check_answer(box,False)
    assert "Unsupported expansion" in result.inner_text()
    assert "Factored" in result.inner_text() and rows(result)[-1][2]==str(100**16)


def test_window_trials_include_rejections_and_partial_status(page):
    from fractions import Fraction as Q
    from math import ceil
    box = bench(page,"window")
    for low,high,goal,correct,kept in [("1/4","3/4",2,1,[2,3]),("1/3","2/3",3,2,[4,5,7]),
                                      ("0","1",4,0,[1,2,3,4])]:
        result = run(box,correct,lo=low,hi=high,rows=goal)
        check_answer(box)
        l,h = Q(low),Q(high)
        passed=[]
        for n,row in enumerate(rows(result),1):
            m,eps = ceil((2/(h+l))**n), Q(1,4*2**len(passed))
            a,b = 1-(1-l**n)**m,(1-h**n)**m
            ok = max(a,b)<=eps
            assert row==[str(len(passed)),str(eps),str(n),str(m),str(a),str(b),"Accept" if ok else "Reject"]
            if ok:
                passed.append(n)
        assert passed==kept
    result = run(box,2,lo="49/100",hi="51/100",rows=1)
    assert "Search incomplete" in result.inner_text() and "Unsupported" in result.inner_text()
    assert box.locator(".status").get_attribute("data-kind")=="unsupported"
    assert all(r[-1]=="Reject" for r in rows(result))


def test_directed_ruler(page):
    box = bench(page,"ruler")
    for a,b,n in [(1,3,3),(1,3,2),(7,3,5),(2,7,5),(2,7,0),(0,20,20),(3,3,4)]:
        cost = max(0,min(n,b)-min(n,a))
        result = run(box,min(cost,2),a=a,b=b,n=n)
        check_answer(box)
        actual = rows(result)
        assert len(actual)==n+1
        for t, row in enumerate(actual):
            x,y = [len(set(range(c,t))) for c in (a,b)]
            d = max(x-y,0)
            assert list(map(int,row))==[t,x,y,d,max(y-x,0),cost-d,abs(t-min(b,n))]
            assert 0 <= cost-d <= abs(t-min(b,n))
        assert max(int(row[3]) for row in actual)==cost

        # When a marker is on the floor, the dashed line must stop clear of its label.
        assert result.locator("svg").evaluate("""svg => {
          const rule=svg.querySelector('line[stroke-dasharray]').getBBox();
          return [...svg.querySelectorAll('text')].every(t=>{
            const b=t.getBBox();
            return b.y+b.height<rule.y || b.y>rule.y+rule.height;
          });
        }""")


def test_reconstruct_two_columns_from_all_charges(page):
    from fractions import Fraction
    from itertools import product
    box=bench(page,"ceiling")
    def costs(a,b):
        return Fraction(sum(max(0,l-r) for l,r in zip(a,b)),2)
    def alternatives(z,v):
        # Add the observed excess only to clipped columns that touch the ceiling.
        excess=sum(max(0,h-v) for h in z)
        clipped=tuple(min(v,h) for h in z)
        for add in product(range(excess+1),repeat=2):
            if sum(add)==excess and all(a==0 or h==v for a,h in zip(add,clipped)):
                yield tuple(a+h for a,h in zip(add,clipped))
    for x,y,v in [((2,0),(0,2),1),((2,0),(0,2),0),((3,2),(4,0),1),
                  ((8,8),(8,8),1),((8,8),(1,6),3),((1,1),(2,0),1)]:
        result=run(box,"own",a=x[0],b=x[1],c=y[0],d=y[1],v=v)
        item=result.locator(".compatible")
        if max(x)<=v or max(y)<=v:
            assert not item.count()
            continue
        pairs=[(costs(p,q),costs(q,p)) for p,q in product(alternatives(x,v),alternatives(y,v))]
        statement=item.inner_text()
        assert f"Compatible pairs = {len(pairs)}." in statement
        assert ("two costs are fixed" in statement)==(min(pairs)==max(pairs))
        for f,r in [min(pairs),max(pairs)]:
            assert f"gives {f} from X to Y and {r} in reverse" in statement


def test_profile_is_read_from_the_cost_vector(page):
    from fractions import Fraction as Q
    from itertools import product
    box = bench(page, "ceiling")
    def cells(t):
        return {(j,k) for j,n in enumerate(t) for k in range(n)}
    def cost(x,y):
        return Q(len(cells(x)-cells(y)),2)
    for x,y,v in [((1,1),(2,0),0),((1,1),(2,0),1),((1,1),(2,0),2),((2,2),(3,1),2),
                  ((1,3),(4,0),1),((1,3),(4,0),2),((3,1),(1,2),4),((8,8),(0,0),8)]:
        tests = list(product(range(v+1),repeat=2))
        raw = lambda a,b: max([0]+[cost(a,t)-cost(b,t) for t in tests])
        code = int(raw(x,y)>0)+2*int(raw(y,x)>0)
        result = run(box,code,a=x[0],b=x[1],c=y[0],d=y[1],v=v)
        check_answer(box)
        intervals,records = rows(result),rows(result,1)
        assert len(records)==len(tests)
        assert len(intervals)==2
        clip = lambda a: tuple(min(v,i) for i in a)
        least = min(cost(x,(v,v)),cost(y,(v,v)))
        for i,(s,t) in enumerate(((x,y),(y,x))):
            upper = cost(s,clip(t))
            lower = max(0,upper-least)
            text = str(upper) if lower==upper else f"[{lower}, {upper}]"
            assert intervals[i][1:]==[str(raw(s,t)),text,str(cost(s,t))]
        for t,r in zip(tests,records,strict=True):
            a,b,clean = cost(x,t),cost(y,t),cost(clip(y),t)
            score = Q(len(cells(t)^cells(clip(y))),2)
            assert r == [str(t),*map(str,[a,b,max(a-b,0),max(b-a,0),clean,max(a-clean,0),score])]
        assert result.locator("tr.marked th").text_content()==str(clip(y))
        assert result.locator("svg text").all_text_contents().count("×")==int(2*(cost(x,(v,v))+cost(y,(v,v))))


def test_ceiling_controls(page):
    box = bench(page,"ceiling")
    run(box,2)
    box.locator('[data-delta="1"]').click()
    assert box.locator("[name=v]").input_value()=="2"
    assert not box.locator(".result").inner_text() and not box.locator("[name=guess]").input_value()
    run(box,3)
    check_answer(box)
    action(box,"undo").click()
    action(box,"undo").click()
    assert box.locator("[name=v]").input_value()=="1" and len(rows(box.locator(".result"),1))==4
    set_values(box,v=0)
    box.locator('[data-delta="-1"]').click()
    assert box.locator(".status").get_attribute("data-kind")=="error"
    set_values(box,v=8)
    box.locator('[data-delta="1"]').click()
    assert box.locator(".status").get_attribute("data-kind")=="unsupported"


def test_nested_and_separate_patches(page):
    from fractions import Fraction as Q
    box=bench(page,"patches")
    for n,w in [(1,0),(3,0),(4,2),(8,8),(6,5)]:
        for mode in ["nested","separate"]:
            nested = mode=="nested"
            result=run(box,int(nested and n>1),n=n,w=w,mode=mode)
            check_answer(box)
            area=above=Q(0)
            data=rows(result)
            assert len(data)==n
            widths=[]
            for k,row in enumerate(data,1):
                size=Q(1,k*2**k)
                widths.append(size)
                added=size if nested else k*size
                area+=added
                if k>w:
                    above+=size if nested else (k-w)*size
                assert row==list(map(str,[k,size,k*size,added,area,above]))
            bars = result.locator("[data-height]").evaluate_all(
                "xs => xs.map(x=>[+x.dataset.height, +x.getAttribute('width'),+x.getAttribute('height')])")
            assert len(bars)==n
            assert sum(b*h/(336*130)*n for _,b,h in bars)==pytest.approx(float(area))
            assert sum(b/336 for _,b,_ in bars)==pytest.approx(float(widths[0] if nested else sum(widths)))


def test_prime_clocks_and_timing(page):
    from math import gcd
    box = bench(page,"menu")
    for p,menu,z,first in [(3,"2,9",81,81),(5,"-10 25 2",-1250,625),(7,"14, -98",343,2401),
                           (2,"",2,4),(3,"-1 +1 1",-9,9),(5,"2 -10",25,125)]:
        result=run(box,int(z%first==0),p=p,list=menu,probe=z,predict=first)
        check_answer(box)
        assert f"Your forecast of {first} is exact" in result.inner_text()
        calculated,counts,stops = (rows(result,i) for i in range(3))
        assert len(counts)==2*len(calculated)
        for r in counts:
            q,m = int(r[0]),int(r[2])
            assert m==(first//p if r[1]=="A" else first)
            assert list(map(int,r[3:]))==[gcd(q,m),m//gcd(q,m),gcd(q,m)]
        assert all(r[4:]==["(0, 0)","(0, 0)"] for r in calculated)
        assert next(int(r[1]) for r in stops if r[2]!=r[4])==first
        assert next(int(r[1]) for r in stops if r[3]!=r[4])==first*p
    action(box,"reset").click()
    first = run(box,1,predict=27)
    assert "too early" in first.inner_text()
    assert not page.locator("#new-pair").is_visible()
    action(box,"announce").click()
    assert box.locator("[name=list]").input_value()=="2 9 81"
    assert all(not box.locator(f"[name={n}]").input_value() for n in ["guess","predict"])
    assert not box.locator(".result").inner_text()
    second=run(box,0,probe=243,predict=729)
    assert "first separating power 729" in second.inner_text().lower()
    assert ["729","6","(5, 5)","(6, 6)","(0, 0)","(0, 0)"] in rows(second)
    action(page.locator("#menu"),"turn").click()
    assert "729" in page.locator("#new-pair").inner_text()
    set_values(box,p=2,list=524288,probe=1)
    assert not page.locator("#new-pair").is_visible()
    result=run(box,0)
    assert "formula prediction only" in result.inner_text() and "(20, 20)*" in result.inner_text()
    assert "Independent finite counts" not in result.inner_text()
    result=run(box,0,list=262144)
    assert "(20, 20)*" in result.inner_text()
    assert all(row[1]=="A" for row in rows(result,1))


def test_points_and_prediction_scope(page):
    box = bench(page,"points")
    for value,expected in [("101 011 110","001"),("0101 1111 1111 0000","1001"),
                           ("1","0"),("00 00","11"),(" ".join(["10101010"]*8),"01010101")]:
        result=run(box,0,rows=value,bits=expected)
        assert "Your string agrees." in result.inner_text()
        assert expected not in value.split()
        assert "".join(r[-1] for r in rows(result))==expected
        assert all(expected[i]!=s[i] for i,s in enumerate(value.split()))
    result=run(box,0,rows="0101 1111 1111 0000",bits="1110")
    assert "catalogue prediction agrees" in box.locator(".status").inner_text()
    assert "row 2" in result.inner_text()
    run(box,1,bits="111")
    assert box.locator(".status").get_attribute("data-kind")=="error"

@pytest.mark.parametrize(("name","invalid","kind","reason"),[
    ("cut",dict(c="0"),"error","strictly between"),
    ("cut",dict(r="1/0"),"error","zero denominator"),
    ("cut",dict(r="1/101"),"unsupported","denominators"),
    ("window",dict(lo="2/3",hi="2/3"),"error","strictly below"),
    ("ruler",dict(n="-1"),"error","negative"),
    ("ceiling",dict(a="9"),"unsupported","range"),
    ("patches",dict(n="2",w="3"),"unsupported","at most N"),
    ("menu",dict(list="2,0,9"),"error","Zero"),
    ("menu",dict(probe=0),"error","Zero"),
    ("menu",dict(list="1,,3"),"error","blank item"),
    ("menu",dict(p=77),"error","composite"),
    ("menu",dict(p=101),"unsupported","range"),
    ("points",dict(rows="00 1"),"error","square"),
])
def test_inputs_prediction_history_and_reset(page,name,invalid,kind,reason):
    box=bench(page,name)
    defaults=box.locator("input,select").evaluate_all("a=>a.map(e=>e.value)")
    assert not box.locator(".result").inner_text()
    action(box,"run").press("Enter")
    assert box.locator("[name=guess]").evaluate("n=>n==document.activeElement")
    assert "Choose a prediction" in box.locator(".status").inner_text()
    initial=run(box,"own").inner_text()
    assert initial and "written prediction" in box.locator(".status").inner_text()
    set_values(box,**invalid)
    assert not box.locator(".result").inner_text()
    assert not box.locator("[name=guess]").input_value()
    assert not page.locator(f"#{name} .hand").is_visible()
    result=run(box,0)
    assert not result.inner_text()
    assert box.locator(".status").get_attribute("data-kind")==kind
    assert reason in box.locator(".status").inner_text()
    action(box,"undo").click()
    assert result.inner_text()==initial
    action(box,"redo").click()
    assert reason in box.locator(".status").inner_text()
    action(box,"preset").click()
    assert not result.inner_text() and not box.locator("[name=guess]").input_value()
    actual=run(box,"own").inner_text()
    assert actual and actual!=initial
    action(box,"undo").click()
    action(box,"redo").click()
    assert result.inner_text()==actual
    action(box,"reset").click()
    assert not result.inner_text() and action(box,"undo").is_disabled() and action(box,"redo").is_disabled()
    assert defaults==box.locator("input,select").evaluate_all("a=>a.map(e=>e.value)")
    action(box,"hand").click()
    assert page.locator(f"#{name} .hand").evaluate("n=>n==document.activeElement")
    assert not result.inner_text()


def test_every_reset_and_edited_history(page):
    page.locator('[data-gap="0"]').click()
    page.locator("[data-query='1']").click()
    for name in ["cut","window","ceiling","ruler","patches","menu","points"]:
        box=bench(page,name)
        action(box,"preset").click()
        assert run(box,0).inner_text()
    box=bench(page,"menu")
    action(box,"undo").click()
    run(box,1,list="7,14,49",p=7,probe=2401)
    assert action(box,"redo").is_disabled()
    page.locator(".rail .reset").press("Enter")
    assert page.url.endswith("#question") and page.locator("#question").evaluate("n=>n==document.activeElement")
    assert page.locator(".answered").count()==0
    assert page.locator(".result").all_inner_texts()==[""]*7
    assert page.locator("[data-do=undo]:enabled,[data-do=redo]:enabled").count()==0
    assert "W · unasked" in page.locator(".readings").inner_text()
    assert page.locator("#menu-list").input_value()=="2 9"
    assert page.locator("#points-rows").input_value()=="101 011 110"


def test_small_touch_screen_and_keyboard_table(browser):
    with browser.new_context(offline=True, has_touch=True, is_mobile=True,
                             viewport={"width":320,"height":480},device_scale_factor=2) as ctx:
        page=ctx.new_page()
        page.goto((ROOT/"dashboard.html").as_uri())
        page.locator(".rail a").last.tap()
        assert page.url.endswith("#observers")
        labels = page.locator(".rail .labels")
        r = labels.bounding_box()
        assert r["y"]+r["height"]<=page.locator(".rail a").first.bounding_box()["y"]
        labels.tap()
        assert labels.get_attribute("aria-expanded")=="true"
        page.locator(".rail a[href='#menu']").tap()
        assert labels.get_attribute("aria-expanded")=="false"
        box = bench(page,"menu")
        set_values(box,guess="1")
        action(box,"run").tap()
        view = box.locator(".table-wrap").first
        assert view.get_attribute("aria-label") and view.evaluate("e=>e.scrollWidth>e.clientWidth")
        view.focus()
        view.press("ArrowRight")
        page.wait_for_function("()=>document.querySelector('#menu .table-wrap').scrollLeft>0")
        for width,height in [(280,640),(390,844),(667,320),(320,480)]:
            page.set_viewport_size(dict(width=width,height=height))
            assert page.evaluate("document.documentElement.scrollWidth<=innerWidth")
            assert "First separating power 81" in box.locator(".result").inner_text()
        page.locator(".rail .reset").tap()
        assert not box.locator(".result").inner_text()


@pytest.mark.parametrize("state",["off","missing","late"])
def test_static_route(browser,state):
    with browser.new_context(offline=True,java_script_enabled=state!="off",
                             viewport={"width":390,"height":844}) as ctx:
        page=ctx.new_page()
        if state=="missing":
            page.add_init_script("globalThis.BigInt=undefined")
        if state=="late":
            # Block just the last setup lookup. Leave static links and the DOM intact.
            page.add_init_script("""{
              const original=Document.prototype.getElementById;
              let once=true;
              Document.prototype.getElementById=function(k){
                if(k==='points' && once){ once=false; throw Error('initialization interrupted'); }
                return original.call(this,k);
              };
            }""")
        page.goto((ROOT/"dashboard.html").as_uri())
        assert not page.locator("html.ready").count()
        assert page.locator(".live:visible").count()==0 and page.locator(".hand:visible").count()==8
        assert page.locator(".first-hand svg").is_visible()
        assert page.locator(".challenge .paper-only").evaluate("e=>getComputedStyle(e).color")=="rgb(35, 31, 54)"
        for name,mark in [("question","one quarter stays empty"), ("cut","9/16"),("window","14911/65536"),
                          ("ruler","0, 0, 1, 2"), ("ceiling","1/2 − 0"),("patches","21"),
                          ("menu","729"), ("points","001")]:
            assert mark in page.locator("#"+name+" .hand").inner_text()
        page.locator(".rail a[href='#points']").click()
        assert page.url.endswith("#points") and page.locator("#points .carry").is_visible()
        page.emulate_media(media="print")
        assert not page.locator("nav:visible").count()
        assert "729" in page.locator("#menu").inner_text()


def test_printed_results_and_inputs(page):
    from io import BytesIO
    from pypdf import PdfReader
    for name in ["cut","window","ceiling","ruler","patches","menu","points"]:
        box=bench(page,name)
        assert run(box,"own").inner_text()
    run(bench(page,"menu"),1,p=5,list="-10",probe=125,predict=125)
    page.emulate_media(media="print")
    assert not page.locator("button:visible,nav:visible,input:visible,select:visible").count()
    assert page.locator(".snapshot:visible").count()==7
    assert page.locator("#cut .result td .print-math:visible").count() == 2
    menu=page.locator("#menu .result > details")
    assert not menu.evaluate("e=>e.open")
    book=PdfReader(BytesIO(page.pdf(prefer_css_page_size=True)))
    assert not menu.evaluate("e=>e.open")
    text=" ".join(" ".join(p.extract_text().split()) for p in book.pages)
    for s in ["9/16","14911/65536","81","729","First separating power 125","Missing subset 001",
              "Compare the first reading with the exponent"]:
        assert s in text
    assert all(label not in text for label in ["Reset all","Make a prediction","Choose your own inputs"])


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
