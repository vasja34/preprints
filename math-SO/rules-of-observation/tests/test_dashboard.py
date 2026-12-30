import csv
from hashlib import sha256
from itertools import product
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from unittest.mock import patch

from playwright.sync_api import sync_playwright
from pypdf import PdfReader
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


@pytest.fixture
def lab(browser):
    with browser.new_context(offline=True) as context:
        page = context.new_page()
        errors = []
        page.on("pageerror", lambda exc: errors.append(str(exc)))
        page.on("console", lambda m: errors.append(m.text) if m.type in ("error", "warning") else None)
        page.on("request", lambda r: errors.append(r.url) if not r.url.startswith("file:") else None)
        page.set_default_timeout(4000)
        page.goto((ROOT / "dashboard.html").as_uri())
        assert page.locator("html.ready").count() == 1
        assert not page.locator(".error").count()
        yield page
        assert not errors


def trial(lab, name, section=""):
    lab.locator(section + ' [data-set="' + name + '"]').click()


def text(lab, target):
    return " ".join(lab.locator("#" + target).inner_text().split())


def test_predict_then_reveal(lab):
    assert "first readings agree" in text(lab, "lamps")
    assert "After adding" not in text(lab, "lamps")
    lab.locator("#reveal").click()
    assert "A B → C ● on" in text(lab, "lamps")
    assert "B B ○ off" in text(lab, "lamps")
    trial(lab, "idle")
    assert lab.locator("#reveal").get_attribute("aria-pressed") == "false"
    lab.locator("#reveal").click()
    assert "second readings agree" in text(lab, "lamps")
    trial(lab, "mixed")
    lab.locator("#reveal").click()
    assert "same object" in text(lab, "lamps")
    lab.locator("#question [data-action=reset]").click()
    lab.select_option("#lamp", "parity")
    lab.locator("#reveal").click()
    assert text(lab, "lamps").count("● on") == 2
    lab.fill("#hand1", "")
    assert lab.locator("#reveal").is_disabled() and not lab.locator(".hand").count()
    lab.fill("#hand1", "<script>")
    assert "letters" in text(lab, "lamps")
    lab.fill("#hand1", "abc")
    lab.fill("#hand2", "BBBC")
    lab.fill("#adjoin", "")
    lab.select_option("#lamp", "all")
    lab.locator("#reveal").click()
    assert text(lab, "lamps").count("● on") == 4
    lab.fill("#adjoin", "C"*13)
    assert "twelve" in text(lab, "lamps")
    drawing = (ROOT / "visualizations/substitution.svg").read_text().strip()
    assert drawing in (ROOT / "dashboard.html").read_text()
    assert lab.locator('.solution svg title').text_content() == "One lamp, two different continuations"


def test_dots_are_instructions(lab):
    assert "5 written → 5" in text(lab, "countsOut")
    assert "6 written → 6" in text(lab, "countsOut")
    trial(lab, "count1")
    assert "Same object" in text(lab, "countsOut")
    trial(lab, "count2")
    assert "5 written → 1" in text(lab, "countsOut")
    assert "6 written → 2" in text(lab, "countsOut")
    lab.fill("#n1", "8")
    lab.fill("#n2", "7")
    assert "56 written → 2" in text(lab, "countsOut")
    assert lab.locator("#countsOut .dotline").last.locator("i").count() == 56
    lab.fill("#n2", "2.5")
    assert "integer" in text(lab, "countsOut")
    assert not lab.locator("#countsOut .dots").count()


def test_every_total_extension(lab):
    assert "Both answers occur" in text(lab, "model")
    assert "Yes 4 0000" in text(lab, "model") and "No 4 0001" in text(lab, "model")
    lab.select_option("#query", "same")
    assert "Forced yes" in text(lab, "model")
    lab.select_option("#query", "impossible")
    assert "Forced no" in text(lab, "model")
    lab.select_option("#given", "clash")
    assert "No lamp fits" in text(lab, "model")
    assert "Forced" not in text(lab, "model")
    lab.select_option("#given", "pin")
    lab.select_option("#query", "other")
    assert "No 2 0010" in text(lab, "model")
    expected = (ROOT / "src/data/ground.csv").read_text().splitlines()[1:]
    actual = lab.evaluate("""() => {
        const seen = SODesk.ground('tie','same').map(x=>x.key.join(''));
        const sets = ['same','other','impossible'].map(q=>SODesk.ground('free',q));
        return sets[0].map(({key},i)=>[...key,+seen.includes(key.join('')),...sets.map(m=>+m[i].yes)].join(','));
    }""")
    assert actual == expected


def test_common_pair(lab):
    assert "Together · 3" in text(lab, "rings") and "(0, 11)" in text(lab, "rings")
    lab.uncheck("#off4")
    assert text(lab, "rings").count("Together · 6") == 2
    trial(lab, "ternary")
    assert text(lab, "rings").count("2, 2") >= 2 and lab.locator("#off4").is_disabled()
    assert "Together · 1" in text(lab, "rings") and "(1, 2)" in text(lab, "rings")
    assert "Together · 0" in text(lab, "rings")
    lab.uncheck("#off1")
    lab.uncheck("#off2")
    assert "Select at least" in text(lab, "rings")
    lab.fill("#wheel1", "0011")
    assert "on both rings" in text(lab, "rings")
    trial(lab, "binary")
    lab.fill("#wheel2", "101")
    assert "Right · 101" in text(lab, "rings")
    lab.fill("#wheel2", "1")
    assert "Use 2" in text(lab, "rings")
    rows = read_fixture("turns")
    hits = lab.evaluate("""rows=>rows.map(([s,cols,i,j,a,b])=>{
        const offsets=s.length===8?[1,2]:[1,2,4];
        const whole=SODesk.wheel(s,offsets).rows;
        if([i,j].some((p,r)=>whole.find(x=>x.i===+p).marks.join('')!==[a,b][r])) throw Error(s);
        return +SODesk.wheel(s,cols.split('+').map(Number)).hits.some(([x,y])=>x===+i && y===+j);
    })""", rows)
    assert hits == [int(r[-1]) for r in rows]


def read_fixture(name):
    with (ROOT / "src/data" / (name+".csv")).open() as f:
        return list(csv.reader(f))[1:]


def test_handles_and_stopping(lab):
    assert "M+ 110 · R+ 101" in text(lab, "fixed")
    assert "cannot decide every device" in text(lab, "fixed")
    lab.click("#feedback")
    assert "right row is missing" in text(lab, "adaptive")
    lab.click("#feedback")
    assert "The law holds" in text(lab, "adaptive")
    lab.click("#feedback")
    assert not text(lab, "adaptive")
    trial(lab, "otherTriangle")
    lab.click("#feedback")
    assert "left row is missing" in text(lab, "adaptive")
    trial(lab, "minimum")
    assert "decide every legal device" in text(lab, "fixed") and not text(lab, "adaptive")
    trial(lab, "outside")
    assert "4 outer" in text(lab, "fixed")
    trial(lab, "broken")
    lab.click("#feedback")
    assert "right row is missing" in text(lab, "adaptive")
    lab.click("#feedback")
    assert "law fails" in text(lab, "adaptive")
    lab.locator("#handles details").first.locator("summary").click()
    lab.fill("#step", "0")
    assert "nonneutral" in text(lab, "fixed") and lab.locator("#feedback").is_disabled()
    lab.fill("#step", "-12")
    lab.fill("#centre2", "-12")
    lab.fill("#centre1", "12")
    lab.fill("#centre3", "0")
    lab.click("#feedback")
    assert "law fails" in text(lab, "adaptive")
    lab.locator("#handles details").last.locator("summary").click()
    assert "Stopped at request" in text(lab, "device")
    lab.fill("#centre3", "12")
    assert not text(lab, "device") and not text(lab, "adaptive")


def test_all_devices_and_every_inadequate_subset(lab):
    data = read_fixture("probe")
    n = lab.evaluate("""rows=>{
        const s=SODesk, keys=s.handles, groups=new Set();
        for(const [id,d,u,v,w,...r] of rows){
            const a=s.device(...[d,u,v,w].map(s.delta));
            const bits=r.slice(0,6);
            if(bits.join('/')!==a.replies.join('/') || +r[6]!==+a.accept || s.scan(a).accept!==a.accept)
                throw Error(id);
            if(a.accept) groups.add(a.replies.join(''));
        }
        return groups.size;
    }""",data)
    assert n == 2 and len(data) == 3960
    masks = read_fixture("menus")
    decisions = lab.evaluate("""masks=>masks.map(([mask])=>{
        const s=SODesk, pair=s.rival(mask), answer=s.selection(mask,s.lines[0]);
        if(Boolean(pair)===answer.ok || !answer.fits) throw Error(mask);
        if(pair) {
            const [a,b]=pair.map(({u,w})=>s.device(1,u,0,w));
            if(a.accept===b.accept||answer.selected.some(i=>a.replies[i]!==b.replies[i]))throw Error(mask);
        }
        return answer.ok;
    })""",masks)
    assert decisions == [int(r[3]) == 0 for r in masks]
    assert sum(decisions) == 34
def test_packets_and_return_word(lab):
    assert "Test for home directly" in text(lab, "return")
    trial(lab, "more")
    assert "no separating question" in text(lab, "return")
    assert "I · no, II · no" in text(lab, "return")
    trial(lab, "moreFix")
    assert "((1+1)+(1+1))" in text(lab, "ordinary")
    trial(lab, "equivalent")
    assert "bags are equal" in text(lab, "return")
    assert "I · yes, II · yes" in text(lab, "return")
    assert "states coincide" in text(lab, "ordinary")
    lab.select_option("#menu", "AB,A")
    lab.fill("#second", "B")
    assert "bags are equal" in text(lab, "return")
    trial(lab, "longWord")
    assert "AAABAA" in text(lab, "return") and "AAABAA" in text(lab, "ordinary")
    lab.fill("#first", "B"*12)
    assert "A"*24 in text(lab, "return")
    lab.fill("#second", "C")
    assert "letters" in text(lab, "return") and "correction" in text(lab, "ordinary")
    assert "identifies" not in text(lab, "ordinary")
    trial(lab, "left")
    assert lab.locator("[data-trial=right]:visible").count() == 0
    assert "left test" in text(lab, "holdText")
    trial(lab, "right")
    assert "right test" in text(lab, "holdText")
    trial(lab, "both")
    assert lab.locator(".piles .fixed:visible").count() == 2
    rows = read_fixture("bags")
    checked = lab.evaluate("""rows=>rows.map(([id,c,u,v])=>{
        const {w,x,y,rx,ry}=SODesk.sides(['','AB','AB,BB','AB,A'][id],u,v);
        return [w,+(x===y), ...[x,y,rx,ry].map(q=>+(+c===2 && q===0))].join(',');
    })""", rows)
    assert checked == [",".join(r[4:]) for r in rows]


def assert_chart(lab, tag, parts, cap):
    figure = lab.locator('figure[data-kind="'+tag+'"]')
    sizes, right, slots = figure.evaluate("""f=>{
        const widths=[...f.querySelectorAll('rect')].map(n=>n.width.baseVal.value);
        const line=f.querySelector('[data-limit]');
        return [widths,line.getBBox().x,[...f.querySelectorAll('[data-slots]')].map(g=>+g.dataset.slots)];
    }""")
    scale = 704/max(sum(parts), cap)
    assert slots == parts and sizes == pytest.approx([x*scale for x in parts])
    assert right == pytest.approx(16+cap*scale)
    assert str(cap)+" slots available" in figure.inner_text()


def test_conflict_then_repair(lab):
    trial(lab, "conflict")
    assert "Slots · 24 of 16" in text(lab, "ordinary")
    assert_chart(lab, "f", [8, 8, 8], 16)
    assert lab.locator("#chosen").is_disabled()
    lab.click("#oneWidth")
    assert "((3+3)+(3+3))" in text(lab, "ordinary")
    assert_chart(lab, "f", [4]*4, 16)
    assert lab.input_value("#k") == lab.input_value("#kLevel") == "16"
    lab.locator("#budget [data-action=undo]").first.click()
    assert lab.input_value("#kLevel") == "15"
    assert_chart(lab, "f", [8, 8, 8], 16)
    lab.locator("#answers [data-group=bag] [data-action=redo]").click()
    assert_chart(lab, "f", [4]*4, 16)
    trial(lab, "conflict")
    lab.click("#oneDepth")
    assert "(4+(4+4))" in text(lab, "ordinary")
    assert_chart(lab, "f", [8]*3, 32)
    assert lab.locator("#budget [data-action=redo]").first.is_disabled()
    lab.fill("#kBudget", "14")
    assert "least width is 15" in text(lab, "ordinary")
    assert not lab.locator('figure[data-kind="f"]').count()
    lab.fill("#tLevel", "0")
    assert "Depth zero" in text(lab, "fork")


def test_fork_and_invalid_bounds(lab):
    trial(lab, "firstFork", "#budget")
    assert "Add B" in text(lab, "ordinary")
    assert "Reject this fork" in text(lab, "fork")
    lab.click("#chosen")
    assert "This fork works" in text(lab, "fork")
    assert lab.input_value("#leftWidth") == "2"
    lab.click("#miss")
    assert lab.input_value("#leftWidth") == "1"
    lab.fill("#leftTotal", "0")
    assert "Empty total" in text(lab, "fork")
    lab.fill("#leftTotal", "2")
    assert "Left markers must" in text(lab, "fork")
    trial(lab, "large")
    assert "((3+7)+(7+7))" in text(lab, "ordinary")
    lab.click("#chosen")
    assert lab.input_value("#leftTotal") == "10" and lab.input_value("#leftWidth") == "12"
    lab.fill("#leftWidth", "11")
    assert "Reject this fork" in text(lab, "fork")
    for id_, bad, good in [("t", "8", "5"), ("kBudget", "49", "48"), ("mLevel", "1", "12"),
                           ("c", "4", "24"), ("k", "1.5", "1"),
                           ("t", "1e-350", "4"), ("kBudget", "3.9999999999999999", "1"), ("cBudget", "", "24")]:
        lab.fill("#"+id_, bad)
        for part in ("return", "fork", "ordinary", "direction", "sample"):
            assert "integer" in text(lab, part)
        assert lab.locator("#chosen").is_disabled() and not lab.locator(".ledger").count()
        lab.fill("#"+id_, good)
        assert not lab.locator(".error").count()
    assert lab.locator("#miss").is_disabled()


def test_direction_and_finite_sample(lab):
    trial(lab, "point")
    assert "Finite sets" in text(lab, "direction")
    assert "window? yes. On every excess? no." in text(lab, "sample")
    lab.select_option("#pattern", "point")
    lab.fill("#parameter", "-3")
    assert "Add AAA" in text(lab, "sample")
    lab.select_option("#pattern", "parity")
    assert lab.input_value("#parameter") == "2"
    assert "both" in text(lab, "sample").lower()
    assert lab.locator("#sample .lit").count() == 3
    lab.fill("#parameter", "0")
    assert "integer" in text(lab, "sample")
    lab.select_option("#pattern", "ray")
    trial(lab, "almost")
    assert "Slots · 10 of 8" in text(lab, "direction")
    assert_chart(lab, "d", [8, 2], 8)
    trial(lab, "ray")
    assert_chart(lab, "d", [8, 2], 16)
    assert "Add B" in text(lab, "sample") and "On every excess? yes." in text(lab, "sample")
    lab.select_option("#pattern", "parity")
    assert "On every excess? no." in text(lab, "sample")
    trial(lab, "costly")
    assert_chart(lab, "d", [16, 8, 8, 8], 32)
    lab.fill("#kLevel", "24")
    assert_chart(lab, "d", [16, 4, 4, 4, 4], 32)
    lab.fill("#kLevel", "23")
    lab.fill("#tBudget", "6")
    assert_chart(lab, "d", [16, 8, 8, 8], 64)
    lab.fill("#kLevel", "1")
    assert "Only constant answers" in text(lab, "direction") and "window? no." in text(lab, "sample")


def test_failed_budget_cannot_hide_changed_question(lab):
    lab.fill("#kLevel", "0")
    for key, label in [("point","Target excess"), ("ray",""), ("parity","Sample radius")]:
        lab.select_option("#pattern", key)
        assert lab.locator("#parameter").is_visible()==bool(label)
        if label:
            assert label in text(lab,"parameterLabel")
        assert "integer" in text(lab,"sample")
    trial(lab,"ray")
    assert lab.input_value("#pattern")=="parity" and "On every excess? no" in text(lab,"sample")
    assert "budget presets" in text(lab,"answers").lower()


def test_every_published_plan(lab):
    lines = (ROOT / "src/data/plans.csv").read_text().splitlines()[1:]
    assert len(lines) == 35840
    for start in range(0, len(lines), 2048):
        chunk = lines[start:start+2048]
        errors = lab.evaluate("""lines=>lines.filter(line=>{
            const [m,c,k,t]=line.split(',').slice(0,4).map(Number);
            const {root,f,d,region}=SODesk.plan(m,c,k,t);
            for (const {a,h,d,b,j} of root.trace) {
                const fork=SODesk.branch(m,a,h,d,b,j);
                if(!fork.left||!fork.right)throw Error(line);
            }
            return [m,c,k,t,root.code,f.text,f.sum,d.text,d.sum,region].join(',')!==line;
        })""",chunk)
        assert not errors, errors[:2]


def test_restricted_translations(lab):
    assert "Width 4 · No permitted" in text(lab, "extraOut")
    assert "Width 5 · Ask for at most one" in text(lab, "extraOut")
    trial(lab, "returnB")
    assert "Width 4 · Add A" in text(lab, "extraOut")
    trial(lab, "three")
    assert "Length limits · 3 and 3" in text(lab, "extraOut")
    assert "Width 7 · No permitted" in text(lab, "extraOut") and "Width 8 · Ask" in text(lab, "extraOut")
    trial(lab, "mirror")
    assert text(lab, "extraOut").count("No permitted comparison") == 2
    lab.fill("#short2", "A")
    assert "already equal" in text(lab, "extraOut")
    lab.fill("#short2", "ABC")
    assert "letters" in text(lab, "extraOut") and not lab.locator("#extraOut table").count()
    # Enumerate possible output shifts independently of the short list in the UI.
    pairs = [(menu, p, x, y) for menu, p in product(["AB","A,BBB"], ["","A","B","AB"])
             for x, y in product(range(-12,13),repeat=2)]
    def spell(i):
        return "A"*i if i>=0 else "B"*(-i)
    def expected(menu, p, x, y):
        def state(n):
            return n if menu=="AB" else spell(n).count("B")%3
        shifts = [a-b for a in (range(14) if "A" in p else [0])
                  for b in (range(14) if "B" in p else [0])] if menu=="AB" else (
                      range(3) if "B" in p else [0])
        def accepted(n, h, bound):
            a = state(n)+h
            return (abs(a) if menu=="AB" else a%3) <= bound
        return [any(accepted(x,h,i)!=accepted(y,h,i) for h in shifts) for i in (0,1)]
    actual = lab.evaluate("""pairs=>pairs.map(([menu,p,u,v])=>{
        const spell=i=>(i>0?'A':'B').repeat(Math.abs(i));
        const {home,near}=SODesk.caps(6,menu,p,spell(u),spell(v));
        return [!!home,!!near];
    })""",pairs)
    assert len(actual)==5000 and actual == [expected(*pair) for pair in pairs]
def test_edit_undo_navigation_and_global_reset(lab):
    lab.set_viewport_size({"width":390,"height":844})
    lab.click("#reveal")
    lab.locator(".paths-in a").nth(1).click()
    assert lab.url.endswith("#bags")
    trial(lab, "longWord")
    lab.locator("#bags a[href='#budget']").click()
    lab.click("#chosen")
    lab.fill("#kBudget","31")
    lab.go_back()
    assert lab.url.endswith("#bags") and lab.input_value("#k")=="31"
    lab.go_forward()
    assert lab.url.endswith("#budget") and "AAABAA" in text(lab,"ordinary")
    lab.locator(".rail .labels").click()
    lab.locator(".rail a[href='#records']").click()
    assert not lab.locator(".rail.expanded").count()
    lab.wait_for_selector('.rail a[href="#records"][aria-current="location"]')
    trial(lab, "ternary")
    lab.locator(".rail .reset").click()
    assert lab.url.endswith("#records")
    assert lab.input_value("#kLevel") == "4"
    assert lab.input_value("#wheel1") == "00001001111011"
    assert "After adding" not in text(lab, "lamps")
    assert lab.input_value("#menu")=="AB"
    lab.locator("#records [data-group=wheel] [data-action=undo]").click()
    assert lab.input_value("#wheel1") == "00012021" and lab.locator("#off4").is_disabled()
    assert lab.input_value("#k") == "4"


@pytest.mark.parametrize("scripts", [True, False])
def test_static_path_and_print(browser, tmp_path, scripts):
    with browser.new_context(offline=True, java_script_enabled=scripts) as context:
        p=context.new_page()
        p.goto((ROOT/"dashboard.html").as_uri())
        assert p.locator(".live:visible").count() > 0 if scripts else not p.locator(".live:visible").count()
        assert p.locator(".fallback").is_visible()!=scripts
        p.click(".solution summary")
        assert p.locator(".solution svg").is_visible()
        p.click(".solution summary")
        p.locator(".rail a[href='#bags']").click()
        assert p.url.endswith("#bags")
        if scripts:
            trial(p,"left")
            assert p.locator("[data-trial=right]:visible").count()==0
        p.emulate_media(media="print")
        assert not p.locator(".live:visible").count()
        assert p.locator(".fallback").is_visible()
        if scripts:
            assert p.locator(".piles .match").count()
            assert p.locator(".piles .match").evaluate_all("""nodes=>nodes.every(x=>{
                const s=getComputedStyle(x), r=getComputedStyle(x.parentNode.querySelector(":scope > :not(.match,.fixed)")||x);
                return s.borderBottomStyle!=="double" && s.backgroundColor===r.backgroundColor;
            })""")
        file=tmp_path/"exercise.pdf"
        p.pdf(path=file,prefer_css_page_size=True)
        full="\n".join(" ".join(page.extract_text().split()) for page in PdfReader(file).pages)
        for phrase in ["Give both hands a B", "B → BB. The lamp stays dark.", "Left must fail", "Right must fail",
                       "three different integer centres", "altered device falls outside", "Can you tell two products apart?", "AA cannot give length one",
                       "trigger of two markers", "Require two markers", "An empty row", "A sixteenth place", "Even and odd keep alternating",
                       "only permitted side addition is empty", "Where does the argument end?"]:
            assert phrase in full
        assert "Reset all" not in full and "One more round" not in full


@pytest.mark.parametrize("corrupt", ["script", "tables", "early", "late", "range", "invariant"])
def test_damaged_page_preserves_paper_path(browser,tmp_path,corrupt):
    # Damage each protected script separately. Also exercise initialization failures
    # after the content hashes have passed, both before and during rendering.
    import base64
    data=(ROOT/"dashboard.html").read_text()
    source=(ROOT/"visualizations/tables.js").read_text()
    assert data.count(source)==1
    if corrupt=="script":
        data=data.replace("const presets={","const presets={ ",1)
    elif corrupt=="tables":
        data=data.replace(source,"",1)
    else:
        def digest(s):
            return base64.b64encode(sha256(s.encode()).digest()).decode()
        if corrupt=="early":
            changed=source.replace("window.SODesk=","window.otherDesk=")
        elif corrupt=="range":
            changed=source.replace("function caps(m,menu,p,u,v) {",
                                   'function caps(m,menu,p,u,v) { throw RangeError("bad defaults");')
        elif corrupt=="invariant":
            changed=source.replace("invariant(f.ok===", "invariant(false && f.ok===")
        else:
            changed=source.replace("function caps(m,menu,p,u,v) {",
                                   'function caps(m,menu,p,u,v) { throw Error("failed");')
        assert changed!=source
        data=data.replace(source,changed).replace(digest(source),digest(changed))
    dst=tmp_path/"check.html"
    dst.write_text(data)
    with browser.new_context(offline=True) as context:
        page=context.new_page()
        page.goto(dst.as_uri())
        assert not page.locator(".live:visible").count()
        assert page.locator(".fallback").is_visible()
        assert "The lamp lights" in page.locator(".fallback").inner_text()
        page.locator(".rail a[href='#extra']").click()
        assert page.url.endswith("#extra")
        assert "width seven" in text(page,"extra")


@pytest.mark.parametrize("width", [280, 390, 760, 1100, 1505])
def test_tables_and_full_words_at_width(lab,width):
    lab.set_viewport_size({"width":width,"height":810})
    lab.fill("#coefficient","B")
    lab.fill("#copiesOfX","12")
    lab.evaluate("""() => {
        for(const id of ['hand1','hand2','adjoin','first','second','short1','short2']){
            const x=document.getElementById(id);
            x.value=(['first','short1'].includes(id)?'B':'A').repeat(12);
            x.dispatchEvent(new Event('input',{bubbles:true}));
        }
        for (const id of ['menu','allowed']){
            const x=document.getElementById(id);
            x.value=id==='menu'?'AAB':'AB'; x.dispatchEvent(new Event('input',{bubbles:true}));
        }
        document.querySelector('#reveal').click();
        document.querySelector('[data-set=costly]').click();
        for (const x of document.querySelectorAll('details'))x.open=true;
    }""")
    issues=lab.evaluate("""()=>{
        const bound=document.querySelector('main').getBoundingClientRect();
        return [...document.querySelectorAll('main table, main svg, main input, main button, main figure, main .panel')]
            .filter(n=>n.getBoundingClientRect().width>0&&n.getBoundingClientRect().right>bound.right+1)
            .map(x=>x.outerHTML.slice(0,80));
    }""")
    assert not issues
    assert not lab.locator(".error").count()
    assert lab.evaluate("document.documentElement.scrollWidth <= innerWidth")


def test_return_from_another_file(lab):
    trial(lab, "reversePair")
    trial(lab, "conflict")
    trial(lab, "ternary")
    lab.select_option("#lamp","all")
    lab.select_option("#pattern","point")
    lab.fill("#parameter","-3")
    lab.click("#reveal")
    trial(lab,"left")
    lab.click("#feedback")
    snapshot = {q:text(lab,q) for q in ("lamps","rings","ordinary","direction","sample","adaptive","holdText","witnessOut")}
    lab.locator(".mast a[href='README.md']").click()
    lab.wait_for_url("**/README.md")
    lab.go_back()
    lab.wait_for_selector("html.ready")
    lab.evaluate("new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(()=>resolve(true))))")
    assert lab.input_value("#m") == lab.input_value("#mBudget") == "5"
    assert lab.input_value("#lamp")=="all" and lab.input_value("#wheel1")=="00012021"
    assert lab.input_value("#parameter")=="-3" and lab.locator("#parameter").is_visible()
    for q,expected in snapshot.items():
        assert text(lab,q)==expected
    assert_chart(lab,"f",[8,8,8],16)
    lab.locator("#budget [data-action=undo]").first.click()
    assert lab.input_value("#c")=="2"
    lab.locator(".rail .reset").click()
    assert lab.input_value("#parameter")=="2" and lab.input_value("#lamp")=="neutral"
    assert lab.input_value("#wheel1")=="00001001111011"
def test_cost_of_the_first_tree(lab):
    trial(lab, "different")
    result=text(lab, "ordinary")
    assert "3 + 3" in result and "Slots · 8 of 16" in result
    assert_chart(lab, "f", [4,4],16)
    assert "(1+(2+3))" in result and "1 marker and 2 places" in result
    assert "Tree cost · 9 places, 4 rounds, 10 slots" in result
    lab.fill("#tBudget","3")
    assert "Tree cost · 8 places, 3 rounds, 8 slots" in text(lab,"ordinary")
    assert "First tree · (3+3)" in text(lab,"ordinary")
    trial(lab,"firstFork","#budget")
    assert "1 marker and 2 places" in text(lab,"ordinary")
    assert "1 round per child" in lab.locator("#fork caption").inner_text()
    assert "1 markers" not in text(lab,"direction")


def test_witness_same_input_and_orientation(lab):
    assert "No witness. 1 is not a multiple of 2" in text(lab,"witnessOut")
    trial(lab, "once")
    assert "unique reduced witness is A." in text(lab,"witnessOut")
    trial(lab, "reversePair")
    assert "unique reduced witness is B." in text(lab,"witnessOut")
    assert lab.locator("#witnessOut tbody tr").all_inner_texts()==[
        "A\tBB\tBB\tAA\tno", "B\tAA\tBB\tBB\tyes"]
    assert "2, 4, 6, 8, 10, 12." in text(lab,"witnessOut")
    trial(lab, "cancelled")
    assert "product always gives C." in text(lab,"witnessOut")
    assert not lab.locator("#witnessOut table").count()
    lab.fill("#coefficient","cbbabbcb")
    lab.fill("#copiesOfX","12")
    assert "unique reduced witness is BBB." in text(lab,"witnessOut")
    lab.fill("#coefficient","AAAA")
    assert "unique reduced witness is AAA." in text(lab,"witnessOut")
    group=lab.locator("#counts [data-group=witness]")
    group.locator("[data-action=undo]").click()
    assert "unique reduced witness is BBB." in text(lab,"witnessOut")
    group.locator("[data-action=redo]").click()
    assert "unique reduced witness is AAA." in text(lab,"witnessOut")
    for invalid in ("", "D", "A"*13):
        lab.fill("#coefficient",invalid)
        assert lab.locator("#witnessOut .error").count() and not lab.locator("#witnessOut table").count()
    group.locator("[data-action=reset]").click()
    assert lab.input_value("#copiesOfX")=="1"
    assert lab.input_value("#coefficient")=="AA"
    lab.fill("#copiesOfX","0")
    assert "integer" in text(lab,"witnessOut")


def test_witness_against_independent_chart(lab):
    # Traverse actual candidate values including both signs. An input beyond h
    # cannot work since any nonzero product coefficient has magnitude at least one.
    data=["".join(w) for n in range(1,6) for w in product("ABC",repeat=n)]
    got=lab.evaluate("""words=>words.map(d=>Array.from({length:12},(_,i)=>{
        const r=SODesk.repetition(d,i+1);
        return [r.size,r.hit,r.tries.map(t=>[t.x,t.left,t.right])];
    }))""",data)
    def spell(x):
        return "A"*x if x>0 else "B"*(-x) if x<0 else "C"
    for d,rows in zip(data,got,strict=True):
        code=d.count("A")-d.count("B")
        for h,(size,hit,tries) in enumerate(rows,1):
            assert size==abs(code)
            solutions=[spell(x) for x in range(-h,h+1) if x and code*x*x==h*x]
            assert solutions==([hit] if hit else [])
            assert len(tries)==2*len(solutions)
            for trial_x,square,right in tries:
                x=trial_x.count("A")-trial_x.count("B")
                assert square==spell(code*x*x) and right==spell(h*x)
