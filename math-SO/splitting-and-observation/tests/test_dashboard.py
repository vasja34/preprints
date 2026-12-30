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


@pytest.fixture()
def lab(browser):
    errors, requests = [], []
    with browser.new_context(offline=True, viewport={"width": 1141, "height": 768}) as ctx:
        page = ctx.new_page()
        page.set_default_timeout(3500)
        page.on("pageerror", lambda error: errors.append(str(error)))
        page.on("request", lambda request: requests.append(request.url))
        page.goto((ROOT / "dashboard.html").as_uri())
        assert page.locator("html.ready").count() == 1
        yield page
        assert not errors
        assert all(url.startswith("file:") for url in requests)


def cells(page, selector):
    return page.locator(selector + " tbody tr").evaluate_all(
        "rows=>rows.map(r=>Array.from(r.cells, c=>c.textContent.trim()))"
    )


def test_first_trade_and_alternative(lab):
    hand = lab.locator("#hand")
    assert hand.text_content() == "CC" and lab.is_disabled("#undo")
    assert hand.locator(".held").text_content() == "C"
    for action, reason in [("erase", "No rule"), ("take", "needs BC"), ("finish", "needs AB")]:
        lab.click(f"[data-trade={action}]")
        assert reason in lab.inner_text("#move-note .err") and hand.text_content() == "CC"
    for step, result in [("split", "ABC"), ("take", "AB"), ("finish", "C")]:
        lab.click(f"[data-trade={step}]")
        assert hand.text_content() == result
    assert lab.is_disabled("#guide")
    assert "CC → ABC → AB → C" in lab.inner_text("#move-note")
    lab.click("#undo")
    lab.click("[data-trade=growB]")
    assert sorted(hand.text_content()) == list("ABC")
    lab.click("#undo")
    lab.click("[data-trade=grow]")
    assert sorted(hand.text_content()) == list("ABC")
    for _ in range(4):
        lab.click("[data-trade=grow]")
    assert len(hand.text_content()) == 6
    assert "legal on paper" in lab.inner_text("#move-note")
    lab.click("#different")
    assert hand.text_content() == "AC"
    lab.click("[data-trade=absorb]")
    assert hand.text_content() == "A"
    lab.click("[data-reset=trade]")
    for step in ("ABC", "AB", "C"):
        lab.locator("#guide").press("Enter")
        assert hand.text_content() == step
    drawing = (ROOT / "visualizations/trade.svg").read_text().strip()
    assert drawing in (ROOT / "dashboard.html").read_text()


def test_changing_laws_and_steps(lab):
    def trace():
        return lab.locator("#scan-out .state .slip").all_text_contents()
    assert trace() == ["C", "B", "B", "C", "B", "C"]
    lab.click("[data-preset=startAA]")
    assert trace() == ["AA", "A", "A", "AA", "A", "AA"]
    lab.click("[data-preset=lastB]")
    assert trace()[-1] == "BB"
    lab.check("#extra")
    assert "One class remains" in lab.inner_text("#scan-out")
    lab.fill("#origin", "AB")
    assert "already" in lab.inner_text("#scan-out") or "Start at C" in lab.inner_text("#scan-out")
    assert not trace()
    lab.click("[data-reset=scan]")
    assert not lab.is_checked("#extra") and trace()[-1] == "C"
    assert lab.is_disabled("#prev-step")
    for _ in range(6):
        lab.click("#next-step")
    assert lab.is_disabled("#next-step")
    assert cells(lab, "#count-out") == [
        [f"Step {i}" if i else "Start", "BB" * i or "C", "A" * i or "C"] for i in range(7)
    ]
    lab.click("[data-preset=repeat]")
    assert all(row[1] == "C" for row in cells(lab, "#count-out"))
    lab.click("#prev-step")
    lab.click("[data-preset=oneA]")
    assert cells(lab, "#count-out")[-1] == ["Step 5", "AAAAA", "AAAAA"]
    lab.click("[data-reset=count]")
    assert cells(lab, "#count-out") == [["Start", "C", "C"]]


def test_simultaneous_copy(lab):
    lab.fill("#prediction", "BB")
    lab.click("#reveal-copy")
    assert "You wrote BB" in lab.inner_text("#copy-out")
    assert cells(lab, "#copy-out") == [
        ["B", "AA", "AA"], ["A", "BB", "C"], ["A", "BB", "BB"]
    ]
    lab.click("[data-preset=swap]")
    assert not cells(lab, "#copy-out") and lab.input_value("#prediction") == ""
    lab.fill("#prediction", "AA")
    lab.click("#reveal-copy")
    assert "Correct" in lab.inner_text("#copy-out") and cells(lab, "#copy-out")[-1][-1] == "AA"
    for p, x, first, final in [("C","ABB","C","C"), ("AAB","ABC","ABC","C"),
                               ("BCCB","BCAAB","ACBBA","C"), ("ABAA","BCC","BCC","BB")]:
        lab.fill("#recipe", p)
        lab.fill("#data", x)
        assert not cells(lab, "#copy-out")
        lab.click("#reveal-copy")
        readings = cells(lab, "#copy-out")
        assert readings[0][1] == first and readings[-1][2] == final
        assert lab.inner_text("#copy-out .result").endswith("· " + final)
    lab.click("[data-reset=copy]")
    assert lab.input_value("#recipe") == "BAA" and not cells(lab, "#copy-out")


def test_intervention_after_product(lab):
    assert not cells(lab, "#box-out") and lab.is_disabled("#open-box")
    lab.click("#run-box")
    assert cells(lab, "#box-out") == [["A", "off"], ["B", "off"]]
    lab.click("[data-preset=addB]")
    assert not cells(lab, "#box-out") and lab.is_disabled("#open-box")
    lab.click("#run-box")
    assert cells(lab, "#box-out") == [["A", "on"], ["B", "off"]]
    lab.click("#open-box")
    assert cells(lab, "#box-out") == [["A","A","C","on"], ["B","B","BB","off"]]
    lab.click("#open-box")
    assert len(cells(lab, "#box-out")[0]) == 2
    lab.click("[data-preset=receipt]")
    lab.click("#run-box")
    lab.click("#open-box")
    assert cells(lab, "#box-out") == [["A","BB","BBBB","off"], ["B","AA","C","on"]]
    for key, value in (("x","ABB"), ("y","AA"), ("side","BAA")):
        lab.fill("#"+key, value)
    for detector, readings in [("blank",["off","off"]), ("toggle",["on","on"]),
                               ("first",["off","off"]), ("zero",["off","off"])]:
        lab.select_option("#detector", detector)
        assert not cells(lab, "#box-out")
        lab.click("#run-box")
        lab.click("#open-box")
        assert cells(lab, "#box-out") == [["A","BB","B",readings[0]], ["B","AA","AAA",readings[1]]]
    lab.click("[data-preset=bare]")
    lab.click("[data-reset=boxes]")
    assert lab.input_value("#x") == "A" and not cells(lab, "#box-out")



def test_failed_pairs_against_direct_search(lab):
    import sys
    sys.path.insert(0, str(ROOT / "src/python"))
    import reference as cards
    sys.path.pop(0)
    for u, v, w in [
        ("C","AA","AAAA"), ("BB","A","BB"), ("AAA","B","AA"),
        ("A","AC","AAA"), ("ABC","C","BC"), ("AAB","B","BBB"),
        ("C","ABBA","C"), ("A","BB","AAAAAAA"), ("A","C","A"), ("BB","B","AA"),
        ("BBBBBB","AAAAAA","AAAAAAAAAAAA"), ("C","B","ABB")
    ]:
        lab.fill("#u", u)
        lab.fill("#v", v)
        lab.fill("#offered", w)
        good = cards.sufficient(u, v)
        lab.select_option("#edgeGuess", "no" if good else "yes")
        lab.click("#check-pair")
        assert "Reconsider" in lab.inner_text("#pair-out")
        assert lab.locator("#pair-out .result").last.text_content().startswith(
            "Link ·" if good else "No link ·"
        )
        lab.select_option("#edgeGuess", "yes" if good else "no")
        lab.click("#check-pair")
        assert "Correct." in lab.inner_text("#pair-out")
        trial_rows = cells(lab, "#pair-detail table:first-of-type")
        readings = cells(lab, "#pair-detail .twocol > div:first-child")
        assert len(readings) == (2 if good else 3)
        for i, z in enumerate([u, v] if good else [u, v, cards.scan(u+"A")]):
            raw = [cards.trial(d, "A", "A", z, lambda t: cards.screen(u, v, t)) for d in "AB"]
            assert readings[i] == [["U", "V", "UA"][i] + " = " + z] + [
                item.offered + " → " + cards.difference(u, item.offered) + " " + cards.bit(item.answer) for item in raw
            ]
            assert (raw[0].answer == raw[1].answer) == (i < 2)
        log = []
        ok = cards.screen(u, v, w, log)
        assert lab.inner_text("#pair-detail .result .light") == cards.bit(ok)
        assert trial_rows[len(readings):] == [
            [p, f, "yes" if f == cards.difference(u, w) else "no"] for p, f in log
        ]
        assert lab.locator(".railmap").get_attribute("aria-label") == (
            f"Neighbours of {cards.scan(u)} are {cards.scan(u+'B')} and {cards.scan(u+'A')}"
        )
    lab.click("[data-preset=near]")
    assert not cells(lab, "#pair-detail")
    lab.click("#check-pair")
    assert len(cells(lab, "#pair-detail .twocol > div:first-child")) == 2
    lab.fill("#offered", "AAA")
    assert "Light on AAA · off" in lab.inner_text("#pair-detail")
    lab.click("[data-preset=same]")
    lab.click("#check-pair")
    assert "Only the anchor" in lab.inner_text("#pair-out")
    lab.click("details summary")
    for preset, d in [("groupFirst", "AA"), ("groupSecond", "AAAAA"), ("distant","AAA")]:
        lab.click(f"details [data-preset={preset}]")
        assert lab.evaluate("document.activeElement.id") == "u"
        lab.click("#check-pair")
        assert lab.locator("#pair-out .result").first.text_content().endswith("→ " + d)
        assert "No link" in lab.inner_text("#pair-out")
    lab.click("[data-reset=partners]")
    assert lab.input_value("#v") == "AA" and not cells(lab, "#pair-detail")


def test_admission_and_unknown_detector(lab):
    for name, probe, prediction, readings, table in [
        ("desk","A","B",["off","on","on"], "B"),
        ("further","A","tie",["off"]*3, "A"),
        ("further","AA","A",["on","off","on"], "A"),
        ("steady","C","tie",["on"]*3, "B"),
        ("four","AAA","A",["on","off","on"], "A")
    ]:
        lab.select_option("#sealed", name)
        lab.fill("#probe", probe)
        rows = cells(lab, "#read-out")
        assert [r[0:2] for r in rows] == [[probe+"A","C"], [probe+"B","C"], [probe,"A"]]
        assert [r[2] for r in rows] == readings
        assert lab.locator("#read-out .answer,[data-answer][aria-pressed=true]").count() == 0
        alternative = "B" if prediction == "A" else "A"
        lab.click(f"[data-answer={alternative}]")
        assert "Check the two predictions" in lab.inner_text("#read-out")
        lab.click(f"[data-answer={prediction}]")
        assert "Correct" in lab.inner_text("#read-out")
        lab.click("#maker")
        assert f"used box {table}" in lab.inner_text("#read-out .answer")
    lab.click("[data-reset=labels]")
    assert lab.input_value("#probe") == "A" and lab.input_value("#sealed") == "desk"


@pytest.mark.parametrize("active,damage", [(False, "none"), (True, "missing"), (True, "changed"),
                                             (True, "bad_light"), (True, "bad_table")])
def test_offline_fallback_and_print(browser, tmp_path, active, damage):
    import base64
    import hashlib
    data = (ROOT / "visualizations/tables.js").read_text()
    source = (ROOT / "dashboard.html").read_text()
    assert source.count(data) == 1
    if damage == "missing":
        source = source.replace(data, "")
    elif damage in ("changed", "bad_light", "bad_table"):
        # Reach the application's own self-check with an incomplete data table.
        def token(script):
            return base64.b64encode(hashlib.sha256(script.encode()).digest()).decode()
        old, new = {
            "changed": ("desk:{table:", "gone:{table:"),
            "bad_light": ('detector:"third"', 'detector:"unknown"'),
            "bad_table": ('further:{table:"A"', 'further:{table:"C"')
        }[damage]
        altered = data.replace(old, new)
        assert altered != data and token(data) in source
        source = source.replace(data, altered).replace(token(data), token(altered))
    bad = tmp_path / "sheet.html"
    bad.write_text(source)
    with browser.new_context(java_script_enabled=active, offline=True) as ctx:
        page = ctx.new_page()
        page.goto(bad.as_uri())
        assert not page.locator("html.ready,button.live:visible,.live:visible").count()
        assert page.locator(".fallback:visible").count() == 7
        assert "CC → ABC → AB → C" in page.inner_text("#question")
        page.locator(".rail a[href='#partners']").click()
        assert page.url.endswith("#partners") and "four" in page.inner_text("#partners .fallback")
        page.emulate_media(media="print")
        assert page.locator(".worksheet:visible").count() == 3
        assert "None of the pairs" in page.inner_text("#partners")
        assert page.locator("button:visible,input:visible,select:visible").count() == 0



def test_restoring_a_trial(lab):
    lab.click(".rail a[href='#partners']")
    lab.fill("#v","ABAA")
    lab.click("#check-pair")
    first = lab.inner_text("#pair-detail")
    lab.fill("#offered","AB")
    lab.locator("#offered").press("Tab")
    second = lab.inner_text("#pair-detail")
    assert first != second
    lab.go_back()
    lab.wait_for_function("document.querySelector('#offered').value==='AAAA'")
    assert lab.inner_text("#pair-detail") == first
    lab.go_forward()
    lab.wait_for_function("document.querySelector('#offered').value==='AB'")
    assert lab.inner_text("#pair-detail") == second
    lab.click(".rail a[href='#count']")
    lab.click("#next-step")
    lab.click(".rail .reset")
    assert lab.input_value("#v") == "AA" and lab.input_value("#offered") == "AAAA"
    assert not cells(lab, "#pair-detail") and len(cells(lab, "#count-out")) == 1
    lab.go_back()
    lab.wait_for_function("document.querySelector('#offered').value==='AB'")
    assert lab.inner_text("#pair-detail") == second and len(cells(lab, "#count-out")) == 2
    lab.go_forward()
    lab.wait_for_function("document.querySelector('#offered').value==='AAAA'")
    assert len(cells(lab, "#count-out")) == 1
    for target in ("question","scan","count","copy","boxes","partners","labels","limits"):
        lab.locator(f".rail a[href='#{target}']").press("Enter")
        lab.wait_for_function(
            "id=>document.querySelector('.rail [aria-current]').hash==='#'+id", arg=target
        )
        assert lab.url.endswith("#"+target)
        top = lab.locator("#"+target).bounding_box()["y"]
        assert -1 <= top < lab.viewport_size["height"]


def test_input_rejection_clears_previous_work(lab):
    lab.click("#maker")
    lab.click("#check-pair")
    lab.click("#run-box")
    for field, panel, bad in [
        ("word", "scan", ""), ("origin", "scan", "AB"), ("seed", "count", "BBBBBBB"),
        ("recipe", "copy", "<A>"), ("data", "copy", "3"), ("prediction", "copy", "b"),
        ("x", "box", "A A"), ("y", "box", ""), ("side", "box", "X"),
        ("offered", "pair", "A"*13), ("u", "pair", ""), ("v", "pair", "B"*7),
        ("probe", "read", "→")
    ]:
        previous = lab.input_value("#" + field)
        lab.fill("#" + field, bad)
        assert lab.get_attribute("#"+field, "aria-invalid") == "true"
        assert lab.is_visible(f"#{panel}-out .err")
        assert not cells(lab, f"#{panel}-out")
        if panel == "pair":
            assert not cells(lab, "#pair-detail")
        if panel == "box":
            assert lab.is_disabled("#open-box")
        lab.fill("#" + field, previous)
        assert not lab.locator(f"#{panel}-out .err").count()
        assert lab.get_attribute("#" + field, "aria-invalid") is None
    assert not lab.locator("#read-out .answer").count()


def test_full_inputs_on_a_small_screen_and_print(lab):
    for field, row in [("origin","B"*12), ("word","B"*12), ("seed","A"*6),
                       ("recipe","B"*6), ("data","A"*6), ("x","A"*6),
                       ("y","B"*6), ("side","B"*6), ("u","B"*6),
                       ("v","A"*6), ("offered","A"*12), ("probe","A"*8)]:
        lab.fill("#"+field, row)
    for _ in range(6):
        lab.click("#next-step")
    for button in ("reveal-copy", "run-box", "open-box", "check-pair", "maker"):
        lab.click("#" + button)
    for width in (1024,768,500,390,320,280):
        lab.set_viewport_size({"width":width, "height":740})
        overflowing = lab.evaluate("""() => Array.from(document.querySelectorAll(
          'body,main,section,.readout,.twocol,.fieldwork,.workspace,table,td,button,.railmap'
        )).filter(x=>x.clientWidth && x.scrollWidth>x.clientWidth+1)
          .map(x=>[x.nodeName,x.id,x.className,x.scrollWidth,x.clientWidth])""")
        assert overflowing == [], (width, overflowing[:6])
    lab.emulate_media(media="print")
    assert lab.locator(".fallback:visible").count() == 7
    assert not lab.locator("button:visible,select:visible,input:visible,.readout:visible").count()
    assert lab.locator(".worksheet:visible").count() == 3
    assert lab.pdf(prefer_css_page_size=True).startswith(b"%PDF-")



def test_touch_reader(browser):
    with browser.new_context(offline=True, has_touch=True, is_mobile=True,
                             viewport={"width":390, "height":844}) as ctx:
        page = ctx.new_page()
        page.set_default_timeout(3500)
        page.goto((ROOT / "dashboard.html").as_uri())
        page.tap("[data-trade=split]")
        assert page.text_content("#hand") == "ABC"
        page.tap(".rail .labels")
        assert page.get_attribute(".rail .labels", "aria-expanded") == "true"
        page.tap(".rail a[href='#boxes']")
        assert page.get_attribute(".rail .labels", "aria-expanded") == "false"
        page.tap("[data-preset=addB]")
        page.tap("#run-box")
        assert cells(page, "#box-out") == [["A","on"], ["B","off"]]
        page.tap(".rail .reset")
        assert page.text_content("#hand") == "CC" and not cells(page, "#box-out")



def test_shifted_lamp(lab):
    for field, value in [("u", "BBA"), ("v", "AAA"), ("customSide", "BB")]:
        lab.fill("#" + field, value)
    lab.click("#check-pair")
    assert cells(lab, "#pair-detail .twocol > div:first-child")[-1] == [
        "T = BB", "B → C on", "BBB → BB off"
    ]


def test_try_another_side_and_trace_one_cell(lab):
    lab.fill("#u", "AAA")
    lab.fill("#v", "B")
    lab.click("#check-pair")
    table = "#pair-detail .twocol > div:first-child"
    original = cells(lab, table)
    assert original[-1] == ["UA = AAAA", "AAAAA → AA off", "AAA → C on"]
    lab.fill("#customSide", "AA")
    amended = cells(lab, table)
    assert amended == original + [["T = AA", "AAA → C on", "A → BB off"]]
    for w, answer in [("AAA", "on"), ("A", "off")]:
        lab.fill("#offered", w)
        assert cells(lab, table) == amended
        assert lab.inner_text("#pair-detail .result .light") == answer
    lab.fill("#customSide", "AX")
    assert not cells(lab, table) and lab.is_visible("#pair-out .err")
    lab.fill("#customSide", "")
    assert cells(lab, table) == original
    lab.fill("#u", "AACB")
    lab.fill("#v", "BBC")
    lab.fill("#offered", "AAAAAAA")
    lab.fill("#customSide", "C")
    lab.click("#check-pair")
    assert cells(lab, "#pair-detail .twocol > div:last-child") == [
        ["C", "C", "no"], ["A", "BBBBBB", "no"], ["B", "AAAAAA", "yes"]
    ]
    assert cells(lab, table)[-1] == ["T = C", "A → C on", "B → BB off"]
    lab.click("[data-preset=near]")
    assert lab.input_value("#customSide") == ""
    lab.fill("#customSide", "ABBA")
    lab.click("#check-pair")
    assert cells(lab, table)[-1] == ["T = ABBA", "A → A off", "B → B off"]

