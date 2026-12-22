"""Independent table readings, formal addresses, reader files and PDF destinations."""
from collections import Counter
import csv
from functools import lru_cache
from html.parser import HTMLParser
from itertools import product
from pathlib import Path
from subprocess import run
from urllib.parse import unquote, urlsplit
import json
import os
import re
import sys
import pytest
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
VIS = ROOT/"visualizations"
PAPER = "symplectic-tomography.pdf"
GUIDE = "symplectic-tomography-companion.pdf"
BYLINE = "Vadim Moldavsky & Codex GPT-6.3 Astra Max"
ORCID = "0009-0003-6223-4785"
EMAIL = "vajsa34@gmail.com"
TITLES = {
    PAPER: "Why One More Measurement Is Unavoidable with Lengths Alone. Symplectic Tomography from Local Ranks in an Absolute Shtuka",
    GUIDE: "Which Way Does the Arrow Lean?",
}
OUTLINES = {PAPER: [1, 3, 4, 5, 7, 7, 9, 11, 12, 15, 18, 19, 20, 21, 22, 23, 24, 26],
            GUIDE: [1, 2, 3, 4, 5, 7, 8, 9, 10, 10, 11, 12, 13, 14, 15, 17, 17]}
COUNTS = {"four": 8, "ties": 25, "disk": 81, "budgets": 8, "units": 4}


def data(name, convert=int):
    with (VIS/(name + ".csv")).open() as file:
        raw = list(csv.reader(file))
    assert len(raw) == COUNTS[name]+1
    rows = [tuple(map(convert, r)) for r in raw[1:]]
    assert all(len(r) == len(raw[0]) for r in rows)
    return rows


@pytest.mark.parametrize("name", ("four", "ties", "disk", "budgets"))
def test_independent_rust_tables(name):
    binary = Path(os.environ["CARGO_TARGET_DIR"])/"release/symplectic-walks"
    p = run([binary, name], check=True, capture_output=True, timeout=15)
    assert p.stdout == (VIS/(name + ".csv")).read_bytes() and not p.stderr
    for args in ([], [name, "extra"], ["unknown"]):
        proc = run([binary, *args], capture_output=True, timeout=15)
        assert proc.returncode and not proc.stdout and b"Expected one table" in proc.stderr


def test_four_tables_from_steps():
    rows = data("four")
    assert [row[:2] for row in rows] == [pair for k in (2, 1) for pair in product((1,-1), (k,-k))]
    for s, u, *out in rows:
        def norm(a, b, c, d):
            return (a+c*s+d)**2 + (b+c+d*u)**2 + c*c + d*d

        directions = [(1,0,0,0), (0,1,0,0), (1,1,0,0), (0,0,1,0), (0,0,0,1),
                      (1,0,0,1), (1,1,1,1), (1,1,1,2)]
        assert out[:-1] == [norm(*v) for v in directions]
        assert 2*out[-1] == norm(0,0,1,1)-out[3]-out[4]
    assert [r[8] for r in rows] == [27,11,19,3,20,12,12,4]
    assert [r[9] for r in rows] == [57,25,45,13,37,21,25,9]


def test_exact_grid_and_ties():
    ties = data("ties")
    assert [r[:2] for r in ties] == list(product(range(-2,3), repeat=2))
    for p, t, left, right, result in ties:
        assert left != right
        assert all(4*result == (2*p+t*r)**2 + 4*t*t for r in (left, right))
    disk = data("disk")
    assert [r[:2] for r in disk] == list(product(range(-4,5), repeat=2))
    assert all(m*m + n*n + r == 25 for m, n, r in disk)
    assert Counter((r>0)-(r<0) for _, _, r in disk) == {-1:4, 0:8, 1:69}
    for g, energy, mixed, original, sums, low, high in data("budgets"):
        angles = sum(j+(j+1) for j in range(g))
        assert original == angles and mixed == sums == original+g
        assert energy == low == mixed+1
        assert high == (len(designs()[str(g)]) if g <= 4 else mixed+g)
    assert [r[0] for r in data("budgets")] == list(range(1,9))


def designs():
    return json.loads((ROOT/"tests/data/designs.json").read_text())


@lru_cache
def book(name):
    return PdfReader(ROOT/name, strict=True)


@lru_cache
def pages(name):
    return [" ".join(p.extract_text().split()) for p in book(name).pages]


def test_printed_directions_and_units():
    article = pages(PAPER)
    assert sum(map(len, designs().values())) == 44
    for g, rows in designs().items():
        page = article[13 if g == "2" else 22].replace("−", "-")
        assert " ".join(str(x) for v in rows for x in v) in page, g
    for g, raw, unit in data("units",str):
        d = int(g)*(int(g)+1)
        assert f"{g} {d+1} {d} {raw} {unit}" in article[13]


def test_proof_destinations():
    article = pages(PAPER)
    with (ROOT/"src/lean/results.csv").open() as file:
        index = list(csv.DictReader(file))
    assert len({r["lean_declaration"] for r in index}) == len(index) == 872
    assert sum(r["kind"] == "theorem" for r in index) == 607
    for row in index:
        i, line = int(row["page"]), int(row["line"])
        assert 1 <= i <= len(article) and line >= 1
        path = (ROOT/row["source"]).resolve()
        assert path.is_relative_to(ROOT/"src/lean")
        assert row["lean_declaration"].split(".")[-1] in path.read_text().splitlines()[line-1]
        kind, n = row["research_label"].split()
        word = {"Section": " "+n+". ", "Equation": "("+n+")"}.get(kind, row["research_label"])
        assert word in article[i-1], (word, i)


class Destinations(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids, self.links = [], []
        self.feed((ROOT/"dashboard.html").read_text())
        self.close()

    def handle_starttag(self, tag, attributes):
        attrs = dict(attributes)
        if "id" in attrs:
            self.ids.append(attrs["id"])
        if tag == "a":
            self.links.append(attrs["href"])
        if tag in {"img", "script", "iframe", "source", "video", "link", "object"}:
            assert tag == "script" and "src" not in attrs


@lru_cache
def dashboard():
    return Destinations()


def resolve(base, target):
    url = urlsplit(target)
    if url.scheme:
        assert (url.scheme == "https" and url.netloc) or target == "mailto:"+EMAIL, target
        return
    assert not url.netloc and not url.path.startswith("/") and not url.query
    dest = (base.parent/unquote(url.path)).resolve() if url.path else base
    assert dest.is_relative_to(ROOT) and dest.is_file(), (base.name, target)
    if url.fragment:
        if dest.suffix == ".pdf":
            assert re.fullmatch(r"page=[0-9]+", url.fragment) and 1 <= int(url.fragment[5:]) <= len(pages(dest.name))
        elif dest.name == "dashboard.html":
            assert url.fragment in dashboard().ids
        elif dest.suffix == ".md":
            headings = re.findall(r"^#+ (.+)$", dest.read_text(), flags=re.M)
            assert url.fragment in {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings}
        else:
            assert False, target


def compact(text):
    return re.sub(r"\s+", "", text.casefold())


@lru_cache
def normalized_book(name):
    return tuple(map(compact, pages(name)))


def check_page(name, number, label, markers):
    # Count every match, including the contents and citations of a theorem.
    # A page number is meaningful only if the markers single out one page.
    phrases = tuple(map(compact, markers))
    matches = [i for i, text in enumerate(normalized_book(name), 1)
               if all(fragment in text for fragment in phrases)]
    assert matches == [int(number)], (label, number, matches, markers)


def test_experiment_reading_targets():
    # All the numbered PDF links must land on their particular argument or
    # picture. An in-range destination left behind by copy fitting can be wrong.
    expected = {
        "Dial on paper": (GUIDE, "Make a dial with two slips"),
        "Plane inversion": (PAPER, "A collision and its repair"),
        "All four counts": (PAPER, "Theorem 1.2 ("),
        "Two kinds of table": (GUIDE, "Two different tables"),
        "Change the recipe": (GUIDE, "Choose any second length", "Suppose you mistrust the second length"),
        "General obstruction": (PAPER, "Theorem 5.1 ("),
        "How to draw the sheets": (GUIDE, "Set up the sheets"),
        "The block rule": (PAPER, "Proposition 3.1 ("),
        "Four possibilities": (GUIDE, "Figure 6:"),
        "The separating direction": (PAPER, "to separate a finite set"),
        "Copy one step": (GUIDE, "Figure 8:"),
        "Analytic inverse": (PAPER, "(7.4)", "We first work with the converted data"),
        "The puzzle on paper": (GUIDE, "Your turn to build a hidden table", "Someone sends you six numbers"),
        "Try three pairs": (GUIDE, "Figure 13:"),
        "Column recovery": (PAPER, "Working backwards through four vectors"),
        "The lost remainder": (GUIDE, "Figure 9:"),
        "Image and boundary": (PAPER, "Figure 3:"),
        "Exact image": (PAPER, "Theorem 7.1 ("),
        "Draw both walks": (GUIDE, "One table, two routes", "What do six lengths tell us"),
        "Recover the scale": (GUIDE, "Recover the two steps on squared paper"),
        "Column algorithm": (PAPER, "Construction Algorithm", "Extend every surviving suffix"),
        "Two transcripts": (PAPER, "Set up one experiment", "Run two"),
        "No ruler": (GUIDE, "Can we throw the ruler away", "Double the blue arrow"),
        "Length ratio": (PAPER, "(8.2)", "The sum must be formed before taking a cut"),
        "Stability proof": (PAPER, "Theorem 9.2"),
        "Fixed list check": (PAPER, "Check a fixed list on the same hidden object"),
        "Cost of exactness": (GUIDE, "What is one answer worth", "Buying one exact fraction"),
        "Arithmetic realization": (PAPER, "Theorem 10.4 ("),
        "Read the curves": (GUIDE, "Two complete records and one missing answer", "Suppose I let you run the length device"),
        "Build the flat": (PAPER, "Lemma 10.1 ("),
        "The two records": (PAPER, "Corollary 10.5"),
        "One Gaussian space": (PAPER, "Corollary A.2"),
        "Conclusions and open questions": (PAPER, "Conclusions and open questions", "the decisive operation is taking an intersection"),
        "References": (PAPER, "References", "ULAM.AI"),
    }
    links = re.findall(r'<a href="([^"]*\.pdf)#page=(\d+)">([^<]*)</a>', (ROOT/"dashboard.html").read_text())
    assert len(links) == sum(".pdf#page=" in link for link in dashboard().links)
    for name, page, label in links:
        caption, sep, number = label.partition(" · p. ")
        if sep:
            assert page == number, label
        document, *marks = expected.pop(caption)
        assert document == name, (label, name)
        check_page(name, page, label, marks)
    assert not expected


def test_markdown_reading_targets():
    # Resolve by meaning. A surviving page number can also land on the wrong example.
    markers = {
        "Compare the two tips": (GUIDE, "Figure 1:"),
        "For larger sizes": (PAPER, "Conclusions and open questions", "Open question", "the decisive operation is taking an intersection"),
        "paper worksheet": (GUIDE, "Your turn to build a hidden table", "Someone sends you six numbers"),
        "worked solution": (GUIDE, "Open the envelope", "The quickest way to find a mistake"),
        "three-pair puzzle": (GUIDE, "Can you do it on three sheets", "Make a forecast before counting"),
        "companion": (GUIDE, "Two complete records and one missing answer", "Suppose I let you run the length device"),
        "Appendix A": (PAPER, "Gaussian cuts at arbitrary thresholds", "Moving both thresholds"),
        "the derivation from the marked copy": (PAPER, "Where could a sign enter", "A one-pair rehearsal"),
        "the two procedures": (PAPER, "Construction Algorithm", "Extend every surviving suffix"),
        "the two setters": (PAPER, "An independent check on the changed run", "The setter alone"),
        "the full calculation": (PAPER, "Worked examples on one hidden table", "Run two"),
        "labelled frequency": (PAPER, "A different application to labelled frequencies"),
        "Calibration and comparison": (PAPER, "What is being compared", "Converting a reply"),
        "Adaptive lower bound": (PAPER, "Theorem 5.1 (Lower bound"),
        "Analytic inverse": (PAPER, "Theorem 7.1 (Global mixed coordinates"),
        "Observation models": (PAPER, "What is being compared"),
        "Keep a branch alive": (PAPER, "Keeping the full level"),
        "Limit and separate the candidates": (PAPER, "Theorem 6.1 (Integer protocol"),
        "Recover columns from right to left": (PAPER, "Working backwards through four vectors"),
        "All four minima": (PAPER, "Theorem 1.2 (Exact budgets"),
        "Theorems 8.1 and 8.2": (PAPER, "Theorem 8.1 (", "Theorem 8.2 ("),
        "Table 1": (PAPER, "Table 1. Bounds after outward rounding"),
        "Theorems 10.3 and 10.4": (PAPER, "Theorem 10.3 (", "Theorem 10.4 ("),
        "The complete profiles": (GUIDE, "Figure 12:"),
        "bibliography": (PAPER, "References", "ULAM.AI"),
        "§7": (PAPER, "Decoding signs before solving for length", "The mixed list trades the partner energies"),
        "paper": (PAPER, "The answer in one table"),
        "Fill the three columns": (GUIDE, "Figure 13:"),
    }
    for name in ("Theorem 5.1", "Corollary 10.5", "Theorem 1.2", "Theorem 10.4",
                 "Theorem 6.1", "Theorem 7.1", "Corollary 9.3", "Lemma 10.1", "Lemma 10.2"):
        markers[name] = PAPER, name + " ("
    seen = Counter()
    for doc in ROOT.rglob("*.md"):
        if ".lake" in doc.parts:
            continue
        for label, link, number in re.findall(
                r"\[([^\]\n]+)\]\(([^)\n]+\.pdf)#page=(\d+)\)", doc.read_text()):
            name, *phrases = markers[label]
            assert (doc.parent/link).resolve() == ROOT/name
            check_page(name, number, label, phrases)
            seen[label] += 1
    assert seen.keys() == markers.keys()
    assert sum(seen.values()) == 41


def test_reader_links_and_credits():
    html = ROOT/"dashboard.html"
    lab = dashboard()
    assert len(lab.ids) == len(set(lab.ids))
    for link in lab.links:
        resolve(html, link)
    for document in ROOT.rglob("*.md"):
        if ".lake" in document.parts:
            continue
        for link in re.findall(r"\[[^\]\n]*\]\(([^)\n]+)\)", document.read_text()):
            resolve(document, link)
    for path in (ROOT/"README.md",html):
        text = path.read_text().replace("&amp;","&")
        for item in (BYLINE,EMAIL,"https://orcid.org/"+ORCID,PAPER,GUIDE,"src/lean/results.csv"):
            assert item in text, (path, item)


@pytest.mark.parametrize("name", [PAPER, GUIDE])
def test_pages_fonts_and_links(name):
    doc = book(name)
    text = pages(name)
    assert len(text) == OUTLINES[name][-1]
    assert doc.metadata.title == TITLES[name] and doc.metadata.author == BYLINE
    assert ORCID in doc.metadata.subject and "cas-sc" in doc.metadata.creator
    assert text[0].startswith(TITLES[name].replace("Alone. Symplectic", "Alone Symplectic"))
    for phrase in (BYLINE, "ORCID "+ORCID, EMAIL, "Codex provided AI assistance."):
        assert phrase in text[0]
    assert [doc.get_destination_page_number(dest)+1 for dest in doc.outline] == OUTLINES[name]
    assert doc.outline[-1].title == "References"
    assert any(word in d.title for d in doc.outline for word in ("Conclusions","Why the tie survives"))
    seen, remotes = set(), set()
    for i, (page, words) in enumerate(zip(doc.pages, text, strict=True),1):
        assert words.endswith(f"Page {i} of {len(text)}") and len(words)>700
        assert "??" not in words and "\ufffd" not in words
        for font in page["/Resources"]["/Font"].values():
            entry = font.get_object()
            assert entry["/Subtype"] != "/Type3"
            descriptor = entry["/FontDescriptor"]
            assert any(key in descriptor for key in ("/FontFile","/FontFile2","/FontFile3"))
        for note in page.get("/Annots",[]):
            link = note.get_object()
            assert link["/Subtype"] == "/Link"
            action = link["/A"]
            kind = action["/S"]
            if kind == "/GoTo":
                dest = doc.named_destinations[action["/D"]]
                assert 0 <= doc.get_destination_page_number(dest) < len(text)
            elif kind == "/GoToR":
                target = action["/F"]
                assert target == (GUIDE if name == PAPER else PAPER)
                number, mode = action["/D"]
                assert mode == "/Fit" and 0 <= number < len(pages(target))
                remotes.add(number+1)
            else:
                assert kind == "/URI"
                resolve(ROOT/name, action["/URI"])
                seen.add(action["/URI"])
    assert {"mailto:"+EMAIL,"https://orcid.org/"+ORCID,"src/lean/results.csv"} <= seen
    assert {"dashboard.html#"+dest for dest in ("plane","tie","four","disk","tilt","workbench","ruler","shtuka")} <= seen
    if name==GUIDE:
        assert {"dashboard.html#sheets","dashboard.html#challenge"} <= seen
    assert remotes == ({1} if name==PAPER else {1,2,3,4,7,8,9,10,11,16,17,19})


def test_driver():
    script = ROOT/"src/verify_results.sh"
    assert os.access(script, os.X_OK)
    help_text = run([script, "--help"], check=True, capture_output=True).stdout
    assert all(flag in help_text for flag in (b"--quick",b"--lean",b"--offline"))
    for args in (["--quick","--lean"], ["--bad-option"]):
        assert run([script,*args], capture_output=True).returncode == 2


def test_construction_route_and_printed_command():
    doc = book(PAPER)
    assert [x.title for x in doc.outline[10:13]] == [
        "11 Derivation from the absolute shtuka", "12 Construction Algorithm",
        "13 Worked examples on one hidden table"]
    assert "python3 src/python/reconstruction.py" in pages(PAPER)[24]
    out = run([sys.executable, "-IB", "src/python/reconstruction.py"], cwd=ROOT,
              check=True, capture_output=True, text=True, timeout=15).stdout
    assert "b²−ac -7 diagonal options []" in out
    assert "Separate with (1, 0, 1, 0) giving ['7', '3']" in out
    for n in (7,3):
        assert f"six mixed replies agree. Predicted walk {n} " in out
    for h, total in [(3, 12), (-1, 4)]:
        assert f"Changed table, B21 {h} sum {total} " in out
    assert "squares -1 and -9. No seventh question." in out
