"""Check rendered abstracts and destinations against the mathematics at the end of each link."""
import csv
from hashlib import sha256
from html.parser import HTMLParser
from pathlib import Path
import re
import unicodedata

from pypdf import PdfReader
import pytest

ROOT = Path(__file__).resolve().parents[1]
MAIN = "rules-of-observation.pdf"
COMP = "rules-of-observation-companion.pdf"
TITLES = {MAIN:"Splitting and Observation: The Rules of Splitting, Observation and Counting",
          COMP:"Can Two Pieces Hide a Difference?"}
BYLINE = "Vadim Moldavsky & Codex GPT-6.3 Astra Max"
DIGESTS = {
    MAIN: "d4d396823b5ab1acc7d63c3db2a82301c277cfb33a84a4373ec99086f068a9b7",
    COMP: "d7650e9c348f4e1c965c0ac00ed8031cf9f59f4bf602eb13dbca156887811ffb",
}
# Normalized abstracts from the previously verified CAS sources.
ABSTRACT_DIGESTS = {
    MAIN: "007bae344df9fcb8b1142fd601463d2339be19fca0762b2d143cc8ac4461dec0",
    COMP: "7ee80f523ca8c84792a901829342d79ce1945e96e04d9e39e6653cddeb16e30f",
}


def key(s):
    # Math italic A, B and PDF ligatures become ordinary searchable letters.
    return "".join(unicodedata.normalize("NFKC", s).replace("\u00ad","").split())


@pytest.fixture(scope="module")
def printed():
    return {name:[key(p.extract_text()) for p in PdfReader(ROOT/name).pages] for name in TITLES}


def test_title_and_abstract(printed):
    guide=(ROOT/"README.md").read_text()
    dashboard=(ROOT/"dashboard.html").read_text()
    for text in (guide, dashboard.replace("&amp;","&")):
        for entry in (BYLINE,"mailto:vajsa34@gmail.com","https://orcid.org/0009-0003-6223-4785",
                      "Codex provided AI assistance.","src/lean/results.csv"):
            assert entry in text
    assert guide.count("\n# ")==0 and guide.count("<br>")==1
    assert guide.split("\n",1)[0].replace("<br>"," ")=="# ["+TITLES[MAIN]+"][paper]"
    assert "[paper]: "+MAIN in guide and guide.splitlines()[2].startswith(BYLINE)
    for f,digest in DIGESTS.items():
        assert sha256((ROOT/f).read_bytes()).hexdigest()==digest
    for name,title in TITLES.items():
        doc=PdfReader(ROOT/name)
        assert doc.metadata.title==title and doc.metadata.author==BYLINE
        assert len(doc.pages)==(34 if name==MAIN else 8)
        first=printed[name][0]
        assert first.startswith(key(title+BYLINE))
        assert "0009-0003-6223-4785" in first and "vajsa34@gmail.com" in first
        assert key("Codex provided AI assistance.") in first
        body=first.split("ABSTRACT")[1].split("Contents")[0]
        assert sha256(body.encode()).hexdigest() == ABSTRACT_DIGESTS[name]


# Match an explanation in the body, not just a heading in the contents.
ROUTES = {
    "Start on paper": "Would you ask for two piles? Cut out six cards",
    "Hold one pile fixed": "Two extra markers Go back to CC and CCAA",
    "Try to save the eighth place": "Two extra markers Go back to CC and CCAA",
    "Companion · p. 4": "Will twelve markers fit? Keep AB as the only pair",
    "Theorem 5.5 · p. 14": "Theorem 5.5 (Joint price)",
    "Example 11.3 · p. 21": "Example 11.3 (A false positive from separate optima)",
    "Companion · p. 4": "Will twelve markers fit? Keep AB as the only pair",
    "Theorem 5.5 · p. 14": "Theorem 5.5 (Joint price)",
    "Example 11.3 · p. 21": "Example 11.3 (A false positive from separate optima)",
    "Twelve markers by hand": "Will twelve markers fit? Keep AB as the only pair",
    "A surplus in one pile": "Can we tell whether A is ahead? Return to two markers",
    "Rules for replacing a piece": "What can we replace? Definition 2.1 (Two judgements)",
    "Why making this lamp takes more than splitting on the original sheet": "Silence on the signed sheet",
    "Counting by substitution": "Counting by substitution Write a single variable",
    "One expansion per type": "One period for the whole operation",
    "The general test for a finite table with one expansion per type": "One period for the whole operation",
    "The same identities": "Theorem 3.9 (The same identities)",
    "First successful repetition": "Theorem 3.11 (First successful repetition)",
    "The first success": "Theorem 3.11 (First successful repetition)",
    "The reversed witness": "Example 3.12 (Two identical lists of identities)",
    "Total witnesses": "Decision with total witnesses",
    "Two circular displays": "Contacts with a common pair",
    "Device and assumptions": "Six ordered positions",
    "Proof of the request counts": "Which requests suffice",
    "Proof for arbitrary divisions": "Extraction). At any common level",
    "Construction Algorithm": "Construction Algorithm The input consists of the finite ordered packet menu",
    "construction": "Construction Algorithm The input consists of the finite ordered packet menu",
    "Joint price": "Theorem 5.5 (Joint price)",
    "joint price theorem": "Theorem 5.5 (Joint price)",
    "Three possible classes of answers": "Three classes of answers). For",
    "Three classes of answers": "Three classes of answers). For",
    "Constructing a prescribed pattern": "Construction Algorithm for a prescribed pattern Give the designer",
    "separate calculation": "Construction Algorithm for a prescribed pattern Give the designer",
    "First width": "Truth sets at the first price",
    "Next width": "The next width with restricted additions",
    "The next width": "The next width with restricted additions",
    "Three-state calculation": "A packet with one letter",
    "derivation": "Derivation We first derive a test for an exact short length",
    "lower bound": "Why every test pays The difficult case",
    "remaining questions": "Limits and the next question Four choices are essential",
    "limits of the result": "Limits and the next question Four choices are essential",
    "Finite checks": "Finite checks The following finite calculations",
    "Lean scope": "Formal verification and its scope Use Lean",
    "formal scope": "Formal verification and its scope Use Lean",
}


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.local=[]
        self.ids=set()
        self.a=None

    def handle_starttag(self, tag, attrs):
        content=dict(attrs)
        if "id" in content:
            assert content["id"] not in self.ids
            self.ids.add(content["id"])
        if tag=="a":
            self.a=content["href"]
            self.label=""

    def handle_data(self, data):
        if self.a is not None:
            self.label+=data

    def handle_endtag(self, tag):
        if tag=="a":
            self.local.append((self.label,self.a))
            self.a=None


def check_page(printed, file, page, phrase):
    hits=[i for i,body in enumerate(printed[file],1) if key(phrase) in body]
    assert hits==[page], (file,page,phrase,hits)


def test_every_reader_destination(printed):
    lab=Links()
    lab.feed((ROOT/"dashboard.html").read_text())
    targets=[(ROOT,label,url) for label,url in lab.local]
    assert len(lab.ids)>50
    for path in ROOT.rglob("*.md"):
        targets.extend((path.parent,label,url) for label,url in
                       re.findall(r"\[([^]\n]+)\]\(([^)\n]+)\)",path.read_text()))
    checked=[]
    for base,label,url in targets:
        if url.startswith(("mailto:","https://")):
            continue
        dest,_,anchor=url.partition("#")
        file=(base/dest).resolve() if dest else ROOT/"dashboard.html"
        assert file.is_relative_to(ROOT) and file.exists(),url
        if not anchor:
            continue
        if file.name=="dashboard.html":
            assert anchor in lab.ids
        else:
            assert anchor.startswith("page=") and file.name in TITLES
            check_page(printed,file.name,int(anchor[5:]),ROUTES[label])
            checked.append(label)
    assert sorted(checked)==sorted(ROUTES)


def test_reject_wrong_page_and_contents(printed):
    anchor=ROUTES["Rules for replacing a piece"]
    check_page(printed,MAIN,3,anchor)
    with pytest.raises(AssertionError):
        check_page(printed,MAIN,4,anchor)
    assert key("What can we replace?") in printed[MAIN][0]
    with pytest.raises(AssertionError):
        check_page(printed,MAIN,1,anchor)


def test_internal_and_companion_links(printed):
    routes=[]
    back=[]
    for name in TITLES:
        doc=PdfReader(ROOT/name)
        dest=doc.named_destinations
        for p in doc.pages:
            for ann in p.get("/Annots", []):
                obj=ann.get_object()
                assert obj["/Subtype"]=="/Link"
                action=obj["/A"]
                if action["/S"]=="/GoToR":
                    assert action["/F"]==(MAIN if name==COMP else COMP)
                    address=action["/D"][0]+1
                    linked=routes if name==COMP else back
                    if not linked or address!=linked[-1]:
                        linked.append(address)
                elif action["/S"]=="/GoTo":
                    assert 0<=doc.get_destination_page_number(dest[action["/D"]])<len(doc.pages)
                else:
                    assert action["/S"]=="/URI" and action["/URI"].startswith(("mailto:","https://"))
    games=[ROUTES["Start on paper"], ROUTES["Twelve markers by hand"],
           ROUTES["Hold one pile fixed"], ROUTES["A surplus in one pile"]]
    for p,phrase in zip(back,games,strict=True):
        check_page(printed,COMP,p,phrase)
    senses=["Example 12.1 (Three menus)","Definition 5.1 (The test language)",ROUTES["construction"],
            ROUTES["Proof for arbitrary divisions"],ROUTES["Joint price"],
            "A false positive from separate optima","A common answer at large excess",
            "A finite cutoff for every formula",ROUTES["Three classes of answers"],
            "Proposition 4.2 (Transfer of starts)",ROUTES["Rules for replacing a piece"]]
    assert len(senses)==len(routes)
    for p,phrase in zip(routes,senses):
        check_page(printed,MAIN,p,phrase)
    check_page(printed,MAIN,routes[3],"Proposition 8.1 (Early records)")


def test_proof_index_on_printed_pages(printed):
    docs=PdfReader(ROOT/MAIN)
    destinations=docs.named_destinations
    with (ROOT / "src/lean/results.csv").open() as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==len({r["lean_declaration"] for r in rows})==1285
    assert sum(r["kind"]=="theorem" for r in rows)==885
    refs={(r["research_label"],int(r["page"])) for r in rows}
    assert len(refs)==98
    for label,p in refs:
        category,n=label.split()
        if category=="Section":
            ident=("subsection" if "." in n else "section")+"."+n
        else:
            ident=category.lower()+"."+n
        assert docs.get_destination_page_number(destinations[ident])+1==p, label
        if category not in {"Section","Equation"}:
            assert key(label+" (") in printed[MAIN][p-1],label
        elif category=="Equation":
            assert key("("+n+")") in printed[MAIN][p-1]
