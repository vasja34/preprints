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
MAIN = "arithmetic-laws.pdf"
COMP = "arithmetic-laws-companion.pdf"
TITLES = {MAIN:"Splitting and Observation: Arithmetic Laws Carried by the Same Splitting Rules",
          COMP:"Can One Piece Reach the Whole Grid?"}
BYLINE = "Vadim Moldavsky & Codex GPT-6.3 Astra Max"
DIGESTS = {
    "arithmetic-laws.pdf": "8d09973231586d5f4cba7c589aaec63bf93264f1577be99d87084ff46ab01e30",
    "arithmetic-laws-companion.pdf": "dfeebfceed70b19760de01d5afb20b7764852a2041be027374053bc9380cb10e",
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
    assert "title = {"+TITLES[MAIN]+"}" in guide
    assert f'href="{MAIN}">{TITLES[MAIN]}</a>' in dashboard
    assert key(TITLES[MAIN]) in printed[COMP][-1]
    assert all(key(TITLES[MAIN]) in page for page in printed[MAIN])
    assert "[paper]: "+MAIN in guide and guide.splitlines()[2].startswith(BYLINE)
    for f,digest in DIGESTS.items():
        assert sha256((ROOT/f).read_bytes()).hexdigest()==digest
    for name,title in TITLES.items():
        doc=PdfReader(ROOT/name)
        assert doc.metadata.title==title and doc.metadata.author==BYLINE
        assert len(doc.pages)==(27 if name==MAIN else 10)
        first=printed[name][0]
        assert first.startswith(key(title+BYLINE))
        assert "0009-0003-6223-4785" in first and "vajsa34@gmail.com" in first
        assert key("Codex provided AI assistance.") in first
        body=first.split("ABSTRACT")[1].split("Contents")[0]
        if name == MAIN:
            block=guide.split("## Technical abstract",1)[1].split("## From the claim",1)[0]
            assert body==key(block)
        else:
            assert body.startswith(key("Draw two arrows on squared paper."))
            assert body.endswith(key("How much can you learn by asking about just one output?"))
    assert not any(ROOT.rglob("*.abs"))
    assert not any(ROOT.rglob("abstract*.md"))
    assert not re.search(r"\]\([^)]*abstract[^)]*\.md",guide,re.I)


# Match an explanation in the body, not just a heading in the contents.
ROUTES = {
    "Four indispensable replies": "Figure 5: One output, six possible shifts",
    "Play a round": "Play one round face up Take the move sending a step up",
    "Try a new start": "Could a better start fix it? Ask what happens to a single step",
    "Companion · p. 5": "Why this settles a question about multiplication",
    "Theorem 4.5 · p. 5": "Theorem 4.5 (The missing entry)",
    "Construction · p. 7": "6. Construction Algorithm Input and contract",
    "Repair a tally": "A useless pile saves the move Try to make",
    "Design a board": "Design a board for someone else Choose two positive whole numbers",
    "Choose a spacing": "Design a board for someone else Choose two positive whole numbers",
    "Work with cards": "Two trays and one empty box Your friend wants a move",
    "Three games": "Change sheets once Take seven fresh kinds of",
    "A small dictionary": "A small dictionary and a way back Piece, pile, class.",
    "recovery from norm counts": "Theorem 13.2 (First excess)",
    "comparison of spectra": "Theorem D.2 (Ordering the spectra)",
    "Stationary differences": "Definition 3.2 (The mark)",
    "the definition": "Definition 3.2 (The mark)",
    "replacement lists": "For multiplication by w the signed list and its correction",
    "Construct the replacements": "5. Make the replacements. Set",
    "two-tray argument": "Lemma 3.3 (Two trays)",
    "The two comparisons": "Lemma 3.3 (Two trays)",
    "proof": "Proof of Theorem 4.5. Each partial map is additive",
    "the sufficiency proof": "Proof of Theorem 4.5. Each partial map is additive",
    "the three actions": "Proposition 10.4 (The information lost by determinants)",
    "Commutator test": "Proposition D.4 (Exact commutators)",
    "Proof for the chain": "Proposition 8.1 (Explicit realization)",
    "Independent descent": "Proposition 10.3 (Independent minimum calculation)",
    "square sheet": "Proposition 9.4 (What preservation misses)",
    "The parity argument": "Proposition 9.4 (What preservation misses)",
    "Totals in squares": "Proposition D.1 (A stopping rule from total counts)",
    "six steps": "6. Construction Algorithm Input and contract",
    "the six steps": "6. Construction Algorithm Input and contract",
    "Known and withheld residues": "The exact price of testing the proposed unit Can we decide whether",
    "the residue known": "Theorem 12.1 (Known residue)",
    "the residue withheld": "Theorem 12.4 (Withheld residue)",
    "computational section": "Recomputing the examples From an unlabelled child list",
    "Derivation": "Derivation from the splitting rules 5.1. From the second tray",
    "derivation and algorithm": "Derivation from the splitting rules 5.1. From the second tray",
    "formal section": "Formal verification and its scope The Lean library",
    "the open pricing questions": "We know the exact price of testing a specified unit",
    "When do the same questions work for both tasks?": "Corollary 12.2 (Recovery at a short bound)",
    "Recovery at a short bound": "Corollary 12.2 (Recovery at a short bound)",
    "comparison with earlier work": "Where the earlier results stop The earlier sheets",
    "references": "References [1] Pere Ara and Enrique Pardo",
    "three outputs": "Table 1 Changing just the free entry on seven names.",
    "product table": "Table 1 Changing just the free entry on seven names.",
    "Compare the three laws": "Table 1 Changing just the free entry on seven names.",
    "the three outputs": "Table 1 Changing just the free entry on seven names.",
    "Theorem 4.5": "Theorem 4.5 (The missing entry)",
    "main result": "Theorem 4.5 (The missing entry)",
    "All possible entries": "Theorem 4.5 (The missing entry)",
    "limits of finite observations": "Theorem D.3 (No finite isolation of a level)",
    "The exact lower bound": "Theorem 12.4 (Withheld residue)",
    "Finite search for negative discriminant": "Theorem 10.2 (Transport and minimum)",
    "Why area counts": "Theorem 10.2 (Transport and minimum)",
    "Transport and the bounds": "Theorem 10.2 (Transport and minimum)",
    "the exact criterion": "Theorem 4.2 (Prescribed group and mark)",
    "Identification with the unit fixed": "Theorem 11.2 (Identification with the unit held fixed)",
    "Recover the action": "Theorem 11.2 (Identification with the unit held fixed)",
    "A first excess": "Theorem 13.2 (First excess)",
    "First excess": "Theorem 13.2 (First excess)",
    "Compare spectra": "Theorem D.2 (Ordering the spectra)",
    "No size bound": "Theorem 11.5 (No bound on the hidden step)",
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
    anchor=ROUTES["Stationary differences"]
    check_page(printed,MAIN,3,anchor)
    with pytest.raises(AssertionError):
        check_page(printed,MAIN,4,anchor)
    assert key("What one sheet remembers") in printed[MAIN][0]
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
    # Deduplicate adjacent link rectangles belonging to wrapped text.
    games=["A bet on one missing dot Mark a dot", ROUTES["Work with cards"],
           ROUTES["Repair a tally"], "Figure 1: The first bet.",
           ROUTES["Four indispensable replies"]]
    for p,phrase in zip(back,games,strict=True):
        check_page(printed,COMP,p,phrase)
    senses=[ROUTES["Why area counts"],"Definition 3.1 (Trades and piles)",ROUTES["main result"],
            ROUTES["replacement lists"],ROUTES["six steps"],ROUTES["Compare the three laws"],
            "Example 11.4 (Read without opening the matrix)","Example 12.3 (Four indispensable replies)",
            ROUTES["No size bound"],ROUTES["Proof for the chain"],ROUTES["Why area counts"],
            ROUTES["main result"],ROUTES["Why area counts"]]
    for p,phrase in zip(routes,senses,strict=True):
        check_page(printed,MAIN,p,phrase)


def test_classification_and_two_full_addresses():
    guide=(ROOT/"README.md").read_text()
    msc="Primary 16S50. Secondary 20M14, 15B36, 11E16, 16H15, 68Q25."
    urls=["https://github.com/vasja34/preprints/tree/main/math-SO/arithmetic-laws",
          "https://vasja34.github.io/preprints/math-SO/arithmetic-laws/"]
    assert f"**GitHub** <{urls[0]}>\\\n**Website** <{urls[1]}>" in guide
    for code in re.findall(r"\d\d[A-Z]\d\d",msc)+["math.RA","math.NT","math.CO"]:
        assert "`"+code+"`" in guide
    for name in TITLES:
        doc=PdfReader(ROOT/name)
        assert key("MSC 2020. "+msc) in key(doc.pages[0].extract_text())
        page=doc.pages[-1]
        lines=page.extract_text().splitlines()
        i=lines.index("GitHub "+urls[0])
        assert lines[i+1]=="Website "+urls[1] and "References" in lines[:i]
        links=[a.get_object()["/A"].get("/URI") for a in page["/Annots"]]
        assert links[-2:]==urls and all(links.count(u)==1 for u in urls)


def test_proof_index_on_printed_pages(printed):
    docs=PdfReader(ROOT/MAIN)
    destinations=docs.named_destinations
    with (ROOT / "src/lean/results.csv").open() as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==len({r["lean_declaration"] for r in rows})==960
    assert sum(r["kind"]=="theorem" for r in rows)==656
    refs={(r["research_label"],int(r["page"])) for r in rows}
    assert len(refs)==76
    for label,p in refs:
        category,n=label.split()
        ident=category.lower()+"."+n
        assert docs.get_destination_page_number(destinations[ident])+1==p, label
        if category in {"Section","Appendix","Table","Figure"}:
            phrase={"Section 6":ROUTES["six steps"],
                    "Section 9":"9. Which choices survive a change of viewpoint?",
                    "Section 13":"13. The norm comes after the choice",
                    "Appendix B":"B. Building one presentation for both invariants",
                    "Appendix C":"C. Lifting along the rational flag",
                    "Figure 2":"Figure 2: Evaluation at e",
                    "Table 1":ROUTES["product table"]}[label]
            check_page(printed,MAIN,p,phrase)
        elif category=="Equation":
            assert key("("+n+")") in printed[MAIN][p-1]
        else:
            assert key(label+" (") in printed[MAIN][p-1],label
