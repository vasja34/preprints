"""Independent checks of the printed data, inverse and counterexamples."""
from collections import Counter, defaultdict
import csv
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import re
from runpy import run_path

import pytest

root=Path(__file__).resolve().parents[1]
src=root/"src/python"
ref=run_path(str(src/"reference.py"))
rows=ref["tables"]()
q=rows[1]
bases="TCAG"
codons=dict(zip(("".join(x) for x in product(bases,repeat=3)),q,strict=True))


def test_data_correspondence():
    files=root/"src/lean/Sliding"
    value=int(re.search(r"def standard : ℕ := (\d+)",(files/"Code.lean").read_text())[1])
    raw="".join("*ABCDEFGHIJKLMNOPQRSTUVWXYZ"[(value>>(5*j))%32] for j in range(64))
    assert raw==q and value>>320==0
    extra=(files/"Worked.lean").read_text()
    assert "if a == 1 && b == 0 && c == 3 then 19 else code a b c" in extra
    assert [i for i in range(64) if q[i]!=rows[12][i]]==[19]
    assert list(codons)[19]=="CTG" and q[19]+rows[12][19]=="LS"
    txt=(root/"visualizations/tables.js").read_text().strip()
    assert json.loads(txt.removeprefix("const bioTables = ").removesuffix(";"))=={
        str(k):r for k,r in rows.items()}
    assert len(rows)==27 and len(set(rows.values()))==25


def spellings(y):
    xs=[""]
    for letter in y:
        xs=[(x+abc[-1] if x else abc) for x in xs for abc,a in codons.items()
            if a==letter and (not x or abc[:2]==x[-2:])]
    return sorted(xs)


def test_glued_words_against_direct_matches():
    for m in range(1,5):
        for y in ref["partition"](q,m):
            assert ref["recover"](y)==spellings(y)
    for y in ("ERA","SV","SG","RG","R"+"G"*101,"SL*D","NIL","NTL","M","*D","*K","SSS"):
        assert ref["recover"](y)==spellings(y)
    assert ref["recover"]("SV")==["AGTA","AGTC","AGTG","AGTT"]
    assert ref["recover"]("ERA")==[] and ref["recover"]("SG")==[]
    for bad in ("","N-L"," a"):
        with pytest.raises(ValueError):
            ref["recover"](bad)
    with pytest.raises(ValueError,match="different decoder"):
        ref["recover"]("SL*D",rows[12])


def test_rectangles_and_negative_control():
    for i,r in rows.items():
        bins=ref["partition"](r,2)
        fixed=all(len({x[1] for x in xs})==1 for xs in bins.values())
        swap=all(a[:1]+b[1:] in xs for xs in bins.values() for a in xs for b in xs)
        assert fixed==(i not in (16,22,26))
        assert (fixed and swap)==(i not in (12,16,22,23,26))
    assert ref["partition"](rows[12],4).get("SL*D")==None
    assert set(ref["partition"](q,2)["L*"])-set(ref["partition"](rows[12],2)["L*"])=={"CTGA"}
    for f in ("","GGC","T"*20):
        a,b=[ref["report"](q,f+x+f) for x in ("AATTA","AACTA")]
        assert [i for i in range(len(a)) if a[i]!=b[i]]==[len(f)+1]
    assert ref["best"]("L"*64) is None


def test_first_order_posterior_with_forbidden_transitions():
    # A nonuniform biased walk on four letters, stationary by column sums.
    p=[[Fraction((3,1,0,2)[(j-i)%4],6) for j in range(4)] for i in range(4)]
    for m in (2,3,4,5):
        weights=defaultdict(Counter)
        for v in product(range(4),repeat=m+2):
            prob=Fraction(1,4)
            for a,b in zip(v,v[1:]):
                prob*=p[a][b]
            if not prob:
                continue
            x="".join(bases[i] for i in v)
            y="".join(codons[x[i:i+3]] for i in range(m))
            weights[y][x[0],x[-2:]]+=prob
        assert sum(sum(w.values()) for w in weights.values())==1
        for y,w in weights.items():
            total=sum(w.values())
            left,right=Counter(),Counter()
            for (a,t),v in w.items():
                left[a]+=v
                right[t]+=v
            assert all(w[a,t]*total==left[a]*right[t] for a in left for t in right)


def test_period_five_rejections_and_group_witnesses():
    records=list(csv.DictReader((src/"partitions.csv").open()))
    bad=[r for r in records if r["width"]=="-"]
    assert len(records)==236 and len(bad)==3
    for r,(x,z,y) in zip(bad,[("CTGAA","CAAAA","02203"),("CTAAA","CAGAA","0*203"),
                              ("TAATC","TAGGT","*2310")],strict=True):
        h=ref["project"](rows[int(r["id"])],r["partition"])
        assert ref["report"](h,x+x[:2])==ref["report"](h,z+z[:2])==y
        assert ref["best"](h) is None
    for j,g in ref["FIVE"].items():
        assert ref["best"](ref["project"](rows[j],g))==(3,3 if j in (12,26) else 2)
    for scheme in ref["FOUR"]:
        reduced=ref["project"](q,scheme)
        assert ref["best"](reduced)==(4,4)
        for m,g in zip((3,2),ref["refine"](scheme),strict=True):
            assert m in ref["positions"](ref["project"](q,g),m)
    with pytest.raises(ValueError,match="partition"):
        ref["project"](q,"AA")



def test_same_frame_different_intervening_starts():
    triplets = lambda a: [x for x, label in codons.items() if label == a]
    words = {s+m for s, m in product(triplets("S"), triplets("M"))}
    assert len(words) == 6
    # Read each overlapping triplet directly, including the unobserved starts.
    records = {x: "".join(codons[x[i:i+3]] for i in range(4)) for x in words}
    assert {x for x, y in records.items() if y[2] == "H"} == {"AGCATG", "TCCATG"}
    for label, spelling in [("A", "AGCATG"), ("P", "TCCATG")]:
        assert {x for x, y in records.items() if y[1] == label} == {spelling}
        assert records[spelling] == "S"+label+"HM"
        assert ref["recover"](records[spelling]) == [spelling]


@pytest.mark.parametrize("k", [2, 3, 4, 5])
def test_disjoint_and_overlapping_on_the_same_fragment(k):
    groups = [[x for x, a in codons.items() if a == label] for label in "R"+"G"*(k-1)]
    frame = {"".join(parts) for parts in product(*groups)}
    assert len(frame) == 6*4**(k-1)
    if k == 4:
        assert len(frame) == 384
    keep = {x for x in frame if all(codons[x[i:i+3]] == "G"
                                     for i in range(1, len(x)-2) if i % 3)}
    assert keep == {a+"G"*(3*k-2)+d for a in "AC" for d in "TCAG"}
    assert sorted(keep) == ref["recover"]("R"+"G"*(3*k-3))



def test_unique_interval_inside_three_distinct_extensions():
    old = "R" + "G"*9
    report = "K"+old+"V*"
    # All 8 possible old words times the 64 choices of the three outside bases.
    extended = {a+x+b+c for x in spellings(old) for a,b,c in product(bases,repeat=3)}
    assert len(extended) == 512
    keep = {x for x in extended if
            "".join(codons[x[i:i+3]] for i in range(13)) == report}
    assert keep == {"AA"+"G"*10+stop for stop in ("TAA", "TAG", "TGA")}
    assert {x[1:-2] for x in keep} == {"A"+"G"*10+"T"}
    assert sorted(keep) == ref["recover"](report)

