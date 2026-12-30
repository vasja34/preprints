"""Independent small inputs and the public transcription boundary."""
import csv
import importlib.util
import json
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
PYTHON = ROOT / "src/python"
spec = importlib.util.spec_from_file_location("reference", PYTHON / "reference.py")
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def test_all_public_rows():
    tables = r.rows()
    script = (ROOT / "visualizations/tables.js").read_text().strip()
    assert {str(k): v for k, v in tables.items()} == json.loads(
        script.removeprefix("const bioTables = ").removesuffix(";"))
    cat = (ROOT / "src/lean/Joint/Catalogue.lean").read_text()
    pairs = re.findall(r"theorem table(\d+) :\s+let b := (\d+)", cat)
    assert len(pairs) == 27
    decoded = {}
    for k, value in pairs:
        value = int(value)
        text = ""
        for _ in range(64):
            value, digit = divmod(value, 32)
            text += chr(64+digit) if digit else "*"
        assert value == 0
        decoded[int(k)] = text
    assert decoded == tables
    assert [(x, y) for x, y in zip(tables[1], tables[15]) if x != y] == [("*", "Q")]
    assert r.WORDS[11] == "TAG"
    assert tables[1][11]+tables[15][11] == "*Q"


@pytest.mark.parametrize("values,answer", [
    ((3,3,2,1,2,2,2,1), (1,2,2,1,1,1)),
    ((3,3,2,2,1,2,2,1), (2,1,2,1,1,1)),
    ((4,2,3,1,3,1,2,2), (1,3,1,1,1,2)),
    ((2,4,1,1,1,3,2,0), (1,1,3,1,1,0)),
    ((0,)*8, (0,)*6)
])
def test_uncovered_endpoints(values, answer):
    ly, lc, rg, i, t, v, a, e = values
    report = {0:{"L":ly+lc,"R":rg}, 1:{"Y":ly,"C":lc,"G":rg},
              2:dict(zip("ITVAE",(i,t,v,a,e))), 3:{"LY":ly,"LC":lc,"RG":rg}}
    counts, trace = r.decode(r.rows()[1], (0,), report)
    assert len(trace) == 64
    names = "TTA CTA TTG CTG CGG AGG".split()
    assert [counts[r.WORDS.index(s)] for s in names] == list(answer)
    assert sum(counts) == sum(answer)


def test_design_and_report_failures():
    code = r.rows()[1]
    with pytest.raises(ValueError, match="negative residual"):
        r.decode(code, (0,), r.example(I=2,A=1))
    with pytest.raises(ValueError, match="unequal totals"):
        r.decode(code, (0,), r.example(I=2))
    for x in [-1, 1.25, True]:
        with pytest.raises(ValueError, match="inadmissible"):
            r.decode(code, (0,), r.example(I=x))
    bad = r.example()
    bad[0] = {"L":5,"R":3}
    with pytest.raises(ValueError, match="inconsistent projection"):
        r.decode(code, (0,), bad)
    bad = r.example()
    bad[3]["ZZ"] = 2
    with pytest.raises(ValueError, match="inadmissible"):
        r.decode(code, (0,), bad)
    # The empty population itself is unique. The chosen design is still insufficient.
    with pytest.raises(r.AmbiguousDesign):
        r.decode(r.rows()[15], (0,), {k:{} for k in range(4)})
    with pytest.raises(r.AmbiguousDesign):
        r.decode(code, (), {k:{} for k in range(3)})


def test_shifted_obstructions():
    for k, code in r.rows().items():
        h = r.histories(code)
        for i in range(3):
            def turns(words):
                return r.population([r.WORDS.index(x[i:]+x[:i]) for x in words.split()])
            a, b = turns("TTT TCC CTC CCT"), turns("TTC TCT CTT CCC")
            assert a != b and r.project(h,a,()) == r.project(h,b,())
            if k in (6,15,27,28):
                x,y = turns("TTG CAG"), turns("TAG CTG")
                start = (3-i)%3
                assert r.project(h,x,(start,)) == r.project(h,y,(start,))
                for extra in {0,1,2}-{start}:
                    chosen = (extra,start)
                    rec = r.project(h,x,chosen)
                    assert rec != r.project(h,y,chosen)
                    assert r.decode(code,chosen,rec)[0] == x


def test_every_full_population():
    for row in csv.DictReader((PYTHON / "counts.csv").read_text().splitlines()):
        j = int(row["id"])
        code = r.rows()[j]
        h = r.histories(code)
        xs = [0 if i%9==0 else 10**20+3*i for i in range(64)]
        for starts, name in zip(r.SETS, list(row)[1:-1], strict=True):
            result = r.project(h,xs,starts)
            if int(row[name]) == 64:
                assert r.decode(code,starts,result)[0] == xs
            else:
                with pytest.raises(r.AmbiguousDesign):
                    r.decode(code,starts,result)

