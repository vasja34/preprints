"""Exact arithmetic and independent matrices, without any Lean interfaces."""
import csv
from pathlib import Path
from subprocess import check_output
import sys

import pytest

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "src/python"))
import reference as ref
import gram


def test_squares_and_masks():
    least = None
    for p in range(8,1001):
        if p%8 not in (3,5) or any(p%i == 0 for i in range(2,p)):
            with pytest.raises(ValueError):
                ref.classify(p)
            continue
        square = {a*a%p for a in range(p)}
        hits = [d for d in (3,5,-7) if d%p in square]
        k, signs = ref.classify(p)
        assert k == (4 if hits else 3)
        if k == 3 and least is None:
            least = p
        assert signs == tuple(1 if d in hits else p-1 for d in (3,5,-7))
        for d in hits:
            for s in range(p):
                if (s*s-d)%p == 0:
                    masks, counts = ref.certificate(p,d,s)
                    assert masks == ('0111','1011','1101','1110')
                    assert counts == (24,{3:4,5:3,-7:2}[d],1,0)
    assert least == 173
    assert 63**2%283 == 7 and ref.classify(283)[0]==3
    assert ref.classify(173)[1] == (172,172,172)
    with pytest.raises(ValueError):
        ref.certificate(13,3,3)
    for p in (0,-3,7,17,187,1000001):
        with pytest.raises(ValueError):
            ref.classify(p)


def test_selecting_the_face():
    # This row passes the individual tests but should have been reoriented.
    a,b=(0,0,2,-2),(0,2,-2,0)
    assert gram.permitted(4,8,8,0,0,-4) == {6}
    assert 6 not in gram.permitted(4,8,4,0,0,0)
    assert gram.norm(gram.cross(a[1:],b[1:])) == 48
    with pytest.raises(AssertionError):
        gram.check(a,b,4,0,0,4)
    assert gram.check((1,-1,-1,-1),(0,0,0,2),4,0,2,0)==64


@pytest.mark.parametrize("program,fixture",[("gram","gram.json"),("matrix_probe","matrix.jsonl")])
def test_independent_search(program,fixture):
    out=check_output([sys.executable,"-IB",root/"src/python"/(program+".py")])
    assert out==(root/"tests/data"/fixture).read_bytes()


def test_illustrations():
    check_output([sys.executable,"-IB",root/"visualizations/figures.py"])
    html=(root/"dashboard.html").read_text()
    for name in ("witnesses","squares","geometry"):
        svg=(root/"visualizations"/(name+".svg")).read_text()
        assert svg.replace('id="title"',f'id="{name}-title"').replace('id="desc"',f'id="{name}-desc"').replace(
            'labelledby="title desc"',f'labelledby="{name}-title {name}-desc"') in html


def test_transfer_index():
    with (root/"src/lean/results.csv").open() as f:
        entries = {row["lean_declaration"]:row for row in csv.DictReader(f)}
    assert len(entries)==653
    for name in ("rc_iff_sufficient","sufficient_iff_interpolates"):
        row = entries["Klein."+name]
        assert row["research_label"]=="§4"
        assert name in (root/row["source"]).read_text().splitlines()[int(row["line"])-1]
