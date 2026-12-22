"""Check the two depth-one compilers against independent small quotients."""
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"src/python"))
from compiler import Form, Matrix, add, cut, decode, encode, identity, move, seed, unit
from demo import read_word
from finite_model import CountingModel, joined, product_term, two_marks
from layers import Presentation, compare, full, layers, normal, plan, query
from residue import ResidueReader, kernel, pivots

EX = ROOT/"tests/examples"


def table(x, c, w=None):
    return [[c.read(v) for v in row] for row in layers(x, c.p, w)]


def height(x, c, w=None):
    w = int(x.width()) if w is None else w
    rows = table(x, c, w)
    assert len(rows) == 2*w and all(len(row) == x.d for row in rows)
    return sum(sum(row, Q()) for row in rows) - w*x.d


@pytest.mark.parametrize("p,n", [(2, 0), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1), (7, 1)])
def test_agreement_with_enumeration(p, n):
    c = CountingModel(p, n, 2, {"U": [0], "V": [1]})
    r = ResidueReader(p, c.r, c.names)
    u, v = (seed(n, Form("name", 1, tag)) for tag in ("U","V"))
    floor = move(n, unit(1))
    for t, left, right in product([0, 1, p, -p**2], [u, floor, unit(1)], [v, floor]):
        a = Matrix(1, [[t]])
        for x in (add(a,left,right), cut(a,left,right)):
            assert height(x, r) == c.height(x)
    a = Matrix(1, [[1], [p]])
    x = add(a, u, move(n,unit(2)))
    assert height(x, r) == c.height(x)
    assert height(cut(a,unit(1),x), r) == c.height(cut(a,unit(1),x))


@pytest.mark.parametrize("p", [2, 3, 5])
def test_signed_displacements_with_deeper_or_equal_floor(p):
    r = ResidueReader(p, 1, {})
    for a, b, v in product([-1,0,1], [-1,0,1], range(3)):
        x, y = move(a,unit(1)), move(b,unit(1))
        t = Matrix(1, [[-p**v]])
        assert height(add(t,x,y),r,2) == -min(a+v,b)
        assert height(cut(t,x,y),r,2) == -max(a,b-v)
    assert height(read_word(EX/"backwards.json"),r) == int(p == 2)
    assert table(move(-2,unit(1)),r) == [[1]]*4
    assert table(move(2,unit(1)),r) == [[0]]*4


def test_non_axis_rational_input_denominators():
    x = read_word(EX/"slope.json")
    # The line (1/2,1) has primitive vector (1,2) at 2. Reading the
    # unnormalized last entry instead would return a false positive.
    for p in (2, 3, 5):
        r = ResidueReader(p, 2, {"U":[1]})
        assert r.read(x.form) == (0 if p == 2 else Q(1,2))
        assert height(x,r) == Q(-3,2)
        assert table(x,r)[1] == ([0,Q(1,2)] if p == 2 else [Q(1,2),0])
    ids, rows = pivots(2, [(Q(1),Q(1,2),Q(1,8)), (Q(1,4),Q(1,4),Q(0))])
    assert len(ids) == 2 and all(v.denominator % 2 for r in rows for v in r)
    assert all(sum(x*y for x,y in zip(row,z)) == 0 for row in rows for z in kernel(2,3,rows))


def test_zero_fibre_and_division():
    x = read_word(EX/"diagonal.json")
    r = ResidueReader(2, 1, {})
    assert table(x,r) == [[0,0],[1,0]]
    assert height(x,r) == -1
    assert height(x,r,3) == -1
    # Omitting the p-lift when restricting the second row would lose
    # the surviving coordinate of diag(1,p) ordered last row first.
    u = Presentation(Matrix(2,[[1,0],[0,2]]), full(2))
    assert list(map(r.read,u.rows(2))) == [0,1]
    v = Presentation(Matrix(1,[[1],[2]]),full(1))
    assert list(map(r.read,v.rows(2))) == [0,1]
    assert list(map(r.read,v.divide(2).rows(2))) == [0,1]
    assert list(map(r.read,Presentation(Matrix(1,[[0],[0]]),full(1)).rows(2))) == [0,0]


@pytest.mark.parametrize("order", [None,(1,0)])
def test_plane_schedule_without_hidden_heights(order):
    x = product_term()
    a,b = (ResidueReader(2,4,two_marks(i).names) for i in (1,2))
    assert table(x,a) == [[0,0],[Q(3,4),Q(1,4)]]
    assert table(x,b) == [[0,0],[Q(1,2),Q(1,2)]]
    s = plan(x,2,order=order)
    assert (s.d,s.m,s.w,len(s.probes)) == (2,4,1,12)
    report = compare(s,2,a,b)
    assert len(report["trace"]) == 36
    if order is None:
        assert report["trace"][4] == (1,Q(1,2),True,False)
        assert report["rejected"] == (1,Q(1,2)) and report["bounds"] is None
    else:
        assert report["bounds"] == (-4,2) and report["rejected"] is None
    for i,e,t in s.schedule(2):
        assert s.probes[i] == decode(encode(e), Form)
        u = query(e,t)
        assert u.d == 1 and u.amount == t-1
        assert u.args[0].args[0] == seed(1,e)
    for c in (a,b):
        v = list(map(c.read,s.probes))
        assert sum(v[:s.d*2*s.w])-s.d*s.w == height(x,c)
        assert sum(v) == 3


def test_zero_width_empty_outputs_and_equalities():
    r = ResidueReader(2,1,{})
    assert normal(unit(0),2).out.shape == (0,0)
    assert table(move(1,unit(0)),r) == [[],[]]
    for x in (unit(0),unit(1),unit(2),seed(0,Form("zero",1))):
        s = plan(x,2)
        assert compare(s,3,r,r) == {"rejected":None,"bounds":(0,0),"trace":[]}
    s = plan(read_word(EX/"zero-target.json"),2)
    assert (s.d,s.m,s.w,len(s.probes)) == (0,1,2,4)
    assert all(not z for _,q,z,_ in compare(s,2,r,r)["trace"] if q == 1)
    s = plan(joined(),2)
    a,b = (ResidueReader(2,4,two_marks(i).names) for i in (0,2))
    assert compare(s,1,a,b)["bounds"] == (-2,2)
    assert height(joined(),a) - height(joined(),b) == Q(1,2)


def test_bad_inputs_and_unknown_values():
    with pytest.raises(ValueError, match="integer"):
        normal(move("1/2",move("-1/2",unit(1))),3)
    with pytest.raises(ValueError, match="integer"):
        plan(add(identity(1),move("1/2",unit(1)),move(1,unit(1))),3)
    with pytest.raises(ValueError, match="below"):
        plan(move(-1,unit(1)),3,0)
    with pytest.raises(ValueError):
        plan(unit(1),4)
    with pytest.raises(ValueError):
        ResidueReader(2,1,{}).read(Form("name",1,"U"))
    with pytest.raises(ValueError):
        query(full(0),Q(0))
    with pytest.raises(ValueError):
        list(plan(unit(1),2).schedule(0))
    with pytest.raises(ValueError):
        compare(plan(joined(),2),1,lambda *_: None,lambda *_: True)
    with pytest.raises(ValueError):
        Presentation(Matrix(1,[["1/2"]]),full(1))


def test_layer_command():
    cmd = [sys.executable,"-IB","src/python/demo.py","layers","tests/examples/pair.json","--evaluate"]
    result = json.loads(subprocess.check_output(cmd,cwd=ROOT))
    assert result["positions per side"] == 36
    assert result["A"]["F"] == ["-1/4","-3/4"]
    assert result["B"]["G"] == ["-1","-1","0","0"]
    assert result["first refusal (probe numbered from 1, threshold)"] == [2,"1/2"]
    assert result["certified interval in this exercise"] is None


def test_independently_labelled_readers():
    s = plan(joined(),2)
    a,b = (ResidueReader(3,4,two_marks(i).names) for i in (1,2))
    with pytest.raises(ValueError,match="same prime"):
        compare(s,16,a,b)
    a = ResidueReader(2,4,two_marks(1).names)
    b = ResidueReader(2,4,{"U":[0], "V":[2,3]})
    with pytest.raises(ValueError,match="calibration"):
        compare(s,16,a,b)
    with pytest.raises(ValueError,match="signature"):
        compare(s,16,a.yes,a.yes)
    b = ResidueReader(2,4,two_marks(2).names)
    b.yes = lambda *_: None
    with pytest.raises(ValueError,match="exact yes"):
        compare(s,16,a,b)
    assert table(product_term(),a)[1] == [Q(3,4),Q(1,4)]
    direct = [[a.read(q) for q in row] for row in layers(product_term(),2,order=(1,0))]
    assert direct == [[0,0],[Q(1,2),Q(1,2)]]


def test_zero_level_labels():
    from finite_model import inspect_lists
    a = CountingModel(2,0,1,{"U":[]})
    b = CountingModel(2,0,1,{"U":[0]})
    x = seed(0,Form("name",1,"U"))
    assert inspect_lists(x,a,b).radius == 0


def test_two_flag_orders_of_operations_can_disagree():
    x = read_word(EX/"slope-two.json")
    r = ResidueReader(2,4,two_marks(1).names)
    direct = table(x,r)
    assert direct == [[0,0],[0,0],[0,Q(1,2)],[0,Q(1,2)]]
    first = [sum(col)-2 for col in zip(*direct)]
    v = list(map(r.read,plan(x,2).probes))
    second = [sum(v[i:i+4])-2 for i in (0,4)]
    assert first == [-2,-1] and second == [Q(-3,2),Q(-3,2)]
    assert sum(first) == sum(second) == -3


@pytest.mark.parametrize('bad',['omit','scramble','bit','witness','bound','short','both'])
def test_misreported_answers_are_detected(bad, monkeypatch):
    from argparse import Namespace
    from demo import first_depth
    import layers as driver

    def altered(*args):
        data = compare(*args)
        if bad == 'omit':
            data['trace'].pop()
        elif bad == 'scramble':
            data['trace'].reverse()
        elif bad == 'bit':
            i,q,b,c = data['trace'][0]
            data['trace'][0] = (i,q,not b,c)
        elif bad == 'witness':
            data['rejected'] = (1,Q(0))
        elif bad in ('short','both'):
            data['bounds'] = (Q(0),Q(0))
        elif bad == 'bound':
            data['bounds'] = (Q(1),Q(2))
        return data

    monkeypatch.setattr(driver, 'compare', altered)
    args = Namespace(file=EX/'pair.json',p=2,k=2,width=None,order=None if bad == 'both' else (1,0),
                     a=1,b=2,show=False,evaluate=True)
    with pytest.raises(ArithmeticError):
        first_depth(args)
