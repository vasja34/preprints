"""Checks independent of the equations rendered in the article and the Lab."""
from fractions import Fraction as F
from importlib.util import spec_from_file_location, module_from_spec
from itertools import combinations, product
from math import comb
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("reference", ROOT / "src/python/reference.py")
ref = module_from_spec(spec)
spec.loader.exec_module(ref)


def test_article_decks_and_cost_by_separate_flows():
    cards = [-3,-1,0,4]
    prices = [ref.price(cards,i) for i in (1,2,3)]
    assert prices == [F(4,3),1,1]
    assert ref.recover(prices,1) == [4,0,-1,-3]
    assert [ref.price([12+x for x in cards],i) for i in (1,2,3)] == prices
    assert ref.price([-3,-1,1,3],2) == prices[1]
    assert ref.price([-3,-1,1,3],1) != prices[0]
    p,u,v = ref.sector_reports(2,F(1))
    assert u == [F(i,8) for i in range(5)]
    assert v == [0,0,0,F(1,4),F(1,2)]
    assert ref.direct_repair(p,u,v,[4,1,2]) == 1
    assert ref.direct_repair(p,u,v,[2,1,4]) == 1  # symmetry can mask a wrong order
    p,u,v = ref.sector_reports(1,F(1))
    assert ref.direct_repair(p,u,v,[4,1,2]) == F(4,3)
    assert ref.direct_repair(p,u,v,[2,1,4]) != F(4,3)
    with pytest.raises(ValueError):
        ref.recover([0,0,0],0)
    for j in (1,2,3):
        assert ref.price([3]*4,j,F(1)) == ref.price([3]*4,j,F(0)) == 0
        assert ref.price(cards,j,F(0)) == 0


def test_minimum_against_all_eighth_mass_repairs():
    for j in (1,2,3):
        p,u,v = ref.sector_reports(j,F(1))
        for gaps in ([4,1,2],[1,0,3],[0,0,0],[3,0,0]):
            best = ref.direct_repair(p,u,v,gaps)
            for atoms in product(range(3),repeat=4):
                if sum(atoms)!=4:
                    continue
                plan = [F(sum(atoms[:i]),8) for i in (1,2,3)]
                cost = sum(g*(abs(x-u[i])+abs(p[i]-x-v[i]))
                           for i,(g,x) in enumerate(zip(gaps,plan),1))
                assert cost>=best


def test_three_costs_and_fourth_prediction():
    base = [-3,-1,0,4]
    for cards in ([1,8,5,7],[2,2,1,9],[7]*4):
        for j,r in product((1,2,3),(F(0),F(1,4),F(2,3),F(1))):
            p,q = (ref.price(xs,j) for xs in (cards,base))
            a,b = (ref.price(xs,j,r) for xs in (cards,base))
            assert p*b==q*a
            plus,minus = ref.contrast(cards,j,r)
            assert (minus-plus)/4 == a
            if p:
                assert a/p==r
            else:
                assert a==0 and len(set(cards))==1


def test_window_profiles_and_stopping():
    for v in ((1,3),(2,2),(0,0,0),(0,2,5)):
        losses=[sum(min(h,d) for d in v) for h in range(8)]
        active=[sum(max(0,h-d) for d in v) for h in range(8)]
        assert [a+b for a,b in zip(losses,active)] == [len(v)*h for h in range(8)]
        remaining=[b-a for a,b in zip(losses,losses[1:])]
        assert remaining == [sum(d>h for d in v) for h in range(7)]
        assert [a-b for a,b in zip([len(v)]+remaining,remaining)]==[v.count(i) for i in range(7)]
        assert remaining.index(0)==max(v)
    assert [sum(min(1,d) for d in v) for v in ((1,3),(2,2))]==[2,2]
    assert [sum(min(2,d) for d in v) for v in ((1,3),(2,2))]==[3,4]


def test_internal_position_and_depth_model():
    ring=range(9)
    xaxis={(x,0) for x in ring}
    yaxis={(0,y) for y in ring}
    add=lambda x,y: tuple((3*u+3*v)%9 for u,v in zip(x,y))
    assert len({add(x,y) for x in xaxis for y in xaxis})==3
    assert len({add(x,y) for x in xaxis for y in yaxis})==9
    # e1, e2, e1+e2+c e3 all have the same pair sizes.
    for q in (7,49):
        for c in (7,49):
            vectors=[(1,0,0),(0,1,0),(1,1,c)]
            for a,b in combinations(vectors,2):
                assert len({tuple((u*x+v*y)%q for x,y in zip(a,b))
                            for u,v in product(range(q),repeat=2)})==q*q
            assert len({(c*x)%q for x in range(q)})==(7 if q==49 and c==7 else 1)


def test_homology_counts_without_variances():
    for h in (1,2,3):
        q=3**h
        for a,b in product((1,3,9),repeat=2):
            cycles={(x,y) for x,y in product(range(q),repeat=2) if a*x%q==0}
            boundaries={(0,b*x%q) for x in range(q)}
            assert boundaries<=cycles
            excess=sum(min(h,ref.valuation(z,3)) for z in (a,b))
            assert len(cycles)==len(boundaries)*3**excess
            assert a*b!=0  # moving to (bt,0) fails the integral composite test


def test_affine_and_bounds():
    assert ref.check_affine()==comb(101,2)
    assert len({(b,(7*m+b)%101) for m,b in product(range(101),repeat=2)})==101**2
    assert len({(m+b)%101 for m,b in product(range(101),repeat=2) if b==0})==101
    with pytest.raises(ValueError):
        ref.valuation(0,3)


def test_graph_signs_and_thinning():
    for p in (F(0),F(1,4),F(1,2),F(2,3),F(1)):
        assert ref.response(1,p)==p**3+p**4-p**5
        assert ref.response(1,p,False)==p**4
        assert ref.response(16,p)==2*p**3-p**5
        assert ref.response(0,p)==0
        for m in (0,1,5,16):
            assert ref.response(m,p)==ref.response(m^25,p)  # switching vertex A


def test_six_cuts_and_attainment():
    # An ordered-atom construction, in the coordinates of the paper.
    for k in (2,3,8):
        points=[]
        for i in range(6):
            points.append([F(4*z+3*(i in pair),k)
                           for z,pair in enumerate(product(range(3),range(3,6)),1)])
        assert all(sorted(row)==row for row in points)
        for i,j in combinations(range(6),2):
            w=sum(abs(a-b) for a,b in zip(points[i],points[j]))/9
            assert w == (F(2,k) if i//3==j//3 else F(4,3*k))
    for k in range(2,9):
        ratios = [F(k*(2**k-2**(k-r)),r*(2**k-1)) for r in range(1,k+1)]
        assert ratios[0]==F(k*2**(k-1),2**k-1)
        assert ratios[-1]==1 and ratios==sorted(ratios,reverse=True)


def test_wrong_order_and_missing_rows_are_not_a_pass():
    for lines in ([],["image 2 1 1 1"], ["image 2 1 2 1","image 2 1 1 2"]):
        with pytest.raises(ValueError,match="row 1"):
            ref.check_rows(lines)
