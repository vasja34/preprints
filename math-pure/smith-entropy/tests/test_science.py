"""Reader-side falsification attempts for the mathematical claims."""
import csv
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
from pathlib import Path
import sys

from pypdf import PdfReader
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'src/python'))
from lattice import cap, check_chain, flag, impose, jumps, price_gap, unit
from layers import candidates, corners, grid, path, primes, solve
from reference import CASES, compare


def test_threshold_and_signed_bound():
    assert [cap(1, 1), cap(1, 2), cap(2, 2), cap(1, 3)] == [16, 45, 256, 89]
    for p, q in product(range(1, 6), repeat=2):
        n = p+q
        b = cap(p,q)
        assert cap(q,p) == b
        assert b*p**(2*p)*q**(2*q) <= n**(2*n) < (b+1)*p**(2*p)*q**(2*q)
        if p == q:
            assert b == 2**(2*n)
    for p,q in [(1,1),(1,2),(2,1),(2,2)]:
        for d in (1, cap(p,q), cap(p,q)+1):
            ds = [d] + [1]*(min(p,q)-1)
            trace, _, t = check_chain(p,q,ds,'UW',[(1,1)])
            assert trace==((d,p+q),)
            assert t==[[Q(q,p+q)],[Q(p,p+q)]]
            assert price_gap(p,q,d,'UW',[(1,1)],trace,t)==0
            # An extra factor in the measured index violates the sharp bound.
            assert price_gap(p,q,d,'UW',[(1,1)],[(2*d,p+q)],t)<0


def test_unit_flags_and_primitive_dual():
    assert jumps(1,1,[4],"V",[])==()
    assert jumps(1,1,[4],"0",[(1,)])==((1,2),)
    assert jumps(1,1,[4],"0",[(2,),(3,)])==((4,2),(1,0))
    assert jumps(1,1,[5],"0",[(0,),(-3,),(4,)])==((1,0),(9,2),(1,0))
    # Using an unfilled lattice after a redundant direction would lose the factor four.
    for v in ((-12,18),(6,-4),(0,-15),(1001,35)):
        kernel=impose([unit(2,i) for i in range(2)], v)
        assert len(kernel)==1 and gcd(*kernel[0])==1
        assert sum(t*x for t,x in zip(kernel[0],v))==0
    for check in (lambda: jumps(1,1,[4],"UW",[(1,0)]),
                  lambda: flag('UW',[(1,0)],'U')):
        with pytest.raises(ValueError,match="incomplete"):
            check()


def test_same_directions_in_reversed_order():
    for d in (1,7,17):
        t1,_,_=check_chain(1,1,[d],"UW",[(1,1),(1,0)])
        t2,_,_=check_chain(1,1,[d],"UW",[(1,0),(1,1)])
        assert t1 == ((d,2),(1,0)) and t2 == ((1,1),(1,1))


def test_signed_unequal_dimensions():
    trace, blocks, matrix=check_chain(1,2,[5],"UW0",[(2,1,1),(1,-2,2)])
    assert blocks==(4,3,4,5)
    assert matrix[2][0]==Q(1,3)*Q(1,2)+Q(2,3)*Q(1,5)==Q(3,10)
    assert prod(v for v,_ in trace)==180


def test_exact_kernel_from_exhausting_residues():
    # Count elements explicitly, without using the gcd formula for a cyclic factor.
    for ds in [(4,1),(2,2),(12,3),(30,6)]:
        elements=list(product(*(range(d) for d in ds)))
        for m in [0,1,2,3,4,6,8,9,12,15]:
            image=[tuple((a*m)%d for a,d in zip(g,ds)) for g in elements]
            count=image.count((0,0))
            trace=jumps(2,2,ds,'UW0',[(1,1,m),(0,0,1)])
            assert [i for i,_ in trace]==[count,len(set(image))]
    assert [i for i,_ in jumps(2,2,[30,6],'UW0',[(1,1,15),(0,0,1)])]==[45,4]


def test_transcripts_and_certificates():
    b, r = 80, 2
    cells = grid(b)
    replies = [(2,4,1),(3,3,2)]
    matches = {ds for ds,x in candidates(b,r).items() if x[4]==1 and x[3]==2}
    assert matches=={(12,3),(12,6),(24,3)}
    assert solve(b,r,cells,replies)==((12,3),{2,8})
    assert solve(b,r,cells,replies+[(2,2,1),(2,8,0)])==((12,3),set())
    assert solve(b,r,cells,replies+[(2,4,0)]) is None
    assert solve(1,2,[],[])==((1,1),set())


def test_stream_costs_and_omission_witnesses():
    for b,r,size,adaptive,fixed in CASES:
        assert len(grid(b))==fixed and len(primes(b))==adaptive
        trivial=path(b,grid(b),lambda _:0)
        assert len(trivial)==adaptive and [u for _,u,_ in trivial]==primes(b)
        for p,u in grid(b):
            # Two cyclic factors differing only at that address.
            assert [v for _,v in grid(b) if (u%v==0)!=((u//p)%v==0)]==[u]
    for ds, trace in [((12,),[2,4,8,3]),((16,),[2,4,8,16])]:
        replies=path(16,grid(16),candidates(16,1)[ds].__getitem__)
        assert [u for _,u,_ in replies]==trace
    row = candidates(16,1)[(16,)]
    assert corners(16,1,grid(16),row)==[16]


def test_depth_loss_and_moving_prime():
    for n in range(4,65,4):
        r=next(q for q in primes(2*n) if q>n)
        sizes=[j for j in range(2*n+1) if 2**n*r**j<=cap(n//2,n//2)]
        order=2**n*r**max(sizes)
        assert order<=4**n<order*r
        assert 4**n<order*2*n
        if n in (8,16):
            assert max(sizes)=={8:2,16:3}[n]
        assert sum(1 for k in range(1,2*n+1) if 4**n%2**k==0)==2*n
    assert (2**6*11**2)*4==30976
    assert 2**15*13==425984==832*8*8*2*2*2


def test_reply_order_and_multiplicity():
    compare(["A","B","A"],["B","A","A"])
    with pytest.raises(ValueError,match="Row mismatch"):
        compare(["A","B"],["A","B","B"])


def test_index_covers_print_and_real_sources():
    with (ROOT/"src/lean/results.csv").open() as stream:
        entries=list(csv.DictReader(stream))
    assert len(entries)==len({v["lean_declaration"] for v in entries})==508
    assert sum(v["kind"]=="theorem" for v in entries)==336
    paper=PdfReader(ROOT/"smith-entropy.pdf")
    companion=PdfReader(ROOT/"smith-entropy-companion.pdf")
    for book in (paper,companion):
        assert book.metadata.author=="Vadim Moldavsky & Codex GPT-6.3 Astra Max"
        assert "0009-0003-6223-4785" in book.pages[0].extract_text()
    assert "Absolute Shtukas" in paper.metadata.title
    assert "absolute shtuka" in paper.pages[0].extract_text().lower()
    texts={}
    for e in entries:
        page=int(e["page"])
        if page not in texts:
            texts[page]="".join(paper.pages[page-1].extract_text().split())
        assert "".join(e["research_label"].split()) in texts[page], (page,e)
        assert e["lean_declaration"].split(".")[-1] in (ROOT/e["source"]).read_text().splitlines()[int(e["line"])-1]
