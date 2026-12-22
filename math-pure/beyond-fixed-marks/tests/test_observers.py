"""Check the printed calculations, calculator limits and independent native counts."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, gcd
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"src/python"))
import observe as ob
import reference


def call(*args, ok=True):
    job = subprocess.run([sys.executable, "-IB", ROOT/"src/python/observe.py", *map(str,args)],
                         text=True, capture_output=True, check=False)
    assert job.returncode == (0 if ok else 2), (job.stdout,job.stderr)
    if not ok:
        assert "error:" in job.stderr and "Traceback" not in job.stderr and not job.stdout
    return job.stdout


def test_two_rules():
    a,b,c,d = ob.forecast(Q(1,2),Q(1,2),2)
    assert a == (">=",1,1,2,2,1,Q(1,4))
    assert b == (">=",2,4,16,66,1,Q(1,4)*Q(15,16)**16)
    assert c == (">",1,2,2,4,Q(1,2),Q(9,16))
    assert d == (">",2,6,16,100,Q(1,4),Q(9,16)*Q(63,64)**16)
    assert "at least True | strict False" in call("cut","1/2","1/2",2)
    a,b = ob.forecast(Q(1,3),Q(1,3),1)
    assert (1-a[-1],1-b[-1]) == (Q(19,27),Q(217,729))
    assert "at least False | strict False" in call("cut","1/3","1/2",1)
    assert "at least True | strict True" in call("cut","2/3","1/2",1)
    assert ob.row_gap(Q(0),9,6) == ob.row_gap(Q(1),9,0) == 1
    assert ob.row_gap(Q(1),9,1) == 0


def test_ceilings():
    for c,k in product([Q(1,2),Q(4,7),Q(3,4),Q(1,3),Q(99,100)],range(1,5)):
        x,y = [ob.stage(c,k,j) for j in (False,True)]
        assert x==(k*k,ceil((1/c)**(k*k))) and y==(k*k+k,x[1])
        alpha = x[1]*c**x[0]
        assert 1<=alpha<2 and y[1]*c**y[0]==alpha*c**k
    for r in [Q(0),Q(1,3),Q(1,2),Q(1)]:
        old = ob.forecast(r,Q(1,2),1)
        assert all(0<=x[-1]<=1 for x in old)
        assert all((x[-1]==0)==(r==1) for x in old)


def test_windows():
    assert ob.windows(Q(1,4),Q(3,4),2)==[
        (0,Q(1,4),2,4,Q(14911,65536),Q(2401,65536)),
        (1,Q(1,8),3,8,1-Q(63,64)**8,Q(37,64)**8)]
    assert "14911/65536" in call("window","1/4","3/4",2)
    for l,h in [(Q(0),Q(1)),(Q(0),Q(2,3)),(Q(1,4),Q(3,4))]:
        n=0
        for k,t,w,m,low,gap in ob.windows(l,h,3):
            assert w>n and m==ceil((2/(l+h))**w)
            assert max(low,gap)<=t==Q(1,4*2**k)
            for j in range(n+1,w):
                count=ceil((2/(l+h))**j)
                assert max(1-(1-l**j)**count,(1-h**j)**count)>t
            n=w


@pytest.mark.parametrize(("p","ns","b","first"),[
    (3,[2,9],2,81), (3,[2,9,81],4,729), (2,[-8,3],3,32), (5,[],0,25),
    (5,[-25,5,10],2,625), (7,[7,7,-1],1,343), (97,[1],0,9409)])
def test_menu(p,ns,b,first):
    cap,high,rows = ob.menu(p,ns)
    assert (cap,high)==(b,first)
    replies = subprocess.check_output([reference.executable(),"menu",str(p),*map(str,ns)],text=True).splitlines()
    assert replies[0]=="prime,cap,multiplier,lower_kernel,lower_index,upper_kernel,upper_index"
    assert len(replies)==len(ns)+3
    for k,((n,v,left,right),read) in enumerate(zip(rows,replies[1:],strict=True)):
        assert list(map(int,read.split(",")))==[p,b,n,left,left,right,right]
        assert left==p**min(v,b+1) and right==p**min(v,b+2)
        assert (left!=right)==(k==len(rows)-1)
    assert str(first) in call("menu",p,*ns)


def test_enumeration_limit_is_separate():
    b,h,rows=ob.menu(2,[2**19])
    assert (b,h,rows[-2][1])==(19,2**21,20)
    assert rows[-1][2:]==(h//2,h)
    assert "2097152" in call("menu",2,2**19)
    job=subprocess.run([reference.executable(),"menu","2",str(2**19)],text=True,capture_output=True)
    assert job.returncode==2 and "enumeration limit" in job.stderr and not job.stdout


def test_scalar():
    assert ob.directed(1,3,3)==[(0,0,0,0,2,3),(1,0,0,0,2,2),(2,1,0,1,1,1),(3,2,0,2,0,0)]
    assert "3 2 0 2 0 0" in call("length",1,3,3)
    for a,b,n in product(range(8),repeat=3):
        t=ob.directed(a,b,n)
        ans=max(0,min(b,n)-min(a,n))
        assert max(v[3] for v in t)==ans==t[min(b,n)][3]
        assert all(0<=v[4]<=v[5] and v[3]+v[4]==ans for v in t)


def test_threshold_failure_and_correction():
    assert gcd(27,81)!=gcd(81,81)
    assert gcd(243,81)==gcd(729,81)
    for p in [2,3,5,7]:
        for d in range(10):
            assert next(k for k in range(20) if gcd(p**k,p**d)<p**k)==d+1


@pytest.mark.parametrize("args",[
    "cut 1/0 1/2 1","cut 2 1/3 1","cut 0 0 1","cut 1 1 1","cut 1/2 1/3 3",
    "cut 1/2 1/2 0","cut 1e99 1/2 1","window 1/2 1/2 2","window 1/2 1/3 1",
    "menu 3 0","menu 3 -0","menu 9 2","menu 1 1","menu 2 1000001",
    "length 1 -1 2","length 2 101 4"])
def test_bad_args(args):
    call(*args.split(),ok=False)
    if args.startswith("menu"):
        job=subprocess.run([reference.executable(),*args.split()],capture_output=True)
        assert job.returncode==2 and not job.stdout and job.stderr


def test_native_rows():
    def native(cmd):
        return subprocess.run([reference.executable(), *cmd.split()], capture_output=True,
                              text=True, check=False)
    for request, row in [("2 1 0 0 0 1 0 2", "2,3,1,0,2,2,1,2,1"),
                         ("2 0 1 0 0 1 0 2", "2,5,1,0,2,1,2,1,2"),
                         ("4 1 1 0 2 1 1 2", "4,42405,1,1,2,2,4,2,8")]:
        r = native("row "+request)
        assert r.returncode == 0
        assert r.stdout.splitlines() == [reference.HEADERS["rows"], row]
    for bad in ["row 4 1 1 0 2 1 1 0", "row 4 1 1 0 2 1 1 3", "row 2 3 0 0 0 1 0 2",
                "row 9 0 0 0 0 0 0 1", "row 2 0 0 0 0 0 2 1", "row 2", "not-a-table"]:
        assert native(bad).returncode == 2


@pytest.mark.parametrize("table", reference.TABLES)
def test_control_mutations(table):
    data = (ROOT/"tests/fixtures"/(table+".csv")).read_bytes()
    hdr, first, tail = data.split(b"\n", 2)
    for bad in (b"", data[1:], hdr+b"\n99"+first+b"\n"+tail,
                hdr+b"\n"+tail, hdr+b"\n"+first+b"\n"+first+b"\n"+tail):
        with pytest.raises(ValueError):
            reference.check_table(table, bad)



def test_short_ruler():
    assert "maxima 0 1/2" in call("columns",0,1)
    assert "maxima 1/2 1/2" in call("columns",1,3)
    for w in range(8):
        for v in range(12):
            rows=ob.columns(w,v)
            dx,dy=[max(row[i] for row in rows) for i in (4,5)]
            assert dx==Q(int(v>=w+2),2) and dy==Q(int(v>=w+1),2)
            x,y=rows[-1][2:4]
            ax=max(a-(b-y) for _,_,a,b,*rest in rows)
            ay=max(b-(a-x) for _,_,a,b,*rest in rows)
            assert ax-min(x,y)<=Q(1,2)<=ax
            assert ay-min(y,x)<=Q(1,2)<=ay
            if v>=w+1:
                assert ax==ay==Q(1,2)
    call("columns",0,-1,ok=False)
    call("columns",21,2,ok=False)


def test_beyond_each_fixed_ceiling():
    assert "4 1/64 1/16 15/16 1/160 1/16" in call("escape",4)
    for j,a,c,total,lo,hi in ob.escape(100):
        assert a>0 and j*a==c
        assert sum(Q(1,2**i) for i in range(1,j+1))==total
        assert hi==1-total and (j+1)*lo==hi/2
    call("escape",0,ok=False)
    call("escape",101,ok=False)


def test_profiles_and_selection():
    def cost(x,y):
        return sum(max(0,u-v) for u,v in zip(x,y,strict=True))
    for w in range(4):
        tests=list(product(range(w+1),repeat=2))
        shapes=list(product(range(5),repeat=2))
        for y in shapes:
            r=[cost(y,t) for t in tests]
            fees=r[-1]
            residual=[a-fees for a in r]
            clipped=tuple(min(w,j) for j in y)
            def read(x):
                return max(max(cost(x,t)-c,0) for t,c in zip(tests,residual,strict=True))
            scores=[read(t)+e for t,e in zip(tests,residual,strict=True)]
            assert scores==[cost(t,clipped)+cost(clipped,t) for t in tests]
            assert [t for t,s in zip(tests,scores,strict=True) if s==0]==[clipped]
            for x in shapes:
                d=read(x)
                assert d==cost(x,clipped)
                assert d-min(fees,cost(x,(w,w)))<=cost(x,y)<=d
                if fees*cost(x,(w,w))==0:
                    assert d==cost(x,y)
