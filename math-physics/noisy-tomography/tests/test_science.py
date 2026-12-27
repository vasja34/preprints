"""Theorems have hypotheses. Check both sides of each computational gate."""
from fractions import Fraction as Q
from math import isclose, sqrt
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
before = sys.path[:]
sys.path.insert(0,str(ROOT / "src/python"))
try:
    import exact
    import ranks
    import reference
    import solver
finally:
    sys.path[:] = before


@pytest.mark.parametrize("g",range(1,5))
@pytest.mark.parametrize("unit",[False,True])
def test_exact_transition_and_identity(g,unit):
    lo,hi = exact.bracket(g,unit)
    inv = exact.floor_matrix(g,unit)
    assert not exact.positive(exact.shifted(inv,lo))
    assert exact.positive(exact.shifted(inv,hi))
    assert (hi-lo)*2**36 <= lo
    if g == 1 and not unit:
        assert lo == 1
        exact.admitted(g,unit,lo)
    else:
        with pytest.raises(ValueError,match="penalty"):
            exact.admitted(g,unit,lo)
    if g == 1 and unit:
        assert (lo-1)**2 <= 3 < (hi-1)**2
    # The identity satisfies the stationarity equations in every dimension.
    y = [1 if unit else sum(x*x for x in v) for v in exact.labels(g)]
    k,x,err = solver.fit(g,unit,hi,y,limit=0)
    assert k == 0 and err == 0 and x == exact.eye(2*g)
    # Exercise a genuine spectral move, including every non-unit list.
    y[0] += Q(1,100)
    it = solver.trajectory(g,unit,hi,y)
    first,second=next(it),next(it)
    assert second != first and exact.positive(second)
    assert exact.error_sq(g,unit,hi,y,second)>0


def test_design_is_not_just_invertibility():
    a = [[0,1],[1,0]]
    assert exact.inverse(a) == a
    assert not exact.positive(a)
    # The unmeasured off-diagonal direction for e1, e2 has negative B.
    X = [[0,1],[1,0]]
    assert exact.read([[1,0],[0,1]],[1,1],X)==[0,0]
    assert sum(exact.dot(u,v) for u,v in zip(X,exact.turn(X))) == -2
    with pytest.raises(ValueError,match="incomplete"):
        exact.design(5,False)


@pytest.mark.parametrize("t",[1,2,10,10000])
def test_swap_and_correction(t):
    A,B,S = 3*t-Q(1,2*t),3*t-Q(1,t),3*t
    x,z = exact.shortcut((A,B,S)),exact.shortcut((B,A,S))
    assert x==(2*t,0,t) and z==(t,0,2*t)
    for trial,y in [(x,(A,B,S)),(z,(B,A,S))]:
        assert exact.error_sq(1,False,1,y,exact.matrix(trial))==0
    assert (x[0]-z[0])/(A-B)==2*t*t
    u,v=map(lambda row:solver.restore(exact.matrix(row)),(x,z))
    assert isclose(u[0][0]-v[0][0],t,rel_tol=1e-12)
    assert isclose(u[0][0]*u[1][1],1,rel_tol=1e-12)
    assert solver.restore([[1,0],[0,1]]) == solver.restore([[2,0],[0,2]])


def test_midpoints_and_equality():
    y=(Q(5,2),2,4)
    assert exact.shortcut(y) is None
    history=[]
    low,top,x,_=exact.bisection(y,2,history)
    assert history==[(Q(5,2),None,False),(Q(15,4),(Q(24,23),Q(4,23),Q(16,23)),True)]
    assert (low,top,sum(x))==(Q(5,2),Q(15,4),Q(44,23))
    assert exact.shortcut((Q(11,3),3,4))==(3,0,1)
    for j in (0,1,8,80):
        low,top,x,bound=exact.bisection((0,0,0),j)
        assert (low,top)==(1-Q(1,2**j),1)
        assert x==(Q(2,3),-Q(1,3),Q(2,3))
        assert bound==Q(8,2**j)
    # This root lands exactly on a midpoint. Keep it as the closed top.
    low,top,x,_=exact.bisection((Q(5,2),2,3),2)
    assert (low,top,x)==(2,3,(2,0,1))
    with pytest.raises(ValueError):
        exact.bisection((0,0,0),-1)


def test_stopping_and_illegal_trials():
    y=(1,1,2)
    assert solver.parameters(1,False,1,y)[2:]==(Q(1,7),82,Q(2275,2277))
    for bad in ([[0,0],[0,0]],[[1,0],[0,0]],[[1,0],[0,-1]],[[1,1],[0,1]],[[1]]):
        with pytest.raises(ValueError):
            exact.error_sq(1,False,1,y,bad)
    with pytest.raises(ValueError,match="penalty"):
        solver.fit(1,False,Q(1,2),(3,3,3))
    with pytest.raises(ValueError,match="count"):
        solver.fit(1,False,1,(1,1))
    with pytest.raises(ArithmeticError,match="no residual"):
        solver.fit(1,False,1,(2,2,2),limit=0)
    with pytest.raises(ArithmeticError,match="Jacobi"):
        solver.spectral([[1,2],[2,1]],1,sweeps=0)
    assert 0 < solver.root(-1e20,1) < 1.1e-20


def test_positive_fit_and_independent_error_bounds():
    for lam in [1,2,4]:
        y=(Q(5,2),2,4)
        i,x,e=solver.fit(1,False,lam,y,Q(1,10**6),limit=2500)
        assert 0<i<=2500 and 0<=e<=Q(1,10**12)
        assert e==exact.error_sq(1,False,lam,y,x)
        if lam==1:
            _,_,trial,bound=exact.bisection(y,80)
            dist=solver.norm(solver.difference(x,exact.matrix(trial)))
            assert 0<dist<=sqrt(e)+sqrt(bound)
            assert abs(x[0][1]-0.649571963)<1e-6
        fixed=solver.restore(x)
        assert abs(fixed[0][0]*fixed[1][1]-fixed[0][1]**2-1)<1e-12


def test_hidden_signal_is_opened_only_to_score():
    data=ranks.decode_cards()
    assert [x for x,c in data]==[2,Q(81,128),Q(32,9)]
    assert [[k for k,s,v,b in calls] for x,calls in data]==[[0,-1,1],[0,-1,1,-2,2],[0,-1,1,-2,2]]
    assert ranks.score_cards(data)==13
    _,_,trial,err=exact.bisection([x for x,c in data],80)
    assert [round(float(x),6) for x in trial]==[1.993226,.473886,.617499]
    assert err < Q(6,10**11)**2
    data[1][1][0]=(0,Q(1),Q(0),False)
    with pytest.raises(ValueError,match="report"):
        ranks.score_cards(data)


def test_rational_crossings_and_answer_ties():
    cutoff,intervals=ranks.certify_alternating()
    assert all((lo>cutoff[1] if i%2==0 else hi<cutoff[0]) for i,(lo,hi) in enumerate(intervals))
    setting=(2,Q(3,2),Q(2,3),Q(1,32),Q(19,100),2)
    def oracle(scale):
        return Q(19,100) if scale <= 1 else Q(1,4)
    val,calls=ranks.rational_scan(oracle,*setting)
    assert val==Q(9,8) and calls[0][-1] is False
    with pytest.raises(ValueError,match="budget"):
        ranks.rational_scan(lambda s:Q(19,100),*setting)
    with pytest.raises(ValueError,match="cutoff"):
        ranks.rational_scan(oracle,*setting[:4],Q(1,10),2)
    assert ranks.rank_bounds(0)==(0,0)
    with pytest.raises(ValueError):
        ranks.rank_bounds(-1)


@pytest.mark.parametrize("band",[None,(.01,100.0)])
def test_unknown_energy_query_only(band):
    for energy in (.01,1,1.2,100):
        for side in (-1,1):
            calls=[]
            def query(scale):
                calls.append(scale)
                return ranks.tail(scale*scale*energy)+side/32
            estimate,log=ranks.calibrate(query,2,1/32,inner=(1.5,2/3),band=band)
            assert len(calls)==len(log)
            assert energy/2<=estimate<=2*energy
            if band:
                assert len(log)<=4
            else:
                assert len(log)%2==1
    with pytest.raises(ValueError,match="budget"):
        ranks.calibrate(lambda _:0,2,1/32,max_calls=2)
    with pytest.raises(ValueError,match="report"):
        ranks.calibrate(lambda _:1,2,1/32)
    with pytest.raises(ValueError):
        ranks.calibrate(lambda _:0,2,.09)
    with pytest.raises(ValueError):
        ranks.setting(1,0)


def test_rejection_of_mismatched_grid():
    with pytest.raises(ValueError,match="mismatch"):
        reference.grid_check(b"deliberately different")

def test_signed_fractions_on_command_line():
    import subprocess
    command=[sys.executable,"-IB",str(ROOT/"src/python/reference.py")]
    data=["-1/2","2","4"]
    trial=subprocess.check_output(command+["triple","--steps","2","--",*data],text=True)
    assert "24/95 4/95 64/95" in trial
    fit=subprocess.check_output(command+["fit","--tol","1/10000","--","1","1",*data],text=True)
    assert fit.startswith("Certified at step ")
