"""Exact algebra controls that do not depend on a browser or external library."""
from itertools import product

def test_hand_calculation_and_one_bad_change():
    def multiply(L,R):
        return tuple(sum(L[2*i+k]*R[2*k+j] for k in (0,1)) for i,j in product((0,1),repeat=2))
    T=(0,6,1,0)
    P=(7,3,2,1)
    Q=(1,-3,-2,7)
    assert multiply(P,Q)==multiply(Q,P)==(1,0,0,1)
    B=multiply(multiply(P,T),Q)
    assert B==(-81,285,-23,81)
    assert multiply(T,T)==multiply(B,B)==(6,0,0,6)
    assert (B[0]-B[3])%27==(B[1]+3*B[2])%27==0
    assert (T[1]+3*T[2])%27!=0 and (T[1]+6*T[2])%9!=0
    bad=(2,0,0,1)
    assert bad[0]*bad[3]-bad[1]*bad[2]==2
    assert multiply(bad,Q)!=(1,0,0,1)

def test_counts_from_intersections():
    for h in range(1,16):
        menu={(d,d) for d in range(1,h+1)}
        for d in range(1,h+1):
            menu.update({(d,h),(h,d)})
        intersections={(min(a,c),min(b,d)) for (a,b),(c,d) in product(menu,repeat=2)}
        assert 1+len(menu)==3*h-1
        assert intersections==set(product(range(1,h+1),repeat=2))
        assert len(intersections-menu)==(h-1)*(h-2)

def test_missing_roots():
    for a,q,K in [(2,9,3),(1,27,81)]:
        # If x is a multiple of q, its square vanishes modulo q².
        assert all((3*a*z*z-q*j*z-K)%(q*q) for z,j in product(range(q*q),range(q)))


def test_proof_destinations_distinguish_the_two_names():
    """Same final component, different kinds, claims and destinations."""
    from pathlib import Path
    import csv
    path=Path(__file__).resolve().parents[1]/"src/lean/results.csv"
    with path.open() as f:
        entries={r["lean_declaration"]:r for r in csv.DictReader(f)}
    def place(name):
        row=entries[name]
        return (row["kind"],row["research_label"])
    assert place("Splitting.two")==("definition","Section 3")
    assert place("Splitting.Actions.ActionLaw.two")==("theorem","Section 13")
    for lemma in ("align","fourth","two_closed_tests"):
        assert place("Splitting.Actions.Witness."+lemma)==("theorem","Proposition 12.3")
