"""Recompute article data, or compare with the independently implemented Rust binary."""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import sqrt
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exact
from exact import check
import ranks
import solver


def records():
    decoded = ranks.decode_cards()
    return [(1,1,2),(0,0,0),(Q(5,2),2,3),(Q(5,2),2,4),(-1,0,3),
            tuple(a for a,_ in decoded)]


def grid():
    rows = []
    for y in product(range(-2,7),repeat=3):
        h = []
        lo,hi,x,_ = exact.bisection(y,36,h)
        word = ''.join('F' if u is None else 'L' if ok else 'R' for _,u,ok in h)
        check(lo < hi and (hi*2**36).denominator == 1 and sum(x) <= hi, "not enclosed")
        rows.append('\t'.join(map(str,(*y,word,hi*2**36)))+'\n')
    return ''.join(rows).encode('ascii')


def thresholds():
    rows = ['g\tunits\tlower_inclusive\tupper_exclusive\n']
    for g in range(1,5):
        for unit in (False,True):
            lo,hi = exact.bracket(g,unit)
            check(0 < lo < hi and (hi-lo)*2**36 <= lo, "interval width")
            rows.append(f"{g}\t{'unit' if unit else 'raw'}\t{lo}\t{hi}\n")
            yield g,unit,lo,hi
    check(''.join(rows).encode() == (exact.DATA/'thresholds.tsv').read_bytes(), "threshold drift")


def grid_check(payload, rust=None):
    h = sha256(payload).hexdigest()
    check(h == (exact.DATA/'grid.sha256').read_text().strip(), "Python grid mismatch")
    if rust is not None:
        check(payload == rust, "Rust grid mismatch")
    words = [s.split(b'\t')[3] for s in payload.splitlines()]
    check(len(words) == 729 and all(len(s)==36 for s in words), "grid shape")
    counts = [sum(w.count(k) for w in words) for k in (b'F',b'R',b'L')]
    print("Grid",len(words),"triples",sum(counts),"decisions F R L",*counts)
    print("Grid SHA256",h)


def compare(binary=None):
    lines = None
    raw = None
    if binary:
        exe = str(Path(binary).resolve(strict=True))
        raw = subprocess.check_output([exe, "grid"])
        lines = iter(subprocess.check_output([exe,"summary"],text=True).splitlines())
    def row(tag,count):
        name,*fields = next(lines).split('\t')
        check(name == tag and len(fields)==count,"Rust row")
        return fields
    grid_check(grid(),raw)
    worst = 0
    for g,u,lo,hi in thresholds():
        print(f"g={g} {'unit' if u else 'raw '} [{float(lo):.13g}, {float(hi):.13g})")
        if lines is not None:
            a,b,c = row("threshold",3)
            check((int(a),int(b)) == (g,int(u)), "list mismatch")
            rel = abs(Q(float(c))-(lo+hi)/2)/lo
            check(rel < Q(1,10**8), "eigensolve mismatch")
            worst = max(worst,rel)
    max_fit = max_rank = Q(0)
    for y in records():
        _,_,trial,err = exact.bisection(y,80)
        exact.check(err < Q(1,10**18), "bisection accuracy")
        k,x,bound = solver.fit(1, False, 1, y)
        dist = solver.norm(solver.difference(x,exact.matrix(trial)))
        check(dist < 1.01e-7, "solver disagreement")
        print("Input",*(str(v) for v in y),"trial",*(f"{float(z):.9f}" for z in trial),
              "steps",k,"upper",f"{sqrt(float(bound)):.3e}")
        if lines is not None:
            control = [Q(float(t)) for t in row("fit",3)]
            diff = max(abs(a-b) for a,b in zip(trial,control))
            check(diff < Q(1,10**10), "generalized eigenvalue mismatch")
            check(exact.error_sq(1,False,1,y,exact.matrix(control)) < Q(1,10**18), "Rust residual")
            max_fit = max(max_fit,diff)
    cutoff,reports = ranks.certify_alternating()
    print("H L H L",*(f"{float(a):.9f}" for a,_ in reports),"cutoff",round(float(cutoff[0]),9))
    cards = ranks.decode_cards()
    print("Cut audit",ranks.score_cards(cards),"calls | estimates",*(str(a) for a,_ in cards))
    if lines is not None:
        for (_,calls),e in zip(cards,(Q(9,4),Q(4,9),Q(97,36)),strict=True):
            for k,scale,_,_ in calls:
                idx,c = row("card",2)
                lo,hi = ranks.rank_bounds(e*scale*scale)
                gap = max(abs(Q(float(c))-lo),abs(Q(float(c))-hi))
                check(k == int(idx) and gap < Q(1,10**11),"rank mismatch")
                max_rank = max(max_rank,gap)
        check(next(lines,None) is None,"unexpected Rust output")
        print(f"Rust matched exact grid. Maximum discrepancies: spectral relative {float(worst):.4e}, "
              f"fit entry {float(max_fit):.4e}, rank {float(max_rank):.4e}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    actions = p.add_subparsers(dest="mode")
    actions.add_parser("compare").add_argument("binary")
    actions.add_parser("cards")
    b = actions.add_parser("triple")
    b.add_argument("values",type=Q,nargs=3)
    b.add_argument("--steps",type=int,default=20)
    s = actions.add_parser("fit")
    s.add_argument("modes",type=int,choices=range(1,5))
    s.add_argument("penalty",type=Q)
    s.add_argument("values",type=Q,nargs='+')
    s.add_argument("--unit",action="store_true")
    s.add_argument("--tol",type=Q,default=Q(1,10**7))
    s.add_argument("--limit",type=int,default=20000)
    a = p.parse_args()
    if a.mode == 'triple':
        print("Diagonal shortcut",exact.shortcut(a.values))
        lo,hi,x,e = exact.bisection(a.values,a.steps)
        print("Moment in",f"({lo}, {hi}]")
        print("Entries a c b",*x)
        print("Decimal",*(f"{float(t):.9f}" for t in x))
        print("Squared error at most",min(e,exact.error_sq(1,False,1,a.values,exact.matrix(x))))
    elif a.mode == 'fit':
        k,x,b = solver.fit(a.modes,a.unit,a.penalty,a.values,a.tol,a.limit)
        print("Certified at step",k,"squared error at most",b)
        for r in x: print(*r)
        print("Approximate pure correction")
        for r in solver.restore(x): print(*r)
    elif a.mode == 'cards':
        estimates = ranks.decode_cards()
        for i,(a,calls) in enumerate(estimates):
            print(i+1,"".join('H' if b else 'L' for _,_,_,b in calls),a)
        print("Verified reports",ranks.score_cards(estimates))
    else:
        compare(a.binary if a.mode=="compare" else None)


if __name__=="__main__":
    try:
        main()
    except (ValueError,ArithmeticError) as e:
        raise SystemExit(f"Stopped: {e}") from e
