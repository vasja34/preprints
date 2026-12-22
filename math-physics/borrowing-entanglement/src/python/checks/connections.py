"""Recreate the replication and rank tables or print the four-column test."""
from math import asin, log, pi, sin
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from reference import compare, entropy, profile


def rows():
    for k in (8,12,16,20):
        n = 2**k
        w = profile(n)
        for name, p in (("two",(.5,.5)), ("three",(1/3,)*3),
                        ("biased",(.75,.25)), ("skew",(.94,.03,.02,.01))):
            d,f = compare(w,p)
            yield n,name,d,f,entropy(p),log(n)*d/(pi*entropy(p))


def table():
    print("n\ttarget\tdistance\toverlap\tentropy\tratio")
    for n,t,*values in rows():
        print(n,t,*(f"{v:.12f}" for v in values),sep="\t")


def rank(n,columns=4,tolerance=.2):
    if type(columns) is not int or columns < 1 or not 0 <= tolerance <= columns/2:
        raise ValueError("invalid column count or tolerance")
    w = profile(n)
    d2,d3 = (compare(w,[1/q]*q)[0] for q in (2,3))
    d = max(d2,d3)
    return d2,d3,columns*asin(d/2)/pi,d <= 2*sin(pi*tolerance/columns)


if __name__ == "__main__":
    if sys.argv[1:] == ["--table"]:
        table()
    elif not sys.argv[1:]:
        for n in (256,4096,65536):
            x,y,b,passed = rank(n)
            print(n,f"{x:.6f} {y:.6f} {b:.6f}", "certified" if passed else "unresolved")
    else:
        raise SystemExit("use --table to print the replication grid")
