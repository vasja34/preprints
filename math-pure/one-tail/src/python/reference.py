"""Exact angular intersections and greedy labelling by the two current loads."""
from itertools import product
import os
from pathlib import Path
import subprocess


def angular(d):
    """An active A has angles [0,90+d) and [270+d,360), modulo 360."""
    if type(d) is not int or not 0 <= d < 45:
        raise ValueError("use whole degrees 0 through 44")
    A = [[(90+d,270+d)],[(0,90+d),(270+d,360)]]
    B = [[(180,360)],[(0,180)]]
    bins = []
    for a,b,c in product(range(2),repeat=3):
        pieces = product(A[a],B[b])
        bins.append(sum(max(0,min(v,t)-max(u,s)) for (u,v),(s,t) in pieces))
    assert sum(bins) == 720
    both = sum(bins[-2:])
    either = 720-sum(bins[:2])
    later = sum(bins[i] for i in (2,3,5,6,7))
    # The matrix only loses one column when all three bits are active.
    q = sum(i.bit_count()*w for i,w in enumerate(bins))
    return [d,*bins,both,either,later,q,q-bins[7]]


def greedy(a,b):
    """Minimize the weighted occupied count, breaking ties to the left."""
    for x in (a,b):
        if (not isinstance(x,(list,tuple)) or len(x)!=4 or
                any(type(v) is not int or not 0<=v<=2 for v in x) or sum(x)!=4):
            raise ValueError("each row must distribute four words with no count above two")
    load = [[0,0],[0,0]]
    bins = ""
    for x,y in zip(a,b):
        s = min(range(2),key=lambda j:x*load[j][0]+y*load[j][1])
        bins += "LR"[s]
        load[s][0] += x
        load[s][1] += y
    la,lb = load[0]
    assert la+load[1][0] == lb+load[1][1] == 4
    return [*a,*b,bins,la,lb,*load[1],abs(la-2),abs(lb-2)]


def controls():
    alphabet = [t for t in product(range(3),repeat=4) if sum(t)==4]
    assert len(alphabet)==19
    return (["angle "+" ".join(map(str,angular(d))) for d in range(45)] +
            ["table "+" ".join(map(str,greedy(a,b))) for a,b in product(alphabet,repeat=2)])


if __name__ == "__main__":
    rows=controls()
    assert len(rows)==406
    assert angular(30)[-5:]==[240,480,420,1080,960]
    assert greedy([2,1,1,0],[0,2,1,1])[8:]==["LRLL",3,2,1,2,1,0]
    print("Checked all 45 angles and 361 pairs of frequency rows.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        exe=Path(target)/"release"/"one-tail-controls"
        other=subprocess.check_output([exe],text=True).splitlines()
        assert other==rows
        print("Midpoint and quadratic controls agree with the interval and weighted rules.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
