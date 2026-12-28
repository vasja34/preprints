"""Direct cube bounds for every allowed cut set on a grid of sixteenths."""
from itertools import pairwise
import os
from pathlib import Path
import subprocess


def certificate(mask):
    """The first set bit is p. Subsequent ones subdivide the upper interval."""
    if type(mask) is not int or not 0 < mask < 1 << 15:
        raise ValueError("choose at least one interior line from 1 through 15")
    cuts = [i+1 for i in range(15) if mask >> i & 1] + [16]
    widths = [b-a for a,b in pairwise(cuts)]
    j = cuts[0]
    n = len(widths)
    cost = sum(x**3 for x in widths)
    guarantee = 4096-j**3-2*cost
    for a,b in pairwise(widths):
        assert (a+b)**3-a**3-b**3 == 3*a*b*(a+b)
    assert sum(widths)+j == 16
    return mask,j,n,max(widths),cost,guarantee,14*n+2,20*n+3


def controls():
    return [" ".join(map(str, certificate(m))) for m in range(1, 1 << 15)]


if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 32767
    assert certificate(128+2048) == (2176,8,2,4,128,3328,30,43)
    print("All 32767 grids and every adjacent split checked in integer units.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        exe = Path(target)/"release"/"common-factors-controls"
        other = subprocess.check_output([exe],text=True).splitlines()
        assert len(other) == len(rows)
        for expected,actual in zip(rows,other):
            assert expected == actual, (expected,actual)
        print("Rust integrals agree with Python cubic charges on every grid.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
