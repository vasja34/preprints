"""Explicit sorting reference, from amplitudes to the global overlap."""
import argparse
from fractions import Fraction
from math import fsum, isfinite, log, pi, sqrt
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))


def probabilities(values):
    p = np.asarray(values, dtype=float)
    if p.ndim != 1 or not 1 <= p.size <= 256 or not np.isfinite(p).all() or (p < 0).any():
        raise ValueError("expected 1 to 256 finite nonnegative entries")
    if (p > 1).any() or abs(fsum(p) - 1) > 1e-13:
        raise ValueError("probabilities must sum to one")
    return p / fsum(p)


def entropy(p):
    return -fsum(t * log(t) for t in probabilities(p) if t)


def profile(n, method="sine"):
    if type(n) is not int or not 1 <= n <= 2 ** 22:
        raise ValueError("size must be an integer from 1 to 4194304")
    if method not in ("flat", "harmonic", "bare", "sine"):
        raise ValueError("unknown method")
    if n <= 2 and method == "bare":
        raise ValueError("zero vector cannot be normalized")
    if n == 1:
        return np.ones(1)
    x = np.arange(1, n+1, dtype=np.float64)
    w = np.ones(n) if method == "flat" else x ** -0.5
    if method in ("bare", "sine"):
        shift = 2 if method == "sine" else 0
        w *= np.sin(pi * (np.log(x)+shift) / (log(n)+shift))
        w[-1] = 0
    return w / np.linalg.norm(w)


def unit(values):
    x = np.asarray(values, dtype=float)
    if x.ndim != 1 or not x.size or not np.isfinite(x).all() or (x < 0).any():
        raise ValueError("invalid amplitude list")
    if abs(np.linalg.norm(x)-1) > 2e-13:
        raise ValueError("amplitudes must have Euclidean norm one")
    return x


def compare(w, p, r=(1,)):
    w, p, r = unit(w), probabilities(p), probabilities(r)
    m = max(len(p), len(r))
    if m * len(w) > 2**24:
        raise ValueError("the explicit expansion exceeds the calculator budget")
    def expand(t):
        data = np.multiply.outer(w, np.sqrt(np.pad(t, (0, m-len(t))))).ravel()
        data.sort()
        return data[::-1]
    a, b = expand(r), expand(p)
    d = float(np.linalg.norm(a-b))
    f = float(a @ b)
    if not isfinite(d+f) or abs(d*d+2*f-2) > 2e-11:
        raise ArithmeticError("norm and overlap disagree")
    return d, f


def labelled(w, p):
    """Use the original decimal or rational squares to order tied labels exactly."""
    x, y = unit(w), probabilities(p)
    entries = [(u * sqrt(t), i+1, j+1) for i, u in enumerate(x) for j, t in enumerate(y)]
    squares = [Fraction(str(v)) ** 2 for v in w]
    areas = [Fraction(str(v)) for v in p]
    return sorted(entries, key=lambda row: (-squares[row[1]-1]*areas[row[2]-1], row[1], row[2]))


def example():
    w, p = [0.8, 0.6], [0.75, 0.25]
    for k, ((a,i,j), (b,t,u)) in enumerate(zip(labelled(w,[1,0]), labelled(w,p), strict=True), 1):
        print(f"{k}  ({i},{j}) {a:.9f} -> ({t},{u}) {b:.9f}  {(a-b)**2:.9f}")
    d, f = compare(w,p)
    print(f"d={d:.9f} F={f:.9f} squared_error={d*d:.9f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int)
    parser.add_argument("--method", default="sine")
    parser.add_argument("--target", type=float, nargs="+", default=[0.5,0.5])
    parser.add_argument("--input", type=float, nargs="+", default=[1])
    parser.add_argument("--example", action="store_true")
    args = parser.parse_args()
    if args.example:
        example()
        return
    if args.size is not None:
        try:
            d,f = compare(profile(args.size,args.method),args.target,args.input)
            gap = abs(entropy(args.input)-entropy(args.target))
            print(f"d={d:.12g} F={f:.12g} log(n)*d={log(args.size)*d:.12g} pi*gap={pi*gap:.12g}")
        except ValueError as error:
            parser.error(str(error))
        return
    if (sys.flags.optimize or not __debug__):
        raise RuntimeError("run with assertions enabled")
    from controls import run
    run()


if __name__ == "__main__":
    main()
