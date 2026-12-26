"""Two scans for labelled phases y - Mx. Floating-point illustration.

Calibration uses only the public equation. No numerical score-error bound
is asserted for these binary64 computations. Ties may change with rounding.
"""

import argparse
import cmath
import math
from dataclasses import dataclass
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import tomography as exact


@dataclass(frozen=True)
class Scale:
    p: int
    e: int
    a: int
    b: int
    m: int
    pair: tuple
    base: tuple
    axes: tuple
    ticks: tuple
    gap: float


def calibrate(p, e, a, b, m):
    exact.validate(p, e, a, b)
    if type(m) is not int:
        raise ValueError("Supply an integer tilt")
    if e > 10 or p**e > 200_000:
        raise ValueError("The demonstration supports q up to 200000")
    q, h = p**e, p**(e-1)
    m %= q
    contacts = [(x, y) for x, y in exact.all_points(p, a, b)
                if (3*x*x+a-2*m*y) % p == 0]
    if len(contacts) != 2:
        raise ValueError("The ruler requires exactly two contacts in all")
    pair = exact.marks(p, a, b, m)
    # Simulate c0 = (a,b). Extract both local contributions from actual
    # affine points. A lifted contact also satisfies the jet equation.
    waves = {point: [] for point in contacts}
    heights = {}
    for x, y in exact.all_points(q, a, b):
        key = (x % p, y % p)
        if key in waves:
            phase = (y-m*x) % q
            waves[key].append(cmath.rect(1, math.tau*phase/q))
            if (3*x*x+a-2*m*y) % q == 0:
                heights[key] = phase
    def total(terms):
        return complex(math.fsum(z.real for z in terms), math.fsum(z.imag for z in terms))
    u, v = (total(waves[key]) for key in contacts)
    w = cmath.sqrt(u*v)
    rotors = tuple(cmath.rect(1, math.tau*i/h) for i in range(h))
    d = 2*(pair[0].base-pair[1].base) % p
    gap = 4*math.sqrt(q)*math.sin(math.pi/h)*math.sin(math.pi*min(d, p-d)/(2*q))
    return Scale(p, e, a, b, m, pair, tuple(heights[key] for key in contacts),
                 tuple(w*x for x in rotors), tuple(2*(u/w*x).real for x in rotors), gap)


def scan(scale, sample):
    """Return both finalists in min/max projection order and one nearest lift."""
    if not cmath.isfinite(sample) or abs(sample.real) > 1e100 or abs(sample.imag) > 1e100:
        raise ValueError("Use finite components of absolute value at most 1e100")
    scores = [(sample*x.conjugate()).real for x in scale.axes]
    rows = range(len(scores))
    low, high = min(rows, key=scores.__getitem__), max(rows, key=scores.__getitem__)
    finalists = []
    for i in (low, high):
        square, j = min((abs(r*scale.axes[i]-sample)**2, j)
                        for j, r in enumerate(scale.ticks))
        finalists.append((square, i, j, scores[i], scale.ticks[j]))
    _, i, j, _, _ = min(finalists)
    p, q = scale.p, scale.p**scale.e
    x, y = scale.base
    heights = ((x+p*(i+j)) % q, (y+p*(i-j)) % q)
    lift, _ = exact.recover(p, scale.e, scale.a, scale.b, scale.m, scale.pair, heights)
    return finalists, heights, lift


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("prime", "depth", "a", "b", "tilt"):
        parser.add_argument(key, type=int)
    parser.add_argument("real", type=float)
    parser.add_argument("imag", type=float)
    args = parser.parse_args()
    try:
        scale = calibrate(args.prime, args.depth, args.a, args.b, args.tilt)
        finalists, heights, lift = scan(scale, complex(args.real, args.imag))
    except ValueError as exc:
        parser.error(str(exc))
    print("Reference heights", scale.base)
    for side, (loss, i, j, score, tick) in zip(("Min", "Max"), finalists, strict=True):
        print(f"{side} {i} score {score:.6f} tick {j} at {tick:.6f} distance {math.sqrt(loss):.6f}")
    print("Nearest heights", heights, "coefficients", lift)
    print(f"Half gap {scale.gap/2:.6f}. Rounded search only.")


if __name__ == "__main__":
    main()
