"""Order statistics, the information moment example and inverse count lists."""
from math import comb, exp, factorial, floor, fsum, log, pi, sqrt
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from reference import compare, entropy, probabilities, profile

LEFT = [9/18, 8/18, 1/18]
RIGHT = [12/18, 3/18, 3/18]


def moment(p, k):
    if type(k) is not int or not 0 <= k <= 16:
        raise ValueError("moment order must be an integer from 0 to 16")
    return fsum(t * (-log(t))**k for t in probabilities(p) if t)


def require_sizes(n, k):
    if type(n) is not int or not 1 <= n <= 2**22:
        raise ValueError("expected an integer size from 1 to 4194304")
    if type(k) is not int or not 1 <= k <= 16:
        raise ValueError("profile order must be an integer from 1 to 16")


def height(x, L, k):
    return 1 + x * (L-x) / ((4*k)*(L+4*k))


def mass_logs(n, k):
    """Vectorized bisection of x + 2k log B(x) = log i. Endpoints are exact."""
    require_sizes(n, k)
    target = np.log(np.arange(1, n+1, dtype=float))
    L = log(n)
    lo, hi = np.zeros(n), np.full(n, L)
    for _ in range(55):
        mid = (lo+hi)*.5
        right = mid + (2*k)*np.log(height(mid, L, k)) < target
        lo = np.where(right, mid, lo)
        hi = np.where(right, hi, mid)
    x = (lo+hi)*.5
    x[0], x[-1] = 0, L
    if np.max(abs(x + 2*k*np.log(height(x, L, k)) - target)) > 5e-14:
        raise ArithmeticError("inverse count residual is too large")
    return x


def inverse_list(n, k):
    w = np.exp(-.5*mass_logs(n, k))
    return w / np.linalg.norm(w)


def smooth_count(x, L, k):
    """The unclipped count is used only for 0 <= x <= L."""
    return exp(x)*height(x, L, k)**(2*k)


def product_count(x, n, k, p):
    """Estimate the count above a log threshold. Use off integer boundaries."""
    require_sizes(n, k)
    if not np.isfinite(x):
        raise ValueError("the threshold must be finite")
    total = 0
    for t in probabilities(p):
        if t == 0:
            continue
        y = x+log(t)
        if y >= log(n):
            total += n
        elif y >= 0:
            total += floor(smooth_count(y, log(n), k))
    return total


def position(n, p, k):
    """Return the change from W(log k) and the first-order prediction."""
    if type(k) is not int or not 1 <= k <= n or n < 2:
        raise ValueError("expected 1 <= position <= n, n >= 2")
    p = probabilities(p)
    require_sizes(n, 1)
    if len(p)*n > 2**23:
        raise ValueError("explicit comparison is limited to 8388608 labels")
    i = np.arange(1, n+1, dtype=float)
    rate = pi/(log(n)+2)
    angle = rate*(np.log(i)+2)
    W = np.sin(angle)/rate
    W[-1] = 0
    products = np.multiply.outer(W/np.sqrt(i), np.sqrt(p)).ravel()
    z = sqrt(k)*np.partition(products, products.size-k)[-k]
    return z-W[k-1], -entropy(p)*np.cos(angle[k-1])


def dyadic_pair(k):
    """Full-support moment matches from (1-X)^k (2-X)."""
    if type(k) is not int or not 1 <= k <= 4:
        raise ValueError("the explicit dyadic fixture supports orders 1 to 4")
    pos, neg = [], []
    for j in range(k+2):
        c = (-1)**j * (2*comb(k, j) + (comb(k, j-1) if j else 0))
        dest = pos if c > 0 else neg
        dest.extend([1/(3*2**(k-1+j))]*(2**j*abs(c)))
    return pos, neg


def check():
    exact_h = log(3)-log(2)/3
    gap = log(4/3)*log(27/4)/3
    assert max(abs(entropy(p)-exact_h) for p in [LEFT,RIGHT]) < 5e-15
    assert abs(moment(RIGHT, 2)-moment(LEFT, 2)-gap) < 5e-15
    actual, predicted = position(100, [.5, .5], 4)
    assert (round(actual, 6), round(predicted, 6)) == (-.086044, .027590)
    print(f"sign at k=4, n=100: predicted {predicted:+.9f}, observed {actual:+.9f}")
    print(f"equal entropy {exact_h:.12f}, second moment difference {gap:.12f}")
    for k in range(1,5):
        p,r = dyadic_pair(k)
        assert len(r) == len(p) == 2*3**k
        assert all(abs(moment(r,j)-moment(p,j)) < 2e-12 for j in range(k))
        expected = (-1)**k * factorial(k)*log(2)**k/(3*2**(k-1))
        assert abs(moment(p,k)-moment(r,k)-expected) < 5e-12
        x = mass_logs(127, k)
        for i, y in enumerate(x[1:-1], 2):
            root = brentq(lambda u: smooth_count(u,log(127),k)-i, 0, log(127), xtol=1e-14)
            assert abs(root-y) < 2e-13
        print(f"order {k} length {len(r)} dyadic difference {expected:+.12f}")
    print("n sine-distance inverse-order-two-distance")
    grid = [(16, .122521, .109333), (256, .062076, .072791),
            (4096, .042392, .053858), (65536, .031399, .042097)]
    for n, a, b in grid:
        d = compare(profile(n), RIGHT, LEFT)[0]
        d2 = compare(inverse_list(n,2), RIGHT, LEFT)[0]
        assert d >= profile(n)[0]*(sqrt(2/3)-sqrt(.5))-2e-15
        assert round(d,6) == a and round(d2,6) == b
        print(f"{n} {d:.9f} {d2:.9f}")
    for n in (4,16,64):
        delta = 1/1000
        target = (.5+delta,.5-delta)
        fair = (.5,.5)
        tuned = np.sqrt(1-2*delta)**np.arange(n)
        tuned /= np.linalg.norm(tuned)
        fixed = compare(profile(n), target, fair)[0]
        fitted = compare(tuned, target, fair)[0]
        assert abs(fixed/delta-1) < 2e-6
        assert abs(sqrt(n)*fitted/delta-1) < .003
        print(f"binary n={n} sine={fixed:.12g} tailored={fitted:.12g}")


if __name__ == "__main__":
    check()
