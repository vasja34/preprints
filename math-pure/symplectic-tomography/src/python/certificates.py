"""Exact certificates for the four fixed energy designs.

Coordinates are in x,y order. Run directly to compare all proof inputs
with their integers in the checked files. This module uses only the standard
library. The pivots, inverse and outward roundings use rational arithmetic.
"""
from fractions import Fraction
from functools import reduce
from math import gcd, isqrt, lcm
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled for certificate checks")

ROOT = Path(__file__).resolve().parents[2]
MICRO = 10**6


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def omega(u, v):
    g = len(u) // 2
    return dot(u[:g], v[g:]) - dot(u[g:], v[:g])


def gram(rows, pairing):
    return [[pairing(u, v)**2 for v in rows] for u in rows]


def transpose(rows):
    return [list(col) for col in zip(*rows, strict=True)]


def mul(rows, other):
    cols = transpose(other)
    return [[dot(u, v) for v in cols] for u in rows]


def trace(matrix):
    return sum(row[i] for i, row in enumerate(matrix))


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def primitive(row):
    scale = lcm(*(x.denominator for x in row))
    integers = [int(x * scale) for x in row]
    common = reduce(gcd, integers)
    return [x // common for x in integers]


def congruence(M):
    """Produce integer rows orthogonal for M, with one positive square."""
    n = len(M)
    basis = identity(n)
    basis[0][1] = basis[1][0] = 1
    basis[1][1] = -1
    rows, dual, diag = [], [], []
    for x in basis:
        for row, covector, pivot in zip(rows, dual, diag, strict=True):
            ratio = Fraction(dot(x, covector), pivot)
            x = [s - ratio * t for s, t in zip(x, row, strict=True)]
        x = primitive(x)
        dual.append([dot(u, x) for u in M])
        diag.append(dot(dual[-1], x))
        rows.append(x)
    assert diag[0] > 0 and all(d < 0 for d in diag[1:])
    assert mul(rows, transpose(dual)) == [
        [d * e for e in u] for d, u in zip(diag, identity(n), strict=True)
    ]
    # R M Rᵀ = diag(d) gives H = M⁻¹ = Rᵀ diag(1/d) R.
    H = mul(transpose(rows), [
        [Fraction(x, d) for x in u] for d, u in zip(diag, rows, strict=True)
    ])
    assert mul(M, H) == identity(n) and transpose(H) == H
    return rows[1:], H


def ceilroot(q):
    """Smallest integer at least sqrt(q), including perfect squares."""
    assert q >= 0
    m = isqrt(q.numerator // q.denominator)
    return m + int(m*m < q)


def constants(g, H, N, weights):
    rho = -g - trace(mul(H, N))
    alpha = sum(row[i]*weights[i]**2 for i, row in enumerate(mul(mul(H, N), H)))
    beta = sum((z * weights[i] * weights[j])**2
               for i, row in enumerate(H) for j, z in enumerate(row))
    a = ceilroot(alpha * MICRO**2)
    b = ceilroot(beta * MICRO**4)
    c = ceilroot(rho * b)
    return a, b, c


def certify(g, V):
    assert type(g) is int and g > 0 and len(V) == 1 + g*(g+1)
    assert all(len(u) == 2*g and any(u) and all(type(x) is int for x in u) for u in V)
    M, N = gram(V, omega), gram(V, dot)
    rows, H = congruence(M)
    den = lcm(*(x.denominator for u in H for x in u))
    num = [[int(x * den) for x in u] for u in H]
    raw = constants(g, H, N, [1]*len(V))
    unit = constants(g, H, N, [dot(u, u) for u in V])
    return rows, num, den, raw, unit


def literal(matrix):
    return '[\n    ' + ',\n    '.join(map(str, matrix)) + ']'


def lean_text(g, V):
    T, J, f, raw, unit = certify(g, V)
    n = len(V)
    k, u = raw[0]+raw[2], unit[0]+unit[2]
    return f"""import SymplecticTomography.Checked

/-! One fixed list. All numerical conditions are checked in the kernel. -/
namespace SymplecticTomography.Certificate.Design{g}
open IntegerTest

def vectors : List (List ℤ) := {literal(V)}

def data : Data {g} {n} {n-1} where
  labels := vectors
  negative := {literal(T)}
  numerator := {literal(J)}
  denominator := {f}
  raw := ⟨{raw[0]}, {raw[1]}, {raw[2]}⟩
  unit := ⟨{unit[0]}, {unit[1]}, {unit[2]}⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem checked : check data = true := by decide +kernel

theorem result : certified {g} {n} vectors ({k} / 1000000) ({u} / 1000000) :=
  by convert sound data checked using 1 <;> norm_num [cap, data]

end SymplecticTomography.Certificate.Design{g}
"""


def inputs():
    data = json.loads((ROOT / "tests/data/designs.json").read_text())
    assert set(data) == {"1", "2", "3", "4"}
    return {int(g): V for g, V in data.items()}


def main():
    for g, V in inputs().items():
        *_, raw, unit = certify(g, V)
        proof = ROOT / f"src/lean/SymplecticTomography/Design{g}.lean"
        assert proof.read_text() == lean_text(g, V), proof
        print(f"g={g}, n={len(V)}, integer {(raw[0]+raw[2])/MICRO:.6f}, "
              f"unit {(unit[0]+unit[2])/MICRO:.6f}")


if __name__ == "__main__":
    main()
