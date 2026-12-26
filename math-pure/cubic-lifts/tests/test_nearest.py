"""Independent raw sums, extremum choices, score perturbations and failed hypotheses."""
from cmath import rect
from math import fsum, sqrt, tau
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/python"))
from nearest import calibrate, scan


def raw(p, e, a, b, m):
    q = p**e
    roots = [[] for _ in range(q)]
    for y in range(q):
        roots[y*y % q].append(y)
    phases = [rect(1, tau*t/q) for t in range(q)]
    for A in range(a, q, p):
        for B in range(b, q, p):
            terms = [phases[(y-m*x) % q] for x in range(q)
                     for y in roots[(x**3+A*x+B) % q]]
            yield (A, B), complex(fsum(z.real for z in terms), fsum(z.imag for z in terms))


@pytest.mark.parametrize("spec", [(5, 2, 2, 1, 1), (5, 3, 2, 1, 6), (5, 3, 2, 4, 2),
                                  (7, 3, 0, 3, 10), (41, 2, 1, 1, 13)])
def test_scans_against_all_affine_sums(spec):
    c = calibrate(*spec)
    values = dict(raw(*spec))
    h = spec[0]**(spec[1]-1)
    assert len(values) == h*h
    seen = set()
    for n, (lift, z) in enumerate(values.items()):
        rows, _, result = scan(c, z + rect(0.49*c.gap, n))
        assert result == lift
        _, i, j, _, _ = min(rows)
        assert abs(c.axes[i]*c.ticks[j]-z) < 1e-10
        seen.add((i, j))
    assert len(seen) == h*h
    # No promise, including projection ties and possible nearest-point ties.
    for z in (0, 5, 10, -2.2-13.47j, 4+9j, -13+26j, 20-50j, 1e-12j):
        rows, _, result = scan(c, z)
        optimum = min(abs(v-z) for v in values.values())
        assert abs(abs(values[result]-z)-optimum) < 1e-10
        assert abs(sqrt(min(rows)[0])-optimum) < 1e-10


def test_perturbed_scores():
    c = calibrate(5, 3, 2, 4, 2)
    n = len(c.axes)
    noise, gamma = .4*c.gap, .1*c.gap
    tol = c.gap*gamma/6
    assert 10*tol < 2*c.gap*gamma
    for k, (lift, response) in enumerate(raw(5, 3, 2, 4, 2)):
        z = response + rect(noise, k)
        def score(i):
            return (z*c.axes[i].conjugate()).real + (-1)**(k+i)*tol
        lo, hi = min(range(n), key=score), max(range(n), key=score)
        _, i, j = min((abs(x*r-z)**2 + (-1)**(i+j)*tol, i, j)
                      for i in [lo, hi] for x in [c.axes[i]] for j, r in enumerate(c.ticks))
        assert abs(c.axes[i]*c.ticks[j]-response) < 1e-10


def test_positive_direction_alone_fails():
    c = calibrate(41, 2, 1, 1, 13)
    for z, winner, heights, lift in [(5, 0, (391, 1265), (1600, 206)),
                                     (10, 1, (391, 1306), (206, 1026)),
                                     (-2.2-13.47j, 0, (842, 1593), (124, 821))]:
        rows, actual, result = scan(c, z)
        assert (actual, result) == (heights, lift)
        assert rows[winner][0] < rows[1-winner][0]
        assert (sqrt(rows[winner][0]) < c.gap/2) == (z == -2.2-13.47j)
    with pytest.raises(ValueError, match="exactly two"):
        calibrate(5, 2, 1, 1, 1)
    with pytest.raises(ValueError, match="ordinary abscissae"):
        calibrate(5, 2, 2, 1, 0)
    with pytest.raises(ValueError, match="200000"):
        calibrate(41, 4, 1, 1, 13)
    with pytest.raises(ValueError, match="finite"):
        scan(c, float("nan"))


def test_nearest_command():
    proc = subprocess.run([sys.executable, "-IB", "src/python/nearest.py",
                           "41", "2", "1", "1", "13", "-2.20", "-13.47"],
                          cwd=ROOT, check=True, capture_output=True, text=True)
    assert "Min 3 score -559.587504 tick 9 at -0.332972 distance 0.004697" in proc.stdout
    assert "(842, 1593) coefficients (124, 821)" in proc.stdout
