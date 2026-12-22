"""Read the certificates independently, then sweep every scaling orbit.

This file never imports the certificate writer. It reconstructs both actual
ordinates in each packed triple. The orbit calculation counts slopes by
visiting affine points and using the actual ordinate for the sign.
"""
from collections import defaultdict
from math import isqrt
from pathlib import Path
import re

LIB = Path(__file__).resolve().parents[1] / "lean/CubicLifts"
HEADER = re.compile(
    r"theorem field_(\d+) : covered (\d+) := by\s+refine ⟨(\d+), (0x[\da-f]+), "
    r"\[([\s\da-fx,]+)\], \?_⟩\s+decide \+kernel")


def need(test, *reason):
    if not test:
        raise ArithmeticError(reason)


def read_words(directory=LIB):
    tables = {}
    for path in sorted(directory.glob("Witnesses*.lean")):
        text = path.read_text()
        matches = list(HEADER.finditer(text))
        need(matches and text.count("theorem ") == len(matches), "Unreadable table", path)
        for item in matches:
            name, modulus, base, exponents, payload = item.groups()
            p = int(modulus)
            need(name == modulus and p not in tables, "Duplicate or mislabelled field", p)
            tables[p] = int(base), int(exponents, 16), tuple(int(z, 16) for z in payload.split(","))
    return tables


def inspect(p, g, index, words):
    """Check the packed file without using its construction routine."""
    need(1 < g < p and len(words) == 2*p+10, "Table dimensions", p)
    for r in range(p-1, 0, -1):
        index, i = divmod(index, 512)
        need(i < p-1 and pow(g, i, p) == r, "Power", p, r, i)
    need(index == 0, "Leftover power bits", p)
    inverses = [0] + [pow(2*m, -1, p) for m in range(1, p)]
    slots, triples, singular = set(), 0, 0
    for pos, word in enumerate(words):
        if pos < 2*p:
            u = g if pos % 2 else 1
            a, b = u*u*(pos//2) % p, u**3*(pos//2) % p
        elif pos < 2*p+4:
            a, b = pow(g, pos-2*p, p), 0
        else:
            a, b = 0, pow(g, pos-2*p-4, p)
        if (4*a**3+27*b*b) % p == 0:
            need(word == 0, "Singular row", p, pos)
            singular += 1
            continue
        slots.add((a, b))
        previous = 0
        for _ in range((p+42)//43):
            word, m = divmod(word, 512)
            word, x = divmod(word, 512)
            word, z = divmod(word, 512)
            need(previous < m and 2*m < p and x < z < p, "Triple", p, pos, m, x, z)
            previous = m
            for signed in (m, p-m):
                heights = set()
                for r in (x, z):
                    y = (3*r*r+a)*inverses[signed] % p
                    need((y*y-r*r*r-a*r-b) % p == 0 and
                         (2*signed*y-3*r*r-a) % p == 0 and
                         (3*r-signed**2) % p, "Contact", p, a, b, r, y, signed)
                    heights.add((y-signed*r) % p)
                need(len(heights) == 2, "Shared intercept", p, a, b)
            triples += 1
        need(word == 0, "Leftover triple bits", p, pos)
    need(singular == 4, "Number of singular slots", p, singular)
    return slots, triples


def tables(p):
    roots = [[] for _ in range(p)]
    for y in range(p):
        roots[y*y % p].append(y)
    return roots, [0]+[pow(2*y, -1, p) for y in range(1, p)]


def slopes(p, a, b, roots, inv):
    """Keep both signs, all flexes and the two excluded projection types."""
    hits = defaultdict(dict)
    for x in range(p):
        for y in roots[(x**3+a*x+b) % p]:
            m = (3*x*x+a)*inv[y] % p if y else None
            hits[m].setdefault(x, []).append(y)
    return hits


def orbit_row(p, slots=None):
    roots, inv = tables(p)
    scales = {(pow(u, 4, p), pow(u, 6, p)) for u in range(1, p)}
    seen = bytearray(p*p)
    models = orbits = failed = mass = attained = 0
    low, first = p, (-1, -1)
    for a in range(p):
        for b in range(p):
            if seen[a*p+b] or not (4*a**3+27*b*b) % p:
                continue
            marks = slopes(p, a, b, roots, inv)
            valid = {m for m, pts in marks.items() if m and len(pts) >= 2}
            ordinary = {m for m, pts in marks.items()
                        if m and sum((3*x-m*m) % p != 0 for x in pts) >= 2}
            need(valid == ordinary == {p-m for m in valid}, "Slope test", p, a, b)
            orbit = {(a*u % p, b*v % p) for u, v in scales}
            if slots is not None:
                need(not orbit.isdisjoint(slots), "Unrepresented orbit", p, a, b)
                slots.difference_update(orbit)
            for A, B in orbit:
                need(not seen[A*p+B] and (4*A**3+27*B*B) % p, "Orbit overlap", p, A, B)
                seen[A*p+B] = 1
            orbits += 1
            models += len(orbit)
            if not valid:
                if not failed:
                    first = a, b
                failed += len(orbit)
            if len(valid) < low:
                low, attained = len(valid), 0
            if len(valid) == low:
                attained += len(orbit)
            mass += len(orbit)*len(valid)
    fixed_sum = sum((p if pow(u, 4, p) == 1 else 1)*(p if pow(u, 6, p) == 1 else 1) -
                    (p if pow(u, 2, p) == 1 else 1) for u in range(1, p))
    need((p-1)*orbits == fixed_sum, "Orbit count", p)
    need(sum(seen) == models == p*(p-1), "Models", p)
    need(not slots, "Unused representatives", p)
    need(p < 41 or 43*low >= 2*p, "Density", p, low)
    return (p, models, failed, *first), (p, low, attained, mass, failed), orbits


def census():
    ps = [p for p in range(5, 500) if all(p % d for d in range(2, isqrt(p)+1))]
    certs = read_words()
    need(sorted(certs) == ps[10:] and ps[10] == 41, "Interval")
    pairs, signed, cover = [], [], []
    for p in ps:
        slots = None
        if p in certs:
            slots, count = inspect(p, *certs[p])
        first, density, orbits = orbit_row(p, slots)
        pairs.append(first)
        signed.append(density)
        if p in certs:
            cover.append((p, orbits, first[1], 2*p+10, count))
    need(len(cover) == 83 and tuple(map(sum, zip(*cover)))[1:] ==
         (42916, 7008920, 43508, 353212), "Coverage totals")
    need(slopes(37, 0, 9, *tables(37)).keys() == set(
        [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 14, 15, 17, 20, 22, 23, 26, 27, 29, 30, 31, 33, 34, 35, 36]),
        "Reduced obstruction")
    return pairs, signed, cover
