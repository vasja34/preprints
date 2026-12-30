"""Run the entire construction, starting at the child list. No stored chart or fixtures.

Rules use one ASCII letter per name, as in 'a=ao,b=bo,c=co,o=af,f=bc'.
Arguments after the list are piles for e and w, then one of
  square D | choose T N | fill Z X | lift A B C D | inspect A B C D
The output matrices use columns for parents. The program prints a JSON certificate.
"""

import json
from math import gcd, isqrt
import re
import sys


class Outside(ValueError):
    """A hypothesis for this branch is missing."""


class Impossible(ValueError):
    """The requested witness is excluded inside the admitted domain."""


def check(condition, message):
    if not condition:
        raise ArithmeticError("certificate failed: " + message)


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def columns(rows):
    return [list(c) for c in zip(*rows, strict=True)]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def apply(matrix, x):
    return [dot(row, x) for row in matrix]


def product(A, B):
    C = columns(B)
    return [[dot(row, col) for col in C] for row in A]


def opening_products(A, pairs):
    """Return AP and PA in quadratic time. Each occurrence opens separately."""
    n = len(pairs)
    before = [[0] * n for _ in pairs]
    after = [[0] * n for _ in pairs]
    for j, children in enumerate(pairs):
        for k in children:
            for i in range(n):
                before[i][j] += A[i][k]
                after[k][i] += A[j][i]
    return before, after


def combine(x, y, k):
    return [a + k * b for a, b in zip(x, y, strict=True)]


def subtract(A, B):
    return [combine(x, y, -1) for x, y in zip(A, B, strict=True)]


def determinant(A):
    (a, b), (c, d) = A
    return a * d - b * c


def swap(A, i, j):
    A[i], A[j] = A[j], A[i]


def swap_columns(A, i, j):
    for row in A:
        swap(row, i, j)


class Diagonal:
    """Unimodular elimination. Never replace an integral solve by a rational one."""

    def __init__(self, A):
        h, w = len(A), len(A[0])
        self.left, self.right = L, R = identity(h), identity(w)
        D = [r[:] for r in A]
        self.pivots = []
        for i in range(min(h, w)):
            first = next(((j, k) for j in range(i, h) for k in range(i, w) if D[j][k]), None)
            if first is None:
                break
            j, k = first
            for X in (D, L):
                swap(X, i, j)
            for X in (D, R):
                swap_columns(X, i, k)
            while True:
                if D[i][i] < 0:
                    D[i] = [-x for x in D[i]]
                    L[i] = [-x for x in L[i]]
                p = D[i][i]
                for j in range(i + 1, h):
                    q, r = divmod(D[j][i], p)
                    for X in (D, L):
                        X[j] = combine(X[j], X[i], -q)
                        if r:
                            swap(X, i, j)
                    if r:
                        break
                else:
                    for k in range(i + 1, w):
                        q, r = divmod(D[i][k], p)
                        for X in (D, R):
                            for row in X:
                                row[k] -= q * row[i]
                            if r:
                                swap_columns(X, i, k)
                        if r:
                            break
                    else:
                        self.pivots.append(p)
                        break
        r = len(self.pivots)
        target = [[self.pivots[i] if i == j and i < r else 0 for j in range(w)] for i in range(h)]
        check(D == target and product(product(L, A), R) == target, "diagonalization")
        self.kernel = columns(R)[r:]

    def preimage(self, x, missing):
        y = apply(self.left, x)
        r = len(self.pivots)
        if any(y[r:]) or any(y[i] % k for i, k in enumerate(self.pivots)):
            raise Outside(missing)
        return apply(
            self.right, [y[i] // k for i, k in enumerate(self.pivots)] + [0] * len(self.kernel)
        )


def connected(edges, n):
    for reverse in (False, True):
        adj = [[] for _ in range(n)]
        for j, children in enumerate(edges):
            for k in children:
                if reverse:
                    adj[k].append(j)
                else:
                    adj[j].append(k)
        seen, todo = {0}, [0]
        while todo:
            for k in adj[todo.pop()]:
                if k not in seen:
                    seen.add(k)
                    todo.append(k)
        if len(seen) != n:
            raise Outside("Names must be mutually reachable")


def parse(rules, e, w):
    if not re.fullmatch(r"[A-Za-z]=[A-Za-z]{2}(,[A-Za-z]=[A-Za-z]{2})*", rules):
        raise Outside("Use comma-separated rules, one letter and two children per rule")
    items = rules.split(",")
    names = "".join(t[0] for t in items)
    n = len(names)
    if len(set(names)) != n:
        raise Outside("Give exactly one rule per name")

    def pile(z):
        if not z or any(i not in names for i in z):
            raise Outside("A pile must contain only declared names and be nonempty")
        return [z.count(i) for i in names]

    pairs = [item[2:] for item in items]
    P = columns([pile(pair) for pair in pairs])
    connected([[names.index(i) for i in pair] for pair in pairs], n)
    return names, P, columns([[-x for x in pile(w)], pile(e)]), pile


class Calculation:
    def __init__(self, rules, e, w):
        names, P, s, self.pile = parse(rules, e, w)
        self.I = I = identity(len(P))
        B = subtract(I, P)
        steps = Diagonal(B)
        if len(steps.kernel) != 2 or any(p != 1 for p in steps.pivots):
            raise Outside("The group is not free of rank two")
        Q = steps.left[-2:]
        basis = product(Q, s)
        det = determinant(basis)
        if abs(det) != 1:
            raise Outside("The proposed classes do not form a basis")
        (a, b), (c, d) = basis
        self.q = q = product([[det * d, -det * b], [-det * c, det * a]], Q)
        R = columns(
            [steps.preimage(x, "no relation witness") for x in columns(subtract(I, product(s, q)))]
        )
        check(product(q, s) == identity(2) and product(q, B) == [[0] * len(P)] * 2, "coordinates")
        check(product(B, R) == subtract(I, product(s, q)), "exact quotient")
        K = columns(steps.kernel)
        image = product(q, K)
        self.U = U = apply(K, Diagonal(image).preimage([1, 0], "The named w is not stationary"))
        self.m = m = gcd(*image[1])
        coeffs = Diagonal([image[1]]).preimage([m], "no gcd witness")
        V = apply(K, coeffs)
        self.V = V = combine(V, U, -dot(q[0], V))
        g = product([q[1]], R)[0]
        check(apply(P, U) == U and apply(P, V) == V, "stationarity")
        check(apply(q, U) == [1, 0] and apply(q, V) == [0, m], "images")
        check(
            all(self.marked(x) for x in combine(q[1], product([g], B)[0], -1)), "reverse inclusion"
        )
        double = Diagonal(subtract(P, [[2 * x for x in row] for row in I]))
        first = double.kernel[0]
        self.h = h = [abs(x) // gcd(*first) for x in first]
        check(
            min(h) > 0 and apply(P, h) == [2 * x for x in h] and apply(q, h) == [0, 0],
            "doubling column",
        )
        self.P, self.s = P, s
        self.children = [[i for i, count in enumerate(col) for _ in range(count)] for col in columns(P)]
        self.record = dict(names=names, P=P, q=q, section=s, relations=R, m=m, U=U, V=V, g=g, h=h)

    def marked(self, y):
        return y % self.m == 0 if self.m else y == 0

    def repair(self, A):
        k = max(0, max(1 + ((-min(row)) // h) for h, row in zip(self.h, A, strict=True)))
        M = [[x + k * h for x in row] for h, row in zip(self.h, A, strict=True)]
        check(all(min(row) > 0 for row in M), "positivity")
        return k, M

    def put(self, z):
        if not self.marked(z[1]):
            raise Impossible("The proposed square is not a stationary class")
        _, bag = self.repair(columns([apply(self.s, z)]))
        pile = columns(bag)[0]
        check(apply(self.q, pile) == z, "representative")
        self.record.update(cell=z, pile=pile)

    def lift(self, a, b, c, d):
        if not self.marked(c):
            raise Impossible("The action does not preserve the mark")
        j = c // self.m if self.m else 0
        D = columns([combine([(a - d) * x for x in self.U], self.V, j), [b * x for x in self.U]])
        M0 = [combine(row, diag, d) for row, diag in zip(product(D, self.q), self.I, strict=True)]
        k, M = self.repair(M0)
        T = [[a, b], [c, d]]
        for A in (M0, M):
            before, after = opening_products(A, self.children)
            check(before == after, "commutation")
            check(product(self.q, A) == product(T, self.q), "action")
        self.record.update(T=T, signed=M0, offset=k, M=M, at_e=abs(b))

    def choose(self, t, n):
        def f(x):
            return x * x - t * x + n

        m = self.m
        x = None
        if m:
            x = next((r for r in range(m) if f(r) % m == 0), None)
        elif t * t >= 4 * n:
            j = isqrt(t * t - 4 * n)
            if j * j == t * t - 4 * n and (t - j) % 2 == 0:
                x = (t - j) // 2
        if x is None:
            raise Impossible("No admissible action")
        self.record.update(root=x)
        self.put([t - 2 * x, -f(x)])
        self.lift(x, -1, f(x), t - x)

    def inspect(self, a, b, c, d):
        self.lift(a, b, c, d)
        D = 4 * (a * d - b * c) - (a + d) ** 2
        if D <= 0:
            self.record.update(search="outside the negative-discriminant search")
            return

        def side(k):
            return isqrt((4 * abs(k) * min(abs(b), abs(c))) // D)

        X, Y = side(b), side(c)
        best, points = None, []
        for x in range(-X, X + 1):
            for y in range(-Y, Y + 1):
                if x or y:
                    v = abs(c * x * x + (d - a) * x * y - b * y * y)
                    if best is None or v < best:
                        best, points = v, []
                    if v == best:
                        points.append([x, y])
        check(bool(points), "no minimum")
        self.record.update(delta=D, bounds=[X, Y], minimum=best, starts=points, generates=best == 1)


def integer(value):
    if not re.fullmatch(r"[+-]?[0-9]+", value):
        raise Outside("Expected decimal integers")
    return int(value)


def run(args):
    if len(args) < 4:
        raise Outside(
            "Expected RULES E W then square D, choose T N, fill Z X, lift A B C D or inspect A B C D"
        )
    rules, e, w, kind, *items = args
    task = Calculation(rules, e, w)
    if kind == "square" and len(items) == 1:
        D = integer(items[0])
        if D <= 0:
            raise Outside("Request a positive D for square -D")
        task.choose(0, D)
    elif kind == "fill" and len(items) == 2:
        z = apply(task.q, task.pile(items[0]))
        x, y = apply(task.q, task.pile(items[1]))
        task.put(z)
        task.lift(x * z[0] + y, x, x * z[1], y)
    elif kind == "choose" and len(items) == 2:
        task.choose(*map(integer, items))
    elif kind in ("lift", "inspect") and len(items) == 4:
        (task.lift if kind == "lift" else task.inspect)(*map(integer, items))
    else:
        raise Outside("Expected square D, choose T N, fill Z X, lift A B C D or inspect A B C D")
    return task.record


if __name__ == "__main__":
    try:
        print(json.dumps(run(sys.argv[1:]), indent=1))
    except Impossible as exc:
        print("impossible:", exc, file=sys.stderr)
        sys.exit(1)
    except ValueError as exc:
        print("outside:", exc, file=sys.stderr)
        sys.exit(2)
