"""Check literal bag identities independently, working by rows."""

from functools import lru_cache


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def rooted(edges):
    inward = [[] for _ in edges]
    for j, row in enumerate(edges):
        for x in row:
            require(0 <= x < len(edges), "unknown name")
            inward[x].append(j)
    for adj in edges, inward:
        seen, stack = set(), [0]
        while stack:
            j = stack.pop()
            if j not in seen:
                stack.extend(adj[j])
                seen.add(j)
        require(len(seen) == len(edges), "sheet is disconnected")
    return inward


def member(y, m):
    return y % m == 0 if m else y == 0


class Sheet:
    def __init__(self, m, edges, weights, flow, price, horizontal, vertical):
        self.inward = rooted(edges)
        self.n = len(edges)
        self.m, self.edges, self.q, self.h = m, edges, weights, flow
        self.U, self.V = horizontal, vertical
        require(
            all(len(x) == self.n for x in [weights, flow, price, horizontal, vertical]),
            "dimensions",
        )
        for j, (l, r) in enumerate(edges):
            x, y = weights[j]
            require(
                (x, y) == tuple(a + b for a, b in zip(weights[l], weights[r])),
                "split changed a label",
            )
            require(member(y - price[j] + price[l] + price[r], m), "upper bound on the mark")
            require(sum(flow[k] for k in self.inward[j]) == 2 * flow[j] > 0, "correction")
        for v, target in ((horizontal, (1, 0)), (vertical, (0, m)), (flow, (0, 0))):
            require(self.read(v) == target, "wrong projection")
        for v in horizontal, vertical:
            require(
                all(sum(v[i] for i in col) == v[j] for j, col in enumerate(self.inward)),
                "representative failed stationarity",
            )

    def read(self, v):
        return tuple(sum(a * b for a, b in zip(row, v)) for row in zip(*self.q))

    def check(self, matrix, op, positive):
        a, b, c, d = op
        for j, (left, right) in enumerate(self.edges):
            col = [row[j] for row in matrix]
            if positive:
                require(min(col) > 0, "entry is not positive")
            x, y = self.q[j]
            require(self.read(col) == (a * x + b * y, c * x + d * y), "output comparison")
            for i, parents in enumerate(self.inward):
                require(
                    matrix[i][left] + matrix[i][right] == sum(col[k] for k in parents),
                    "failed literal commutation",
                )

    def solve(self, op, extra=None):
        a, b, c, d = op
        require(member(c, self.m), "The action does not preserve the mark")
        # First and second columns of the stationary part.
        D = [
            ((a - d) * x + (c // self.m if self.m else 0) * y, b * x)
            for x, y in zip(self.U, self.V)
        ]
        signed = [
            [d * (i == j) + r * x + s * y for j, (x, y) in enumerate(self.q)]
            for i, (r, s) in enumerate(D)
        ]
        return self.finish(op, signed, extra)

    def finish(self, op, signed, extra):
        self.check(signed, op, False)
        offset = (
            max(
                0,
                max(
                    1 - min(row) // h if min(row) % h == 0 else -(min(row) // h)
                    for row, h in zip(signed, self.h)
                ),
            )
            if extra is None
            else extra
        )
        full = [[x + offset * h for x in row] for h, row in zip(self.h, signed)]
        self.check(full, op, True)
        return offset, signed, full

    def details(self, op):
        k, signed, full = self.solve(op)
        yield "level,a,b,c,d,parent,left,right,u,e,offset,h,signed,positive"
        for j, (l, r) in enumerate(self.edges):
            yield (
                self.m,
                *op,
                j,
                l,
                r,
                *self.q[j],
                k,
                self.h[j],
                " ".join(str(row[j]) for row in signed),
                " ".join(str(row[j]) for row in full),
            )


def five():
    v = Sheet(
        3,
        [(0, 3), (1, 3), (2, 3), (0, 4), (1, 2)],
        [(-1, -2), (1, 1), (0, 1), (0, 0), (1, 2)],
        [2, 1, 1, 2, 1],
        [-3, 0, 0, -1, 2],
        [0, 1, -1, 0, 0],
        [-1, -1, 2, 0, 0],
    )
    for op in [(0, -3, 3, 0), (0, -1, 9, 0), (-9, -2, 45, 9), (2, -1, -9, 5), (5, 1, 9, 2)]:
        v.solve(op)
    yield from v.details((0, -1, 3, 0))


@lru_cache(None)
def make(m, style="ladder"):
    # The first six slots initially follow the archived order.
    edges = [(0, 4), (1, 4), (2, 5), (3, 5), (0, 2), (1, 3)]
    weights = [(-1, -1), (0, -1 - m), (1, 1), (0, 1), (0, 0), (0, 0)]
    price = [1, None, 0, 0, 1, -1]
    last = 3

    def add(left, right):
        height = weights[left][1] + weights[right][1]
        weights.append((0, height))
        edges.append((left, right))
        price.append(height + price[left] + price[right])
        return len(edges) - 1

    if style == "ladder":
        for _ in range(m):
            last = add(3, last)
    else:

        def generate(n):
            if n == 1:
                return 3
            if n % 2:
                return add(generate(n - 1), 3)
            j = generate(n // 2)
            return add(j, j)

        last = generate(m + 1)

    price[1] = -1 - price[last]
    edges[5] = (1, last)
    require(weights[last][1] == m + 1, "wrong final height")
    n = len(edges)
    base = 2 ** (n if style == "compressed" else m if style == "ladder" else 1)
    flow = [base] * 6 + [0] * (n - 6)
    links = rooted(edges)
    for j in reversed(range(6, n)):
        flow[j], r = divmod(sum(flow[i] for i in links[j]), 2)
        require(r == 0, "nonintegral normalization")
    U = [0, 0, 1, -1, 0, 0] + [0] * m
    V = [1, -1, 1, -1, 0, 0] + [0] * m
    order = [0, 1, 2, 4, 5, 3, *range(6, n)] if style == "ladder" else list(range(n))

    def renumber(data):
        return [data[i] for i in order]

    renamed = [tuple(order.index(j) for j in row) for row in renumber(edges)]
    return Sheet(
        m, renamed, renumber(weights), renumber(flow), renumber(price), renumber(U), renumber(V)
    )


def tables():
    yield "level,parent,left,right,weight1,weight2,positive_correction"
    for m in range(97):
        v = make(m, "compressed")
        for j, row in enumerate(v.edges):
            yield m, j, *row, *v.q[j], v.h[j]


def levels():
    yield "level,types,min_lift_entry,max_lift_entry,stationary_det"
    for m in range(97):
        v = make(m, "compressed")
        all_entries = []
        for op in [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, m, 0), (0, 0, 0, 1), (-1, 0, 0, -1)]:
            _, _, lift = v.solve(op, m + 3)
            all_entries.extend(z for row in lift for z in row)
        yield m, v.n, min(all_entries), max(all_entries), m


def lifts():
    yield (
        "action,i,j,transition,quotient_u,quotient_v,stationary_u,stationary_v,"
        "correction,signed,positive"
    )
    v = make(1, "seven")
    targets = {"minus": (0, -1, 1, 0), "plus": (0, 1, 1, 0), "nilpotent": (0, 1, 0, 0)}
    for k in range(4):
        targets[f"e{1 + k // 2}{1 + k % 2}"] = tuple(int(k == i) for i in range(4))
    for name, op in targets.items():
        a, b, c, d = op
        raw = [
            [(a * x + b * y) * u + (c * x + d * y) * w for (x, y) in v.q] for u, w in zip(v.U, v.V)
        ]
        _, _, full = v.finish(op, raw, 3)
        if name in ("plus", "nilpotent"):
            v.solve(tuple(-x for x in op))
        for i, row in enumerate(raw):
            for j, z in enumerate(row):
                yield (
                    name,
                    i,
                    j,
                    v.edges[j].count(i),
                    *v.q[j],
                    v.U[i],
                    v.V[i],
                    3 * v.h[i],
                    z,
                    full[i][j],
                )


def laws():
    yield "m,p,q,legal,det_plus,offset,least"
    for m in range(13):
        v = make(m)
        for p in range(-6, 7):
            for q in range(-12, 13):
                if not member(q, m):
                    yield m, p, q, 0, "", "", ""
                else:
                    k, _, lift = v.solve((p, -1, -q, 0))
                    yield m, p, q, 1, p + 1 - q, k, min(map(min, lift))
