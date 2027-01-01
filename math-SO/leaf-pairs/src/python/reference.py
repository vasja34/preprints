"""Exact, bottom-up audit. Only the final comparison reads the reference table."""
import csv
from itertools import combinations
from math import prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]


def edge(x, y):
    return (x, y) if x < y else (y, x)


def validate(depths):
    if not depths or any(type(d) is not int or d < 0 for d in depths):
        raise ValueError("Use nonnegative integer depths on a nonempty list")
    if max(depths) >= len(depths):
        raise ValueError("A path of length d requires at least d+1 leaves")
    h = max(depths)
    units = tuple(1 << (h-d) for d in depths)
    if sum(units) != 1 << h:
        raise ValueError("The depth weights must sum to one")
    return units


def pools(d, q):
    w = validate(d)
    if any(not 0 <= i < j < len(d) for i, j in q):
        raise ValueError("List distinct endpoints once in increasing order")
    for i, j in combinations(range(len(d)), 2):
        if w[i] != w[j]:
            continue
        pool = [x for x in range(len(d)) if x not in (i, j) and w[x] <= w[i]
                and edge(i, x) not in q and edge(j, x) not in q]
        yield i, j, pool, sum(w[x] for x in pool), 2*w[i]


def pack(items, w, target):
    rest = sorted(items, key=lambda x: (-w[x], x))
    result = []
    for _ in range(2):
        room, block = target, []
        while room:
            if not rest or w[rest[0]] > room:
                raise ValueError("Cannot fill a block at this scale")
            x = rest.pop(0)
            room -= w[x]
            block.append(x)
        result.append(block)
    return result


def build(items):
    """Pair equal lowest weights. Each item is a (weight, tree) pair."""
    items = sorted(items, key=lambda e: e[0])
    while len(items) > 1:
        (a, l), (b, r) = items[:2]
        if a != b:
            raise ValueError("Unequal siblings")
        items = sorted(items[2:] + [(a+b, (l, r))], key=lambda e: e[0])
    return items[0][1]


def witness(d, q):
    w = validate(d)
    for i, j, missing, total, goal in pools(d, q):
        if total < goal:
            continue
        u, v = pack(missing, w, w[i])
        a, b = (build([(w[x], x) for x in side]) for side in (u, v))
        rest = [(w[x], x) for x in range(len(d)) if x not in [i,j]+u+v]
        return tuple(build(rest+[(4*w[i], ((i, x), (j, y)))]) for x,y in ((a,b),(b,a)))
    return None


def paths(t, prefix=""):
    if isinstance(t, int):
        return {t: prefix}
    return paths(t[0], prefix+"0") | paths(t[1], prefix+"1")


def record(t, d):
    words = paths(t)
    assert [len(words[x]) for x in range(len(d))] == list(d)
    return {e: next(k for k,(a,b) in enumerate(zip(words[e[0]],words[e[1]])) if a != b)
            for e in combinations(range(len(d)), 2)}


def match(items):
    if not items:
        yield []
    for j in range(1, len(items)):
        for other in match(items[1:j]+items[j+1:]):
            yield [(items[0], items[j])] + other


def trees(forest):
    if len(forest) == 1:
        assert forest[0][0] == 0
        yield forest[0][1]
        return
    h = max(d for d,_ in forest)
    rest = [(d,t) for d,t in forest if d < h]
    for joined in match([t for d,t in forest if d == h]):
        yield from trees(rest+[(h-1,t) for t in joined])


def records(d):
    validate(d)
    return [record(t,d) for t in trees([(x,i) for i,x in enumerate(d)])]


def rectangle_masks(d, edges):
    w = validate(d)
    for i,j,items,_,goal in pools(d, set()):
        for size in range(2, len(items)+1):
            for y in combinations(items,size):
                if sum(w[x] for x in y) == goal:
                    yield sum(1 << edges.index(edge(z,x)) for z in (i,j) for x in y)


def row(d):
    n = len(d)
    edges = list(combinations(range(n),2))
    rows = [tuple(r.values()) for r in records(d)]
    assert len(set(rows)) == len(rows)
    costs = [[1]*len(edges)]+[[(v*v*(k+1)+(v+1)*(i+1)+3*(j+1)+k*k)%(v+3)
                               for k,(i,j) in enumerate(edges)] for v in range(1,8)]
    rectangles = set(rectangle_masks(d,edges))
    changes, unit = set(), set()
    minima = [None]*8
    for a,b in combinations(rows,2):
        delta = [abs(x-y) for x,y in zip(a,b)]
        mask = sum(1 << k for k,x in enumerate(delta) if x)
        changes.add(mask)
        if max(delta)==1:
            unit.add(mask)
        for v,c in enumerate(costs):
            val = sum(x*y for x,y in zip(delta,c))
            minima[v] = val if minima[v] is None else min(minima[v],val)
    minimal = {s for s in changes if not any(t != s and t & s == t for t in changes)}
    assert minimal == rectangles <= unit
    for v,c in enumerate(costs):
        value = lambda mask: sum(x for k,x in enumerate(c) if mask>>k & 1)
        assert minima[v] == min(map(value,changes),default=None) == min(map(value,rectangles),default=None)
    limit = 1 << len(edges) if n<=6 else 0
    count, smallest = 0, None
    for mask in range(limit):
        indices = [k for k in range(len(edges)) if mask>>k & 1]
        actual = len({tuple(r[k] for k in indices) for r in rows}) == len(rows)
        q = {edges[k] for k in indices}
        claim = all(v < g for *_,v,g in pools(d,q))
        assert actual == claim
        if not actual:
            left,right = witness(d,q)
            first,second = record(left,d),record(right,d)
            assert first != second and all(first[e]==second[e] for e in q)
        else:
            count += 1
            smallest = len(q) if smallest is None else min(smallest,len(q))
    text = lambda xs: " ".join(str(x if x is not None else -1) for x in xs)
    m = len(rows)
    return list(map(str,(n,prod(range(1,2*n-2,2)),text(d),m,m*(m-1)//2,len(changes),
                         len(rectangles),limit,count,-1 if smallest is None else smallest,text(minima))))


def census():
    profiles = {(0,)}
    for _ in range(2,9):
        profiles = {tuple(sorted(d[:k]+d[k+1:]+(x+1,x+1))) for d in profiles for k,x in enumerate(d)}
        for d in sorted(profiles):
            yield row(d)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    d = (2,2,2,3,3)
    for q in ({(0,1),(3,4)},{(0,1),(0,2)}):
        print("pairs",sorted(q),"pools",list(pools(d,q)),"witness",witness(d,q))
    if sys.argv[1:] == ["--example"]:
        return
    if len(sys.argv)>1:
        raise SystemExit("Usage: python3 src/python/reference.py [--example]")
    result = list(census())
    with (ROOT/"tests/fixtures/profiles.csv").open() as source:
        expected = list(csv.reader(source))[1:]
    if result != expected:
        raise AssertionError("Profile census differs from the fixture")
    print(len(result),"profiles. Trees, pairs, supports, rectangles, lists, separating lists:")
    print(*(sum(int(r[i]) for r in result) for i in range(3,9)))


if __name__=="__main__":
    main()
