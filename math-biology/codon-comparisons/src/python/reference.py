"""Exact comparisons of finite lookup records, using only the standard library."""
import argparse
import csv
import hashlib
import io
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = (HERE / "tables.tsv").read_bytes()
assert hashlib.sha256(DATA).hexdigest() == "7bb666c43bf5968a38995ee3120c0b03177a0ca758bd76c4963b3aa80d7386e1"
Q = {int(k): v for k, v in (s.split() for s in DATA.decode().splitlines()[1:])}
BASES = "TCAG"
WORDS = ["".join(x) for x in product(BASES, repeat=3)]
MASKS = range(1, 64)


def groups(xs, key):
    out = defaultdict(list)
    for x in xs:
        out[key(x)].append(x)
    return dict(out)


def pattern(values):
    seen = {}
    return "".join(str(seen.setdefault(x, len(seen))) for x in values)


def row(q, mask):
    return "".join("1" if q[i] == q[i ^ mask] else "0" for i in range(64) if i < (i ^ mask))


CODES = groups(Q, lambda k: tuple(row(Q[k], m) for m in MASKS))
REPS = tuple(ids[0] for ids in CODES.values())
NEXT = {REPS: 1, (1, 6, 10, 25, 29, 30): 2, (1, 6, 25, 30): 48,
        (1, 6): 4, (2, 3, 5, 13): 16, (2, 5): 2, (4, 27, 31): 16,
        (4, 31): 48, (12, 26): 20, (15, 16, 32): 4, (15, 16): 8}


def decode(oracle, live=REPS):
    """Receive a 32-character string from the caller for each requested mask."""
    while len(live) > 1:
        m = NEXT[live]
        answer = oracle(m)
        live = tuple(i for i in live if row(Q[i], m) == answer)
        if not live:
            raise ValueError("Answer outside this catalogue branch")
    return live[0]


def numbers(xs):
    return " ".join(map(str, sorted(xs)))


def strategy():
    used = set()

    def walk(live, depth):
        if len(live) == 1:
            return
        used.add(live)
        m = NEXT[live]
        for answer, child in groups(live, lambda i: row(Q[i], m)).items():
            yield depth, numbers(live), m, answer, numbers(child)
            yield from walk(tuple(child), depth + 1)

    yield from walk(REPS, 1)
    assert used == NEXT.keys()


def hard():
    five = (1, 4, 6, 10, 25)
    for m in MASKS:
        split = groups(five, lambda i: row(Q[i], m))
        assert max(map(len, split.values())) >= 4
        yield m, next((v[0] for v in split.values() if len(v) == 1), "-")


def requirements(q):
    def cross(a, b):
        return frozenset(x ^ y for x in a for y in b)
    parts = list(groups(range(64), q.__getitem__).values())
    for a, b in combinations(parts, 2):
        yield cross(a, b)
    for a in parts:
        for k in range(1, len(a)):
            for left in combinations(a[1:], k):
                yield cross(left, set(a).difference(left))


def compare():
    for a, b in combinations(CODES, 2):
        yield frozenset(m for m in MASKS if a[m - 1] != b[m - 1])


def minimal(raw):
    keep = []
    for g in sorted(set(raw), key=lambda a: (len(a), sorted(a))):
        assert g
        if not any(h <= g for h in keep):
            keep.append(g)
    return keep


def solve(req):
    """Factor by overlapping requirements. Count every smallest local choice."""
    parts = []
    for g in req:
        merged = g.union(*(p for p in parts if p & g))
        parts = [p for p in parts if not p & g] + [merged]
    witness, ways = [], 1
    for p in parts:
        tests = [g for g in req if g <= p]
        for k in range(1, len(p) + 1):
            good = [x for x in combinations(sorted(p), k) if all(not g.isdisjoint(x) for g in tests)]
            if good:
                witness.extend(good[0])
                ways *= len(good)
                break
    return len(witness), ways, numbers(witness)


def budgets():
    entries = {str(k): list(requirements(q)) for k, q in Q.items()}
    entries["common"] = sum(entries.values(), [])
    entries["promise"] = list(compare())
    for name, raw in entries.items():
        req = minimal(raw)
        price, ways, witness = solve(req)
        assert all(g & set(map(int, witness.split())) for g in raw)
        yield name, len(raw), len(set(raw)), len(req), price, ways, witness


def local(q):
    # Contract identical replies before using any outcome names.
    blocks = [frozenset([x]) for x in range(64)]
    apart, counts = set(), Counter()
    for i, j in combinations(range(64), 2):
        d = sum(x != y for x, y in zip(WORDS[i], WORDS[j]))
        if d > 2:
            continue
        counts[d] += 1
        if q[i] == q[j]:
            merged = blocks[i] | blocks[j]
            for x in merged:
                blocks[x] = merged
        else:
            apart.add((i, j))
    assert counts == {1: 288, 2: 864}
    assert len(set(blocks)) == len(set(q))
    return sorted("".join(sorted((q[min(a)], q[min(b)]))) for a, b in combinations(set(blocks), 2)
                  if all(tuple(sorted(pair)) not in apart for pair in product(a, b)))


@cache
def matchings(edges):
    if not edges:
        return Counter({0: 1})
    a, b = edges[0]
    free = tuple(e for e in edges if a not in e and b not in e)
    return matchings(edges[1:]) + Counter({k + 1: v for k, v in matchings(free).items()})


def site(q, j):
    lines = ["".join(q[k] for k in block) for block in
             groups(range(64), lambda k: WORDS[k][:j] + WORDS[k][j + 1:]).values()]

    def profile(I):
        v = list(zip(*(lines[i] for i in I)))
        return pattern(v), pattern((v[i], v[i ^ 2]) for i in range(4))
    raw, paired = profile(range(16))
    for k in range(1, 17):
        wins = [s for s in combinations(range(16), k) if profile(s)[1] == paired]
        if wins:
            return raw, paired, sum(len(set(w)) == 4 for w in lines), k, numbers(wins[0]), len(wins), " ".join(lines)


def signs():
    for v in permutations((-2, -1, 1, 2)):
        if all(v[i] == -v[i ^ 2] for i in range(4)):
            yield *v, pattern(x % 2 for x in v), pattern(x % 3 for x in v)


def loss(q, record, j):
    def key(i):
        return tuple(record[BASES.index(x)] if j in (3, k) else x for k, x in enumerate(WORDS[i]))
    return 64 - sum(max(Counter(q[x] for x in g).values()) for g in groups(range(64), key).values())


def reports():
    edges = tuple(local(Q[1]))
    assert all("*" not in e for e in edges)
    assert all(len(set("".join(s))) > 3 for s in combinations(edges, 3))
    yield "missing", "pair", [(e,) for e in edges]
    yield "census", "mergers,sense,partitions", [(i, 20 - i, n) for i, n in sorted(matchings(edges).items())]
    yield "costs", "target,raw,unique,reduced,cost,ways,example", budgets()
    yield "choices", "target,masks", ((name, numbers(g)) for name, raw in [
        ("standard", requirements(Q[1])), ("common", (r for q in Q.values() for r in requirements(q))),
        ("promise", compare())] for g in minimal(raw))
    yield "tree", "depth,live,mask,indexed,child", strategy()
    yield "hard", "mask,exception", hard()
    yield "sites", "code,site,raw,paired,injective,needed,first,winners,slices", (
        (i, j + 1, *site(q, j)) for i, q in Q.items() for j in range(3))
    yield "signs", "T,C,A,G,parity,mod3", signs()
    yield "loss", "code,record,first,second,third,whole", (
        (i, r, *(loss(q, r, j) for j in range(4))) for i, q in Q.items() for r in ("0101", "0011", "0110", "0123"))


def files():
    for name, header, lines in reports():
        buf = io.StringIO()
        w = csv.writer(buf, lineterminator="\n")
        w.writerow(header.split(","))
        w.writerows(lines)
        yield HERE / (name + ".csv"), buf.getvalue().encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--demo", type=int, choices=Q)
    mode.add_argument("--decode", action="store_true", help="enter one indexed row per line")
    mode.add_argument("--write", action="store_true", help="replace the nine derived CSVs")
    args = parser.parse_args()
    if args.demo or args.decode:
        def answer(mask):
            print("Mask", mask, flush=True)
            return row(Q[args.demo], mask) if args.demo else input().strip()
        print("Representative", decode(answer))
    else:
        for path, data in files():
            if args.write:
                path.write_bytes(data)
            elif path.read_bytes() != data:
                raise SystemExit(f"Mismatch in {path.name}")
            print(path.name, len(data.splitlines()) - 1)
