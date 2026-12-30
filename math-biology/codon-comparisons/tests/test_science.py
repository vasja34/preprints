"""Cross-medium checks on the mathematical inputs, certificates and decoder."""
import json
import re
import runpy
from itertools import combinations
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
F = runpy.run_path(str(ROOT / "src/python/reference.py"))
Q, reps, row = (F[k] for k in ("Q", "REPS", "row"))


def test_literal_inputs_and_web():
    assert len(Q) == 27 and all(len(s) == 64 for s in Q.values())
    assert [v for v in F["CODES"].values() if len(v) > 1] == [[1, 11], [27, 28]]
    assert [k for k in Q if "*" not in Q[k]] == [27, 28, 31]
    lean = (ROOT / "src/lean/Codon/Catalogue.lean").read_text()
    codes = re.findall(r"\d{70,}", lean)
    assert len(codes) == len(reps) == 25
    for key, code in zip(reps, codes):
        assert int(code) < 32**64
        assert "".join("*ABCDEFGHIJKLMNOPQRSTUVWXYZ"[(int(code) >> (5*i)) % 32] for i in range(64)) == Q[key]
    data = (ROOT / "visualizations/tables.js").read_text()
    web, lists, tree = [json.loads(s.split(" = ", 1)[1]) for s in data.strip().rstrip(";").split(";\n")]
    assert web == {str(i): q for i, q in Q.items()}
    assert tree == {F["numbers"](g): m for g, m in F["NEXT"].items()}
    for k, raw in [("standard", F["requirements"](Q[1])),
                   ("common", (g for v in Q.values() for g in F["requirements"](v))),
                   ("promise", F["compare"]())]:
        assert lists[k] == [sorted(t) for t in F["minimal"](raw)]
        assert all(set(x).isdisjoint(y) for x, y in combinations(lists[k], 2))


def test_coverage_and_profile_controls():
    assert all(p.read_bytes() == val for p, val in F["files"]())
    for j, expected in enumerate([(10, 7), (13, 8), (0, 0)]):
        lines = [F["site"](q, j)[-1].split() for q in Q.values()]
        inj = [a for a in zip(*lines) if all(len(set(s)) == 4 for s in a)]
        assert (len(inj), sum(len(set(a)) == 1 for a in inj)) == expected
    section = {k: F["site"](q, 2) for k, q in Q.items()}
    assert [i for i, a in section.items() if a[1] != "0123"] == [2, 3, 5, 13]
    assert sum(a[3] == 2 for a in section.values()) == 10
    assert section[4][3:6] == (2, "0 8", 7)
    assert {s[-2:] for s in F["signs"]()} == {("0101", "0011"), ("0101", "0110")}
    assert len(list(F["signs"]())) == 8
    for k in section:
        raw = section[k][0]
        if raw == "0012":
            assert F["pattern"]((raw[i], raw[i ^ 1]) for i in range(4)) == "0012"


def test_mask_is_an_indexed_perfect_matching():
    seen = set()
    for m in range(1, 64):
        pairs = [(x, x ^ m) for x in range(64) if x < (x ^ m)]
        assert set(sum((list(p) for p in pairs), [])) == set(range(64))
        assert len(pairs) == 32
        seen.update(pairs)
    assert len(seen) == 2016
    a, b = [row(Q[i], 1) for i in (1, 9)]
    assert a.count("1") == b.count("1") == 30
    assert [j for j,(x,y) in enumerate(zip(a,b), 1) if x != y] == [8,22]


def test_mergers_and_failures():
    assert F["matchings"](tuple(F["local"](Q[1]))) == {0:1, 1:14, 2:65, 3:114, 4:60}
    for symbol, other, expected in [("C", "E", {54,55}), ("M", "W", {44})]:
        rival = Q[1].replace(symbol, other)
        masks = {m for m in F["MASKS"] if row(Q[1],m) != row(rival,m)}
        assert masks == expected
    assert [q[14] for q in [Q[1],Q[4],Q[6],Q[10],Q[25]]] == list("*W*CG")
    reference = Q[1][:14] + "!" + Q[1][15:]
    assert list(F["hard"]()).count((1,4)) == 1
    assert sum(x == "-" for m,x in F["hard"]()) == 52
    for m, odd in F["hard"]():
        assert [j for j in (1,4,6,10,25) if row(reference,m)!=row(Q[j],m)] == ([] if odd == "-" else [odd])


def test_all_designs():
    for k, _, _, _, n, ways, witness in F["budgets"]():
        if k in ("1", "common", "promise"):
            assert (n, ways) == {"1":(30,2**30), "common":(31,2**26), "promise":(6,560)}[k]
        else:
            assert n == {32:28,10:29,33:29,6:31,30:31}.get(int(k),30)
        masks = list(map(int, witness.split()))
        assert len(masks) == len(set(masks)) == n
        if k == "promise":
            assert len({tuple(row(q,m) for m in masks) for q in Q.values()}) == 25
            continue
        for q in Q.values() if k=="common" else [Q[int(k)]]:
            seen = set()
            for x in range(64):
                if x in seen:
                    continue
                live = [x]
                seen.add(x)
                labels = set()
                while live:
                    i = live.pop()
                    for m in masks:
                        j = i ^ m
                        if q[j] != q[i]:
                            labels.add(q[j])
                        elif j not in seen:
                            seen.add(j)
                            live.append(j)
                assert all(j in seen for j in range(64) if q[j] == q[x])
                assert labels == set(q) - {q[x]}


@pytest.mark.parametrize("key", list(Q))
def test_read_only_answers(key):
    paid = []
    def oracle(m):
        paid.append(m)
        return row(Q[key], m)
    assert F["decode"](oracle) == {11:1,28:27}.get(key,key)
    assert len(set(paid)) == len(paid) <= 4
    if key == 1:
        assert paid == [1,2,48,4]
    with pytest.raises(ValueError, match="outside"):
        F["decode"](lambda m: "0"*32)



def test_inferences_from_every_local_explanation():
    """Construct every fitting partition directly, then intersect all pair answers."""
    words = F["WORDS"]
    pairs = set(combinations(range(64), 2))
    local = {(i, j) for i, j in pairs if any(x == y for x, y in zip(words[i], words[j]))}
    blocks = [{x} for x in range(64)]
    forbidden = [set() for _ in words]
    for i, j in local:
        if Q[1][i] == Q[1][j]:
            both = blocks[i] | blocks[j]
            for k in both:
                blocks[k] = both
        else:
            forbidden[i].add(j)
            forbidden[j].add(i)
    units = [block for x, block in enumerate(blocks) if x == min(block)]

    def fit(unplaced, assigned):
        if not unplaced:
            yield assigned
            return
        unit, *tail = unplaced
        excluded = set().union(*(forbidden[x] for x in unit))
        for k, group in enumerate(assigned):
            if group.isdisjoint(excluded):
                yield from fit(tail, assigned[:k] + [unit | group] + assigned[k+1:])
        yield from fit(tail, assigned + [unit])

    always_equal, sometimes_equal = pairs.copy(), set()
    taa = words.index("TAA")
    count = 0
    for partition in fit(units, []):
        count += 1
        block = next(b for b in partition if taa in b)
        assert {words[x] for x in block} == {"TAA", "TAG", "TGA"}
        together = {e for b in partition for e in combinations(sorted(b), 2)}
        always_equal &= together
        sometimes_equal |= together
    undecided = sometimes_equal - always_equal
    assert count == 254 and len(pairs) == 2016 and len(local) == 1152
    assert len(undecided) == 41 and len(pairs - undecided) == 1975
    assert not (undecided & local)
    assert len(pairs - local - undecided) == 823
    assert sum({Q[1][x], Q[1][y]} == {"C","E"} for x,y in undecided) == 4


def test_contrasting_second_observations():
    assert len({row(Q[i],20) for i in (1,6,10,25,29,30)}) == 1
    assert row(Q[12],1) == row(Q[26],1)
    assert [i for i in reps if row(Q[i],1)==row(Q[12],1)] == [12,26]
    assert row(Q[12],20) != row(Q[26],20)
    a, b = map(F["WORDS"].index, ("TCG", "CTG"))
    assert a ^ b == 20
    assert [Q[i][a]+Q[i][b] for i in (12,26)] == ["SS","SA"]

