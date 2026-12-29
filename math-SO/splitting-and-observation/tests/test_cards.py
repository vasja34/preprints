"""Finite controls for the printed examples, including two independent methods."""
from __future__ import annotations

from collections import deque
from hashlib import sha256
from itertools import combinations, islice, product
import os
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/python"))
import reference as cards
sys.path.pop(0)


def words(n: int) -> list[str]:
    return ["".join(p) for k in range(1, n + 1) for p in product("ABC", repeat=k)]


def forms(radius: int) -> list[str]:
    return ["B" * k for k in range(radius, 0, -1)] + ["C"] + ["A" * k for k in range(1, radius+1)]


def independent_cases():
    for word in words(5):
        yield f"row {word}"
    for recipe, data in product(words(3), repeat=2):
        yield f"copy {recipe} {data}"
    for rows in product(words(2), repeat=4):
        yield "trial " + " ".join(rows)
    for rows in product(forms(10), repeat=3):
        yield "pair " + " ".join(rows)
    yield "trial B BAA BB BB"
    yield "trial A BAA BB BB"
    yield "pair BCA ACBA BCA"
    yield "trial " + " ".join(["B" * 32] * 4)
    yield "pair " + " ".join(["B" * 32, "A" * 32, "A" * 32])


def controls():
    return Path(os.environ["CARGO_TARGET_DIR"]) / "release/splitting-and-observation-controls"


def test_independent(tmp_path):
    cases = list(independent_cases())
    assert len(cases) == 31886
    batch = ("\n".join(cases) + "\n").encode()
    py = subprocess.run([sys.executable, "-IB", ROOT/"src/python/reference.py", "--stream"],
                        input=batch, capture_output=True, check=True, cwd=tmp_path)
    rs = subprocess.run([controls()], input=batch, capture_output=True, check=True, cwd=tmp_path)
    assert not py.stderr and not rs.stderr
    assert len(py.stdout.splitlines()) == len(cases)
    assert py.stdout == rs.stdout
    if run := os.environ.get("SHTUKA_RUN"):
        (Path(run)/"card-controls.tsv").write_text(
            "entries\tinput_sha256\tpython_sha256\trust_sha256\n" +
            str(len(cases)) + "\t" + "\t".join(sha256(b).hexdigest()
                                          for b in (batch, py.stdout, rs.stdout)) + "\n")


@pytest.mark.parametrize("invalid", ["", "row", "row A!", "copy C B B", "row a", "trial A C",
                                      "pair C A", "pair A B Δ", "fail A", "row " + "C"*33,
                                      "row\x1cA", "row\x1dA", "row\x1eA", "row\x1fA"])
def test_invalid(invalid):
    data = "row A\n" + invalid + "\n"
    for command in ([controls()], [sys.executable, "-IB", ROOT/"src/python/reference.py", "--stream"]):
        job = subprocess.run(command, input=data, capture_output=True, text=True)
        assert job.returncode == 2 and job.stderr.strip()
        assert job.stdout == "A\tB\toff\ton\n"


def test_no_empty_assembly_or_default_for_missing():
    for row in ("", "1", "a", "AB ", "A\nB", "Ａ"):
        with pytest.raises(ValueError):
            cards.scan(row)
    with pytest.raises(ValueError):
        cards.scan("A", "AB")
    with pytest.raises(ValueError):
        cards.trial("A", "A", "A", "C", lambda _word: None)


def test_moves_from_arbitrary_state():
    for state, prefix, suffix in product(forms(3), [""]+words(2), [""]+words(2)):
        for a, b in (("A", "AC"), ("B", "BC"), ("C", "AB"), ("AB", "BA"),
                     ("AC", "CA"), ("BC", "CB")):
            assert cards.scan(prefix+a+suffix, state) == cards.scan(prefix+b+suffix, state)


def test_copying_and_numbers():
    for x in words(3):
        sums = list(islice(cards.steps(x), 13))
        assert sums[0] == "C"
        for i in range(1, 4):
            assert sums[i] == cards.act("A"*i, x) == cards.act("B"*i, cards.mirror(x))
            for j in range(4):
                assert sums[i+j] == cards.scan(sums[i] + sums[j])
                assert sums[i*j] == cards.act("A"*i, sums[j])
                assert sums[(i+1)*j] == cards.scan(sums[i*j] + sums[j])
    for x, y in product(words(3), repeat=2):
        assert cards.act(x, y) == cards.scan("".join(cards.raw(x, y))) == cards.act(y, x)


def test_no_other_small_units_and_two_uses():
    sample = forms(4)
    found = {(d,u) for d,u in product(sample, repeat=2) if
             all(cards.trial(d,u,x,"C").product == cards.trial(d,x,u,"C").product == x for x in sample)}
    assert found == {("A","A"),("B","B")}
    for x, y, z in product(forms(3), repeat=3):
        def twice(d, e):
            first = cards.trial(d, x, y, "C").product
            return cards.trial(e, first, z, "C").product
        assert twice("A", "A") == twice("B", "B")
    assert twice("A", "A") != twice("A", "B")


def test_zero_does_not_end_a_trial():
    counted = []
    def detector(word):
        counted.append(word)
        return cards.zero(word)
    q = cards.trial("C", "AAAA", "BB", "BA", detector)
    assert q == cards.Trial("B"*8, "C", "C", True)
    assert counted == ["C"]
    assert cards.trial("C","A","A","A",detector) == cards.Trial("A","C","A",False)
    assert counted == ["C","A"]


def test_changed_protocol_and_switch():
    for x, y, z in product(words(2), repeat=3):
        assert cards.trial("A",x,y,"C").answer == cards.trial("B",x,y,"C").answer
        assert cards.trial("A",x,y,z,cards.toggle).answer == cards.trial("B",x,y,z,cards.toggle).answer
    assert cards.zero("A") == cards.zero("B")
    assert cards.zero("AB") != cards.zero("BB")
    assert cards.zero("AA") == cards.toggle("AA")


def test_every_failed_pair_has_its_own_fixed_detector():
    for u, v in product(forms(4), repeat=2):
        trace = []
        for x in forms(4):
            for side in (u,v):
                l,r = cards.compare(u,v,side,x)
                assert l == r
        at_next = cards.compare(u,v,cards.scan(u+"A"))
        assert at_next == ((True,True) if cards.sufficient(u,v) else (False,True))
        cards.screen(u,v,"AA",trace)
        residual = cards.difference(u,"AA")
        assert len(trace) <= 1 + 2*(len(residual) if residual != "C" else 0)
    trace = []
    assert cards.screen("AA", "C", "AAAAAA", trace)
    assert trace == [("C","C"),("A","BBBB"),("B","AAAA")]
    assert cards.screen("A","AC","A") and not cards.screen("A","AC","B")


def test_three_settings():
    rows = ["C","AA","AAAAA"]
    assert not any(cards.sufficient(u,v) for u,v in combinations(rows,2))
    assert cards.scan(rows[2]+cards.mirror(rows[1]+rows[1])) == "A"


def test_false_labels_and_sampling():
    stripe = lambda w: (w.count("A") - w.count("B")) % 4 < 2
    for x in forms(10):
        assert stripe(x) != stripe("AA"+x)
        assert stripe(x+"A") != stripe(x+"B")
    q = lambda w: w == "AAA"
    for x, v, d in product("CAB","CA","AB"):
        assert not cards.trial(d,x,"A",v,q).answer
    assert cards.trial("A","AA","A","A",q).answer and not cards.trial("B","AA","A","A",q).answer


def test_changed_sheet_by_bounded_reachability():
    def connected(extra):
        edges = (("A","AC"), ("B","BC"), ("C","AB")) + extra
        queue, seen = deque(["C"]), {"C"}
        while queue:
            w = queue.popleft()
            for p, q in edges:
                for x,y in ((p,q),(q,p)):
                    rest = w
                    for letter in x:
                        if letter not in rest:
                            break
                        rest = rest.replace(letter, "", 1)
                    else:
                        new = "".join(sorted(rest + y))
                        if len(new) <= 5 and new not in seen:
                            seen.add(new)
                            queue.append(new)
        return seen
    assert connected(()) & set("ABC") == {"C"}
    assert connected((("A","AA"),)) & set("ABC") == set("ABC")
