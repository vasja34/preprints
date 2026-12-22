"""Exercise public commands, arithmetic controls and deliberate errors."""
import json
from itertools import product
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"src/python"))
import diagrams
import reference


def call(*args, success=True):
    r = subprocess.run([sys.executable, "-IB", ROOT/"src/python/demo.py", *map(str, args)],
                       cwd=ROOT, capture_output=True, text=True, check=False)
    assert r.returncode == (0 if success else 2), r.stderr
    if success:
        return json.loads(r.stdout)
    assert "error:" in r.stderr and "Traceback" not in r.stderr


def test_cli():
    assert call("axes", 1, 0) == {"E": [2, 1, 2, 1], "N": [1, 2, 1, 2]}
    assert call("sections")["covered_sources_lost"] == 0
    assert call("chain", "--missing")["verdict"] == "no arrow supplied"
    assert call("closure", "--rules", "sum")[-1]["before"] == ["E", "N", "P"]
    assert call("interval") == {"reply": "undetermined"}
    assert call("flags", 2) == [4, 2, 2, 2]
    assert call("flags", 3) == [9, 3, 1, 1]
    assert call("depth", 2, 2, 4)["exponents"] == [2, 2]
    assert call("compile", "tests/examples/pair.json", "--level", 1, "--order", 1, 0,
                "--show")["F"][0]["matrix"]["rows"] == [["1", "0"]]
    assert call("translate", "tests/examples/sum.json")["formula"]["op"] == "sup"
    assert len(call("marks", "--trace")["adaptive"]["B log"]) == 3
    assert call("marks", "--order", "zx")["grid"]["interval for H(A)-H(B)"] == ["-2", "1"]
    assert call("marks", "--word", "sum")["adaptive"]["B calls"] == 1


@pytest.mark.parametrize("args", [
    ["interval", "--lo=1/4", "--hi=-1/3"], ["depth", 2, 8, 0], ["scalar", 4, 3],
    ["marks", "--k", 0], ["marks", "--rounds", -1], ["marks", "--a", 3],
    ["marks", "--word", "sum", "--order", "zx"], ["chain", "--length", 0],
    ["translate", "tests/examples/mixed.json"], ["compile", "tests/examples/pair.json", "--level", 2],
    ["closure", "--rules", "mystery"], ["flags", 6],
])
def test_invalid_exercises(args):
    call(*args, success=False)


def test_two_scalar_questions():
    assert call("scalar", 2, 2) == {"valuation": 1, "J": "-1", "K": "0", "q": "-1/2",
                                   "J yes": False, "K yes": True}
    b = call("scalar", 3, 2)
    assert (int(b["J"]), int(b["K"]), b["J yes"], b["K yes"]) == (0, -1, True, False)
    assert call("scalar", 2, 2, "--q=-1")["J yes"] is False
    assert call("scalar", 3, -18, "--depth=5/2")["K"] == "-1/2"
    assert call("scalar", 5, 2, "--depth=-2/3")["J"] == "2/3"


def test_plane_rules():
    assert [list(z["added"]) for z in diagrams.closure()] == [["P", "0"], ["D"], []]
    assert diagrams.closure("ENP0")[0]["added"] == {"D": "x-y = 0"}
    assert diagrams.closure("ENP0D")[0]["added"] == {}
    for s, m, p in product((False, True), repeat=3):
        rules = [r for r, enabled in zip(("sum", "meet", "pull"), (s, m, p)) if enabled]
        final = diagrams.closure(rules=rules)[-1]["before"]
        assert ("P" in final, "0" in final, "D" in final) == (s, m, m and p)
        assert not diagrams.closure(final, rules)[0]["added"]
    for a, b, full in product(range(2), range(2), (False, True)):
        for label, nonzero in (("E", a), ("N", b)):
            assert diagrams.axes(a, b, full)[label] == (1+nonzero, 2-nonzero,
                                                       1+int(full or nonzero),
                                                       2-int(nonzero and not full))


def test_chain_order_and_sections():
    assert diagrams.chain()["verdict"] == "agrees"
    assert diagrams.chain(1, 2)["verdict"] == "mark mismatch"
    assert diagrams.chain(2)["first_index"] == (2, 0, 2, 3)
    assert diagrams.chain(2)["checks"][7:] == [(2, 1, 1, 2), (2, 2, 0, 0)]
    assert diagrams.chain(2, 0, False)["checks"] == []
    s = diagrams.sections()
    assert s["duplicate_preserves_order"] and s["pulled_marks"] == [["a"], ["a", "b1", "b2"]]
    assert len(s["unreflected"]) == 9 and ("c", "") in s["unreflected"]
    assert not s["covered_sources_lost"]


def test_places_and_depth():
    for p in (2, 3, 5, 7, 11):
        assert diagrams.flags(p) == (p*p, p, p if p == 2 else 1, p if p == 2 else 1)
        for n, k in product(range(1, 5), range(5)):
            for t in (p**k, -(p**k)*(p+1)):
                data = diagrams.depth(p, n, t)
                v = min(k, n)
                assert data["exponents"] == (v, v)
                assert data["kernel"] == data["cokernel"] == p**v
                assert data["valuation"] == k


def test_native_rows():
    def native(cmd):
        return subprocess.run([reference.executable(), *cmd.split()], capture_output=True,
                              text=True, check=False)
    for request, row in [("2 1 0 0 0 1 0 2", "2,3,1,0,2,2,1,2,1"),
                         ("2 0 1 0 0 1 0 2", "2,5,1,0,2,1,2,1,2"),
                         ("4 1 1 0 2 1 1 2", "4,42405,1,1,2,2,4,2,8")]:
        r = native("row "+request)
        assert r.returncode == 0
        assert r.stdout.splitlines() == [reference.HEADERS["rows"], row]
    for bad in ["row 4 1 1 0 2 1 1 0", "row 4 1 1 0 2 1 1 3", "row 2 3 0 0 0 1 0 2",
                "row 9 0 0 0 0 0 0 1", "row 2 0 0 0 0 0 2 1", "row 2", "not-a-table"]:
        assert native(bad).returncode == 2


@pytest.mark.parametrize("table", reference.TABLES)
def test_control_mutations(table):
    data = (ROOT/"tests/fixtures"/(table+".csv")).read_bytes()
    hdr, first, tail = data.split(b"\n", 2)
    for bad in (b"", data[1:], hdr+b"\n99"+first+b"\n"+tail,
                hdr+b"\n"+tail, hdr+b"\n"+first+b"\n"+first+b"\n"+tail):
        with pytest.raises(ValueError):
            reference.check_table(table, bad)


def test_reject_malformed_data(tmp_path):
    call("scalar",2,2,"--q=1/0",success=False)
    f = tmp_path/"test.json"
    for text in ['{"op":"base","d":3,"d":0}',
                 '{"op":"move","d":1,"args":[{"op":"base","d":1}]}',
                 '{"op":"seed","d":1,"form":{"op":"zero","d":1}}',
                 '{"op":"base","d":3,"args":{}}',
                 '{"op":"add","d":1,"matrix":{"cols":2,"rows":["12"]},'
                 '"args":[{"op":"base","d":2},{"op":"base","d":1}]}']:
        f.write_text(text)
        call("compile",f,success=False)
    f.write_text('{"op":"seed","d":1,"amount":"0","form":{"op":"name","name":"W","d":1}}')
    assert call("layers",f)["probes"] == 0
    call("layers",f,"--evaluate",success=False)
