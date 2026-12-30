"""Recompute exact controls. The verification driver builds Rust in a fresh directory."""
import csv
from collections import Counter
from hashlib import sha256
from itertools import product
import os
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/python"))
import planning
import readings
import reference


def executable():
    return Path(os.environ["CARGO_TARGET_DIR"]) / "release/rules-of-observation-controls"


def records(name):
    with (ROOT / "src/data" / (name+".csv")).open() as f:
        return list(csv.DictReader(f))


def test_independent():
    run = Path(os.environ["SHTUKA_RUN"])
    with (run/"controls.tsv").open() as f:
        receipts = list(csv.DictReader(f, delimiter="\t"))
    assert list(reference.CONTROLS) == [r["table"] for r in receipts]
    expected_counts = (3520, 140, 156, 3960, 64, 35840, 600, 16, 330)
    for row, n in zip(receipts, expected_counts, strict=True):
        name = row["table"]
        a = (ROOT/"src/data"/f"{name}.csv").read_bytes()
        assert a.count(b"\n") == n + 1 and row["entries"] == str(n)
        assert row["fixture_sha256"] == sha256(a).hexdigest()
        assert a == reference.render(reference.CONTROLS[name])
        assert a == subprocess.check_output([executable(), name], timeout=60)
        for lang in ("python", "rust"):
            stream = (run / "controls" / f"{name}.{lang}.csv").read_bytes()
            assert stream == a and row[lang+"_sha256"] == sha256(stream).hexdigest()
    assert sum(expected_counts) == 44626


def test_direct_tree_and_incompatible_minima():
    for inp, answer in [
        ((2, 2, 3, 2), "-"), ((2, 2, 4, 2), "(1+1)"),
        ((2, 4, 4, 2), "-"), ((2, 4, 8, 3), "((1+1)+(1+1))"),
        ((5, 12, 15, 4), "-"), ((5, 12, 16, 4), "((3+3)+(3+3))"),
        ((5, 12, 15, 5), "(4+(4+4))"), ((9, 24, 28, 5), "((3+7)+(7+7))"),
        ((9, 24, 27, 5), "-"), ((12, 24, 40, 7), None),
    ]:
        cli = ["--plan", *map(str, inp)]
        a = subprocess.check_output([sys.executable, "-IB", reference.__file__, *cli])
        b = subprocess.check_output([executable(), "plan", *cli[1:]])
        assert a == b
        if answer is not None:
            assert planning.plan(*inp)[4] == answer
    clashes = []
    for row in records("signed"):
        m, c, k, d = (int(row[key]) for key in ("threshold", "level", "leaves", "depth"))
        if planning.plan(m, c, k, d)[4] == "-":
            clashes.append((m, c))
    assert (5, 12) in clashes and len(clashes) == 12


def test_stopping_and_changes_in_direction():
    counts = Counter(row["region"] for row in records("plans"))
    assert counts == {"constants": 28849, "points": 2993, "intervals": 3998}
    assert planning.plan(2, 2, 7, 3)[-1] == "points"
    assert planning.plan(2, 2, 7, 4)[-1] == "intervals"
    assert planning.plan(5, 16, 23, 5)[-2:] == (40, "points")
    assert planning.plan(5, 16, 24, 5)[-2:] == (32, "intervals")
    assert planning.plan(5, 16, 23, 6)[-1] == "intervals"


def test_two_translations_and_three_menus():
    cases = records("bags")
    h = {(r["menu"], r["markers"], r["second"]):r for r in cases if r["first"] == ""}
    assert [h[str(i), "2", "AA"]["same"] for i in (1, 2, 3)] == ["0", "1", "1"]
    assert [h[str(i), "2", "A"]["same"] for i in (1, 2, 3)] == ["0", "0", "1"]
    assert all(h[str(i), "4", ""]["home_second"] == "0" for i in (1, 2, 3))
    for r in cases:
        if r["markers"]=="2":
            assert r["translated_first"]=="1" and r["translated_second"]==r["same"]
    with pytest.raises(ValueError, match="line 2"):
        reference.compare("changed",b"x\n0\n",b"x\n1\n","control")
    with pytest.raises(ValueError, match="byte length"):
        reference.compare("missing",b"x\n0\n",b"x\n","control")


def test_prescribed_answers_and_unseen_inputs():
    rows = [r for r in records("ground") if r["premise"] == "1"]
    assert len(rows)==8 and all(r["ac_bc"]=="1" and r["ab_ne_c"]=="0" for r in rows)
    assert Counter(r["ab_bb"] for r in rows) == {"0":4, "1":4}


def test_common_witness():
    rows = records("turns")
    counts = Counter((r["display"],r["required"]) for r in rows if r["hit"]=="1")
    for word, total in (("00012021",1),("00100212",0)):
        assert [counts[word,i] for i in ("1","2","1+2")]==[2,2,total]
    for word, total in (("00001001111011",3),("00100001101111",0)):
        assert [counts[word,i] for i in ("1","2","4","1+2","1+4","2+4","1+2+4")]==[12]*3+[6]*3+[total]


def test_singletons_and_all_decoders():
    rows = records("probe")
    assert sum(int(r["accept"]) for r in rows) == 64
    cols = ("l_plus","l_minus","m_plus","m_minus","r_plus","r_minus")
    size = Counter()
    for r in records("menus"):
        mask = r["selection"]
        outer = (mask[:2]+mask[-2:]).count("1")
        ok = outer==4 or (outer>=2 and "1" in mask[2:4])
        assert (r["ambiguous"]=="0") == ok
        if ok:
            size[mask.count("1")] += 1
        else:
            yes, no = (rows[int(r[k])-1] for k in ("yes_id","no_id"))
            assert yes["accept"]=="1" and no["accept"]=="0"
            assert all(yes[c]==no[c] for bit,c in zip(mask,cols) if bit=="1")
    assert size == {3:12,4:15,5:6,6:1}
    with pytest.raises(ValueError):
        readings.instance(0,1,2,3)
    with pytest.raises(ValueError):
        readings.instance(1,1,1,2)


def test_long_written_prefix_with_both_verdicts():
    for w, good in ((-1,1), (-3,0)):
        a, decision = readings.instance(1, 1, 0, w)
        b, shifted = readings.instance(1, 101, 100, 100+w)
        assert a==b and decision==shifted==good
        ends=readings.ends(1, 101, 100, 100+w)
        pairs=tuple(zip(ends[::2], ends[1::2]))
        assert all(readings.disagreement(pairs,{i})=="000" for i in range(-90,91))
        hits=[readings.disagreement(pairs,{i}) for i in set(ends)]
        assert all(sum(int(bits[k]) for bits in hits)==2 for k in range(3))
        assert all(bits.count("1")%2==0 for bits in hits)==bool(good)


@pytest.mark.parametrize("values", [(1,2,4,2),(4,2,4,2),(2,25,5,3),(5,12,49,4),(5,12,0,4),(2,2,3,8)])
def test_invalid_bounds_are_not_negative_answers(values):
    with pytest.raises(ValueError):
        planning.plan(*values)
    result = subprocess.run([executable(), "plan", *map(str,values)],capture_output=True)
    assert result.returncode == 2 and not result.stdout and b"Expected" in result.stderr
    check = subprocess.run([sys.executable, "-IB", reference.__file__, "--plan", *map(str,values)],
                           capture_output=True)
    assert check.returncode == 2 and not check.stdout and b"domain" in check.stderr


def test_both_commands_use_decimal_components():
    for entry in ["0_7", "٧", "-0", " 7", "7.0", "0002", "+7"]:
        args=["2", "2", "4", entry]
        procs=[subprocess.run(cmd + args, capture_output=True)
               for cmd in [[executable(), "plan"], [sys.executable, "-IB", reference.__file__, "--plan"]]]
        assert procs[0].stdout==procs[1].stdout
        if entry in ("0002", "+7"):
            assert all(p.returncode==0 and p.stdout.startswith(b"threshold,") for p in procs)
        else:
            assert all(p.returncode==2 and not p.stdout and p.stderr for p in procs)


def test_balanced_limits_at_the_next_width():
    # Check the two caps by enumerating all ways to allocate the markers
    # and a shortest representative, including the m=2 case.
    for m in range(2, 25):
        left, right = (m+1)//2, (m+2)//2
        assert left+right==m+1 and 1 + right <= 1 << ((m+2).bit_length()-1)
        for length in range(7):
            possible = any(i+a<=left and m-i+length-a<=right
                           for i,a in product(range(1,m), range(length+1)))
            assert possible == (length<=1)
    # A and BBB can disappear, so B and BB both fail home and only B hits the new set.
    assert [(b%3==0,b%3<=1) for b in (1,2)]==[(False,True),(False,False)]
