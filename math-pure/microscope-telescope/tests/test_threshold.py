"""Compare entire image tables from independently assigned nested planes."""
import csv
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import io
import os
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/python"))
import reference as r  # noqa: E402
import flags  # noqa: E402

MASSES = tuple(map(F, ("1/16", "1/8", "1/5", "7/30", "1/4", "1/3", "2/5", "1/2", "233/1000", "117/500")))


@pytest.mark.parametrize("mode,expected_digest", [
    ("--critical", "27c27327fc02070bf6631d4ec34f12cd2ad843fa1877033f350d7b9be47818fa"),
    ("--nested", "69cfd883215e43a28b771876666d0c076d16ffe84f1c15d9dba302012ae07ae8"),
])
def test_full_two_level_table(mode, expected_digest):
    target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT/"src/rust/target"))
    binary = target/"release/microscope-telescope-controls"
    data = subprocess.check_output([binary, mode])
    tables = {p: flags.ranks(p, flags.flags(p)) for p in MASSES}
    seen = set()
    for row in csv.DictReader(io.StringIO(data.decode("ascii")), delimiter="\t"):
        p, h, d = F(row["p"]), int(row["h"]), int(row["D"])
        addr = r.Address(row["panel"].strip("-"), *(int(row[k]) for k in ("k", "i", "j")))
        if mode == "--nested":
            assert d == 864*p.denominator**4
            names = "join H1 H2 H1X H1Y H1Z H2X H2Y H2Z".split()
            actual = [F(int(row[k]),d) for k in names]
            assert actual == [F(5,6),F(1,3),F(2,3)]+[F(5,18)]*3+[F(4,9)]*3
            assert F(int(row["H2Xp"])-int(row["H1Xp"]),d) == p/3
        else:
            assert d == 72*p.denominator**3
        assert (p, h, addr) not in seen
        seen.add((p, h, addr))
        values = [F(int(row[k]), d) for k in ("A0", "Ap", "B0", "Bp")]
        assert values == [flags.survival(tables[p], h, addr, channel, raised)
                          for channel in "AB" for raised in (False, True)], row
        a0, ap, b0, bp = values
        ab, ba = ap+b0, bp+a0
        gap = flags.parameters(p)[1]
        if addr != r.key(h):
            assert a0 == b0 and ap == bp and ab == ba
        else:
            assert a0-b0 == F(1, 24) and ba-ab == gap
            common = (ab+ba)/2
            assert common-ab == ba-common == gap/2
            # The very same adversary hides any position for any mask.
            assert a0-b0-gap/2 == ap-bp+gap/2
            assert flags.parameters(p, gap/2)[2] is False
            if gap:
                assert flags.parameters(p, gap/2-F(1, 10**20))[2] is True
        if p == F(1, 4) and addr == r.key(h):
            assert h-ab == h-ba == F(35, 192)
    assert seen == {(p, h, a) for p in MASSES for h in (2, 3) for a in r.addresses(h)}
    assert len(seen) == 5100
    assert sha256(data).hexdigest() == expected_digest
    assert subprocess.run([binary, "--unknown"], capture_output=True).returncode == 2


def test_mixed_products_and_free_triple():
    for p in map(F, ("1/10000", "1/8", "1/5", "233/1000", "1/4", "1/3")):
        for t in (F(), p*p/3, p*p):
            w = flags.flags(p, t)
            table = flags.ranks(p, w)
            assert table["B", True, "XYZ"] == t
            assert table["B", False, "XYZ"] == F(1, 6)
            pairs = list(flags.paired_axes(flags.axes(p, w)))
            assert all(a[1] == b[1] and all(bool(a[i]) != bool(b[i]) for i in (0, 2, 3))
                       for a, b, _ in pairs)
            for i, j in combinations(range(4), 2):
                for u, v in product(range(2), repeat=2):
                    value = sum(weight for a, b, weight in pairs for x in (a, b)
                                if x[i] > u and x[j] > v)
                    assert value == (p if u else F(1, 2)) * (p if v else F(1, 2))


def test_open_radius_and_critical_mass():
    assert flags.parameters(F(233,1000))[2] and not flags.parameters(F(234,1000))[2]
    assert flags.parameters(F(1,8), F(43,3072)) == (F(1,64), F(43,1536), False)
    for p in (F(0), F(-1,8), F(51,100)):
        with pytest.raises(ValueError):
            flags.parameters(p)
    with pytest.raises(ValueError):
        flags.parameters(F(1,8), F(-1,1000))
    for p, t in ((F(1,4), F(1,8)), (F(1,4), F(-1,32)), (F(2,5), F(0))):
        with pytest.raises(ValueError):
            flags.flags(p, t)
    w = flags.flags(F(1,8))
    w[2,2,2] += F(1,6000)
    with pytest.raises(ValueError, match="axis total"):
        flags.axes(F(1,8), w)
    w = flags.flags(F(1,8))
    data = flags.axes(F(1,8), w)
    data[next(iter(data))] += F(1,6000)
    with pytest.raises(ValueError, match="unpaired"):
        list(flags.paired_axes(data))
