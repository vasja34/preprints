"""Run from any directory. Reconstruct rules in scratch space and compare exact readouts."""
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIX = ROOT / "tests/fixtures"
sys.path.insert(0, str(HERE))
from readback import smith, inv

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def loop(second):
    """Assemble two disjoint literal boxes, closing only their two open slots."""
    blocks = {}
    for line in (FIX / "circuits.txt").read_text().splitlines():
        name, out, *rows = line.split()
        if name in ("pass", second):
            blocks[name] = int(out), rows
    (a, x), (b, y) = blocks["pass"], blocks[second]
    triples = []
    for offset, incoming, box in [(0, b + len(x), x), (len(x), a, y)]:
        for row in box:
            triples.append([offset + i if i < len(box) else incoming for i in map(int, row)])
    n = len(triples)
    assert all(len(set(row)) == 3 for row in triples)
    assert Counter(sum(triples, [])) == Counter({i: 3 for i in range(n)})
    for start in range(n):
        seen = {start}
        for _ in range(n):
            seen |= {c for p in seen for c in triples[p]}
        assert len(seen) == n
    matrix = [[row.count(j) - int(i == j) for j in range(n)] for i, row in enumerate(triples)]
    factors, left = smith(matrix)
    group, quotient = inv(matrix), inv(matrix + left[len(factors):])
    if second == "neg":
        assert group == quotient == (0, [2])
    else:
        assert group == (1, [])
        assert quotient == ((1, []) if second == "pass" else (0, [2]))
    print("PASS loop", second, n, group, quotient, ["".join(map(str, row)) for row in triples])


def raw(m):
    """Solve triangular equations in the order of the unknowns B(i+1), A(i+2)."""
    def end(x, z, y):
        a, b = {0: x, 1: z}, {-1: y, 0: z}
        for i in range(m):
            b[i+1] = a[i] - a[i+1] - b[i]
            a[i+2] = b[i] - b[i-1] - a[i+1]
        return a[m], b[m-1]
    return end


def cases():
    for name in ("pass", "plus", "minus", "neg"):
        loop(name)
    assert raw(3)(1, 1, 7)[0] == 5 and raw(2)(3, 1, 7)[0] == -7
    a0, a, b0, b = 1, 41, 0, -56
    for k in range(1, 65):
        end = raw(8*k)
        for x, z in ((1, 0), (0, 1), (3, 1), (-5, -3)):
            y = a*x + 2*b*z
            assert end(x, z, 0)[0] == end(x, z, 1)[0] == y
            assert end(x, z, y)[1] == a*y
            assert a*y + (1-a*a-2*a*b)*z == a*a*(x-z)+z
        a0, a, b0, b = a, 194*a-a0, b, 194*b-b0
    print("PASS raw strips k=1..64, failed closures m=2,3")


def main():
    cases()
    if sys.argv[1:] == ["--example"]:
        return
    if sys.argv[1:]:
        raise SystemExit("Only --example is supported")
    target = Path(os.environ["CARGO_TARGET_DIR"]) if "CARGO_TARGET_DIR" in os.environ else None
    with TemporaryDirectory(dir=os.environ.get("SHTUKA_RUN")) as d:
        if target is None:
            target = Path(d) / "build"
            subprocess.run(["cargo", "build", "--release", "--offline", "--locked",
                            "--target-dir", target], cwd=ROOT / "src/rust", check=True)
        for command in ([sys.executable, "-IB", HERE / "construct.py"],
                        [target / "release/ternary-cost-controls"],
                        [sys.executable, "-IB", HERE / "readback.py"]):
            subprocess.run(command, cwd=d, check=True)
        for filename in ("targets.csv", "regular_read.csv", "degree.csv", "components.csv"):
            assert (Path(d) / filename).read_bytes() == (FIX / filename).read_bytes(), filename
            print("PASS exact file", filename)


if __name__ == "__main__":
    main()
