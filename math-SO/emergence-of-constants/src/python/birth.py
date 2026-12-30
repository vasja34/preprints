"""Rebuild the shared-purse examples using only integer arithmetic and the paper's recurrence."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/python"))
from reference import power_sum, bracket, window

LENGTHS = (*range(1, 11), 12, 16, 24, 32, 48, 64, 96, 128)


def split_histogram(total):
    """u=a-b and v=a+b must have equal parity. Keep just one zero, the origin."""
    h = [1] + [0] * total
    for u in range(1, total + 1):
        for v in range(1 if u % 2 else 2, total // u + 1, 2):
            h[u*v] += 4
    return h


def entry(k, split):
    h = split_histogram(k*k) if split else window(0, 1, k)[-1]
    a = sum(h)
    b = power_sum(h, k)
    # Strings preserve the full integers in every JS engine.
    return [a, str(b), bracket(a, b, k, 10**6)]


def source():
    rows = [[k, entry(k, False), entry(k, True)] for k in LENGTHS]
    return "const birthCounts = " + json.dumps(rows, separators=(",", ":")) + ";\n"


if __name__ == "__main__":
    path = ROOT / "visualizations/counts.js"
    if sys.argv[1:] == ["--write"]:
        path.write_text(source())
    elif len(sys.argv) != 1:
        raise SystemExit("Use no arguments to verify or --write to regenerate.")
    elif path.read_text() != source():
        raise SystemExit("Shared budget count drift")
    print(f"Verified {len(LENGTHS)} lengths under both signs.")
