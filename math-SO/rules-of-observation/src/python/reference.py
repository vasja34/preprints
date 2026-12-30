"""Recompute every fixture with two programs and keep the two actual streams."""
from hashlib import sha256
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import planning
import readings

CONTROLS = {f.__name__: f for f in (
    planning.capacity, planning.signed, planning.stages, readings.probe, readings.menus,
    planning.plans, readings.bags, readings.ground, readings.turns)}


def render(f):
    rows = f()
    return (next(rows) + "\n" + "".join(",".join(map(str, r)) + "\n" for r in rows)).encode("ascii")


def compare(name, expected, stream, origin):
    if expected != stream:
        for n, (x, y) in enumerate(zip(expected.splitlines(), stream.splitlines()), 1):
            if x != y:
                raise ValueError(f"{name}/{origin}, line {n}: archived {x!r}, recomputed {y!r}")
        raise ValueError(f"{name}/{origin}: byte length or line endings differ")


def check(run, binary):
    out = run / "controls"
    out.mkdir()
    rows = ["table\tentries\tfixture_sha256\tpython_sha256\trust_sha256"]
    for name, f in CONTROLS.items():
        fixture = (ROOT / "src/data" / (name+".csv")).read_bytes()
        python = render(f)
        rust = subprocess.check_output([binary, name], timeout=120)
        for label, data in (("python", python), ("rust", rust)):
            (out / f"{name}.{label}.csv").write_bytes(data)
            compare(name, fixture, data, label)
        n = fixture.count(b"\n") - 1
        rows.append("\t".join([name, str(n)] + [sha256(v).hexdigest() for v in (fixture, python, rust)]))
        print(f"{name}: {n} exact rows")
    (run/"controls.tsv").write_text("\n".join(rows)+"\n")


def component(value):
    if not re.fullmatch(r"\+?[0-9]+", value):
        raise argparse.ArgumentTypeError("expected a nonnegative decimal integer in ASCII")
    # Bound the conversion work, allowing arbitrary leading zeros as in the native reader.
    normalized = value.lstrip("+0") or "0"
    if len(normalized) > 2:
        raise argparse.ArgumentTypeError("outside the control domain")
    return int(normalized)


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    args.add_argument("--plan", type=component, nargs=4, metavar=("M", "C", "K", "T"),
                      help="show one plan without building any files")
    values = args.parse_args()
    if values.plan is not None:
        try:
            row = planning.plan(*values.plan)
            print(next(planning.plans()))
            print(",".join(map(str, row)))
        except ValueError as exc:
            args.error(str(exc))
    else:
        if not {"SHTUKA_RUN", "CARGO_TARGET_DIR"} <= os.environ.keys():
            args.error("run bash src/verify_results.sh --quick or give --plan M C K T")
        check(Path(os.environ["SHTUKA_RUN"]),
              Path(os.environ["CARGO_TARGET_DIR"])/"release/rules-of-observation-controls")
