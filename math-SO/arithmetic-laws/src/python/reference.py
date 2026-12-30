"""Reproduce the tables by two routes. The single-instance commands only print."""

import os
import re
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import arity
import pricing
import readings
import sheets

CONTROLS = {
    f.__name__: f
    for f in (
        sheets.levels,
        sheets.tables,
        sheets.lifts,
        arity.marked,
        arity.rules,
        readings.spectrum,
        readings.inclusion,
        readings.commutators,
        readings.collisions,
        sheets.five,
        sheets.laws,
        readings.indices,
        readings.grid,
        readings.squares,
        pricing.decisions,
    )
}


def render(g):
    header = next(g)
    return (header + "\n" + "".join(",".join(map(str, row)) + "\n" for row in g)).encode("ascii")


def compare(name, expected, stream, origin):
    if expected != stream:
        for n, (x, y) in enumerate(zip(expected.splitlines(), stream.splitlines()), 1):
            if x != y:
                raise ValueError(f"{name}/{origin}, line {n}: stored {x!r}, recomputed {y!r}")
        raise ValueError(f"{name}/{origin}: different length or line endings")


def check(run, binary):
    out = run / "controls"
    out.mkdir()
    rows = ["table\tentries\tfixture_sha256\tpython_sha256\trust_sha256"]
    for name, f in CONTROLS.items():
        fixture = (ROOT / "src/data" / (name + ".csv")).read_bytes()
        python = render(f())
        rust = subprocess.check_output([binary, name], timeout=120)
        for label, data in (("python", python), ("rust", rust)):
            (out / f"{name}.{label}.csv").write_bytes(data)
            compare(name, fixture, data, label)
        n = fixture.count(b"\n") - 1
        rows.append(
            "\t".join([name, str(n)] + [sha256(v).hexdigest() for v in (fixture, python, rust)])
        )
        print(f"{name}: {n} exact rows")
    (run / "controls.tsv").write_text("\n".join(rows) + "\n")


RANGE = "Expected integers in the documented domain"


def number(word):
    if not re.fullmatch(r"[+-]?[0-9]+", word):
        raise ValueError(RANGE)
    digits = word.lstrip("+-0") or "0"
    if len(digits) > 3 or int(digits) > 256:
        raise ValueError(RANGE)
    return int(digits) * (-1 if word.startswith("-") else 1)


def single(name, *args):
    if name in CONTROLS and not args:
        return render(CONTROLS[name]())
    arities = {"--cost": 4, "--lift": 5, "--inspect": 5, "--choose": 3}
    if arities.get(name) != len(args):
        raise ValueError(
            "Choose a table, --choose M T N, --lift M A B C D, --inspect M A B C D or --cost M T N H"
        )
    m, *params = map(number, args)
    if not 0 <= m <= 48:
        raise ValueError(RANGE)
    if name in ("--lift", "--inspect"):
        if not sheets.member(params[2], m):
            raise ValueError("The action does not preserve the mark")
        if name == "--lift":
            return render(sheets.make(m).details(params))
        return render(readings.inspect(m, params))
    t, n = params[:2]
    if t * t >= 4 * n:
        raise ValueError(RANGE)
    roots = (
        readings.points(m, 4 * n - t * t)
        if t in (0, 1)
        else [s for s in range(m) if ((2 * s - t) ** 2 + 4 * n - t * t) % (4 * m) == 0]
    )
    if name == "--choose":
        if not roots:
            return b"No admissible action\n"
        r = roots[0]
        return render(sheets.make(m).details([r, -1, n - r * (t - r), t - r]))
    if m == 0 or not 1 <= params[-1] <= 16:
        raise ValueError(RANGE)
    if not roots:
        raise ValueError("Empty promise")
    return render(pricing.decisions((m, *params)))


if __name__ == "__main__":
    if sys.argv[1:]:
        try:
            sys.stdout.buffer.write(single(*sys.argv[1:]))
        except (ValueError, ArithmeticError) as e:
            print(e, file=sys.stderr)
            sys.exit(2)
    else:
        if not {"SHTUKA_RUN", "CARGO_TARGET_DIR"} <= os.environ.keys():
            sys.exit("Use bash src/verify_results.sh --quick or give a single-instance command")
        check(
            Path(os.environ["SHTUKA_RUN"]),
            Path(os.environ["CARGO_TARGET_DIR"]) / "release/arithmetic-laws-controls",
        )
