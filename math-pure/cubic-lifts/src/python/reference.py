"""Rebuild all numerical tables and compare independent algorithms byte for byte."""

import csv
from hashlib import sha256
from io import StringIO
from os import environ
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import certificate
from census import LIB, census, need
import profiles
import tomography as model

DATA = HERE.parents[1] / "tests/data"


def compare(name, columns, rows, native=False):
    out = StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(columns.split())
    writer.writerows(rows)
    data = out.getvalue().encode()
    need(data == (DATA / (name+".csv")).read_bytes(), "Reference differs", name)
    if native:
        program = Path(environ["CARGO_TARGET_DIR"]) / "release/cubic-lifts-controls"
        actual = subprocess.run([program, name], capture_output=True, check=True)
        need(not actual.stderr and actual.stdout == data, "Rust differs", name)
    print(name, len(rows), "rows", sha256(data).hexdigest(), flush=True)


def main():
    pairs, density, cover = census()
    compare("pairs", "p curves failures first_A first_B", pairs, True)
    compare("density", "p minimum attained sum failures", density, True)
    compare("coverage", "p orbits models slots triples", cover)
    files = 0
    for name, primes in certificate.batches():
        need(certificate.module(primes).encode() == (LIB/(name+".lean")).read_bytes(),
             "Regenerated witnesses differ", name)
        files += 1
    need(files == 14, "Certificate batches")
    print("All 14 certificate files regenerated. 83 primes, 42916 orbits, 7008920 smooth models.")
    rows = []
    for row, vector in profiles.projection_trials():
        p, e, m, t, u, A, B = row
        result, _, _, heights, _ = model.decode(p, e, A % p, B % p, m, vector)
        need(result == (A, B) and heights == (t, u), "Recovery from the basis", row)
        rows.append(row)
    compare("lifts", "p e m T U A B", rows)
    compare("examples", "primitive_classes quintic_lifts",
            [(profiles.directions(), profiles.quintic())], True)
    need(profiles.rank_failures() == 3, "Rank cases")
    print("Verified 353212 contact triples, 12 lift trials, 1406 primitive classes at 37,")
    print("161051 quintic lifts and three rank obstructions. Integer comparisons only.")


if __name__ == "__main__":
    main()
