"""Cross-check exact tables in memory. Run from any working directory with --native DIR."""
from pathlib import Path
import argparse
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"
TABLES = {
    "review": ("patterns", "children"),
    "places": ("oneplace", "rootlist", "polynomials", "simultaneous"),
    "transfer": ("records", "cover", "tests", "comparisons"),
}


def validate(native):
    for program, names in TABLES.items():
        binary = native / program
        for name in names:
            raw = subprocess.check_output([binary, name], cwd=DATA)
            if raw != (DATA / f"{name}.csv").read_bytes():
                raise ValueError(f"{program} disagrees with {name}.csv")
            print(f"Matched {name}: {len(raw.splitlines())-1} rows.", flush=True)
        if program == "review":
            subprocess.run([binary, "verify"], cwd=DATA, check=True)
        subprocess.run([sys.executable, "-IB", HERE / f"{program}.py"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, required=True)
    validate(parser.parse_args().native.resolve())
