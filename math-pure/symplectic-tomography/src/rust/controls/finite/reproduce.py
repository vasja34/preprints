"""Check independent vector addition and the half-step search against the fixtures."""
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CACHE = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "absolute-shtuka"
TARGET = Path(os.environ.get("CARGO_TARGET_DIR", CACHE / HERE.parents[3].name / "cargo"))
CMD = ["cargo", "run", "--quiet", "--release", "--locked", "--offline",
       "--manifest-path", str(HERE.parents[1] / "Cargo.toml"), "--target-dir", str(TARGET),
       "--bin", "walk-search", "--"]

tables = HERE.parents[3] / "visualizations"
for table in ("four", "ties"):
    actual = subprocess.check_output([*CMD, table])
    if actual != (tables / (table + ".csv")).read_bytes():
        raise ValueError(f"Exhaustive control disagrees for {table}")
    print(table, len(actual.splitlines()) - 1, "matching rows")
for args in ([], ["unknown"], ["four", "extra"]):
    if subprocess.run([*CMD, *args], capture_output=True).returncode != 2:
        raise ValueError(f"Expected rejection of {args}")
