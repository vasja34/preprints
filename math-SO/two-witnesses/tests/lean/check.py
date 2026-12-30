"""Build one Lean project and independently replay both proof closures."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/lean"))
import verify as core
from progress import measure, preflight


def digests():
    sources = []
    for sub in ("src/lean", "tests/lean"):
        for folder, dirs, files in os.walk(ROOT / sub):
            dirs[:] = [d for d in dirs if d not in {".lake", "verified"}]
            sources.extend(Path(folder) / name for name in files
                           if Path(name).suffix in {".lean", ".toml", ".json", ".py", ".tsv"})
    sources += [core.PROJECT / name for name in ("lean-toolchain", "results.csv")]
    sources += [ROOT / "src/verify_results.sh", ROOT / "src/formal_report.py"]
    return "".join(f"{core.sha(p)}  {p.relative_to(ROOT)}\n" for p in sorted(sources))


def dependencies(work):
    lock = json.loads((work / "lake-manifest.json").read_text())
    core.require(lock["packages"] == [], "No external Lake packages are expected")
    core.require(not (work / ".lake").exists(), "Build cache found in the isolated copy")
    return "No external packages, only the pinned Lean distribution"


def main(dest, cache):
    dest.mkdir(parents=True)
    if not (dest.parent / "checks/inventory.json").exists():
        preflight(dest.parent, core)
    with measure(dest.parent, 'snapshot') as note:
        snapshot = digests()
        (dest / "proof-inputs.sha256").write_text(snapshot)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN", "LEAN_OPTS"):
        os.environ.pop(key, None)
    os.environ.setdefault("LEAN_NUM_THREADS", "5")
    env = os.environ.copy()
    workers = 2 if env.get("SHTUKA_PARALLEL", "0") == "1" else 1
    cache.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(prefix="clean-", dir=dest) as tmp:
        work = Path(tmp) / "lean"
        with measure(dest.parent, 'dependencies') as note:
            files = core.source_inventory()
            shutil.copytree(core.PROJECT, work, ignore=shutil.ignore_patterns(".lake"))
            note.append(dependencies(work))
        core.build(work, dest, files, env)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            jobs = [pool.submit(core.replay, work, dest, files, env, root)
                    for root in ("Splitting", "Splitting.All")]
            for job in jobs:
                job.result()
        with measure(dest.parent, 'final') as note:
            core.validate_build(work, dest, files)
    with measure(dest.parent, 'inputs') as note:
        core.require(snapshot == digests(), "Proof inputs changed during the run")
    print("One clean build, two audits and both fresh kernel replays passed.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve() / "lean", Path(sys.argv[2]).resolve())
