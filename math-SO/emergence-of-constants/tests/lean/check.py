"""Build one Lean project and independently replay both proof closures."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/lean"))
import verify as core
from progress import measure, preflight


def digests():
    """Enumerate the same inputs for quick, formal-only and full receipts."""
    root = Path(__file__).resolve().parents[2]
    sources = []
    for sub in ("src/lean", "tests/lean"):
        for folder, dirs, files in os.walk(root / sub):
            dirs[:] = [d for d in dirs if d not in {".lake", "verified"}]
            sources.extend(Path(folder)/n for n in files
                           if Path(n).suffix in {".lean", ".toml", ".json", ".py", ".tsv"})
    sources += [root / name for name in ("src/lean/lean-toolchain", "src/lean/results.csv",
                                         "src/formal_report.py", "src/verify_results.sh")]
    return "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root)}\n"
                   for p in sorted(sources))


def dependencies(work, cache):
    lock = work / "lake-manifest.json"
    pinned = json.loads(lock.read_text())
    local = core.PROJECT / pinned["packagesDir"]
    default = local if local.is_dir() else cache / "lean-deps" / sha256(lock.read_bytes()).hexdigest()
    packages = Path(os.environ.get("SHTUKA_PACKAGES", default)).resolve()
    if not packages.is_dir():
        if "SHTUKA_PACKAGES" in os.environ:
            raise RuntimeError(f"Missing SHTUKA_PACKAGES directory {packages}")
        if os.environ.get("SHTUKA_OFFLINE") == "1":
            raise RuntimeError(f"Offline mode requires dependency checkouts in {packages}")
        print("Lake will fetch the locked packages in the cache.")
        packages.mkdir(parents=True)
    pending = []
    for pkg in pinned["packages"]:
        if not (packages / pkg["name"]).exists() and os.environ.get("SHTUKA_OFFLINE") != "1":
            pending.append(pkg["name"])
            continue
        if not (packages / pkg["name"]).is_dir():
            raise RuntimeError(f"Missing dependency {pkg['name']} under {packages}")
        cmd = ["git", "-C", str(packages / pkg["name"])]
        rev = subprocess.check_output(cmd + ["rev-parse", "HEAD"], text=True).strip()
        if rev != pkg["rev"] or subprocess.check_output(cmd + ["status", "--porcelain"]):
            raise RuntimeError("Dependency checkout differs from the lock: " + pkg["name"])
    (work / ".lake").mkdir()
    (work / pinned["packagesDir"]).symlink_to(packages.resolve(), target_is_directory=True)
    print("Dependency directory", packages)
    print("Building all article modules from source.")
    if pending:
        return "Pending Lake download and revision checks for " + ", ".join(pending)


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
            note.append(dependencies(work, cache) or "Pinned checkouts validated")
        core.build(work, dest, files, env)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            jobs = [pool.submit(core.replay, work, dest, files, env, root)
                    for root in ("Observables", "Observables.All")]
            for job in jobs:
                job.result()
        with measure(dest.parent, 'final') as note:
            core.validate_build(work, dest, files)
    with measure(dest.parent, 'inputs') as note:
        core.require(snapshot == digests(), "Proof inputs changed during the run")
    print("One clean build, two audits and both fresh kernel replays passed.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve() / "lean", Path(sys.argv[2]).resolve())
