"""Record each attempted check in a distinct file, including parallel kernel jobs."""
from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

CHECKS = {
    "read": "Read Lean source files",
    "admissions": "Source scan for sorry, sorryAx, admit and admitAx",
    "axiom_source": "Source scan for new axioms and constants",
    "shortcuts": "Source scan for native_decide, decide +native, trustCompiler and other shortcuts",
    "safety": "Source scan for unsafe and partial definitions",
    "inventory": "Source hashes, imports and inventory",
    "snapshot": "Proof input manifest",
    "dependencies": "Isolated project and dependency setup",
    "version": "Pinned Lean toolchain",
    "build": "Clean build of every article module",
    "build_axioms": "Build-time axiom reports",
    "diagnostics": "Build diagnostics and admissions",
    "objects": "Compiled objects, lockfile and dependency revisions",
    "controls": "Positive and negative controls of the verifier",
}
for group in ("core", "reader"):
    CHECKS.update({
        group+"_index": group+" index and required targets",
        group+"_audit": group+" transitive proof dependencies, no extra axioms, sorryAx, unsafe or partial dependencies",
        group+"_coverage": group+" indexed declaration coverage",
        group+"_axioms": group+" individual axiom reports for every indexed declaration",
        group+"_replay": group+" fresh Lean kernel replay",
    })
CHECKS["final"] = "Final object and dependency integrity"
CHECKS["inputs"] = "Unchanged proof inputs"
SOURCE = ("read", "admissions", "axiom_source", "shortcuts", "safety", "inventory")
LOGS = {"version": "version.log", "build": "build.log", "controls": "controls.log"}
for group in ("core", "reader"):
    for check, filename in [("audit","audit"),("axioms","statements"),("replay","replay")]:
        LOGS[group+"_"+check] = f"{group}/{filename}.log"

ARTIFACTS = {key: [name] for key, name in LOGS.items()}
ARTIFACTS.update(snapshot=["proof-inputs.sha256"], build_axioms=["build.log"],
                 diagnostics=["build.log", "diagnostics.tsv"], objects=["revisions.tsv"],
                 final=["revisions.tsv"], inputs=["proof-inputs.sha256"])
for group in ("core", "reader"):
    ARTIFACTS[group+"_audit"].extend([group+"/modules.txt", group+"/declarations.tsv"])
    ARTIFACTS[group+"_coverage"] = [group+"/declarations.tsv"]
    ARTIFACTS[group+"_axioms"].append(group+"/axioms.tsv")


def input_manifest():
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


def fingerprints(run, key):
    if key == "inventory":
        return {"inputs": sha256(input_manifest().encode()).hexdigest()}
    return {name: sha256((run/"lean"/name).read_bytes()).hexdigest() for name in ARTIFACTS.get(key, [])}


def reason(exc):
    message = f"{type(exc).__name__}: {exc}"
    if isinstance(exc, subprocess.CalledProcessError) and exc.output:
        message += " " + str(exc.output)
    return " ".join(message.split())[:800]


@contextmanager
def measure(run, key):
    """Publish PASS only on normal return. An interrupted operation stays incomplete."""
    if run is None:
        yield []
        return
    if key not in CHECKS:
        raise ValueError(key)
    folder = Path(run) / "checks"
    folder.mkdir(exist_ok=True)
    path = folder / (key + ".json")
    if path.exists():
        raise ValueError(f"Duplicate check {key}")

    def record(status, detail, artifacts=None):
        data = {"run": run.name, "key": key, "status": status,
                "reason": detail, "artifacts": artifacts or {}}
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(data, sort_keys=True) + "\n")
        tmp.replace(path)
        if status != "RUNNING":
            path.with_suffix(".sha256").write_text(sha256(path.read_bytes()).hexdigest() + "\n")

    record("RUNNING", "interrupted before a result was recorded")
    notes = []
    try:
        yield notes
        artifacts = fingerprints(run, key)
    except BaseException as exc:
        record("FAIL", reason(exc))
        raise
    else:
        record("PASS", " ".join(notes), artifacts)


def preflight(run, core):
    """Classify forbidden tokens independently of the pinned source hashes."""
    with measure(run, "read") as note:
        files = []
        for p in sorted(core.PROJECT.rglob("*.lean")):
            if ".lake" in p.parts or p.is_symlink():
                continue
            try:
                files.append((p, p.read_text()))
            except (OSError, UnicodeError) as exc:
                raise ValueError(f"Cannot read {p}: {exc}") from exc
        core.require(files, "No article sources")
        note.append(f"{len(files)} files")
    errors = {key: [] for key in SOURCE[1:-1]}
    for path, text in files:
        for match in core.BANNED.finditer(text):
            word = match.group()
            if word in {"sorry","admit","sorryAx","admitAx"}:
                key = "admissions"
            elif word in {"axiom","constant"}:
                key = "axiom_source"
            elif word in {"unsafe", "partial"}:
                key = "safety"
            else:
                key = "shortcuts"
            line = text.count("\n", 0, match.start()) + 1
            errors[key].append(f"{word} in {path.relative_to(core.PROJECT)} line {line}")
    failures = []
    for key, hits in errors.items():
        try:
            with measure(run, key) as detail:
                core.require(files, "No article sources")
                core.require(not hits, ", ".join(hits[:3]))
                detail.append(f"{len(files)} files scanned")
        except ValueError as exc:
            failures.append(str(exc))
    core.require(not failures, " | ".join(failures))
    with measure(run, "inventory") as detail:
        files = core.source_inventory()
        detail.append(f"{len(files)} modules")
    return files
