"""Record each attempted check in a distinct file, including parallel kernel jobs."""
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess

CHECKS = {
    "admissions": "Source scan for sorry, sorryAx, admit and admitAx",
    "axiom_source": "Source scan for new axioms and constants",
    "shortcuts": "Source scan for prohibited shortcuts and unsafe constructs",
    "inventory": "Source hashes, imports and inventory",
    "snapshot": "Proof input manifest",
    "dependencies": "Isolated project and dependency setup",
    "version": "Pinned Lean toolchain",
    "build": "Clean build of every article module",
    "build_axioms": "Build-time axiom reports",
    "diagnostics": "Build diagnostics and admissions",
    "objects": "Compiled objects, lockfile and dependency revisions",
    "controls": "Positive and negative controls",
}
for group in ("core", "reader"):
    CHECKS.update({
        group+"_index": group+" index and required targets",
        group+"_audit": group+" declaration audit, foundations and unsafe dependencies",
        group+"_coverage": group+" indexed declaration coverage",
        group+"_axioms": group+" Lean statements and permitted axiom dependencies",
        group+"_replay": group+" fresh kernel replay",
    })
CHECKS["final"] = "Final object and dependency integrity"
CHECKS["inputs"] = "Unchanged proof inputs"
SOURCE = tuple(CHECKS)[:4]
LOGS = {"version": "version.log", "build": "build.log", "controls": "controls.log"}
for group in ("core", "reader"):
    for check, filename in [("audit","audit"),("axioms","statements"),("replay","replay")]:
        LOGS[group+"_"+check] = f"{group}/{filename}.log"


def reason(exc):
    if isinstance(exc, subprocess.CalledProcessError) and exc.output:
        return str(exc.output).strip()[:600]
    return " ".join(str(exc).split())[:650] or type(exc).__name__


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

    def record(status, detail):
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps({"status": status, "reason": detail}) + "\n")
        tmp.replace(path)

    record("RUNNING", "interrupted before a result was recorded")
    notes = []
    try:
        yield notes
    except BaseException as exc:
        record("FAIL", reason(exc))
        raise
    else:
        record("PASS", " ".join(notes))


def preflight(run, core):
    """Classify forbidden tokens independently of the pinned source hashes."""
    files = [(p, p.read_text()) for p in core.PROJECT.rglob("*.lean")
             if ".lake" not in p.parts and not p.is_symlink()]
    errors = {key: [] for key in SOURCE[:3]}
    for path, text in files:
        for match in core.BANNED.finditer(text):
            word = match.group()
            if word in {"sorry","admit","sorryAx","admitAx"}:
                key = "admissions"
            elif word in {"axiom","constant"}:
                key = "axiom_source"
            else:
                key = "shortcuts"
            line = text.count("\n", 0, match.start()) + 1
            errors[key].append(f"{word} in {path.relative_to(core.PROJECT)} line {line}")
    for key, hits in errors.items():
        with measure(run, key) as detail:
            core.require(files, "No article sources")
            core.require(not hits, ", ".join(hits[:3]))
            detail.append(f"{len(files)} files scanned")
    with measure(run, "inventory") as detail:
        files = core.source_inventory()
        detail.append(f"{len(files)} modules")
    return files
