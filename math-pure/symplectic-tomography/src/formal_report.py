"""Validate the evidence of this driver's completed proof stage before reporting success."""
import csv
from hashlib import sha256
from pathlib import Path
import sys

ARTICLE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ARTICLE / "tests/lean"))
import check
import verify

require = verify.require


def verify_logs(folder, names):
    entries = [line.split("\t") for line in (folder / "exits.tsv").read_text().splitlines()]
    require([row[0] for row in entries] == names, f"Missing or repeated log in {folder}")
    for name, code, digest in entries:
        require(code == "0" and digest == verify.sha(folder / name), f"Invalid exit or log: {name}")


def targets(folder, root, expected):
    verify_logs(folder, ["audit.log", "statements.log", "replay.log"])
    require(f"replaying {root} with --fresh" in (folder / "replay.log").read_text(),
            f"No fresh replay for {root}")
    with (folder / "axioms.tsv").open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    require(expected and len(rows) == len(expected) and
            {r["declaration"]: r["kind"] for r in rows} == expected, f"Index mismatch in {root}")
    printed = verify.axiom_reports((folder / "statements.log").read_text())
    require([(r["declaration"], r["axioms"]) for r in rows] == printed,
            f"Axiom table differs from Lean output in {root}")
    return len(rows)


QUICK_STAGES = ['sources', 'python', 'dashboard', 'rust', 'finite', 'certificates', 'tables', 'inverse', 'reconstruction', 'tests']

import json
from progress import CHECKS, SOURCE, LOGS, reason


def evidence(run, key):
    record = json.loads((run / "checks" / (key + ".json")).read_text())
    status, detail = record["status"], record["reason"]
    require(status in ("PASS", "FAIL") and isinstance(detail, str),
            f"Incomplete or invalid check ({status})")
    if status == "FAIL":
        return status, detail or "No diagnostic recorded"
    lean = run / "lean"
    if key in LOGS:
        log = lean / LOGS[key]
        entries = [s.split("\t") for s in (log.parent / "exits.tsv").read_text().splitlines()]
        matches = [row for row in entries if row and row[0] == log.name]
        require(matches == [[log.name, "0", verify.sha(log)]],
                f"Missing, duplicate, failed or changed command log {LOGS[key]}")
        if key == "controls":
            require("Positive control passed. All bad cases were rejected." in log.read_text(),
                    "Incomplete negative controls")
        if key == "version":
            pin = (ARTICLE / "src/lean/lean-toolchain").read_text().strip().split(":v")[-1]
            require(f"version {pin}," in log.read_text(), "Wrong Lean version")
    if key == "snapshot":
        manifest = (lean / "proof-inputs.sha256").read_text()
        require(manifest == check.digests(), "Proof input drift")
        detail = "lean/proof-inputs.sha256 " + sha256(manifest.encode()).hexdigest()
    return status, detail


def report(run, mode, rc):
    quick = mode == "quick"
    lines = ["FORMAL VERIFICATION REPORT", f"Article {ARTICLE.name} | Run {run.name} | Mode {mode}",
             "Permitted foundations: " + ", ".join(sorted(verify.APPROVED))]
    failures = []

    def row(status, label, detail):
        if status == "FAIL":
            failures.append(label)
        lines.append(f"[{status}] {label} — {detail}")

    try:
        with (run / "stages.tsv").open() as src:
            stages = list(csv.DictReader(src, delimiter="\t"))
        plan = [] if mode == "lean" else QUICK_STAGES
        if not quick:
            plan = plan + ["proofs"]
        observed = [s["stage"] for s in stages]
        require(observed == plan[:len(observed)], "Unexpected or duplicate driver stages")
        for stage in stages:
            name, status = stage["stage"], stage["status"]
            log = run / (name + ".log")
            require(status in ("PASS", "FAIL") and log.is_file(), f"Invalid status or missing {log.name}")
            detail = log.name
            if status == "FAIL":
                tail = [s.strip() for s in log.read_text(errors="replace").splitlines() if s.strip()]
                detail += " | " + (" ".join(tail[-2:])[-700:] or f"exit {rc}, no diagnostic")
            row(status, "Command " + name, detail)
        if failures:
            for name in plan[len(observed):]:
                row("SKIP", "Command " + name, "stopped on " + failures[0])
        if rc and not failures:
            raise ValueError(f"Driver stopped with exit {rc} during {next(iter(plan[len(observed):]), 'shutdown')}")
        if not rc:
            require(observed == plan, "Driver stages incomplete")
    except Exception as exc:
        row("FAIL", "Driver evidence", reason(exc))

    required = SOURCE if quick else tuple(CHECKS)
    results = {}
    for key in required:
        if (run / "checks" / (key + ".json")).exists():
            try:
                results[key] = evidence(run, key)
            except Exception as exc:
                results[key] = "FAIL", reason(exc)
    stopped = next((key for key, value in results.items() if value[0] == "FAIL"),
                   next(iter(failures), ""))
    for key, label in CHECKS.items():
        if key not in required:
            row("SKIP", label, "--quick excludes Lean compilation and proof checks")
        elif key in results:
            status, detail = results[key]
            path = f"checks/{key}.json"
            if key in LOGS and (run / "lean" / LOGS[key]).exists():
                path += ", lean/" + LOGS[key]
            row(status, label, (detail + " | " if detail else "") + path)
        elif rc and stopped:
            row("SKIP", label, f"not started, run stopped on {stopped}")
        else:
            row("FAIL", label, f"missing required checks/{key}.json")

    label = "Cross-check nine exits, both axiom tables and proof completion"
    if quick or failures:
        row("SKIP", label, "--quick" if quick else "incomplete evidence after " + failures[0])
    else:
        try:
            lean = run / "lean"
            verify_logs(lean, ["version.log", "build.log", "controls.log"])
            require((run / "proofs.log").read_text().splitlines()[-1:] ==
                    ["One clean build, two audits and both fresh kernel replays passed."],
                    "Missing proof completion record")
            with (ARTICLE / "src/lean/results.csv").open() as src:
                index = list(csv.DictReader(src))
            roots = sorted({r["audit_target"] for r in index})
            require(len(roots) == 2 and roots[1] == roots[0] + ".All", "Unexpected proof roots")
            counts = []
            for group, root in zip(("core", "reader"), roots, strict=True):
                expected = {r["lean_declaration"]: r["kind"] for r in index if r["audit_target"] == root}
                size = targets(lean / group, root, expected)
                counts.append(f"{root} ({size}, lean/{group}/axioms.tsv)")
            count = len({r["lean_declaration"] for r in index})
            row("PASS", label, ", ".join(counts) + f" | {count} declarations, {len(index)} references")
        except Exception as exc:
            row("FAIL", label, reason(exc))
    lines.append("Source scans alone cannot verify proofs. Matching formal statements to the paper requires review.")
    outcome = "FAILED" if failures or rc else "SKIPPED (--quick)" if quick else "PASSED"
    lines.append("FORMAL VERIFICATION " + outcome)
    return "\n".join(lines) + "\n", int(bool(failures or rc))


if __name__ == "__main__":
    run = Path(sys.argv[1])
    text, code = report(run, sys.argv[2], int(sys.argv[3]))
    path = run / "formal-verification.txt"
    tmp = path.with_suffix(".tmp")
    tmp.write_text(text)
    tmp.replace(path)
    print(text, end="")
    print(f"Formal report: {path}")
    sys.exit(code)
