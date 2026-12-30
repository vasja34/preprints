"""Reconcile each operation with its evidence. Never compile or replay from here."""
from contextlib import redirect_stdout
import csv
from functools import cached_property
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import re
import sys
from xml.etree import ElementTree

ARTICLE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ARTICLE / "tests/lean"))
import check
import verify
from progress import ARTIFACTS, CHECKS, LOGS, SOURCE, fingerprints, reason

require = verify.require
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}
CASE_COUNT = 83
CASE_DIGEST = "7c3934710cc1560bc0c5c7803dca898f19f5a85fa0545500dd66bb210342933f"
QUICK_STAGES = ['sources', 'python', 'dashboard', 'rust', 'reference', 'tests']


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "Duplicate evidence field")
    return obj


def table(path, columns):
    fields = columns.split()
    with path.open() as inp:
        rows = csv.reader(inp, delimiter="\t", strict=True)
        require(next(rows, None) == fields, f"Wrong or duplicate columns in {path}")
        for line, values in enumerate(rows, 2):
            require(len(values) == len(fields), f"Wrong field count in {path} line {line}")
            yield dict(zip(fields, values, strict=True))


# Unordered partitions, word controls, class records and detector assignments.
CONTROLS = {
    "capacity": (3520, "f9da10b197ba611d08fc33920e6a1e65d0d401593af2ea8df8a8c6ca40c34e12"),
    "signed": (140, "6611fb352068e0e6b93afd8eece447abbc70c96f259f9acb6293685341fc6719"),
    "stages": (156, "2b8976717b5bcd32b7dadd65dfea4e63fd89a4cd756fb8ec87a01d90a21b05f5"),
    "probe": (3960, "af0d1ed6a50294053a6d97c8b67698ec3b0160e0e9b5aa4588b83de47cc48d6b"),
    "menus": (64, "f987ceab6cecaecf4e85fb610b97688d4ccaefaca68282e5d594942cb8c32932"),
    "plans": (35840, "ed4f192ff5e5646839b194c3098b9a132a0a3374b1b4f8d5f6aaa68c338a03a3"),
    "bags": (600, "4975110515e678a5056a7e9d63a461193cdba9ef59b28777d538489d27e84c58"),
    "ground": (16, "5ff085d36f78ce97fffd7aa81321eda3ad77ac0de3b857d821d71ca5da9e4754"),
    "turns": (330, "7de3ce314d1c61b385e9b25f8e58ab26c44b374e061a36c97ed36e4074970cb2"),
}


def reader_evidence(run):
    """Check a complete pytest summary and both streams on successful test stages."""
    xml = ElementTree.parse(run / "tests.xml").getroot()
    require(xml.tag == "testsuites" and len(xml) == 1 and xml[0].tag == "testsuite",
            "Expected a single suite in tests.xml")
    suite = xml[0]
    cases = suite.findall("testcase")
    require(cases and suite.get("tests") == str(len(cases)) and
            all(suite.get(attr) == "0" for attr in ("skipped", "failures", "errors")) and
            not any(suite.findall(".//" + tag) for tag in ("failure", "error", "skipped")),
            "Missing or unsuccessful cases in tests.xml")
    pairs = {(c.get("classname", ""), c.get("name", "")) for c in cases}
    inventory = ARTICLE / "tests/cases.tsv"
    require(verify.sha(inventory) == CASE_DIGEST, "Changed test inventory in tests/cases.tsv")
    expected = [(r["classname"], r["name"]) for r in table(inventory, "classname name")]
    require(len(cases) == len(suite) == len(pairs) == CASE_COUNT and sorted(pairs) == expected,
            "Unexpected, missing or repeated test in tests.xml compared with tests/cases.tsv")
    summary = (run / "tests.log").read_text().strip().splitlines()[-1]
    require(re.fullmatch(str(len(cases)) + r" passed in [0-9]+(?:\.[0-9]+)?s(?: \([0-9:]+\))?", summary),
            "Pass count mismatch between tests.log and tests.xml")
    rows = list(table(run / "controls.tsv", "table entries fixture_sha256 python_sha256 rust_sha256"))
    require([r["table"] for r in rows] == list(CONTROLS), "Expected every control exactly once")
    total = 0
    for r in rows:
        key = r["table"]
        n, digest = CONTROLS[key]
        total += n
        require(r["entries"] == str(n), f"Wrong row count for {key}")
        for origin, path in (("fixture", ARTICLE/"src/data"/f"{key}.csv"),
                             ("python", run/"controls"/f"{key}.python.csv"),
                             ("rust", run/"controls"/f"{key}.rust.csv")):
            stream = path.read_bytes()
            require(r[f"{origin}_sha256"] == sha256(stream).hexdigest() == digest
                    and stream.count(b"\n") == n+1, f"Wrong {origin} stream for {key}")
    return f"{len(cases)} cases in tests.xml, {total} exact rows across {len(rows)} tables in controls.tsv"


def verify_logs(folder, names):
    entries = [line.split("\t") for line in (folder / "exits.tsv").read_text().splitlines()]
    require([row[0] for row in entries] == names, f"Missing or repeated log in {folder}")
    for name, code, digest in entries:
        require(code == "0" and digest == verify.sha(folder / name), f"Invalid exit {code} or log: {folder/name}")


def targets(folder, root, expected):
    rows = list(table(folder / "axioms.tsv", "declaration kind axioms"))
    require(expected and len(rows) == len(expected) and
            {r["declaration"]: r["kind"] for r in rows} == expected, f"Index mismatch in {root}")
    text = (folder / "statements.log").read_text()
    require(not re.search(r"(?:warning|error):", text), f"Inspection diagnostic in {root}")
    printed = verify.axiom_reports(text)
    require([(r["declaration"], r["axioms"]) for r in rows] == printed,
            f"Axiom table differs from Lean output in {root}")
    return len(rows)


class Evidence:
    def __init__(self, run):
        self.run = run
        self.lean = run / "lean"

    @cached_property
    def files(self):
        # The standalone scanner may print progress. Only the receipt owns stdout.
        # Keep exceptions visible to the individual check that requested this scan.
        with redirect_stdout(StringIO()):
            return verify.source_inventory()

    @cached_property
    def index(self):
        with (ARTICLE / "src/lean/results.csv").open() as source:
            rows = list(csv.DictReader(source))
        roots = sorted({r["audit_target"] for r in rows})
        require(len(roots) == 2 and roots[1] == roots[0] + ".All", "Unexpected proof roots")
        return rows, roots

    def reconcile(self, key):
        lean = self.lean
        if key in LOGS:
            log = lean / LOGS[key]
            entries = [s.split("\t") for s in (log.parent / "exits.tsv").read_text().splitlines()]
            matches = [row for row in entries if row[0] == log.name]
            require(matches == [[log.name, "0", verify.sha(log)]],
                    f"Missing, repeated, failed or changed {log} in {log.parent/'exits.tsv'}")
            require(log.stat().st_size > 0, f"Empty {log}")
        if key == "version":
            pin = (ARTICLE / "src/lean/lean-toolchain").read_text().strip().split(":v")[-1]
            require(f"version {pin}," in log.read_text(), f"Expected Lean {pin}")
        elif key in ("snapshot", "inputs"):
            require((lean / "proof-inputs.sha256").read_text() == check.digests(), "Proof input drift")
        elif key == "build":
            built = set(re.findall(r"\] Built (\S+) \(", log.read_text()))
            require(self.files and set(self.files) <= built, "Missing clean module builds")
        elif key == "build_axioms":
            verify.axiom_check((lean / "build.log").read_text())
        elif key == "diagnostics":
            require(verify.diagnostics((lean / "build.log").read_text()) == (lean/"diagnostics.tsv").read_text(),
                    "Diagnostic table mismatch")
        elif key in ("objects", "final"):
            lock = json.loads((ARTICLE/"src/lean/lake-manifest.json").read_text())
            expected = [(p["name"], p["rev"]) for p in lock["packages"]]
            actual = [(p["package"], p["revision"]) for p in table(lean/"revisions.tsv", "package revision")]
            require(expected == actual, "Revisions differ from the lockfile")
        elif key == "controls":
            require("Positive control passed. All bad cases were rejected." in log.read_text(),
                    "Incomplete negative controls")
        elif key.startswith(("core_", "reader_")):
            group, action = key.split("_", 1)
            folder = lean / group
            rows, roots = self.index
            root = roots[0 if group == "core" else 1]
            expected = {r["lean_declaration"]: r["kind"] for r in rows if r["audit_target"] == root}
            if action == "index":
                require(expected and verify.closure(self.files, root), f"Empty closure or index for {root}")
            elif action == "audit":
                modules = verify.closure(self.files, root)
                require((folder/"modules.txt").read_text().splitlines() == sorted(modules),
                        f"Wrong module set for {root}")
                verify.validate_report(log.read_text(), folder/"declarations.tsv", modules)
            elif action == "coverage":
                found = {(r["declaration"], r["kind"])
                         for r in table(folder/"declarations.tsv", "module kind declaration")}
                require(expected and expected.items() <= found, f"Missing declarations for {root}")
            elif action == "axioms":
                targets(folder, root, expected)
            elif action == "replay":
                require(f"replaying {root} with --fresh" in log.read_text(), f"No fresh replay for {root}")

    def operation(self, key):
        record = self.run/"checks"/(key+".json")
        raw = record.read_bytes()
        obj = json.loads(raw, object_pairs_hook=unique)
        require(obj["status"] in ("PASS", "FAIL"), f"Incomplete or invalid check ({obj['status']})")
        require(obj["run"] == self.run.name and obj["key"] == key, "Stale or mislabelled evidence")
        require(record.with_suffix(".sha256").read_text().strip() == sha256(raw).hexdigest(),
                "Changed operation record")
        require(isinstance(obj["reason"], str), "Invalid diagnostic")
        if obj["status"] == "FAIL":
            return "FAIL", obj["reason"] or "Missing diagnostic"
        require(obj["artifacts"] == fingerprints(self.run, key), "Changed operation output")
        self.reconcile(key)
        return "PASS", obj["reason"]

    def complete(self):
        verify_logs(self.lean, ["version.log", "build.log", "controls.log"])
        for group in ("core", "reader"):
            verify_logs(self.lean / group, ["audit.log", "statements.log", "replay.log"])
        require((self.run/"proofs.log").read_text().splitlines()[-1:] ==
                ["One clean build, two audits and both fresh kernel replays passed."],
                "Missing proof completion record")
        rows, roots = self.index
        return (f"{', '.join(roots)} | {len({r['lean_declaration'] for r in rows})} distinct declarations, "
                f"{len(rows)} references | proofs.log, lean/{{,core/,reader/}}exits.tsv")


def report(run, mode, rc):
    quick = mode == "quick"
    lines = ["FORMAL VERIFICATION REPORT", f"Article {ARTICLE.name} | Run {run.name} | Mode {mode}",
             f"Evidence directory: {run}", "Permitted foundations: propext, Classical.choice, Quot.sound"]
    failures = []
    completed = set()

    def row(status, label, detail):
        if status == "FAIL":
            failures.append(label)
        lines.append(f"[{status}] {label} — {detail}")

    plan = ([] if mode == "lean" else QUICK_STAGES) + ([] if quick else ["proofs"])
    if mode not in ("quick", "lean", "all") or verify.APPROVED != FOUNDATIONS:
        row("FAIL", "Mode or foundation policy", f"{mode}, {sorted(verify.APPROVED)} | tests/lean/verify.py")
    observed = []
    try:
        stopped = False
        for stage in table(run/"stages.tsv", "stage status seconds exit sha256 run"):
            name = stage["stage"]
            if name not in plan or name in observed:
                row("FAIL", "Driver evidence", f"Unexpected or duplicate stage {name} | stages.tsv")
                continue
            if stopped or plan[len(observed):len(observed)+1] != [name]:
                row("FAIL", "Driver evidence", f"Stage out of order {name} | stages.tsv")
            observed.append(name)
            log = run/(name+".log")
            try:
                require(stage["seconds"].isdigit() and stage["exit"].isdigit(), "Invalid duration or exit")
                code = int(stage["exit"])
                stopped |= bool(code)
                require(stage["run"] == run.name and stage["sha256"] == verify.sha(log),
                        "Stale stage or altered log")
                require(stage["status"] == ("PASS" if code == 0 else "FAIL"), "Exit and status disagree")
                detail = f"{log.name} | exit {code} | stages.tsv"
                if code:
                    tail = [s.strip() for s in log.read_text(errors="replace").splitlines() if s.strip()]
                    detail += " | " + (tail[-1][:600] if tail else "No command diagnostic")
                else:
                    require(log.stat().st_size > 0, f"Empty {log.name}")
                    if name == "tests":
                        detail += " | " + reader_evidence(run)
                    completed.add(name)
                row(stage["status"], "Command "+name, detail)
            except Exception as exc:
                row("FAIL", "Command "+name, f"{log.name} | {reason(exc)} | stages.tsv")
        marker = run/"in-progress"
        if marker.exists() and marker.read_text().strip():
            active = marker.read_text().strip()
            row("FAIL", "Command "+active, f"Interrupted, exit {rc} | {active}.log, in-progress")
            if active in plan:
                observed.append(active)
        if not failures:
            require(not rc and observed == plan, f"Incomplete stages or driver exit {rc}")
    except Exception as exc:
        row("FAIL", "Driver evidence", f"{reason(exc)} | stages.tsv, exit {rc}")
    for name in plan:
        if name not in observed:
            row("SKIP", "Command "+name, "stopped on " + failures[0])

    evidence = Evidence(run)
    required = SOURCE if quick else tuple(CHECKS)
    records = {p.stem for p in (run/"checks").glob("*.json")}
    if records - set(required):
        row("FAIL", "Unexpected checks", f"{sorted(records-set(required))} | checks/")
    results = {}
    for key in required:
        if key in records:
            try:
                results[key] = evidence.operation(key)
            except Exception as exc:
                results[key] = "FAIL", reason(exc)
    first_failed = next((k for k, (s, _) in results.items() if s == "FAIL"), "")
    for key, label in CHECKS.items():
        stage = "sources" if key in SOURCE and mode != "lean" else "proofs"
        path = f"checks/{key}.json"
        if key not in required:
            row("SKIP", label, "--quick excludes compilation and proof checks")
        elif key in results:
            status, detail = results[key]
            paths = [path, stage+".log"] + ["lean/"+p for p in ARTIFACTS.get(key, [])]
            row(status, label, " | ".join(filter(None, [detail, *paths])))
        elif stage in completed or not rc or (run/"checks"/(key+".sha256")).exists():
            row("FAIL", label, f"missing required {path} | {stage}.log")
        else:
            row("SKIP", label, f"not started, run stopped on {first_failed or failures[0]}")
    label = "Nine command exits, log digests and proof completion"
    if failures or quick or rc:
        row("SKIP", label, "stopped on " + failures[0] if failures else "--quick")
    else:
        try:
            row("PASS", label, evidence.complete())
        except Exception as exc:
            row("FAIL", label, reason(exc) + " | proofs.log, lean/")
    lines.append("Lean kernel replay checks formal proofs. Source scans alone cannot verify proofs.")
    lines.append("An independent reviewer must check that the formal statements express the mathematics of the paper.")
    outcome = "FAILED" if failures or rc else "SKIPPED (--quick)" if quick else "PASSED"
    lines.append("FORMAL VERIFICATION " + outcome)
    return "\n".join(lines) + "\n", int(bool(failures or rc))


def emit(run, mode, rc):
    text, code = report(run, mode, rc)
    path = run / "formal-verification.txt"
    tmp = path.with_suffix(".tmp")
    tmp.write_text(text)
    tmp.replace(path)
    print(text, end="")
    return code


if __name__ == "__main__":
    sys.exit(emit(Path(sys.argv[1]), sys.argv[2], int(sys.argv[3])))
