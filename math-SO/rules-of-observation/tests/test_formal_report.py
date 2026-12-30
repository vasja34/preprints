"""Isolated report fixtures. No Lean command is run or certified here."""
import csv
from hashlib import sha256
from xml.etree import ElementTree
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("formal_report", ROOT / "src/formal_report.py")
fr = importlib.util.module_from_spec(spec)
before = sys.path[:]
try:
    spec.loader.exec_module(fr)
finally:
    sys.path[:] = before


def put(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return path


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def stages(run, names, rc=0):
    lines = ["stage\tstatus\tseconds\texit\tsha256\trun\n"]
    for i, name in enumerate(names):
        code = rc if i == len(names)-1 else 0
        log = run / (name+".log")
        if name == "tests" and not code and not log.exists():
            with (ROOT/"tests/cases.tsv").open() as stream:
                tests = list(csv.DictReader(stream, delimiter="\t"))
            put(log, f"{len(tests)} passed in 0.01s\n")
            xml = ElementTree.Element("testsuites")
            suite = ElementTree.SubElement(xml,"testsuite",tests=str(len(tests)),skipped="0",errors="0",failures="0")
            for test in tests:
                ElementTree.SubElement(suite,"testcase",test)
            ElementTree.ElementTree(xml).write(run/"tests.xml")
            receipts = ["table\tentries\tfixture_sha256\tpython_sha256\trust_sha256"]
            for key, (n, h) in fr.CONTROLS.items():
                for tag in ("rust", "python"):
                    p = run / "controls" / f"{key}.{tag}.csv"
                    p.parent.mkdir(exist_ok=True)
                    shutil.copyfile(ROOT / "src/data" / (key+".csv"), p)
                receipts.append(f"{key}\t{n}\t{h}\t{h}\t{h}")
            put(run/"controls.tsv", "\n".join(receipts)+"\n")
        if not log.exists():
            put(log, "fixture failure" if code else "fixture")
        status = "FAIL" if code else "PASS"
        lines.append(f"{name}\t{status}\t1\t{code}\t{digest(log)}\t{run.name}\n")
    put(run/"stages.tsv", "".join(lines))


def complete(run, checks):
    for key in checks:
        with fr.check.measure(run, key) as detail:
            detail.append("fixture")


def test_quick_and_missing_evidence(tmp_path):
    stages(tmp_path, fr.QUICK_STAGES)
    complete(tmp_path, fr.SOURCE)
    text, code = fr.report(tmp_path, "quick", 0)
    assert not code and "FORMAL VERIFICATION SKIPPED" in text
    assert "FORMAL VERIFICATION PASSED" not in text
    assert "[SKIP] Clean build" in text and "independent reviewer" in text
    (tmp_path/"checks/inventory.json").unlink()
    text, code = fr.report(tmp_path, "quick", 0)
    assert code and "missing required checks/inventory.json" in text


def test_failed_stage_keeps_completed_checks(tmp_path):
    stages(tmp_path, ["sources", "python"], 17)
    complete(tmp_path, fr.SOURCE)
    (tmp_path/"checks/admissions.json").unlink()
    text, code = fr.report(tmp_path, "quick", 17)
    assert code and "[FAIL] Command python" in text and "exit 17" in text and "fixture failure" in text
    assert "[FAIL] Source scan for sorry" in text and "[PASS] Source scan for new axioms" in text
    assert "[SKIP] Command dashboard" in text and "FORMAL VERIFICATION PASSED" not in text


def test_interrupted_stage(tmp_path):
    stages(tmp_path, ["sources"])
    complete(tmp_path, fr.SOURCE)
    put(tmp_path/"in-progress", "python")
    text, code = fr.report(tmp_path, "quick", 130)
    assert code and "[FAIL] Command python" in text and "Interrupted, exit 130" in text
    assert "[SKIP] Command python" not in text


def test_repeated_and_changed_logs(tmp_path):
    log = put(tmp_path/"audit.log", "fixture")
    entry = f"audit.log\t0\t{digest(log)}\n"
    record = put(tmp_path/"exits.tsv", entry)
    fr.verify_logs(tmp_path, [log.name])
    for bad in ("", entry + entry, entry.replace("\t0\t", "\t1\t")):
        record.write_text(bad)
        with pytest.raises(ValueError):
            fr.verify_logs(tmp_path, [log.name])
    record.write_text(entry)
    log.write_text("changed")
    with pytest.raises(ValueError):
        fr.verify_logs(tmp_path, [log.name])


def test_altered_operation(tmp_path):
    stages(tmp_path, fr.QUICK_STAGES)
    complete(tmp_path, fr.SOURCE)
    path = tmp_path/"checks/admissions.json"
    obj = json.loads(path.read_bytes())
    for change in (dict(status="RUNNING"), dict(run="previous"), dict(key="safety"), dict(reason="altered")):
        path.write_text(json.dumps({**obj, **change}))
        text, code = fr.report(tmp_path, "quick", 0)
        assert code and "[FAIL] Source scan for sorry" in text
    put(path, '{"status":"FAIL","status":"PASS"}')
    text, code = fr.report(tmp_path, "quick", 0)
    assert code and "Duplicate evidence field" in text


def test_all_source_violations_are_visible(tmp_path, monkeypatch):
    project = tmp_path/"example"
    put(project/"Bad.lean", "sorry\naxiom\nnative_decide\npartial\n")
    monkeypatch.setattr(fr.verify, "PROJECT", project)
    with pytest.raises(ValueError):
        fr.check.preflight(tmp_path, fr.verify)
    stages(tmp_path, ["sources"], 1)
    text, code = fr.report(tmp_path, "quick", 1)
    assert code and text.count("[FAIL] Source scan") == 4
    assert all(f"Bad.lean line {i}" in text for i in range(1, 5))
    assert "[SKIP] Source hashes" in text


def test_axiom_boundary(tmp_path):
    for axiom in ("propext", "sorryAx", "extraAxiom"):
        put(tmp_path/"statements.log", f"'example' depends on axioms: [{axiom}]")
        put(tmp_path/"axioms.tsv", "declaration\tkind\taxioms\nexample\ttheorem\t" + axiom + "\n")
        if axiom == "propext":
            assert fr.targets(tmp_path, "Example", {"example":"theorem"}) == 1
            with pytest.raises(ValueError):
                fr.targets(tmp_path, "Example", {"wrong":"theorem"})
        else:
            with pytest.raises(ValueError, match="Unapproved axiom"):
                fr.targets(tmp_path, "Example", {"example":"theorem"})


@pytest.fixture
def sample(tmp_path, monkeypatch):
    """Only a synthetic two-root article. All paths stay in pytest's temporary area."""
    article = tmp_path/"fixture-article"
    run = tmp_path/"fixture-run"
    lean = run/"lean"
    src = article/"src/lean"
    shutil.copytree(ROOT/"src/data", article/"src/data")
    put(article/"tests/cases.tsv",(ROOT/"tests/cases.tsv").read_text())
    monkeypatch.setattr(fr, "ARTICLE", article)
    monkeypatch.setattr(fr.check, "digests", lambda: "fixture inputs")
    monkeypatch.setattr(fr.verify, "source_inventory", lambda: {"Example": 1, "Example.All": 2})
    monkeypatch.setattr(fr.verify, "closure", lambda files, root: {"Example", root})
    monkeypatch.setattr(fr.verify, "FULL", "Example.All", raising=False)
    monkeypatch.setattr(fr.verify, "EXPECTED", {"first"})
    monkeypatch.setattr(fr.verify, "READER", {"second"})
    put(src/"lean-toolchain", "fixture:v1")
    put(src/"lake-manifest.json", '{"packages":[]}')
    put(src/"results.csv", "audit_target,lean_declaration,kind\nExample,first,theorem\nExample.All,second,theorem\n")
    put(lean/"proof-inputs.sha256", "fixture inputs")
    put(lean/"revisions.tsv", "package\trevision\n")
    put(lean/"version.log", "version 1, fixture")
    build = "[1/2] Built Example (1s)\n[2/2] Built Example.All (1s)\n"
    for name in ("first", "second"):
        build += f"'{name}' depends on axioms: [propext]\n"
    put(lean/"build.log", build)
    put(lean/"diagnostics.tsv", fr.verify.diagnostics(build))
    put(lean/"controls.log", "Positive control passed. All bad cases were rejected.")
    for group, root, name in [("core", "Example", "first"), ("reader", "Example.All", "second")]:
        folder = lean/group
        modules = sorted({"Example", root})
        put(folder/"modules.txt", "\n".join(modules)+"\n")
        put(folder/"declarations.tsv", "module\tkind\tdeclaration\nExample\ttheorem\tfirst\n" +
            ("Example.All\ttheorem\tsecond\n" if group == "reader" else ""))
        audit = f"Project modules {len(modules)}\nProject declarations {len(modules)}\n"
        for ax in fr.FOUNDATIONS:
            audit += f"Foundation {ax}\nMatched Init type and origin for {ax}\n"
        put(folder/"audit.log", audit)
        put(folder/"statements.log", f"'{name}' depends on axioms: [propext]\n")
        put(folder/"axioms.tsv", f"declaration\tkind\taxioms\n{name}\ttheorem\tpropext\n")
        put(folder/"replay.log", f"replaying {root} with --fresh\n")
    for folder, names in [(lean, ["version","build","controls"]),
                          (lean/"core", ["audit","statements","replay"]),
                          (lean/"reader", ["audit","statements","replay"])]:
        put(folder/"exits.tsv", "".join(f"{n}.log\t0\t{digest(folder/(n+'.log'))}\n" for n in names))
    put(run/"proofs.log", "One clean build, two audits and both fresh kernel replays passed.\n")
    stages(run, ["proofs"])
    complete(run, fr.CHECKS)
    return run


def test_synthetic_success_and_failure(sample):
    for mode, sequence in (("lean", ["proofs"]), ("all", fr.QUICK_STAGES+["proofs"])):
        stages(sample, sequence)
        text, code = fr.report(sample, mode, 0)
        assert not code and "FORMAL VERIFICATION PASSED" in text, text
        assert text.count("fresh Lean kernel replay") == 2 and "2 distinct declarations" in text
        assert "unsafe or partial" in text and "trustCompiler" in text and "Quot.sound" in text
    put(sample/"proofs.log", "changed")
    text, code = fr.report(sample, "all", 0)
    assert code and "[FAIL] Command proofs" in text and "FORMAL VERIFICATION PASSED" not in text


@pytest.mark.parametrize("broken", [False, True])
def test_inventory_progress_cannot_change_receipt(sample, monkeypatch, capsys, broken):
    # Real inventory checks also announce progress in the standalone source scan.
    inventory = fr.verify.source_inventory

    def noisy_inventory():
        print("Checked both import closures.", flush=True)
        return inventory()

    monkeypatch.setattr(fr.verify, "source_inventory", noisy_inventory)
    stages(sample, fr.QUICK_STAGES + ["proofs"])
    if broken:
        (sample/"lean/reader/replay.log").unlink()
    code = fr.emit(sample, "all", 0)
    printed = capsys.readouterr()
    saved = (sample/"formal-verification.txt").read_bytes()
    assert code == int(broken)
    assert not printed.err and printed.out.encode() == saved
    assert saved.startswith(b"FORMAL VERIFICATION REPORT\n")
    assert b"Checked both import closures." not in saved
    assert saved.endswith(b"FORMAL VERIFICATION FAILED\n" if broken else b"FORMAL VERIFICATION PASSED\n")
    if broken:
        assert "[FAIL] reader fresh" in printed.out and "[PASS] core fresh" in printed.out


def test_bad_outputs_fail_the_right_row(sample):
    for name, label in [("core/axioms.tsv", "core individual"), ("core/declarations.tsv", "core transitive"),
                        ("reader/modules.txt", "reader transitive"), ("diagnostics.tsv", "Build diagnostics"),
                        ("revisions.tsv", "Compiled objects"), ("proof-inputs.sha256", "Proof input"),
                        ("reader/replay.log", "reader fresh"), ("controls.log", "Positive and negative")]:
        path = sample/"lean"/name
        original = path.read_bytes()
        for change in ("missing", "changed"):
            if change == "missing":
                path.unlink()
            else:
                path.write_bytes(b"changed")
            text, code = fr.report(sample, "lean", 0)
            assert code and f"[FAIL] {label}" in text and name in text
            assert "FORMAL VERIFICATION PASSED" not in text
            path.write_bytes(original)


def test_malformed_table_and_independent_later_stages(sample):
    path = sample/"stages.tsv"
    header, row = path.read_text().splitlines()
    for columns, record in (
        (header.replace("status", "status\tstatus"), row.replace("PASS", "FAIL\tPASS")),
        (header.replace("exit", "exit\texit"), row.replace("\t0\t", "\t17\t0\t")),
        (header, row+"\tFAIL"), (header, row+"\n"+row),
    ):
        put(path, columns+"\n"+record+"\n")
        text, code = fr.report(sample, "lean", 0)
        assert code and "FORMAL VERIFICATION PASSED" not in text and "stages.tsv" in text
    stages(sample, fr.QUICK_STAGES+["proofs"])
    put(sample/"sources.log", "changed")
    text, code = fr.report(sample, "all", 0)
    assert code and "[FAIL] Command sources" in text
    assert "[PASS] Command python" in text and "[PASS] Command proofs" in text
    assert "[SKIP] Command" not in text


def test_empty_build_and_audit_even_with_matching_hashes(sample):
    for name, key, label in [("build.log", "build", "Clean build"), ("core/audit.log", "core_audit", "core transitive")]:
        path = sample/"lean"/name
        original = path.read_bytes()
        old_hash = digest(path)
        path.write_text("")
        record = sample/"checks"/(key+".json")
        exits = path.parent/"exits.tsv"
        for p in (record, exits):
            p.write_text(p.read_text().replace(old_hash, digest(path)))
        put(record.with_suffix(".sha256"), digest(record))
        text, code = fr.report(sample, "lean", 0)
        assert code and f"[FAIL] {label}" in text and f"Empty {path}" in text
        path.write_bytes(original)


def test_simultaneous_failure_and_success(sample):
    path = sample/"checks/core_replay.json"
    obj = json.loads(path.read_text())
    obj.update(status="FAIL", reason="core replay failed, exit 5")
    put(path, json.dumps(obj))
    put(path.with_suffix(".sha256"), digest(path))
    stages(sample, ["proofs"], 5)
    text, code = fr.report(sample, "lean", 5)
    assert code and "[FAIL] core fresh" in text and "core replay failed, exit 5" in text
    assert "[PASS] reader fresh" in text


@pytest.mark.parametrize("stale", [False, True])
def test_reporter_failure_after_completed_stage(tmp_path, stale):
    """Exercise the real EXIT trap without invoking a proof tool or reader tests."""
    article = tmp_path/"driver-fixture"
    (article/"src").mkdir(parents=True)
    driver = article/"src/verify_results.sh"
    shutil.copyfile(ROOT/"src/verify_results.sh", driver)
    put(article/"src/formal_report.py", 'raise RuntimeError("reporter unavailable")\n')
    source = "from pathlib import Path\nimport sys\n"
    if stale:
        source += '(Path(sys.argv[-1])/"formal-verification.txt").write_text("FORMAL VERIFICATION PASSED")\n'
    put(article/"tests/lean/verify.py", source)
    env = dict(os.environ, SHTUKA_PYTHON=str(tmp_path/"absent"), XDG_CACHE_HOME=str(tmp_path/"cache"),
               SHTUKA_OUTPUT=str(tmp_path/"runs"))
    result = subprocess.run(["bash", driver, "--quick", "--offline"], env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert result.returncode and "FORMAL VERIFICATION PASSED" not in result.stdout
    run = Path(result.stdout.splitlines()[0].removeprefix("Run directory: "))
    text = (run/"formal-verification.txt").read_text()
    assert text in result.stdout and "sources\tPASS" in text and "python\tFAIL" in text
    assert "report-errors.log" in text and "FORMAL VERIFICATION FAILED" in text
    assert ("pre-existing report" if stale else "reporter unavailable") in text
    assert not (run/"proofs.log").exists()


@pytest.mark.parametrize("bad", ["tests.log", "tests.xml", "controls.tsv", "count", "stream", "input"])
def test_reader_evidence_is_required_even_with_matching_stage_hashes(sample, bad):
    plan = fr.QUICK_STAGES + ["proofs"]
    stages(sample, plan)
    if bad == "tests.log":
        put(sample / bad, "")
        stages(sample, plan)
    elif bad == "count":
        put(sample / "tests.log", "13 passed in 0.01s\n")
        stages(sample, plan)
    elif bad in {"stream", "input"}:
        src = sample / "controls.tsv"
        if bad == "stream":
            put(sample/"controls"/"plans.rust.csv", "mismatch")
        else:
            h = fr.CONTROLS["ground"][1]
            put(src, src.read_text().replace(h, "0"*64, 1))
    else:
        (sample / bad).unlink()
    text, rc = fr.report(sample, "all", 0)
    assert rc and "[FAIL] Command tests" in text
    assert "[PASS] Command proofs" in text
    assert text.endswith("FORMAL VERIFICATION FAILED\n")


@pytest.mark.parametrize("damage", ["rename", "smaller", "repeat", "replace", "inflated", "inventory"])
def test_require_exact_test_inventory(sample, damage):
    plan = fr.QUICK_STAGES + ["proofs"]
    stages(sample, plan)
    tree = ElementTree.parse(sample/"tests.xml")
    suite = tree.getroot()[0]
    if damage == "rename":
        suite[1].set("name","demo")
    elif damage == "smaller":
        for c in list(suite):
            if c.get("classname") == "tests.test_edition":
                suite.remove(c)
        suite.set("tests",str(len(suite)))
        put(sample/"tests.log",f"{len(suite)} passed in 0.01s\n")
    elif damage == "repeat":
        suite[1].attrib = dict(suite[0].attrib)
    elif damage == "replace":
        for c in suite:
            if c.get("classname") == "tests.test_edition":
                c.set("classname","tests.test_other")
    elif damage == "inflated":
        put(sample/"tests.log",f"2 failed, {len(suite)} passed in 0.01s\n")
    else:
        put(fr.ARTICLE/"tests/cases.tsv", "classname\tname\n")
    tree.write(sample/"tests.xml")
    stages(sample, plan)
    text, rc = fr.report(sample,"all",0)
    assert rc and "[FAIL] Command tests" in text and "FORMAL VERIFICATION FAILED" in text
    assert "[PASS] Command proofs" in text


def test_lake_positions_do_not_hide_axiom_free_results():
    entry = "'Observations.price' does not depend on any axioms"
    prefix = "info: Observations.lean:14:0: "
    assert fr.verify.axiom_reports(prefix+entry) == fr.verify.axiom_reports(entry) == [
        ("Observations.price", "none")
    ]
    assert not fr.verify.axiom_reports("unrelated prefix " + entry)
    valid = "\n".join(prefix+f"'{n}' does not depend on any axioms"
                      for n in sorted(fr.verify.EXPECTED | fr.verify.READER))
    fr.verify.axiom_check(valid)
    with pytest.raises(ValueError, match="Missing reports"):
        fr.verify.axiom_check(valid.split("\n", 1)[1])
    with pytest.raises(ValueError, match="Duplicate"):
        fr.verify.axiom_check(valid + "\n" + prefix + entry)
