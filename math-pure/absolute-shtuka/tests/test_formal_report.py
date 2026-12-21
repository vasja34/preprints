"""Exercise report validation with isolated fixtures. These tests do not run Lean."""
import importlib.util
from hashlib import sha256
from pathlib import Path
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


def test_log_evidence(tmp_path):
    log = tmp_path / "audit.log"
    log.write_bytes(b"fixture")
    record = tmp_path / "exits.tsv"
    entry = f"audit.log\t0\t{sha256(log.read_bytes()).hexdigest()}\n"
    record.write_text(entry)
    fr.verify_logs(tmp_path, [log.name])
    for bad in ("", entry + entry, entry.replace("\t0\t", "\t1\t")):
        record.write_text(bad)
        with pytest.raises(ValueError):
            fr.verify_logs(tmp_path, [log.name])
    record.write_text(entry)
    log.write_bytes(b"changed")
    with pytest.raises(ValueError):
        fr.verify_logs(tmp_path, [log.name])


def test_incomplete_stage(tmp_path):
    for line in ("tests\tPASS", "proofs\tFAIL", "tests\tFAIL\nproofs\tPASS"):
        (tmp_path / "stages.tsv").write_text("stage\tstatus\n" + line + "\n")
        text, code = fr.report(tmp_path, "lean", 0)
        assert code and "FORMAL VERIFICATION FAILED" in text


def test_targets_and_axioms(tmp_path):
    for axiom in ("propext", "sorryAx", "extraAxiom"):
        logs = {"audit.log": "fixture", "statements.log": f"'example' depends on axioms: [{axiom}]",
                "replay.log": "replaying Example with --fresh"}
        with (tmp_path / "exits.tsv").open("w") as out:
            for name, text in logs.items():
                (tmp_path / name).write_text(text)
                print(name, 0, sha256(text.encode()).hexdigest(), sep="\t", file=out)
        (tmp_path / "axioms.tsv").write_text("declaration\tkind\taxioms\nexample\ttheorem\t" + axiom + "\n")
        if axiom == "propext":
            assert fr.targets(tmp_path, "Example", {"example": "theorem"}) == 1
            with pytest.raises(ValueError):
                fr.targets(tmp_path, "Example", {"different": "theorem"})
            with pytest.raises(ValueError):
                fr.targets(tmp_path, "WrongRoot", {"example": "theorem"})
        else:
            with pytest.raises(ValueError, match="Unapproved axiom"):
                fr.targets(tmp_path, "Example", {"example": "theorem"})

def test_partial_and_interrupted_results(tmp_path):
    measure = fr.check.measure
    (tmp_path / "stages.tsv").write_text("stage\tstatus\nproofs\tFAIL\n")
    (tmp_path / "proofs.log").write_text("example failure")
    with measure(tmp_path, "admissions"):
        pass
    with pytest.raises(ValueError):
        with measure(tmp_path, "axiom_source"):
            raise ValueError("axiom on line 7")
    text, code = fr.report(tmp_path, "lean", 1)
    assert code and "[PASS] Source scan for sorry" in text
    assert "[FAIL] Source scan for new axioms" in text and "axiom on line 7" in text
    assert "[SKIP] Clean build" in text and "stopped on axiom_source" in text
    (tmp_path / "checks/admissions.json").write_text('{"status":"RUNNING","reason":""}')
    text, code = fr.report(tmp_path, "lean", 1)
    assert code and "Incomplete or invalid check" in text


def test_quick_and_missing_evidence(tmp_path):
    measure = fr.check.measure
    (tmp_path / "stages.tsv").write_text("stage\tstatus\n" + "".join(
        f"{name}\tPASS\n" for name in fr.QUICK_STAGES))
    for name in fr.QUICK_STAGES:
        (tmp_path / (name + ".log")).touch()
    for key in fr.SOURCE:
        with measure(tmp_path, key):
            pass
    text, code = fr.report(tmp_path, "quick", 0)
    assert not code and "FORMAL VERIFICATION SKIPPED" in text
    assert "FORMAL VERIFICATION PASSED" not in text
    (tmp_path / "checks/inventory.json").unlink()
    text, code = fr.report(tmp_path, "quick", 0)
    assert code and "missing required checks/inventory.json" in text
