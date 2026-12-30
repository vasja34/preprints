"""Exercise the closure join on mixed records, without asserting a Lean run."""
import csv
import importlib.util
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("inventory", ROOT / "tests/lean/verify.py")
audit = importlib.util.module_from_spec(spec)
before = sys.path[:]
try:
    spec.loader.exec_module(audit)
finally:
    sys.path[:] = before


@pytest.mark.parametrize("root", [audit.CORE, audit.FULL])
def test_mixed_kinds_and_both_closures(root, tmp_path):
    tree = audit.source_inventory()
    included = audit.closure(tree, root)
    owners = {p: m for m, p in tree.items() if m in included}
    with (ROOT / "src/lean/results.csv").open() as f:
        records = [(owners[ROOT/r["source"]], r["kind"], r["lean_declaration"])
                   for r in csv.DictReader(f) if ROOT/r["source"] in owners]
    assert len(records) == (568 if root == audit.CORE else 960)
    ledger = tmp_path / "example.tsv"

    def check(rows):
        with ledger.open("w") as out:
            w = csv.writer(out, delimiter="\t", lineterminator="\n")
            w.writerow(["module", "kind", "declaration"])
            w.writerows(rows)
        report = f"Project modules {len(included)}\nProject declarations {len(rows)}\n"
        for ax in sorted(audit.APPROVED):
            report += f"Foundation {ax}\nMatched Init type and origin for {ax}\n"
        audit.validate_report(report, ledger, included)

    check(records)
    for kind in ["definition", "inductive", "theorem"]:
        i = next(i for i, (_, tag, _) in enumerate(records) if tag == kind)
        owner, _, name = records[i]
        before, after = records[:i], records[i+1:]
        for fault in [[], [(owner, "constructor", name)], [(root, kind, name)]]:
            with pytest.raises(ValueError, match="Missing or misclassified"):
                check(before + fault + after)
    if root == audit.FULL:
        with pytest.raises(ValueError, match="Missing or misclassified"):
            check([r for r in records if r[2] not in audit.EXPECTED])
@pytest.mark.parametrize("n", [2047, 2048, 2049, 200000])
def test_oversize_log_is_a_failed_operation(tmp_path, monkeypatch, n):
    import os
    import hashlib

    monkeypatch.setattr(audit, "MAX_OUTPUT", 2048)
    log = tmp_path / "build.log"
    cmd = [sys.executable, "-IBc", f"import sys;sys.stdout.write('a'*{n})"]
    if n <= 2048:
        assert audit.run(cmd, tmp_path, log, os.environ.copy()) == "a"*n
    else:
        with pytest.raises(ValueError, match="exceeds 2048 bytes, incomplete log"):
            audit.run(cmd, tmp_path, log, os.environ.copy())
        assert log.read_bytes().startswith(b"a"*2048 + b"\nVerification stopped.")
        assert log.stat().st_size < 2112
    name, code, digest = (tmp_path / "exits.tsv").read_text().strip().split("\t")
    assert name == "build.log" and digest == hashlib.sha256(log.read_bytes()).hexdigest()
    assert n > 2048 or code == "0"


def test_failure_keeps_diagnosis(tmp_path):
    import os

    lines = "warning: context\nerror: first failure\nother text\n"
    cmd = [sys.executable, "-IBc", f"import sys;sys.stderr.write({lines!r});sys.exit(17)"]
    with pytest.raises(ValueError, match="exit 17: error: first failure"):
        audit.run(cmd, tmp_path, tmp_path / "bad.log", os.environ.copy())
    assert (tmp_path / "bad.log").read_text() == lines
    assert (tmp_path / "exits.tsv").read_text().startswith("bad.log\t17\t")
