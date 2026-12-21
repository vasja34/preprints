"""Source index, proof audits and independent fresh replays of both import roots."""
from __future__ import annotations

import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

CHECKS = Path(__file__).resolve().parent
sys.path.insert(0, str(CHECKS))
from progress import measure, preflight
PAPER = CHECKS.parents[1]
PROJECT = PAPER / "src" / "lean"
CORE = "SymplecticTomography"
FULL = CORE + ".All"
EXPECTED = {CORE + "." + name for name in (
    "budgets", "marked_budgets", "energy_lower", "energy_upper", "real_optimal",
    "fixed_bounds", "rank_lower", "orbit_iff", "Mixed.global_coordinates",
    "Quadratic.attained", "frequency_recovery",
)}
READER = {CORE + "." + name for name in (
    "Ambient.frame_mass", "Ambient.sharp", "Local.smooth_lower", "Quadrant.optimal", "Quadrant.fixed", "small_optimal",
    "Certificate.stable_of_invertible", "Certificate.Design1.result",
    "Certificate.Design2.result", "Certificate.Design3.result", "Certificate.Design4.result",
    "Plane.two_answers", "Plane.boundary", "Four.disk", "schur_column", "schur_residual",
    "Four.exactly_four", "Four.changed_fibre", "Four.message_iff", "Four.envelope",
    "Four.endpoint", "Four.hemisphere", "Plane.dial_slot", "Plane.dial_count",
    "Three.reconstruction", "Three.recover_order",
    "Four.tilted", "Four.tilted_grid", "Four.tilted_scores", "Plane.decimal_collision",
    "SignedAxes.name_columns", "MarkedPaths.genuine", "Shtuka.joint_rank", "Shtuka.fixed_iff",
    "Shtuka.at_any_prime", "Shtuka.zero_cut", "Shtuka.two_tips", "Shtuka.designs",
    "Shtuka.absolute", "Shtuka.finite_layer", "Shtuka.threshold_places", "Shtuka.unary_small",
    "Shtuka.fixed_pairs", "Shtuka.all_marginals", "Shtuka.unseen",
    "Shtuka.curve", "Shtuka.no_decoder", "Marking.fixed_iff",
    "Regular.closed_level", "Last.coercive_image", "collision_count",
)}
SIZES = {CORE: (32, 315, 446), FULL: (1158, 292, 426)}
DIAGNOSTICS = "475974cd98ba0aa349082f0a1d6ef711886895bdab0a4014180ec4ce0cc95ef9"
PINS = {
    "Foundations/upstream.tsv": "a3467997291c7e088d2984c79e879e3599a8d3e7131f7b72153de24ff844296b",
    "results.csv": "e829a5e9c717daddca3d75f4cccccdad91c31a3e7e8267691bfcaede913c2cef",
    "lake-manifest.json": "3ae501e524eb13ab4e33de715f1a8162e6da03d5430147a8e4a8770a31df28fd",
    "lakefile.toml": "7ae1e8146f2f1ef8b3ff8ae211a48fcda84773c5b6c15083049e2f4189bcf719",
    "lean-toolchain": "8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
}
TOOLS = {
    "Audit.lean": "a6e014748d997af26f02928a5e475e9ab197ef2742ddd16c91ec9cef9987fdc4",
    "Inspect.lean": "ea7766b631f5d1dd6e9a412b53c027c99a8f5e01fa6f59dd91c45fdf9427c1a1",
    "InspectReader.lean": "ff581f68b042131460adc50a9bd2ba616bad7b0996b83c50a5d6ecc6015fc50f",
    "sources.tsv": "61bf5c233d74f21415150f1ea575ffc481f0f2fdb55ee4896e9010f16f6b3dcf",
}
APPROVED = {"propext", "Classical.choice", "Quot.sound"}
BANNED = re.compile(
    r"\b(?:sorry|sorryAx|admit|admitAx|axiom|constant|opaque|unsafe|partial|"
    r"native_decide|ofReduceBool|ofReduceNat|trustCompiler|run_tac|run_cmd|"
    r"run_meta|extern|implemented_by|implementedBy|unreachable|allow_sorry|"
    r"debug|sorry_if_sorry)\b"
    r"|\bset_option\s+(?:linter\.\S+|warn\.\S+|autoImplicit)\s+false"
    r"|(?:exact|apply)\?|decide\s*\+\s*native\b|#(?:eval|exit|guard_msgs)\b|by_elab\b|eval%"
    r"|\bset_option\s+(?:pp\.proofs|warningAsError|trustLevel|compiler\.)"
)
IMPORT = re.compile(r"^(?:public )?import\s+(?:all )?([A-Za-z0-9_.]+)", re.M)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")


def require(condition: bool, error: str) -> None:
    if not condition:
        raise ValueError(error)


def source_check(name: str, text: str) -> None:
    # A conservative first pass. A successful scan never replaces elaboration.
    if match := BANNED.search(text):
        line = 1 + text[:match.start()].count("\n")
        raise ValueError(f"Forbidden source construct in {name} on line {line}")
    require("\0" not in text, f"Invalid character in {name}")


DECL = re.compile(r"^(?:@\[[^]]+\]\s*)?(?:noncomputable )?"
                  r"(abbrev|def|structure|inductive|theorem|lemma|instance) ([\w.']+)", re.M)


def naming_check(name: str, content: str) -> None:
    require(name == CORE or re.fullmatch(r"SymplecticTomography\.[A-Z][a-zA-Z]*(?:[1-4])?", name),
            f"Unknown library or module name {name}")
    require(not re.search(r"\bM\d{5}\b|\b[vwfoVWFO]\d{6}\b", content), f"Encoded label in {name}")
    for role, label in DECL.findall(content):
        leaf = label.split(".")[-1]
        require(not re.search(r"_\d+$", leaf), f"Numeric suffix in {name} ({leaf})")
        if role in {"lemma", "theorem"}:
            # Mathlib identifiers such as mulVec retain their spelling as components.
            require(re.fullmatch(r"(?:[a-z][a-zA-Z0-9]*|Phi|B|M|N)(?:_[a-zA-Z0-9]+)*", leaf)
                    and (not re.search("[a-z][A-Z]", leaf) or "_" in leaf), f"Proof name {leaf}")
    for option in re.findall(r"\bset_option\s+(\S+)", content):
        require(option in {"maxHeartbeats", "maxRecDepth"}, f"Unexpected option in {name}")


def dependency_names(name: str, content: str) -> None:
    """Reject working labels, encoded identifiers and stale imports."""
    require(all(re.fullmatch(r"[A-Z][A-Za-z0-9]*", part) for part in name.split(".")),
            f"Module names must use UpperCamelCase in {name}")
    require(name.split(".")[0] in {"ArithmeticFoundation", "TensorFoundation", "AbsoluteShtuka"},
            f"Unknown library in {name}")
    require(not re.search(r"\bM\d{5}\b|[vwfoVWFO]\d{6}\b|\b[A-Z][a-zA-Z]+(?:6[6-8]|0[1])\b", content),
            f"Working label in {name}")
    for item in re.finditer(r"(?m)^(?:@\[[^\n]*?\]\s+)?(?:(?:private|protected|noncomputable)\s+)*"
                            r"(lemma|theorem|def|abbrev|class|structure|inductive)\s+([\w'.]+)", content):
        role, leaf = item[1], item[2].split(".")[-1]
        require(not re.search(r"_\d+$", leaf), f"Unexplained numeric suffix in {name} ({leaf})")
        if role in ("lemma", "theorem"):
            require(not re.search(r"[a-z][A-Z]", leaf) or "_" in leaf,
                    f"Use a proof name in snake case in {name} ({leaf})")
    if name == "AbsoluteShtuka" or name.startswith("AbsoluteShtuka."):
        for ns in re.findall(r"^namespace\s+(\S+)", content, re.M):
            require(not re.search(r"\d", ns), f"Numbered namespace {ns}")
        for proof in re.findall(r"^(?:@\[[^\n]*?\]\s+)?(?:(?:private|protected)\s+)?"
                                r"(?:lemma|theorem)\s+([\w'.]+)", content, re.M):
            require(re.fullmatch(r"[a-z][a-z0-9_']*", proof.split(".")[-1]),
                    f"Expected a snake_case theorem name in {name} ({proof})")


def axiom_reports(text: str) -> list[tuple[str, str]]:
    """Normalize two universe annotations. Distinguish an empty report from no report."""
    require("declaration uses 'sorry'" not in text, "Admission reported during elaboration")
    require("declaration uses 'admit'" not in text, "Admission reported during elaboration")
    universe_names = {"Classical.choice.{u}": "Classical.choice", "Quot.sound.{u}": "Quot.sound"}
    rows = []
    for name, raw in AXIOMS.findall(text):
        axioms = {universe_names.get(v.strip(), v.strip()) for v in raw.split(",")}
        require(not axioms - APPROVED, f"Unapproved axiom in {name} {axioms - APPROVED}")
        rows.append((name, ", ".join(sorted(axioms))))
    rows.extend((name, "none") for name in
                re.findall(r"^'([^']+)' does not depend on any axioms$", text, re.M))
    return sorted(rows)


def axiom_check(text: str) -> None:
    reports = {name for name, _ in axiom_reports(text)}
    required = EXPECTED | READER
    require(required <= reports, f"Missing reports {sorted(required - reports)}")


def sha(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as data:
        for block in iter(lambda: data.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def closure(files: dict[str, Path], root: str) -> set[str]:
    seen, stack = set(), [root]
    while stack:
        name = stack.pop()
        if name in seen or name.split(".")[0] == "Mathlib":
            continue
        require(name in files, f"Unresolved project import {name}")
        seen.add(name)
        stack.extend(IMPORT.findall(files[name].read_text()))
    return seen


def index_check(files, tree):
    with (tree / "results.csv").open() as data:
        rows = list(csv.DictReader(data))
    by_line = {(r["source"], int(r["line"])): r for r in rows}
    require(len({r["lean_declaration"] for r in rows}) == len(by_line) == len(rows),
            "Duplicate declaration or source address")
    uses = {CORE: set(), FULL: set()}
    core = closure(files, CORE)
    for module, file in files.items():
        if module.split(".")[0] != CORE:
            continue
        target = CORE if module in core else FULL
        content = file.read_text()
        relative = "src/lean/" + file.relative_to(tree).as_posix()
        for match in DECL.finditer(content):
            line = content.count("\n", 0, match.start()) + 1
            r = by_line.pop((relative, line), None)
            require(r is not None, f"Unindexed term in {module} line {line}")
            kind = ("inductive" if match[1] in {"structure", "inductive"} else
                    "theorem" if match[1] in {"theorem", "lemma", "instance"} else "definition")
            name = r["lean_declaration"]
            require(name.startswith(CORE + ".") and name.endswith("." + match[2]) and
                    r["kind"] == kind and r["audit_target"] == target, f"Wrong address for {name}")
            require(r["role"] and r["research_label"] and int(r["page"]) > 0, f"Unmapped {name}")
            uses[target].add(name)
    require(not by_line, f"Missing declaration {next(iter(by_line), '')}")
    for root, filename, main in [(CORE, "Inspect.lean", EXPECTED), (FULL, "InspectReader.lean", READER)]:
        nmodules, proofs, all_terms = SIZES[root]
        require(len(closure(files, root)) == nmodules, f"Wrong import count for {root}")
        require(len(uses[root]) == all_terms and main <= uses[root], f"Missing targets for {root}")
        require(sum(r["kind"] == "theorem" and r["audit_target"] == root for r in rows) == proofs,
                f"Wrong theorem count for {root}")
        check = (CHECKS / filename).read_text()
        source_check(filename, check)
        require(IMPORT.findall(check) == [root], filename)
        for cmd in ["#check @", "#print axioms "]:
            names = re.findall("^" + cmd + r"(\S+)$", check, re.M)
            require(names == sorted(uses[root]), f"Inspection list drift in {filename}")


def source_inventory(tree: Path = PROJECT) -> dict[str, Path]:
    tree = tree.resolve()
    for name, value in PINS.items():
        require(sha(tree / name) == value, f"Changed Lean input {name}")
    for name, value in TOOLS.items():
        require(sha(CHECKS / name) == value, f"Changed proof check {name}")
    require({p.name for p in CHECKS.rglob("*.lean")} == {n for n in TOOLS if n.endswith(".lean")}
            and len(list(CHECKS.rglob("*.lean"))) == 3, "Unexpected Lean test file")
    with (CHECKS / "sources.tsv").open() as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    with (tree / "Foundations/upstream.tsv").open() as src:
        upstream = {r["path"]: r["sha256"] for r in csv.DictReader(src, delimiter="\t")}
    inventory, used = {}, set()
    for row in rows:
        name = row["module"]
        require(name not in inventory, f"Duplicate module {name}")
        path = tree / row["path"]
        require(path.resolve() == path and path.is_relative_to(tree), f"Outside source {name}")
        require(sha(path) == row["sha256"], f"Source drift in {name}")
        adapted = name.startswith(("ArithmeticFoundation.", "TensorFoundation."))
        where = tree / "Foundations" if adapted else tree
        require(path == where / (name.replace(".", "/") + ".lean"), name)
        if adapted:
            relative = "src/" + path.relative_to(where).as_posix()
            require(upstream[relative] == row["original_sha256"], f"Upstream hash mismatch in {name}")
            change = "unchanged" if row["sha256"] == upstream[relative] else "adapted"
            require(change == row["change"] and row["source"] == "Alpöge–Anonymous–Claude", name)
            used.add(relative)
        else:
            group = "Absolute Shtuka" if name.startswith("AbsoluteShtuka.") else "Symplectic tomography"
            require(not row["original_sha256"] and row["source"] == group and row["change"] == "article", name)
        content = path.read_text()
        source_check(name, content)
        if name.split(".")[0] == CORE:
            naming_check(name, content)
        else:
            dependency_names(name, content)
        inventory[name] = path
    for name in ("LICENSE", "NOTICE"):
        require(sha(tree / "Foundations" / name) == upstream[name], f"Changed {name}")
    require(used | {"NOTICE", "LICENSE"} == set(upstream) and len(used) == 1070,
            "Incomplete source attribution")
    files = set()
    for folder, dirs, names in os.walk(tree):
        dirs[:] = [d for d in dirs if d != ".lake"]
        require(not any((Path(folder) / d).is_symlink() for d in dirs), f"Linked source in {folder}")
        files.update(Path(folder) / name for name in names if name.endswith(".lean"))
    require(files == set(inventory.values()) and set(inventory) == closure(inventory, FULL),
            "Unindexed or unreachable Lean source")
    index_check(inventory, tree)
    print(f"Checked {len(files)} proof sources, both import graphs and all indexed terms.", flush=True)
    return inventory


def run(command: list[str], directory: Path, log: Path, env: dict[str, str]) -> str:
    print(" ".join(command), flush=True)
    with log.open("w") as output:
        job = subprocess.run(command, cwd=directory, env=env, stdout=output,
                             stderr=subprocess.STDOUT, check=False)
    # A replay log alone only proves the checker started. Record the
    # actual process exit and the digest of the corresponding output.
    with (log.parent / "exits.tsv").open("a") as record:
        record.write(f"{log.name}\t{job.returncode}\t{sha(log)}\n")
    if job.returncode:
        lines = [line.strip() for line in log.read_text(errors="replace").splitlines() if line.strip()]
        cause = next((s for s in lines if "error:" in s.lower() or "unexpected axiom" in s.lower()),
                     lines[-1] if lines else "no diagnostic output")
        raise ValueError(f"{log.parent.name}/{log.name} exit {job.returncode}: {cause}")
    return log.read_text()


def validate_report(text: str, inventory: Path, modules: set[str]) -> None:
    with inventory.open() as src:
        records = list(csv.DictReader(src, delimiter="\t"))
    require(f"Project modules {len(modules)}\n" in text, "Incomplete project inventory")
    require(f"Project declarations {len(records)}\n" in text, "Incomplete declaration inventory")
    require(all(row["kind"] != "axiom" for row in records), "Project axiom")
    require({r["module"] for r in records} <= modules, "Wrong declaration owner")
    claims = EXPECTED | (READER if FULL in modules else set())
    require(claims <= {r["declaration"] for r in records if r["kind"] == "theorem"},
            "Missing paper theorem")
    require(set(re.findall("^Foundation (.*)$", text, re.M)) == APPROVED,
            "Unexpected or missing foundation in this project")
    require(set(re.findall(r"^Matched Init type and origin for (\S+)$", text, re.M)) == APPROVED,
            "Did not compare all three foundations with Init")


def diagnostics(text: str) -> str:
    """Record every accepted diagnostic at its source position, independent of job order."""
    linters = {"unusedSectionVars", "concreteInstances", "unusedVariables", "unusedSimpArgs",
               "unusedTactic", "unnecessarySimpa", "unnecessarySeqFocus"}
    rows = []
    for block in re.split(r"\n(?=warning: |[✔ℹ⚠✖] )", text):
        if not block.startswith("warning: "):
            continue
        m = re.match(r"warning: (Foundations/[\w/]+\.lean):(\d+):(\d+): (.*)", block)
        require(m is not None, "Warning outside the adapted inputs: " + block[:180])
        path, line, col, message = m.groups()
        hint = re.search(r"set_option linter\.(\w+) false", block)
        if hint and hint[1] in linters:
            category = hint[1]
        elif "deprecated" in message:
            category = "deprecated"
        elif "semireducible" in message:
            category = "classReducibility"
        elif message.startswith("Try this:"):
            category = "tacticSuggestion"
        elif re.match(r"exponent \d+ exceeds the threshold 256,", message):
            category = "exponentLimit"
        else:
            raise ValueError("Unclassified warning: " + block[:180])
        rows.append((path, int(line), int(col), category))
    require(len(rows) == len(re.findall(r"^warning:", text, re.M)), "Unread warning")
    require(not re.search(r"^(?:error:|.*: (?:error|warning):)|declaration uses '(?:sorry|admit)'",
                          text, re.M), "Unclassified diagnostic or admission")
    hint = ("Hint: The binding can be removed (if unused) or named `_` (if used implicitly). "
            "Alternatively, prefix the name with `_` to silence this warning:")
    require(not re.search(r"(?im)^(?!warning: ).*(?:\b(?:error|warning)(?:\([^)]*\))?:|✖)",
                          text.replace(hint, "")),
            "Unexpected error or warning")
    header = "source\tline\tcolumn\tcategory\n"
    return header + "".join(f"{p}\t{l}\t{c}\t{k}\n" for p, l, c, k in sorted(rows))


def build(work, dest, files, env):
    require(not (work / ".lake/build").exists(), "Project build directory must start empty")
    with measure(dest.parent, 'version') as note:
        version = run(["lean", "--version"], work, dest / "version.log", env)
        pin = (work / "lean-toolchain").read_text().strip().split(":v")[-1]
        require(f"version {pin}," in version, "Compiler differs from the pinned toolchain")
        note.append(pin)
    with measure(dest.parent, 'build') as note:
        log = run(["lake", "build", "+SymplecticTomography.All"], work, dest / "build.log", env)
        built = set(re.findall(r"\] Built (\S+) \(", log))
        require(set(files) <= built, f"Missing clean builds: {sorted(set(files) - built)[:5]}")
        note.append(f"{len(files)} modules")
    with measure(dest.parent, 'build_axioms') as note:
        axiom_check(log)
    with measure(dest.parent, 'diagnostics') as note:
        (dest / "diagnostics.tsv").write_text(diagnostics(log))
        require(sha(dest / "diagnostics.tsv") == DIAGNOSTICS,
                "The diagnostic locations and classes of the adapted inputs changed")
    with measure(dest.parent, 'objects') as note:
        validate_build(work, dest, files)
    with measure(dest.parent, 'controls') as note:
        controls = run(["lake", "env", sys.executable, "-B", str(CHECKS / "negative_tests.py")],
            work, dest / "controls.log", env)
        require("Positive control passed. All bad cases were rejected." in controls, "Missing control completion record")


def validate_build(work, dest, files):
    for filename in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        require(sha(work / filename) == sha(PROJECT / filename), f"Configuration drift in {filename}")
    source_inventory(work)
    for name in files:
        obj = work / ".lake/build/lib/lean" / (name.replace(".", "/") + ".olean")
        require(obj.is_file(), f"Missing object for {name}")
    lock = json.loads((work / "lake-manifest.json").read_text())
    with (dest / "revisions.tsv").open("w") as record:
        record.write("package\trevision\n")
        for dep in lock["packages"]:
            name = dep["name"]
            git = ["git", "-C", str(work / lock["packagesDir"] / name)]
            rev = subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip()
            require(rev == dep["rev"], f"Different revision for {name}")
            require(not subprocess.check_output(git + ["status", "--porcelain"]), f"Changed {name}")
            record.write(f"{name}\t{rev}\n")


def replay(work, dest, files, env, root):
    folder, source, expected = {
        "SymplecticTomography": ("core", "Inspect.lean", EXPECTED),
        "SymplecticTomography.All": ("reader", "InspectReader.lean", READER),
    }[root]
    with measure(dest.parent, folder + "_index") as note:
        modules = closure(files, root)
        with (PAPER / "src/lean/results.csv").open() as index:
            indexed = {r["lean_declaration"]: r["kind"] for r in csv.DictReader(index)
                       if r["audit_target"] == root}
        names = {name for name, kind in indexed.items() if kind == "theorem"}
        require(expected <= names, f"Missing primary results in the manuscript index for {root}")
        require((len(names), len(indexed)) == SIZES[root][1:],
                f"Wrong proof count for {root}")
        note.append(f"{len(indexed)} targets")
    log = dest / folder
    log.mkdir()
    path, table = log / "modules.txt", log / "declarations.tsv"
    path.write_text("\n".join(sorted(modules)) + "\n")
    with measure(dest.parent, folder + "_audit") as note:
        report = run(["lake", "env", "lean", "--run", str(CHECKS / "Audit.lean"),
                      root, str(path), str(table)], work, log / "audit.log", env)
        validate_report(report, table, modules)
        note.append(f"{len(modules)} modules")
    with measure(dest.parent, folder + "_coverage") as note:
        with table.open() as data:
            terms = {(row["declaration"], row["kind"]) for row in csv.DictReader(data, delimiter="\t")}
        require(indexed.items() <= terms, f"Missing declarations in {root} including {list(indexed.items() - terms)[:3]}")
        note.append(f"{len(indexed)} declarations")
    with measure(dest.parent, folder + "_axioms") as note:
        types = run(["lake", "env", "lean", str(CHECKS / source)], work, log / "statements.log", env)
        require(not re.search(r"(?:warning|error):", types), f"Inspection diagnostic in {root}")
        reports = axiom_reports(types)
        require([n for n, _ in reports] == sorted(indexed), f"Wrong axiom reports for {root}")
        (log / "axioms.tsv").write_text("declaration\tkind\taxioms\n" + "".join(
            f"{name}\t{indexed[name]}\t{axioms}\n" for name, axioms in reports))
        note.append(f"{len(reports)} reports")
    with measure(dest.parent, folder + "_replay") as note:
        result = run(["lake", "env", "leanchecker", "--fresh", "-v", root],
                     work, log / "replay.log", env)
        require(len(diagnostics(result).splitlines()) == 1 and "⚠" not in result, "Replay diagnostic")
        require(f"replaying {root} with --fresh" in result, f"Missing fresh replay of {root}")
        note.append(root)
    print(f"{root} · {len(modules)} modules · {len(reports)} targets · fresh kernel exit 0", flush=True)


if __name__ == "__main__":
    if sys.argv[1:2] != ["--sources"] or len(sys.argv) > 3:
        raise SystemExit("Use --sources here or the article driver under src for the full run.")
    preflight(Path(sys.argv[2]), sys.modules[__name__]) if len(sys.argv) == 3 else source_inventory()
