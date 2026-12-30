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
CORE = "Observables"
FULL = CORE + ".All"
EXPECTED = set(['Observables.allowance_count', 'Observables.area_limit', 'Observables.bills', 'Observables.boundary_check', 'Observables.budget_interval', 'Observables.chord_deficit', 'Observables.coarse_bound', 'Observables.coarse_divergence', 'Observables.corner_limit', 'Observables.disc', 'Observables.disk_in_window', 'Observables.endpoint', 'Observables.firstExcess', 'Observables.firstTray', 'Observables.flat_size', 'Observables.free_only', 'Observables.group_price', 'Observables.histogram_words', 'Observables.independent_budgets', 'Observables.last_bin', 'Observables.norm', 'Observables.normalized', 'Observables.outruns', 'Observables.pay_head', 'Observables.positive_disc', 'Observables.prefix_bills', 'Observables.recover_window', 'Observables.rescaled_limits', 'Observables.resolved_squeeze', 'Observables.row_bounds', 'Observables.row_identity', 'Observables.same_prefix', 'Observables.secondTray', 'Observables.shift', 'Observables.spend', 'Observables.strict_gap', 'Observables.total_test', 'Observables.trace_shift', 'Observables.tray_check', 'Observables.unseen_axis', 'Observables.window', 'Observables.window_rows', 'Observables.words', 'Observables.worst_depth'])
READER = set(['Observables.admitted', 'Observables.conjugate_signs', 'Observables.depth_step', 'Observables.distinct_bound', 'Observables.golden', 'Observables.growth_action', 'Observables.legal', 'Observables.opposite_diagonal', 'Observables.phi_bounds', 'Observables.quarter', 'Observables.ratio_limit', 'Observables.square_test', 'Observables.squares', 'Observables.three_prime', 'Observables.threshold', 'Observables.turns'])
SIZES = {'Observables': [7, 32, 44], 'Observables.All': [10, 11, 16]}
PINS = {'lean-toolchain': '8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205', 'lakefile.toml': '0f70ed73e470cb5893ba940a304083c6aefc6380331f960ad5205f2f400d22a5', 'lake-manifest.json': 'e5fea2a96a0f4c872c9d7a6c8abbe0d0179af740cd35dcb0829b97fbd9e6790d', 'results.csv': 'de14f8b537c14bc55c86f85b0fd5a0ae643ab36c90298b25533a5d3d9addc91a'}
TOOLS = {'Audit.lean': 'a6e014748d997af26f02928a5e475e9ab197ef2742ddd16c91ec9cef9987fdc4', 'Inspect.lean': 'd292214349ed1fde61dba64d5408e1b1f4f7793a855dced9cddc293284234f97', 'InspectReader.lean': 'c561b02f9bd9eeda419531df8c958295d020209feee61c70cf74df8b7ddbae9e', 'sources.tsv': '2f7d2ca03a419c055d7ca2730b1716982a8034bdb056049a9a316123ac0e75a8', 'negative_tests.py': '675e5f9884bad253f9a8d9c27acb8871ad082d191e8d5bcff0b4442f37fc07b9', 'check.py': 'cdf3a7a4e1d328be6894101f44ac73080586566d77f421cd6ef0ba1f858e401d', 'progress.py': '7a67867a01385c5349e7dd19d9b61cac9493398bf8792c43e391f74a3bc55016'}
DIAGNOSTICS = '6a71ac4412a945fc3d51bdf2694aba7c23789acb3cf9e087f3f1e9eb4d76c771'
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
AXIOMS = re.compile(r"^'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]$", re.M)
LAKE_INFO = re.compile(r"^info: [^\r\n]+?\.lean:\d+:\d+: (?=')", re.M)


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
    require(name == CORE or re.fullmatch(r"Observables\.[A-Z][a-zA-Z]*", name),
            f"Unknown library or module name {name}")
    require(not re.search(r"\bM\d{5}\b|\b[vwfoVWFO]\d{6}\b", content), f"Encoded label in {name}")
    for role, label in DECL.findall(content):
        leaf = label.split(".")[-1]
        require(not re.search(r"_\d+$", leaf), f"Numeric suffix in {name} ({leaf})")
        if role in {"lemma", "theorem"}:
            # Theorems have descriptive lower-case components.
            require(re.fullmatch(r"[a-z][a-zA-Z0-9]*(?:_[a-zA-Z0-9]+)*", leaf)
                    and (not re.search("[a-z][A-Z]", leaf) or "_" in leaf), f"Proof name {leaf}")
    for option in re.findall(r"\bset_option\s+(\S+)", content):
        require(option in {"maxHeartbeats", "maxRecDepth"}, f"Unexpected option in {name}")


def axiom_reports(text: str) -> list[tuple[str, str]]:
    """Normalize two universe annotations. Distinguish an empty report from no report."""
    require("declaration uses 'sorry'" not in text, "Admission reported during elaboration")
    require("declaration uses 'admit'" not in text, "Admission reported during elaboration")
    universe_names = {"Classical.choice.{u}": "Classical.choice", "Quot.sound.{u}": "Quot.sound"}
    rows = []
    # Lake adds source positions to both kinds of report. Direct Lean does not.
    text = LAKE_INFO.sub("", text)
    for name, raw in AXIOMS.findall(text):
        axioms = {universe_names.get(v.strip(), v.strip()) for v in raw.split(",")}
        require(not axioms - APPROVED, f"Unapproved axiom in {name} {axioms - APPROVED}")
        rows.append((name, ", ".join(sorted(axioms))))
    rows.extend((name, "none") for name in
                re.findall(r"^'([^'\n]+)' does not depend on any axioms$", text, re.M))
    return sorted(rows)


def axiom_check(text: str) -> None:
    entries = axiom_reports(text)
    reports = {name for name, _ in entries}
    required = EXPECTED | READER
    require(len(entries) == len(reports), "Duplicate build-time axiom report")
    require(required <= reports, f"Missing reports {sorted(required - reports)}")
    require(reports <= required, f"Unexpected reports {sorted(reports - required)}")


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
        if name in seen or name.startswith("Mathlib."):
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
                    "theorem" if match[1] in {"theorem", "lemma"} else "definition")
            name = r["lean_declaration"]
            require(name.startswith(CORE + ".") and name.endswith("." + match[2]) and
                    r["kind"] == kind and r["audit_target"] == target, f"Wrong address for {name}")
            require(r["role"] and r["research_label"] and int(r["page"]) > 0, f"Unmapped {name}")
            uses[target].add(name)
    require(not by_line, f"Missing declaration {next(iter(by_line), '')}")
    for root, filename, main in [(CORE, "Inspect.lean", EXPECTED), (FULL, "InspectReader.lean", READER)]:
        nmodules, proofs, all_terms = SIZES[root]
        require(len(closure(files, root)) == nmodules, f"Wrong import count for {root}")
        require(len(uses[root]) == all_terms and main == uses[root], f"Missing targets for {root}")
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
    packages = json.loads((tree / "lake-manifest.json").read_text())["packages"]
    require(len(packages)==9 and all(p["type"]=="git" and re.fullmatch(r"[0-9a-f]{40}",p["rev"])
                                  for p in packages), "Unpinned dependencies in lake-manifest.json")
    inventory = {}
    for row in rows:
        name = row["module"]
        require(name not in inventory, f"Duplicate module {name}")
        path = tree / row["path"]
        require(path.resolve() == path and path.is_relative_to(tree), f"Outside source {name}")
        require(sha(path) == row["sha256"], f"Source drift in {name}")
        require(path == tree / (name.replace(".", "/") + ".lean"), name)
        content = path.read_text()
        source_check(name, content)
        naming_check(name, content)
        inventory[name] = path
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


MAX_OUTPUT = 32 * 1024 * 1024


def run(command: list[str], directory: Path, log: Path, env: dict[str, str]) -> str:
    """Fail explicitly on runaway output. Never accept checks of a partial log."""
    print(" ".join(command), flush=True)
    remaining = MAX_OUTPUT
    truncated = False
    with log.open("wb") as output, subprocess.Popen(
        command, cwd=directory, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    ) as job:
        try:
            while chunk := job.stdout.read1(65536):
                output.write(chunk[:remaining])
                remaining -= len(chunk)
                if remaining < 0:
                    truncated = True
                    output.write(b"\nVerification stopped. Output limit exceeded.\n")
                    job.kill()
                    break
        except BaseException:
            job.kill()
            raise
    # A replay log alone only proves the checker started. Record the
    # actual process exit and the digest of the corresponding output.
    with (log.parent / "exits.tsv").open("a") as record:
        record.write(f"{log.name}\t{job.returncode}\t{sha(log)}\n")
    where = f"{log.parent.name}/{log.name} exit {job.returncode}"
    require(not truncated, f"{where}: output exceeds {MAX_OUTPUT} bytes, incomplete log")
    if job.returncode:
        cause = "no diagnostic output"
        with log.open(errors="replace") as lines:
            for line in lines:
                if line.strip():
                    cause = line.strip()[:800]
                    if "error:" in cause.lower() or "unexpected axiom" in cause.lower():
                        break
        raise ValueError(f"{where}: {cause}")
    return log.read_text()


def validate_report(text: str, inventory: Path, modules: set[str]) -> None:
    with inventory.open() as src:
        records = list(csv.DictReader(src, delimiter="\t"))
    require(f"Project modules {len(modules)}\n" in text, "Incomplete project inventory")
    require(f"Project declarations {len(records)}\n" in text, "Incomplete declaration inventory")
    require(all(row["kind"] != "axiom" for row in records), "Project axiom")
    require({r["module"] for r in records} <= modules, "Wrong declaration owner")
    require(set(re.findall("^Foundation (.*)$", text, re.M)) == APPROVED,
            "Unexpected or missing foundation in this project")
    require(set(re.findall(r"^Matched Init type and origin for (\S+)$", text, re.M)) == APPROVED,
            "Did not compare all three foundations with Init")


def validate_owners(inventory, modules):
    with inventory.open() as src:
        records = list(csv.DictReader(src, delimiter="\t"))
    claims = EXPECTED | (READER if FULL in modules else set())
    # Build-time and reader lists also contain structures and definitions.
    # The second closure includes *both* sets, even when its axiom file only
    # repeats the extra names. Preserve ownership and kind in the join.
    with (PROJECT / "results.csv").open() as f:
        required = {(Path(r["source"]).relative_to("src/lean").with_suffix("").as_posix().replace("/", "."),
                     r["kind"], r["lean_declaration"]) for r in csv.DictReader(f)
                    if r["lean_declaration"] in claims}
    require({n for _, _, n in required} == claims and len(required) == len(claims),
            "Incomplete indexed declarations")
    actual = {(r["module"], r["kind"], r["declaration"]) for r in records}
    missing = sorted(required - actual)
    require(not missing, f"Missing or misclassified paper declaration {missing[:3]}")


def diagnostics(text: str) -> str:
    """This project accepts no warnings or admissions."""
    for row in text.splitlines():
        require(not re.search(r"(?:\b(?:warning|error|panic|fatal)\b:|⚠|✖|declaration uses ')", row, re.I),
                "Unexpected diagnostic " + row)
    return "source\tline\tcolumn\tcategory\n"


def build(work, dest, files, env):
    require(not (work / ".lake/build").exists(), "Project build directory must start empty")
    with measure(dest.parent, 'version') as note:
        version = run(["lean", "--version"], work, dest / "version.log", env)
        pin = (work / "lean-toolchain").read_text().strip().split(":v")[-1]
        require(f"version {pin}," in version, "Compiler differs from the pinned toolchain")
        note.append(pin)
    with measure(dest.parent, 'build') as note:
        log = run(["lake", "build", "+Observables.All"], work, dest / "build.log", env)
        built = set(re.findall(r"\] Built (\S+) \(", log))
        require(set(files) <= built, f"Missing clean builds: {sorted(set(files) - built)[:5]}")
        note.append(f"{len(files)} modules")
    with measure(dest.parent, 'build_axioms') as note:
        axiom_check(log)
        entries = axiom_reports(log)
        note.append(f"{len(entries)} reports, {sum(a == 'none' for _, a in entries)} axiom-free")
    with measure(dest.parent, 'diagnostics') as note:
        (dest / "diagnostics.tsv").write_text(diagnostics(log))
        require(sha(dest / "diagnostics.tsv") == DIAGNOSTICS,
                "Unexpected build diagnostic")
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
        "Observables": ("core", "Inspect.lean", EXPECTED),
        "Observables.All": ("reader", "InspectReader.lean", READER),
    }[root]
    with measure(dest.parent, folder + "_index") as note:
        modules = closure(files, root)
        with (PAPER / "src/lean/results.csv").open() as index:
            indexed = {r["lean_declaration"]: r["kind"] for r in csv.DictReader(index)
                       if r["audit_target"] == root}
        names = {name for name, kind in indexed.items() if kind == "theorem"}
        require(expected == set(indexed), f"Different build-time and manuscript lists for {root}")
        require((len(names), len(indexed)) == tuple(SIZES[root][1:]),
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
        validate_owners(table, modules)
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
