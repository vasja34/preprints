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
CORE = "Observations"
FULL = CORE + ".All"
EXPECTED = set(['Observations.Deduction.adequacy', 'Observations.Deduction.completion', 'Observations.Deduction.forced_different', 'Observations.Deduction.forced_equal', 'Observations.Deduction.four_questions', 'Observations.Deduction.independent', 'Observations.Deduction.separation', 'Observations.Deduction.single_context', 'Observations.Deduction.smallest', 'Observations.Deduction.stable_iff_join', 'Observations.Examples.buy_ray', 'Observations.Examples.changed', 'Observations.Examples.disappears', 'Observations.Examples.exposed_cases', 'Observations.Examples.five_leaves', 'Observations.Examples.flat_below', 'Observations.Examples.local_parity', 'Observations.Examples.match_join', 'Observations.Examples.missing_correct', 'Observations.Examples.pair_decision', 'Observations.Examples.parity_fails', 'Observations.Examples.parity_unbounded', 'Observations.Examples.permitted', 'Observations.Examples.permitted_iff', 'Observations.Examples.pick_optimal', 'Observations.Examples.price_extra', 'Observations.Examples.reads_cap', 'Observations.Examples.sign_decision', 'Observations.Examples.sign_onset', 'Observations.Examples.sign_price', 'Observations.Examples.three_regions', 'Observations.Examples.unrestricted_sets', 'Observations.Ground.decision', 'Observations.Ground.three_outcomes', 'Observations.Presentation.list_bridge', 'Observations.Presentation.raw_bridge', 'Observations.Presentation.splits_exactly', 'Observations.Signed.backwards', 'Observations.Signed.classify', 'Observations.Signed.collapsed_square', 'Observations.Signed.enough_roots', 'Observations.Signed.every_profile', 'Observations.Signed.exactly_two', 'Observations.Signed.faithful', 'Observations.Signed.first_success', 'Observations.Signed.forgotten', 'Observations.Signed.hierarchy', 'Observations.Signed.identity_reference', 'Observations.Signed.image_points', 'Observations.Signed.internal_obstruction', 'Observations.Signed.length_action', 'Observations.Signed.named_identity_bound', 'Observations.Signed.named_mark', 'Observations.Signed.none_neutral', 'Observations.Signed.nonzero_idempotent_iff_unit', 'Observations.Signed.product_descends', 'Observations.Signed.same_identities', 'Observations.Signed.scalar_cancel', 'Observations.Signed.scalar_language', 'Observations.Signed.signed_bridge', 'Observations.Signed.silence', 'Observations.Signed.success_iff', 'Observations.Signed.success_one', 'Observations.Signed.success_question', 'Observations.Signed.success_unique', 'Observations.Signed.successes_changed', 'Observations.active_record', 'Observations.actual_paths', 'Observations.all_pairs', 'Observations.balanced_plan', 'Observations.before_threshold', 'Observations.block_width', 'Observations.build_correct', 'Observations.cap_budget', 'Observations.cap_read', 'Observations.compile_read', 'Observations.conflict', 'Observations.decide_price', 'Observations.definable', 'Observations.design_decides', 'Observations.early', 'Observations.early_profile', 'Observations.extra_width', 'Observations.finite_price', 'Observations.finite_restricted', 'Observations.first_price', 'Observations.first_profile', 'Observations.fixed_pack', 'Observations.flatten_exact', 'Observations.generated_at', 'Observations.insufficient_depth', 'Observations.joins_hide', 'Observations.joins_recover', 'Observations.least_depth', 'Observations.least_width', 'Observations.next_pair', 'Observations.next_width', 'Observations.no_extra_depth', 'Observations.pack', 'Observations.price', 'Observations.price_necessary', 'Observations.query_bound', 'Observations.realize_gen', 'Observations.restricted_depth', 'Observations.right_regular', 'Observations.search_iff', 'Observations.shallow', 'Observations.split_local', 'Observations.stabilizer', 'Observations.tabulation', 'Observations.threshold_price', 'Observations.threshold_width', 'Observations.two_markers', 'Observations.width_bound'])
READER = set(['Observations.Alternative.arbitrary_cycle', 'Observations.Alternative.faithful', 'Observations.Cycles.classification', 'Observations.Cycles.maps_orbit', 'Observations.Cycles.pattern_scale', 'Observations.Cycles.pattern_sum', 'Observations.Cycles.unique_cycle', 'Observations.Cycles.word_orbit', 'Observations.Deduction.withhold_each', 'Observations.Examples.all_rows', 'Observations.Examples.opposite_tie', 'Observations.Examples.sample_limit', 'Observations.Examples.three_example', 'Observations.Examples.three_states', 'Observations.Ground.row_counts', 'Observations.Ideals.classify', 'Observations.Ideals.levels', 'Observations.Ideals.matrix_prime', 'Observations.Ideals.matrix_subgroups', 'Observations.Ideals.powers', 'Observations.Ideals.prime_exchange', 'Observations.Ideals.prime_interval', 'Observations.Ideals.strict_gap', 'Observations.Ratios.equivalent', 'Observations.Ratios.ext', 'Observations.Ratios.faithful', 'Observations.Ratios.field_laws', 'Observations.Ratios.finite_failure', 'Observations.Ratios.fraction_rigid', 'Observations.Ratios.inverse', 'Observations.Ratios.positive_cone', 'Observations.Ratios.preserves_names', 'Observations.Rotor.long_example', 'Observations.Rotor.long_rows', 'Observations.Rotor.many_starts', 'Observations.Rotor.matching_margins', 'Observations.Rotor.repeated_starts', 'Observations.Rotor.run_distinct', 'Observations.Rotor.same_start', 'Observations.Rotor.short_example', 'Observations.Rotor.short_rows', 'Observations.Rotor.slot_read', 'Observations.Rotor.third_mark', 'Observations.Rotor.transfer', 'Observations.Rotor.triangle', 'Observations.Scalars.centre', 'Observations.Scalars.detected', 'Observations.Signed.additive_lift', 'Observations.Signed.literal_failure', 'Observations.Signed.literal_success', 'Observations.Signed.stability_needed', 'Observations.Signed.unique_period', 'Observations.Tables.connected_presentation', 'Observations.Tables.deterministic', 'Observations.Tables.least_period', 'Observations.Tables.matrix_rule', 'Observations.Tables.one_column', 'Observations.Tables.singular_iff', 'Observations.Tables.unbounded', 'Observations.Tables.word_lift', 'Observations.Trials.both_ends', 'Observations.Trials.feedback', 'Observations.Trials.fixed_criterion', 'Observations.Trials.fixed_four', 'Observations.Trials.fixed_three', 'Observations.Trials.fixed_verdict', 'Observations.Trials.hidden', 'Observations.Trials.law_iff', 'Observations.Trials.no_fixed_pair', 'Observations.Trials.rivals_exist', 'Observations.Trials.search_written', 'Observations.Trials.singleton_law', 'Observations.Trials.true_replies', 'Observations.Trials.unbounded_names'])
SIZES = {'Observations': [73, 608, 844], 'Observations.All': [115, 277, 441]}
PINS = {'lean-toolchain': '8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205', 'lakefile.toml': '1ffdd3193d68ae7d8e6b6ee3eed4c6784f8427a07b2e972d1cce364405736dd9', 'lake-manifest.json': '900bab8c16d66fc4bbfd0d2075394c913719bf120b5de53a53cc46656b6e67d9', 'results.csv': '2f43d856f15784a6602bfe1f2efaef25cdd35a1198c7e3deb4419441aaf83c9f'}
TOOLS = {'Audit.lean': 'a6e014748d997af26f02928a5e475e9ab197ef2742ddd16c91ec9cef9987fdc4', 'Inspect.lean': '52098192fc8991938185e944cdb91749b732bc3d4c113d08e93dcbd2eb2130f7', 'InspectReader.lean': 'f3cffbb78505dd600712bb0c6068309583856ef4dff1f9f8d6baf466eaf4cdb0', 'sources.tsv': '90bae1e4273e588132d65325259a2f78faff3ee215c6b35bf906e914e29141bf', 'negative_tests.py': 'cc28a4c568913704a5268b4399b0f4d70013c99a6b85e6cbe43d98f6f842bb9e', 'check.py': 'de9e6bb6c4122ca075b32fe35e5725b405aec512ceed7c5890a6627234451aae', 'progress.py': '7a67867a01385c5349e7dd19d9b61cac9493398bf8792c43e391f74a3bc55016'}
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
    require(name == CORE or re.fullmatch(r"Observations\.[A-Z][a-zA-Z]*", name),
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
        if name in seen or name == "Std":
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
    require(json.loads((tree / "lake-manifest.json").read_text())["packages"] == [],
            "A dependency outside the pinned Lean distribution is not part of this project")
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
        log = run(["lake", "build", "+Observations.All"], work, dest / "build.log", env)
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
        require(lock["packages"] == [], "External dependency in the build")


def replay(work, dest, files, env, root):
    folder, source, expected = {
        "Observations": ("core", "Inspect.lean", EXPECTED),
        "Observations.All": ("reader", "InspectReader.lean", READER),
    }[root]
    with measure(dest.parent, folder + "_index") as note:
        modules = closure(files, root)
        with (PAPER / "src/lean/results.csv").open() as index:
            indexed = {r["lean_declaration"]: r["kind"] for r in csv.DictReader(index)
                       if r["audit_target"] == root}
        names = {name for name, kind in indexed.items() if kind == "theorem"}
        require(expected <= names, f"Missing primary results in the manuscript index for {root}")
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
