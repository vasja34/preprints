"""Source inventory, proof audits and independent fresh replays for the two import roots."""
from __future__ import annotations

import csv
import hashlib
import json
import sys
import os
import re
import subprocess
from pathlib import Path

CHECKS = Path(__file__).resolve().parent
sys.path.insert(0, str(CHECKS))
from progress import measure, preflight
PAPER = CHECKS.parents[1]
PROJECT = PAPER / "src" / "lean"
EXPECTED = {'History.diagram_injective', 'History.restricted_input', 'History.meet_membership', 'History.disjoint_constraints', 'History.complete_row', 'History.repeat_dim', 'History.coord_increment', 'History.image_eq_read', 'History.wired_eq', 'History.column_detection', 'History.column_decision', 'History.column_prediction', 'History.marginal_size', 'History.marginal_total', 'History.volume_pair', 'History.volume_rotate', 'History.volume_flag', 'History.side_mass', 'History.volume_halves', 'History.axis_nonneg', 'History.box_mass', 'History.axis_total', 'History.exchange_twice', 'History.label_mass', 'History.equal_labels', 'History.aux_formula', 'History.pair_only', 'History.aux_size', 'History.aux_overlap', 'History.row_mass', 'History.xy_mass', 'History.xz_mass', 'History.yz_mass', 'History.xyz_mass', 'History.bare_total', 'History.same_total', 'History.single_error', 'History.aligned_gap', 'History.outside_gain', 'History.union_bound', 'History.finite_obstruction', 'History.of_depth', 'History.entries', 'History.no_repeats', 'History.all_valid', 'History.card', 'History.distinct', 'History.paired_card', 'History.shared_marks', 'History.nested_marks', 'History.excludes', 'History.mixed', 'History.exact_triple', 'History.tag_sum', 'History.plain_sum', 'History.state_total', 'History.state_positive', 'History.four_modular', 'History.block_meet', 'History.block_rank', 'History.twin_size', 'History.twin_block', 'History.twin_separate', 'History.separate_block', 'History.separate_rank', 'History.sub_rank', 'History.sub_meet', 'History.part_rank', 'History.part_meet', 'History.part_le', 'History.twin_injective', 'History.twin_rank', 'History.twin_meet', 'History.split_exact', 'History.common_lower', 'History.triple_upper', 'History.independent', 'History.guarantee', 'History.parabola', 'History.best_cut', 'History.parity', 'History.anchored_zero', 'History.last_zero', 'History.anchor', 'History.shorter', 'History.suffix_grows', 'History.panel_step', 'History.attained', 'History.tile_nested', 'History.twin_restrictions', 'History.side_restrictions', 'History.one_side_meet', 'History.tile_single', 'History.tile_pairs', 'History.tile_triple', 'History.tile_opposite', 'History.next_slice', 'History.height_slice', 'History.through_levels', 'History.filled_step', 'History.full_after_rows', 'History.vanish_columns', 'History.raw_columns', 'History.from_columns', 'History.sum_levels', 'History.atom_symm', 'History.atoms_positive', 'History.lower_joint', 'History.upper_joint', 'History.extreme_margin', 'History.mass_law', 'History.diagonal_meet', 'History.field_gain', 'History.band_gain', 'History.prefix_mass', 'History.suffix_rule', 'History.delay', 'History.raised_auxiliary', 'History.signed_counts', 'History.zero_balance', 'History.middle_third', 'History.both_cuts', 'History.both_decision', 'History.both_search', 'History.nested_extreme', 'History.four_nested', 'History.four_shared', 'History.block_volume', 'History.block_singles', 'History.block_pairs', 'History.mixed_four', 'History.twin_xz', 'History.twin_y', 'History.tilted_triple', 'History.complement_y', 'History.density_pos', 'History.loss_integral', 'History.shifted_loss', 'History.normal_floor', 'History.normal_ceiling', 'History.strip_continuous', 'History.strip_decreases', 'History.strip_integrable', 'History.cut_tail', 'History.strict_end', 'History.strict_band', 'History.normal_obstruction', 'History.key_valid', 'History.address_iff', 'History.reading', 'History.key_value', 'History.blind', 'History.single_gap', 'History.single_iff', 'History.matched', 'History.pooled_bounds', 'History.pooled_gap', 'History.pooled_iff', 'History.one_of_all', 'History.robust', 'History.link_symmetric', 'History.group_at_least', 'History.link_mass', 'History.total_weight', 'History.average_pair', 'History.centre_comparison', 'History.rare_bounds', 'History.rare_rate', 'History.prediction', 'History.detection', 'History.slant_rank', 'History.slant_meet', 'History.mask_inter', 'History.mask_dim', 'History.weight_modular', 'History.select_meet', 'History.select_rank', 'History.slant_size', 'History.slant_zero', 'History.slant_half', 'History.transcript', 'History.witness_budget', 'History.strategy_lower', 'History.strategy_upper', 'History.search_iff', 'History.singleton', 'History.exp_rate', 'History.squeeze_rate', 'History.normal_rate', 'History.power_rate', 'History.rate_two', 'History.reduced_lower', 'History.reduced_product', 'History.reduced_three', 'History.disjoint_triple', 'History.other_ne_ref', 'History.scale_bound', 'History.scale_decision', 'History.exact_gap', 'History.cross_pair', 'History.joint_example', 'History.least_gap', 'History.common_table', 'History.scale_iff', 'History.common_masks', 'History.eighth_margin', 'History.cap_strict', 'History.critical_mass', 'History.residual', 'History.same_bit', 'History.no_signal', 'History.membership', 'History.reference_count', 'History.noisy_schedule', 'History.budget_lower', 'History.budget_iff', 'History.mask_tolerance', 'History.sum_sectors', 'History.sector_masses', 'History.tile_total', 'History.recovered_weights', 'History.recover_atoms', 'History.recover_box', 'History.ordered_auxiliary', 'History.central_identity', 'History.marked_meet', 'History.combined_eq', 'History.marked_rank', 'History.both_sizes', 'History.both_intersections', 'History.saturated_join'}
READER = {'History.transport_zero', 'History.involution', 'History.relabel', 'History.controls', 'History.hidden_aggregate', 'History.hand_pair', 'History.hand_later', 'History.hand_ranges', 'History.hand_gap', 'History.hand_counts', 'History.hand_budget', 'History.hand_scale', 'History.hand_search'}
INDEX_TOTALS = {'core': (231, 410), 'reader': (13, 14)}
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
IMPORT = re.compile(r"^(?:public )?import\s+([A-Za-z0-9_.]+)", re.M)
# Lean prints bare reports. Lake adds a location to each information message.
REPORT_PREFIX = r"^(?:info: [\w./-]+\.lean:\d+:\d+: )?"
AXIOMS = re.compile(REPORT_PREFIX + r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]$", re.M)
AXIOM_FREE = re.compile(REPORT_PREFIX + r"'([^'\n]+)' does not depend on any axioms$", re.M)


def require(condition: bool, error: str) -> None:
    if not condition:
        raise ValueError(error)


def source_check(name: str, text: str) -> None:
    # A conservative first pass. A successful scan never replaces elaboration.
    if match := BANNED.search(text):
        line = 1 + text[:match.start()].count("\n")
        raise ValueError(f"Forbidden source construct in {name} on line {line}")
    require("\0" not in text, f"Invalid character in {name}")


def naming_check(name: str, content: str) -> None:
    """Reject working labels, encoded identifiers and stale imports."""
    require(all(re.fullmatch(r"[A-Z][A-Za-z0-9]*", part) for part in name.split(".")),
            f"Module names must use UpperCamelCase in {name}")
    require(name.split(".")[0] in {"History"},
            f"Unknown library in {name}")
    require(not re.search(r"\bM\d{5}\b|[vwfoVWFO]\d{6}\b|\b[A-Z][a-zA-Z]+(?:6[6-9]|7[01]|0[1])\b", content),
            f"Working label in {name}")
    for item in re.finditer(r"(?m)^(?:@\[[^\n]*?\]\s+)?(?:(?:private|protected|noncomputable)\s+)*"
                            r"(lemma|theorem|def|abbrev|class|structure|inductive)\s+([\w'.]+)", content):
        role, leaf = item[1], item[2].split(".")[-1]
        require(not re.search(r"_\d+$", leaf), f"Unexplained numeric suffix in {name} ({leaf})")
        if role in ("lemma", "theorem"):
            require(not re.search(r"[a-z][A-Z]", leaf) or "_" in leaf,
                    f"Use a proof name in snake case in {name} ({leaf})")
    if name.split(".")[0] in {"History"}:
        for ns in re.findall(r"^namespace\s+(\S+)", content, re.M):
            require(not re.search(r"\d", ns), f"Numbered namespace {ns}")
        for proof in re.findall(r"^(?:@\[[^\n]*?\]\s+)?(?:(?:private|protected)\s+)?"
                                r"(?:lemma|theorem)\s+([\w'.]+)", content, re.M):
            leaf = proof.split(".")[-1]
            require(re.fullmatch(r"[a-z][a-z0-9_']*", leaf),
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
                AXIOM_FREE.findall(text))
    return sorted(rows)


def axiom_check(text: str) -> None:
    names = [name for name, _ in axiom_reports(text)]
    wanted = EXPECTED | READER
    require(wanted <= set(names), f"Missing reports {sorted(wanted - set(names))}")
    require(len(names) == len(wanted), "Unexpected or repeated build-time axiom report")


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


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


def source_inventory(tree: Path = PROJECT) -> dict[str, Path]:
    with (PAPER / "tests/lean/sources.tsv").open() as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    tree = tree.resolve()
    inventory = {}
    for row in rows:
        name = row["module"]
        require(name not in inventory, f"Duplicate module {name}")
        path = tree / row["path"]
        require(path.resolve() == path and path.is_relative_to(tree), f"Outside source {name}")
        require(sha(path) == row["sha256"], f"Source drift in {name}")
        require(path.as_posix().endswith("/" + name.replace(".", "/") + ".lean"), name)
        content = path.read_text()
        source_check(name, content)
        naming_check(name, content)
        inventory[name] = path
    files = set()
    for folder, dirs, names in os.walk(tree):
        dirs[:] = [d for d in dirs if d != ".lake"]
        require(not any((Path(folder) / d).is_symlink() for d in dirs), f"Linked source in {folder}")
        files.update(Path(folder) / name for name in names if name.endswith(".lean"))
    require(files == set(inventory.values()) and len(files) == len(inventory) == 33,
            "Unindexed or missing Lean source")
    for root, expected in (("History", 31), ("History.All", 33)):
        graph = closure(inventory, root)
        require(len(graph) == expected, f"Wrong import count for {root}")
    print(f"Checked all {len(files)} proof sources and both import closures.", flush=True)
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
    require(EXPECTED <= {r["declaration"] for r in records if r["kind"] == "theorem"},
            "Missing paper theorem")
    require(set(re.findall("^Foundation (.*)$", text, re.M)) == APPROVED,
            "Unexpected or missing foundation in this project")
    require(set(re.findall(r"^Matched Init type and origin for (\S+)$", text, re.M)) == APPROVED,
            "Did not compare all three foundations with Init")


def diagnostics(text: str) -> str:
    """No warnings or admissions are accepted from the article or its dependencies."""
    issue = re.search(r"(?mi)^(?:.*(?:warning|error)(?:\([^)]+\))?:|.*declaration uses '(?:sorry|admit)').*",text)
    require(issue is None, f"Build diagnostic: {issue.group() if issue else ''}")
    return "source\tline\tcolumn\tcategory\n"


def build(work, dest, files, env):
    require(not (work / ".lake/build").exists(), "Project build directory must start empty")
    with measure(dest.parent, 'version') as note:
        version = run(["lean", "--version"], work, dest / "version.log", env)
        pin = (work / "lean-toolchain").read_text().strip().split(":v")[-1]
        require(f"version {pin}," in version, "Compiler differs from the pinned toolchain")
        note.append(pin)
    with measure(dest.parent, 'build') as note:
        log = run(["lake", "build", "+History.All"], work, dest / "build.log", env)
        built = set(re.findall(r"\] Built (\S+) \(", log))
        require(set(files) <= built, f"Missing clean builds: {sorted(set(files) - built)[:5]}")
        note.append(f"{len(files)} modules")
    with measure(dest.parent, 'build_axioms') as note:
        axiom_check(log)
    with measure(dest.parent, 'diagnostics') as note:
        (dest / "diagnostics.tsv").write_text(diagnostics(log))
    with measure(dest.parent, 'objects') as note:
        validate_build(work, dest, files)
    with measure(dest.parent, 'controls') as note:
        controls = run(["lake", "env", sys.executable, "-B", str(CHECKS / "negative_tests.py")],
            work, dest / "controls.log", env)
        require("Positive control passed. All bad cases were rejected." in controls and
                "Rejected four changed comparison statements." in controls and
                all(f"Rejected {case} for the intended type mismatch." in controls
                    for case in ("WrongBudget", "WrongOrder", "WrongThreshold", "ClosedNoise")) and
                all(f"Rejected {case} for the intended reason" in controls
                    for case in ("Clean", "Dependent", "Unused", "Admitted", "Native", "Runtime", "Part")),
                "Missing control completion record")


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
        "History": ("core", "Inspect.lean", EXPECTED),
        "History.All": ("reader", "InspectReader.lean", READER),
    }[root]
    with measure(dest.parent, folder + "_index") as note:
        modules = closure(files, root)
        with (PAPER / "src/lean/results.csv").open() as index:
            indexed = {r["lean_declaration"]: r["kind"] for r in csv.DictReader(index)
                       if r["audit_target"] == root}
        names = {name for name, kind in indexed.items() if kind == "theorem"}
        require(expected <= names, f"Missing primary results in the manuscript index for {root}")
        require((len(names), len(indexed)) == (INDEX_TOTALS[folder]),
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
        require(indexed.items() <= terms, f"Missing declarations in {root}: {indexed.items() - terms}")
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
        require(f"replaying {root} with --fresh" in result, f"Missing fresh replay of {root}")
        note.append(root)
    print(f"{root} · {len(modules)} modules · {len(reports)} targets · fresh kernel exit 0", flush=True)


if __name__ == "__main__":
    if sys.argv[1:2] != ["--sources"] or len(sys.argv) > 3:
        raise SystemExit("Use --sources here or the article driver under src for the full run.")
    preflight(Path(sys.argv[2]), sys.modules[__name__]) if len(sys.argv) == 3 else source_inventory()
