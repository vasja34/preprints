"""Source inventory, proof audits and independent fresh replays for the two import roots."""
from __future__ import annotations

import csv
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

CHECKS = Path(__file__).resolve().parent
sys.path.insert(0, str(CHECKS))
from progress import measure, preflight

PAPER = CHECKS.parents[1]
PROJECT = PAPER / "src" / "lean"
EXPECTED = {
    "ShorterNotFaster.price_of_shortening",
    "ShorterNotFaster.shorter_is_slower",
    "ShorterNotFaster.per_block",
    "ShorterNotFaster.cost_swap",
    "ShorterNotFaster.ratio_rule",
    "ShorterNotFaster.horizon_ratio",
    "ShorterNotFaster.merge_order",
    "ShorterNotFaster.first_mass_swap",
    "ShorterNotFaster.depth_model",
    "ShorterNotFaster.optimal_depth",
    "ShorterNotFaster.at_balance",
    "ShorterNotFaster.square_id",
    "ShorterNotFaster.neighbor_id",
    "ShorterNotFaster.separated",
    "ShorterNotFaster.exclusion_decrease",
    "ShorterNotFaster.fresh_exclusions",
    "ShorterNotFaster.mask_keeps_witness",
    "ShorterNotFaster.fallback_keeps",
    "ShorterNotFaster.same_hit",
    "ShorterNotFaster.first_same",
    "ShorterNotFaster.displacement",
    "ShorterNotFaster.straddles",
    "ShorterNotFaster.union_gain",
    "ShorterNotFaster.paired_churn_identity",
    "ShorterNotFaster.paired_churn_bound",
    "ShorterNotFaster.paired_union_excess",
    "ShorterNotFaster.cold_batch_breakeven",
    "ShorterNotFaster.square_class",
    "ShorterNotFaster.radical_ray",
    "ShorterNotFaster.angle_split",
    "ShorterNotFaster.force_floor",
    "ShorterNotFaster.step_bit",
    "ShorterNotFaster.segment_balance",
    "ShorterNotFaster.no_return",
    "ShorterNotFaster.stretch_identity",
    "ShorterNotFaster.union_of_tiles",
    "ShorterNotFaster.modulo_tag",
    "ShorterNotFaster.root_product",
    "ShorterNotFaster.product_enclosure",
    "ShorterNotFaster.width_three_bracket",
    "ShorterNotFaster.bucket_secure",
    "ShorterNotFaster.bucket_two_choices",
    "ShorterNotFaster.test_square",
    "ShorterNotFaster.align_step",
    "ShorterNotFaster.right_edge",
    "ShorterNotFaster.low_word",
    "ShorterNotFaster.join_interval",
    "ShorterNotFaster.admitted_one",
    "ShorterNotFaster.admitted_pos",
    "ShorterNotFaster.admitted_product",
    "ShorterNotFaster.admitted_divisor",
    "ShorterNotFaster.admitted_exact_quotient",
    "ShorterNotFaster.cancel_once",
    "ShorterNotFaster.cancel_power",
    "ShorterNotFaster.cancel_time",
    "ShorterNotFaster.identity_only",
    "ShorterNotFaster.arbitrary_choice",
    "ShorterNotFaster.returns_iff",
    "ShorterNotFaster.enumerate_returning",
    "ShorterNotFaster.profile_hits",
    "ShorterNotFaster.profile_dark",
    "ShorterNotFaster.equal_if_visible",
    "ShorterNotFaster.profile_classification",
    "ShorterNotFaster.first_witness",
    "ShorterNotFaster.profile_witness",
    "ShorterNotFaster.profile_separation",
    "ShorterNotFaster.joint_classification",
    "ShorterNotFaster.postprocessor_blind",
    "ShorterNotFaster.step_rising",
    "ShorterNotFaster.has_cut",
    "ShorterNotFaster.window_between",
    "ShorterNotFaster.monotone_window",
    "ShorterNotFaster.window_simultaneous",
    "ShorterNotFaster.cut_criterion",
    "ShorterNotFaster.no_earlier",
    "ShorterNotFaster.no_later",
    "ShorterNotFaster.visits_bounded",
    "ShorterNotFaster.guided_scan",
    "ShorterNotFaster.guided_cuts",
    "ShorterNotFaster.score_preserves_first",
    "ShorterNotFaster.score_guided",
    "ShorterNotFaster.gcd_split",
    "ShorterNotFaster.gcd_both",
    "ShorterNotFaster.gcd_no_hit",
    "ShorterNotFaster.common_clock",
    "ShorterNotFaster.smul_exchange",
    "ShorterNotFaster.mirror_plus",
    "ShorterNotFaster.mirror_minus",
    "ShorterNotFaster.residual_order",
    "ShorterNotFaster.double_bound",
    "ShorterNotFaster.collapsed_o",
    "ShorterNotFaster.collapsed_t",
    "ShorterNotFaster.xadd_persists",
    "ShorterNotFaster.collapsed_diff",
    "ShorterNotFaster.nonzero_product",
    "ShorterNotFaster.selberg_moment",
    "ShorterNotFaster.moment_direction",
    "ShorterNotFaster.moment_difference",
    "ShorterNotFaster.even_gap",
    "ShorterNotFaster.read_trace",
    "ShorterNotFaster.schemmel_curvature",
    "ShorterNotFaster.schemmel_edge",
    "ShorterNotFaster.schemmel_outcomes",
    "ShorterNotFaster.best_gap",
    "ShorterNotFaster.two_scales",
    "ShorterNotFaster.scale_determinant",
    "ShorterNotFaster.pair_distance",
    "ShorterNotFaster.blind_shift",
    "ShorterNotFaster.zero_support",
    "ShorterNotFaster.block_memory",
    "ShorterNotFaster.local_code",
    "ShorterNotFaster.compressed_power",
    "ShorterNotFaster.local_sum",
    "ShorterNotFaster.compressed_sum",
    "ShorterNotFaster.cubic_diff",
    "ShorterNotFaster.energy_identity",
    "ShorterNotFaster.solve_gap",
    "ShorterNotFaster.square_diff",
    "ShorterNotFaster.window_bound",
    "ShorterNotFaster.thread_ext",
    "ShorterNotFaster.tower_universal",
    "ShorterNotFaster.tower_equivalent",
    "ShorterNotFaster.mask_spectrum",
    "ShorterNotFaster.unit_loss",
    "ShorterNotFaster.sum_address",
    "ShorterNotFaster.two_roots",
    "ShorterNotFaster.control_gap",
    "ShorterNotFaster.haar_step",
    "ShorterNotFaster.clock_repeat",
    "ShorterNotFaster.nearest_multiple",
    "ShorterNotFaster.walsh3d_involution",
    "ShorterNotFaster.walsh3d_parseval_total",
    "ShorterNotFaster.walsh3d_parseval",
}
READER = {
    "ShorterNotFaster.example_cost_inversion",
    "ShorterNotFaster.example_depth_and_separation",
    "ShorterNotFaster.example_paired_churn",
    "ShorterNotFaster.example_width_three_bracket",
    "ShorterNotFaster.example_clock_support_blindness",
    "ShorterNotFaster.example_monotone_time_window",
    "ShorterNotFaster.example_ecm_collapse_and_schemmel",
    "ShorterNotFaster.example_compressed_code_and_walsh3d",
}
INDEX_TOTALS = {"core": (140, 157), "reader": (8, 8)}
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
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")


def require(condition: bool, error: str) -> None:
    if not condition:
        raise ValueError(error)


def source_check(name: str, text: str) -> None:
    if match := BANNED.search(text):
        line = 1 + text[: match.start()].count("\n")
        raise ValueError(f"Forbidden source construct in {name} on line {line}")
    require("\0" not in text, f"Invalid character in {name}")


def naming_check(name: str, content: str) -> None:
    """Reject working labels, encoded identifiers and stale imports."""
    require(
        all(re.fullmatch(r"[A-Z][A-Za-z0-9]*", part) for part in name.split(".")),
        f"Module names must use UpperCamelCase in {name}",
    )
    require(name.split(".")[0] in {"ShorterNotFaster"}, f"Unknown library in {name}")
    require(
        not re.search(r"\bM\d{5}\b|[vwfoVWFO]\d{6}\b|\b[A-Z][a-zA-Z]+(?:4[1-9]|5[0-9]|6[0-9]|7[01]|0[1])\b", content),
        f"Working label in {name}",
    )
    for item in re.finditer(
        r"(?m)^(?:@\[[^\n]*?\]\s+)?(?:(?:private|protected|noncomputable)\s+)*"
        r"(lemma|theorem|def|abbrev|class|structure|inductive)\s+([\w'.]+)",
        content,
    ):
        role, leaf = item[1], item[2].split(".")[-1]
        require(not re.search(r"_\d+$", leaf), f"Unexplained numeric suffix in {name} ({leaf})")
        if role in ("lemma", "theorem"):
            require(
                not re.search(r"[a-z][A-Z]", leaf) or "_" in leaf,
                f"Use a proof name in snake case in {name} ({leaf})",
            )
    if name.split(".")[0] in {"ShorterNotFaster"}:
        for ns in re.findall(r"^namespace\s+(\S+)", content, re.M):
            require(not re.search(r"\d", ns), f"Numbered namespace {ns}")
        for proof in re.findall(
            r"^(?:@\[[^\n]*?\]\s+)?(?:(?:private|protected)\s+)?(?:lemma|theorem)\s+([\w'.]+)",
            content,
            re.M,
        ):
            leaf = proof.split(".")[-1]
            require(
                re.fullmatch(r"[a-z][a-z0-9_']*", leaf),
                f"Expected a snake_case theorem name in {name} ({proof})",
            )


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
    rows.extend(
        (name, "none")
        for name in re.findall(r"(?:^|info: [^\n]+: )'([^']+)' does not depend on any axioms$", text, re.M)
    )
    return sorted(rows)


def axiom_check(text: str) -> None:
    reports = {name for name, _ in axiom_reports(text)}
    require(EXPECTED <= reports, f"Missing reports {sorted(EXPECTED - reports)}")


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def closure(files: dict[str, Path], root: str) -> set[str]:
    seen, stack = set(), [root]
    while stack:
        name = stack.pop()
        if name in seen or name.split(".")[0] in {"Mathlib", "Init"}:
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
    require(
        files == set(inventory.values()) and len(files) == len(inventory) == 11,
        "Unindexed or missing Lean source",
    )
    for root, expected in (("ShorterNotFaster", 9), ("ShorterNotFaster.All", 11)):
        graph = closure(inventory, root)
        require(len(graph) == expected, f"Wrong import count for {root}")
    print(f"Checked all {len(files)} proof sources and both import closures.", flush=True)
    return inventory


def run(command: list[str], directory: Path, log: Path, env: dict[str, str]) -> str:
    print(" ".join(command), flush=True)
    with log.open("w") as output:
        job = subprocess.run(
            command, cwd=directory, env=env, stdout=output, stderr=subprocess.STDOUT, check=False
        )
    with (log.parent / "exits.tsv").open("a") as record:
        record.write(f"{log.name}\t{job.returncode}\t{sha(log)}\n")
    if job.returncode:
        lines = [line.strip() for line in log.read_text(errors="replace").splitlines() if line.strip()]
        cause = next(
            (s for s in lines if "error:" in s.lower() or "unexpected axiom" in s.lower()),
            lines[-1] if lines else "no diagnostic output",
        )
        raise ValueError(f"{log.parent.name}/{log.name} exit {job.returncode}: {cause}")
    return log.read_text()


def validate_report(text: str, inventory: Path, modules: set[str]) -> None:
    with inventory.open() as src:
        records = list(csv.DictReader(src, delimiter="\t"))
    require(f"Project modules {len(modules)}\n" in text, "Incomplete project inventory")
    require(f"Project declarations {len(records)}\n" in text, "Incomplete declaration inventory")
    require(all(row["kind"] != "axiom" for row in records), "Project axiom")
    require({r["module"] for r in records} <= modules, "Wrong declaration owner")
    require(
        EXPECTED <= {r["declaration"] for r in records if r["kind"] == "theorem"},
        "Missing paper theorem",
    )
    require(
        set(re.findall("^Foundation (.*)$", text, re.M)) == APPROVED,
        "Unexpected or missing foundation in this project",
    )
    require(
        set(re.findall(r"^Matched Init type and origin for (\S+)$", text, re.M)) == APPROVED,
        "Did not compare all three foundations with Init",
    )


def diagnostics(text: str) -> str:
    """No warnings or admissions are accepted from the article or its dependencies."""
    issue = re.search(
        r"(?mi)^(?:.*(?:warning|error)(?:\([^)]+\))?:|.*declaration uses '(?:sorry|admit)').*",
        text,
    )
    require(issue is None, f"Build diagnostic: {issue.group() if issue else ''}")
    return "source\tline\tcolumn\tcategory\n"


def build(work, dest, files, env):
    require(not (work / ".lake/build").exists(), "Project build directory must start empty")
    with measure(dest.parent, "version") as note:
        version = run(["lean", "--version"], work, dest / "version.log", env)
        pin = (work / "lean-toolchain").read_text().strip().split(":v")[-1]
        require(f"version {pin}," in version, "Compiler differs from the pinned toolchain")
        note.append(pin)
    with measure(dest.parent, "build") as note:
        log = run(["lake", "build", "+ShorterNotFaster.All"], work, dest / "build.log", env)
        built = set(re.findall(r"\] Built (\S+) \(", log))
        require(set(files) <= built, f"Missing clean builds: {sorted(set(files) - built)[:5]}")
        note.append(f"{len(files)} modules")
    with measure(dest.parent, "build_axioms") as note:
        axiom_check(log)
    with measure(dest.parent, "diagnostics") as note:
        (dest / "diagnostics.tsv").write_text(diagnostics(log))
    with measure(dest.parent, "objects") as note:
        validate_build(work, dest, files)
    with measure(dest.parent, "controls") as note:
        controls = run(
            ["lake", "env", sys.executable, "-B", str(CHECKS / "negative_tests.py")],
            work,
            dest / "controls.log",
            env,
        )
        require(
            "Positive control passed. All bad cases were rejected." in controls
            and "Rejected three changed comparison statements." in controls
            and all(
                f"Rejected {case} for the intended type mismatch." in controls
                for case in ("WrongCostInversion", "WrongDepthBound", "WrongWalshFactor")
            )
            and all(
                f"Rejected {case} for the intended reason" in controls
                for case in ("Clean", "Dependent", "Unused", "Admitted", "Native", "Runtime", "Part")
            ),
            "Missing control completion record",
        )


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
        "ShorterNotFaster": ("core", "Inspect.lean", EXPECTED),
        "ShorterNotFaster.All": ("reader", "InspectReader.lean", READER),
    }[root]
    with measure(dest.parent, folder + "_index") as note:
        modules = closure(files, root)
        with (PAPER / "src/lean/results.csv").open() as index:
            indexed = {
                r["lean_declaration"]: r["kind"]
                for r in csv.DictReader(index)
                if r["audit_target"] == root
            }
        names = {name for name, kind in indexed.items() if kind == "theorem"}
        require(expected <= names, f"Missing primary results in the manuscript index for {root}")
        require(
            (len(names), len(indexed)) == INDEX_TOTALS[folder],
            f"Wrong proof count for {root}",
        )
        note.append(f"{len(indexed)} targets")
    log = dest / folder
    log.mkdir()
    path, table = log / "modules.txt", log / "declarations.tsv"
    path.write_text("\n".join(sorted(modules)) + "\n")
    with measure(dest.parent, folder + "_audit") as note:
        report = run(
            ["lake", "env", "lean", "--run", str(CHECKS / "Audit.lean"), root, str(path), str(table)],
            work,
            log / "audit.log",
            env,
        )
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
        (log / "axioms.tsv").write_text(
            "declaration\tkind\taxioms\n"
            + "".join(f"{name}\t{indexed[name]}\t{axioms}\n" for name, axioms in reports)
        )
        note.append(f"{len(reports)} reports")
    with measure(dest.parent, folder + "_replay") as note:
        result = run(["lake", "env", "leanchecker", "--fresh", "-v", root], work, log / "replay.log", env)
        require(f"replaying {root} with --fresh" in result, f"Missing fresh replay of {root}")
        note.append(root)
    print(f"{root} · {len(modules)} modules · {len(reports)} targets · fresh kernel exit 0", flush=True)


if __name__ == "__main__":
    if sys.argv[1:2] != ["--sources"] or len(sys.argv) > 3:
        raise SystemExit("Use --sources here or the article driver under src for the full run.")
    preflight(Path(sys.argv[2]), sys.modules[__name__]) if len(sys.argv) == 3 else source_inventory()
