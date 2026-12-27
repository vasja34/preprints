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
EXPECTED = {
    "NoisyTomography.trace_guard",
    "NoisyTomography.sublevel_box",
    "NoisyTomography.continuous_values",
    "NoisyTomography.continuous_loss",
    "NoisyTomography.exists_fit",
    "NoisyTomography.log_trace",
    "NoisyTomography.product_support",
    "NoisyTomography.supporting",
    "NoisyTomography.trace_pair_nonneg",
    "NoisyTomography.pd_neighborhood",
    "NoisyTomography.small_move",
    "NoisyTomography.critical_separation",
    "NoisyTomography.measurement_cost",
    "NoisyTomography.Fits.trace_control",
    "NoisyTomography.Fits.local_gain",
    "NoisyTomography.fro_product",
    "NoisyTomography.fro_trans",
    "NoisyTomography.fro_trace",
    "NoisyTomography.fro_entry",
    "NoisyTomography.rotate_one",
    "NoisyTomography.rotate_det",
    "NoisyTomography.rotate_pd",
    "NoisyTomography.base_energy",
    "NoisyTomography.base_nonneg",
    "NoisyTomography.trace_bound",
    "NoisyTomography.loss_lower",
    "NoisyTomography.penalty_growth",
    "NoisyTomography.depth_upper",
    "NoisyTomography.answer_menu",
    "NoisyTomography.depth_cover",
    "NoisyTomography.depth_lower",
    "NoisyTomography.unbounded_depth",
    "NoisyTomography.residual_pair",
    "NoisyTomography.Fits.residual",
    "NoisyTomography.Fits.ball_gain",
    "NoisyTomography.shell_compact",
    "NoisyTomography.normalize_shell",
    "NoisyTomography.margin_exists",
    "NoisyTomography.restored_anchor",
    "NoisyTomography.corrected_global",
    "NoisyTomography.matrix_local",
    "NoisyTomography.corrected_separation",
    "NoisyTomography.eigen_floor",
    "NoisyTomography.symm_design",
    "NoisyTomography.floor_is_sharp",
    "NoisyTomography.design_threshold",
    "NoisyTomography.size_sq",
    "NoisyTomography.size_nn",
    "NoisyTomography.size_zero",
    "NoisyTomography.size_scale",
    "NoisyTomography.dot_size",
    "NoisyTomography.size_triangle",
    "NoisyTomography.size_sub",
    "NoisyTomography.mul_gain",
    "NoisyTomography.Sharp.bound",
    "NoisyTomography.Fits.gains",
    "NoisyTomography.Fits.pure_gains",
    "NoisyTomography.Fits.twice",
    "NoisyTomography.dim_nn",
    "NoisyTomography.radius_nn",
    "NoisyTomography.envelope_pos",
    "NoisyTomography.rate_range",
    "NoisyTomography.path_pd",
    "NoisyTomography.fro_one",
    "NoisyTomography.Fits.initial",
    "NoisyTomography.trace_box",
    "NoisyTomography.Fits.contract",
    "NoisyTomography.Fits.geometric",
    "NoisyTomography.stops",
    "NoisyTomography.checked_design",
    "NoisyTomography.four_lists",
    "NoisyTomography.actual_model",
    "NoisyTomography.read_cut",
    "NoisyTomography.exact_cut",
    "NoisyTomography.read_scaled",
    "NoisyTomography.actual_squeeze",
    "NoisyTomography.no_certificate",
    "NoisyTomography.actual_band",
    "NoisyTomography.finite_calibration",
    "NoisyTomography.first_threshold",
    "NoisyTomography.same_object",
    "NoisyTomography.kernel_pos",
    "NoisyTomography.Sharp.definite",
    "NoisyTomography.outer_read",
    "NoisyTomography.outer_null",
    "NoisyTomography.total_positive",
    "NoisyTomography.center_positive",
    "NoisyTomography.center_pair",
    "NoisyTomography.norm_dot",
    "NoisyTomography.norm_zero",
    "NoisyTomography.norm_scale",
    "NoisyTomography.norm_add_le",
    "NoisyTomography.read_scale",
    "NoisyTomography.read_add",
    "NoisyTomography.quad_comm",
    "NoisyTomography.quad_add",
    "NoisyTomography.quad_sub",
    "NoisyTomography.quad_scale",
    "NoisyTomography.quad_expand",
    "NoisyTomography.quad_shift",
    "NoisyTomography.Sharp.control",
    "NoisyTomography.Sharp.admissible",
    "NoisyTomography.ConvexRange.cauchy",
    "NoisyTomography.Flat.polar",
    "NoisyTomography.root_positive",
    "NoisyTomography.root_equation",
    "NoisyTomography.spectral_positive",
    "NoisyTomography.spectral_equation",
    "NoisyTomography.restore_pd",
    "NoisyTomography.odd_identity",
    "NoisyTomography.inverse_injective",
    "NoisyTomography.turn_sub",
    "NoisyTomography.turn_mul",
    "NoisyTomography.turn_inverse",
    "NoisyTomography.pure_test",
    "NoisyTomography.restored",
    "NoisyTomography.fixes_pure",
    "NoisyTomography.fro_odd",
    "NoisyTomography.even_pos",
    "NoisyTomography.same_odd",
    "NoisyTomography.restore_bounds",
    "NoisyTomography.restore_compare",
    "NoisyTomography.corrected_lower",
    "NoisyTomography.skip_scales",
    "NoisyTomography.rational_middle",
    "NoisyTomography.finite_obstruction",
    "NoisyTomography.incompatible",
    "NoisyTomography.adaptive_obstruction",
    "NoisyTomography.comparison_equation",
    "NoisyTomography.Fits.compare",
    "NoisyTomography.ray_bound",
    "NoisyTomography.ray_pair",
    "NoisyTomography.data_positive",
    "NoisyTomography.data_gap",
    "NoisyTomography.relative_size",
    "NoisyTomography.calibrated_gain",
    "NoisyTomography.reconstruct",
    "NoisyTomography.tail_mono",
    "NoisyTomography.tail_inverse",
    "NoisyTomography.choose_inner",
    "NoisyTomography.energy_scale",
    "NoisyTomography.two_decisions",
    "NoisyTomography.pitch_gt",
    "NoisyTomography.scales_end",
    "NoisyTomography.finite_crossing",
    "NoisyTomography.calibrate",
    "NoisyTomography.search_stops",
    "NoisyTomography.gap_trace",
    "NoisyTomography.gap_product",
    "NoisyTomography.gap_pos",
    "NoisyTomography.gap_nonneg",
    "NoisyTomography.Fits.secant",
    "NoisyTomography.unique_fit",
    "NoisyTomography.well_posed",
    "NoisyTomography.pure_surplus",
    "NoisyTomography.Fits.anchored",
    "NoisyTomography.normal_area",
    "NoisyTomography.normal_deriv",
    "NoisyTomography.peak_pos",
    "NoisyTomography.peak_sq",
    "NoisyTomography.shift_deriv",
    "NoisyTomography.shift_continuous",
    "NoisyTomography.below_peak",
    "NoisyTomography.separation",
    "NoisyTomography.contrast_pos",
    "NoisyTomography.data_sharp",
    "NoisyTomography.energy_sharp",
    "NoisyTomography.ray_size",
    "NoisyTomography.squeezed_model",
    "NoisyTomography.squeezed_energy",
    "NoisyTomography.first_energy",
    "NoisyTomography.reading_cont",
    "NoisyTomography.shift_upper",
    "NoisyTomography.avoid_pair",
    "NoisyTomography.inverse_continuous",
    "NoisyTomography.loss_expand",
    "NoisyTomography.loss_gap",
    "NoisyTomography.stationary_fits",
    "NoisyTomography.Fits.support",
    "NoisyTomography.Fits.stationary",
    "NoisyTomography.pure_fit",
    "NoisyTomography.cone_convex",
    "NoisyTomography.tangent_strict",
    "NoisyTomography.slope_combine",
    "NoisyTomography.strict_loss",
    "NoisyTomography.two_sides",
    "NoisyTomography.log_scaled",
    "NoisyTomography.midpoint_defect",
    "NoisyTomography.fails_below",
    "NoisyTomography.dual_factors",
    "NoisyTomography.gap_lower",
    "NoisyTomography.trace_cauchy",
    "NoisyTomography.strict_support",
    "NoisyTomography.cost_nn",
    "NoisyTomography.step_pos",
    "NoisyTomography.step_pd",
    "NoisyTomography.force_test",
    "NoisyTomography.force_symm",
    "NoisyTomography.quad_major",
    "NoisyTomography.cross_bound",
    "NoisyTomography.force_stationary",
    "NoisyTomography.step_decay",
}
READER = {
    "NoisyTomography.Bench.readings",
    "NoisyTomography.Bench.two_read",
    "NoisyTomography.Bench.two_pos",
    "NoisyTomography.Bench.two_inv",
    "NoisyTomography.Bench.threshold_square",
    "NoisyTomography.Bench.flat_raw",
    "NoisyTomography.Bench.gradient",
    "NoisyTomography.Bench.pencil_gap",
    "NoisyTomography.Bench.comparison",
    "NoisyTomography.Bench.encloses",
    "NoisyTomography.Bench.high_error",
    "NoisyTomography.Bench.bracket_error",
    "NoisyTomography.Bench.diagonal_iff",
    "NoisyTomography.Bench.shortcut",
    "NoisyTomography.Bench.direct",
    "NoisyTomography.Bench.refused",
    "NoisyTomography.Bench.exchange",
    "NoisyTomography.Bench.exact_pencil",
    "NoisyTomography.Bench.at_root",
    "NoisyTomography.Bench.moment_trace",
    "NoisyTomography.Bench.pencil_rises",
    "NoisyTomography.Bench.sum_read",
    "NoisyTomography.Bench.trace_le",
    "NoisyTomography.Bench.moment_pos",
    "NoisyTomography.Bench.start_cap",
    "NoisyTomography.Bench.turn_two",
    "NoisyTomography.Bench.two_restore",
    "NoisyTomography.Bench.same_exchange",
    "NoisyTomography.Bench.two_dist",
    "NoisyTomography.Bench.sharp_restore",
}
INDEX_TOTALS = {'core': (202, 266), 'reader': (30, 42)}
CONSTRUCTIONS = set()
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
IMPORT = re.compile(r"^(?:public |private |meta )*import (?:all )?([A-Za-z0-9_.]+)", re.M)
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


def naming_check(name: str, content: str) -> None:
    """Reject working labels, encoded identifiers and stale imports."""
    require(all(re.fullmatch(r"[A-Z][A-Za-z0-9]*", part) for part in name.split(".")),
            f"Module names must use UpperCamelCase in {name}")
    require(name.split(".")[0] in {"ArithmeticFoundation", "TensorFoundation", "AbsoluteShtuka", "SymplecticTomography", "NoisyTomography"},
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
    if name.split(".")[0] in {"AbsoluteShtuka", "NoisyTomography"}:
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
    require(EXPECTED <= reports, f"Missing reports {sorted(EXPECTED - reports)}")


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
    with (PAPER / "src/lean/Foundations/upstream.tsv").open() as src:
        upstream = {r["path"]: r["sha256"] for r in csv.DictReader(src, delimiter="\t")}
    with (PAPER / "tests/lean/sources.tsv").open() as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    tree = tree.resolve()
    inventory, used = {}, set()
    for row in rows:
        name = row["module"]
        require(name not in inventory, f"Duplicate module {name}")
        path = tree / row["path"]
        require(path.resolve() == path and path.is_relative_to(tree), f"Outside source {name}")
        require(sha(path) == row["sha256"], f"Source drift in {name}")
        require(path.as_posix().endswith("/" + name.replace(".", "/") + ".lean"), name)
        if name.startswith(("ArithmeticFoundation.", "TensorFoundation.")):
            relative = "src/" + path.relative_to(tree / "Foundations").as_posix()
            require(upstream[relative] == row["original_sha256"], f"Upstream hash mismatch in {name}")
            change = "unchanged" if row["sha256"] == upstream[relative] else "adapted"
            require(change == row["change"] and row["source"] == "Alpöge–Anonymous–Claude", name)
            used.add(relative)
        elif name.startswith(("SymplecticTomography.", "AbsoluteShtuka.")):
            ref = "Symplectic tomography" if name.startswith("SymplecticTomography.") else "Absolute Shtuka"
            require(row["source"] == ref and row["original_sha256"] == row["sha256"] and
                    row["change"] == "unchanged", name)
        else:
            require(name.split(".")[0] == "NoisyTomography" and not row["original_sha256"] and
                    row["source"] == "Convex tomography" and row["change"] == "article", name)
        content = path.read_text()
        source_check(name, content)
        naming_check(name, content)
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
    require(files == set(inventory.values()) and len(files) == len(inventory) == 1174,
            "Unindexed or missing Lean source")
    for root, expected in (("NoisyTomography", 1168), ("NoisyTomography.All", 1174)):
        graph = closure(inventory, root)
        require(len(graph) == expected, f"Wrong import count for {root}")
        require(not graph.intersection({"ArithmeticFoundation.GaussianGeometryExistence.Diophantine.BinaryGaussianModel", "ArithmeticFoundation.GaussianModels.StepRankIntegrals.SurjectiveIffValuation",
                                        "ArithmeticFoundation.NumberFieldAbc.NumberFieldGaussianGeometry.Closed", "ArithmeticFoundation.AbcPolynomialMethod.AllDegreesAbc.ScalarColumnImage", "ArithmeticFoundation.GaussianGeometryMethod.AllDegreesFormSteps.SchemeBranchSmoothCurveIntegralData"}),
                "An upstream final input entered the proof")
    print("Checked all 1,174 proof sources and both import closures.", flush=True)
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


def check_primary(expected, found):
    """Require each public theorem by its fully qualified name and kind."""
    need = {(name, "definition" if name in CONSTRUCTIONS else "theorem") for name in expected}
    missing = need - found
    require(not missing, f"Missing declaration or wrong kind: {sorted(missing)}")


def check_index(folder, expected, indexed):
    check_primary(expected, set(indexed.items()))
    totals = sum(k == "theorem" for k in indexed.values()), len(indexed)
    require(totals == INDEX_TOTALS[folder], f"Wrong proof count for {folder}: {totals}")


def validate_report(text: str, inventory: Path, modules: set[str]) -> None:
    with inventory.open() as src:
        records = list(csv.DictReader(src, delimiter="\t"))
    require(f"Project modules {len(modules)}\n" in text, "Incomplete project inventory")
    require(f"Project declarations {len(records)}\n" in text, "Incomplete declaration inventory")
    require(all(row["kind"] != "axiom" for row in records), "Project axiom")
    require({r["module"] for r in records} <= modules, "Wrong declaration owner")
    check_primary(EXPECTED, {(r["declaration"], r["kind"]) for r in records})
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
        log = run(["lake", "build", "+NoisyTomography.All"], work, dest / "build.log", env)
        built = set(re.findall(r"\] Built (\S+) \(", log))
        require(set(files) <= built, f"Missing clean builds: {sorted(set(files) - built)[:5]}")
        note.append(f"{len(files)} modules")
    with measure(dest.parent, 'build_axioms') as note:
        axiom_check(log)
        require(READER <= {n for n, _ in axiom_reports(log)}, "Missing reader reports")
    with measure(dest.parent, 'diagnostics') as note:
        (dest / "diagnostics.tsv").write_text(diagnostics(log))
    with measure(dest.parent, 'objects') as note:
        validate_build(work, dest, files)
    with measure(dest.parent, 'controls') as note:
        controls = run(["lake", "env", sys.executable, "-B", str(CHECKS / "negative_tests.py")],
            work, dest / "controls.log", env)
        check_controls(controls)


# Require the complete sequence at execution and again when reading saved evidence.
CONTROL_RECORDS = (
    "Rejected an unknown warning, an article warning and a proof admission.",
    "Rejected 25 source patterns, four incorrect axiom lists and a malformed entry.",
    *(f"Rejected {case} for the intended type mismatch." for case in
      ("WrongPenalty", "WrongFit", "WrongAxis", "WrongAnchor", "WrongDecision", "WrongGain")),
    "Rejected six altered tomography statements.",
    *(f"Rejected {case} for the intended reason ({why})." for case, why in (
        ("Clean", "Unloaded project module"),
        ("Dependent", "Unexpected axiom propext"),
        ("Unused", "Unexpected axiom propext"),
        ("Admission", "Unexpected axiom sorryAx"),
        ("Runtime", "Unsafe dependency Bool.ctorIdx._impl"),
        ("Part", "Partial definition Nat.sub._unsafe_rec"),
        ("Native", "one unapproved name in a complete report"))),
    "Positive control passed. All bad cases were rejected.",
)


def check_controls(controls: str) -> None:
    require(tuple(controls.splitlines()) == CONTROL_RECORDS,
            "Missing, repeated or altered control record")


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
        "NoisyTomography": ("core", "Inspect.lean", EXPECTED),
        "NoisyTomography.All": ("reader", "InspectReader.lean", READER),
    }[root]
    with measure(dest.parent, folder + "_index") as note:
        modules = closure(files, root)
        with (PAPER / "src/lean/results.csv").open() as index:
            indexed = {r["lean_declaration"]: r["kind"] for r in csv.DictReader(index)
                       if r["audit_target"] == root}
        check_index(folder, expected, indexed)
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
