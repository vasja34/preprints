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
    "AbsoluteShtuka." + name for name in (
        "exists_arithmetic_shtuka", "uniform_mass", "half_step", "simultaneous",
        "FieldControl.four_element_control", "FieldControl.fixed_line",
        "Allowance.eligible_chain", "Allowance.cost", "Allowance.local_zero", "Allowance.global_zero",
        "ImageGap.over_rationals", "ImageGap.over_residue", "ImageGap.full_gap",
        "ImageGap.half_gap", "ImageGap.sharp",
        "path_variance", "finite_indices", "Transport.empty_column", "Transport.full_row",
        "Transport.no_columns", "Transport.zero_entropy",
    )
}
EXPECTED.update("AbsoluteShtuka.Correspondence." + name for name in (
    "restore_identity", "recover", "correspondence", "marked_correspondence",
    "readable_existence", "uniform_values", "half_values",
))
READER = {
    "AbsoluteShtuka.Recognition.mask_continuum",
    "AbsoluteShtuka.Recognition.separate_both",
    "AbsoluteShtuka.Recognition.profile_continuum",
    "AbsoluteShtuka.Profiles.balance",
    "AbsoluteShtuka.Profiles.readings_survive",
    "AbsoluteShtuka.Profiles.readings_forced",
    "AbsoluteShtuka.Profiles.deep_verified",
    "AbsoluteShtuka.Profiles.depth_formula",
    "AbsoluteShtuka.Profiles.depth_separates",
    "AbsoluteShtuka.Profiles.hidden_agreement",
    "AbsoluteShtuka.Profiles.hidden_separation",
    "AbsoluteShtuka.Profiles.hidden_continuum",
    "AbsoluteShtuka.Recognition.Pair.scalar",
    "AbsoluteShtuka.Recognition.Pair.index",
    "AbsoluteShtuka.Recognition.Pair.single",
    "AbsoluteShtuka.Recognition.Sync.entire",
    "AbsoluteShtuka.Recognition.IsIso.tests",
    "AbsoluteShtuka.Recognition.restore",
    "AbsoluteShtuka.Recognition.IsIso.unique",
    "AbsoluteShtuka.Recognition.classification",
    "AbsoluteShtuka.Recognition.categorical",
    "AbsoluteShtuka.Recognition.excludes",
    "AbsoluteShtuka.Realization.Carriers.two_minimal",
    "AbsoluteShtuka.Recognition.Carriers.vector_gap",
    "AbsoluteShtuka.Recognition.lift_unique",
    "AbsoluteShtuka.Approximation.count_charts",
    "AbsoluteShtuka.Approximation.marked_separable",
    "AbsoluteShtuka.Approximation.count_cuts",
    "AbsoluteShtuka.Approximation.dense_terms",
    "AbsoluteShtuka.Approximation.red_rename",
    "AbsoluteShtuka.Approximation.special_dense",
    "AbsoluteShtuka.Approximation.verified_dense",
    "AbsoluteShtuka.Coefficients.periodic",
    "AbsoluteShtuka.Coefficients.extend",
    "AbsoluteShtuka.Coefficients.mul",
    "AbsoluteShtuka.Coefficients.unit",
    "AbsoluteShtuka.Coefficients.frob",
    "AbsoluteShtuka.Coefficients.continuity",
    "AbsoluteShtuka.Realization.Gluing.zero_iff",
    "AbsoluteShtuka.Realization.Gluing.same",
    "AbsoluteShtuka.Realization.Gluing.continuum",
    "AbsoluteShtuka.Construction.common",
    "AbsoluteShtuka.Construction.same_rank",
    "AbsoluteShtuka.Construction.family_frobenius",
    "AbsoluteShtuka.Construction.generated_iff",
    "AbsoluteShtuka.Construction.obstruction",
    "AbsoluteShtuka.Construction.recover",
    "AbsoluteShtuka.Construction.injective",
    "AbsoluteShtuka.Construction.unique_generated",
    "AbsoluteShtuka.Profiles.clean_scalar",
    "AbsoluteShtuka.Profiles.no_inner_kernel",
    "AbsoluteShtuka.Profiles.uniform_bound",
    "AbsoluteShtuka.Profiles.measured",
    "AbsoluteShtuka.Profiles.realized",
    "AbsoluteShtuka.Profiles.regular_vectors",
    "AbsoluteShtuka.Profiles.widths",
    "AbsoluteShtuka.Profiles.distinct",
    "AbsoluteShtuka.Profiles.free_distinct",
    "AbsoluteShtuka.Profiles.counterexample",
    "AbsoluteShtuka.Profiles.spectrum",
    "AbsoluteShtuka.Profiles.alternative",
    "AbsoluteShtuka.Profiles.against_original",
    "AbsoluteShtuka.Profiles.not_strong",
    "AbsoluteShtuka.Profiles.outside",
    "AbsoluteShtuka.Realization.send_dim",
    "AbsoluteShtuka.Realization.rel_preserved",
    "AbsoluteShtuka.Realization.lift_all",
    "AbsoluteShtuka.Realization.fixes_reductions",
    "AbsoluteShtuka.Realization.natural",
    "AbsoluteShtuka.Realization.length",
    "AbsoluteShtuka.Realization.implemented",
    "AbsoluteShtuka.Realization.core_dense",
    "AbsoluteShtuka.Realization.uniquely_determined",
    "AbsoluteShtuka.Realization.iterate_shift",
    "AbsoluteShtuka.Realization.infinite_orbit",
    "AbsoluteShtuka.Realization.has_vector",
    "AbsoluteShtuka.Realization.commutes",
    "AbsoluteShtuka.Realization.formula",
    "AbsoluteShtuka.Realization.agree",
    "AbsoluteShtuka.Realization.round",
    "AbsoluteShtuka.Realization.reverse_round",
    "AbsoluteShtuka.Realization.all_cuts",
    "AbsoluteShtuka.Realization.pre_rule",
    "AbsoluteShtuka.Realization.omega_profile",
    "AbsoluteShtuka.Realization.generated",
    "AbsoluteShtuka.Realization.semilinear",
    "AbsoluteShtuka.Realization.lift_preimage",
    "AbsoluteShtuka.Realization.full_image",
    "AbsoluteShtuka.Columns.pairs",
    "AbsoluteShtuka.Columns.joint",
    "AbsoluteShtuka.Interaction.other_valid",
    "AbsoluteShtuka.Interaction.other_positive",
    "AbsoluteShtuka.Interaction.other_half",
    "AbsoluteShtuka.Interaction.separate",
    "AbsoluteShtuka.Interaction.same",
    "AbsoluteShtuka.Interaction.two_halves",
    "AbsoluteShtuka.Reader.single",
    "AbsoluteShtuka.Reader.admissible",
    "AbsoluteShtuka.Reader.table",
    "AbsoluteShtuka.Reader.local_term",
    "AbsoluteShtuka.Reader.weighted",
    "AbsoluteShtuka.Reader.expand",
    "AbsoluteShtuka.Reader.combined",
    *("AbsoluteShtuka.NumericalBridge." + n for n in ("common_start", "same_test", "numerical",
        "starting_axioms", "rational_data", "profile", "one_realization")),
    *("AbsoluteShtuka.ScalarComparison." + n for n in ("local_cost", "special_cost", "prime_power")),
    "AbsoluteShtuka.Realization.verified", "AbsoluteShtuka.Realization.exists_minimal", "AbsoluteShtuka.Realization.minimal_absolute",
}
# Additional targets are checked against the private environment, the statements and the report.
READER.update({
    "AbsoluteShtuka.Coefficients.slope_injective",
    "AbsoluteShtuka.Coefficients.two_cycle",
    "AbsoluteShtuka.Coefficients.slope_exists",
    "AbsoluteShtuka.Coefficients.graph_value",
    "AbsoluteShtuka.Coefficients.graph_twist",
    "AbsoluteShtuka.Coefficients.graph_cycle",
    "AbsoluteShtuka.Ranks.exchange_table",
    "AbsoluteShtuka.Coefficients.joint_continuity",
    "AbsoluteShtuka.Reader.clock_kernel",
    "AbsoluteShtuka.Reader.budget_exponents",
    "AbsoluteShtuka.Reader.panel_exponents",
    "AbsoluteShtuka.Reader.panel_readings",

    "AbsoluteShtuka.Profiles.Family.same",
    "AbsoluteShtuka.Profiles.Family.inner",
    "AbsoluteShtuka.Profiles.Family.order",
    "AbsoluteShtuka.Profiles.Family.onto",
    "AbsoluteShtuka.Profiles.Family.cost",
    "AbsoluteShtuka.Profiles.Family.lattice",
    "AbsoluteShtuka.Profiles.Family.marked",
    "AbsoluteShtuka.Profiles.Family.scale",
    "AbsoluteShtuka.Profiles.Family.linear",
    "AbsoluteShtuka.Profiles.Family.pullback",
    "AbsoluteShtuka.Profiles.Family.direct",
    "AbsoluteShtuka.Profiles.Family.motion",
    "AbsoluteShtuka.Profiles.generated_iff",
    "AbsoluteShtuka.Profiles.Threshold.detects",
    "AbsoluteShtuka.Profiles.Threshold.supports",
    "AbsoluteShtuka.Profiles.Threshold.divisible",
    "AbsoluteShtuka.Profiles.Threshold.unique",
    "AbsoluteShtuka.Profiles.Threshold.maps_iff",
    "AbsoluteShtuka.Profiles.Threshold.iso_iff",
    "AbsoluteShtuka.Profiles.Threshold.order",
    "AbsoluteShtuka.Profiles.Threshold.reconstruct",
    "AbsoluteShtuka.Profiles.Threshold.realizes",
    "AbsoluteShtuka.Profiles.Threshold.distinguishes",
    "AbsoluteShtuka.Profiles.Threshold.insufficient",
    "AbsoluteShtuka.Profiles.Comparison.invariant",
    "AbsoluteShtuka.Profiles.Comparison.regular_link",
    "AbsoluteShtuka.Profiles.Comparison.kernel_link",
    "AbsoluteShtuka.Profiles.Comparison.no_common",
    "AbsoluteShtuka.Profiles.Comparison.regular_obstruction",
    "AbsoluteShtuka.Profiles.DepthTest.agree_iff",
    "AbsoluteShtuka.Profiles.DepthTest.unique_iff",
    "AbsoluteShtuka.Profiles.DepthTest.determines_all_iff",
    "AbsoluteShtuka.Profiles.DepthTest.depth_link",
    "AbsoluteShtuka.Inside.trace_kernel",
    "AbsoluteShtuka.Inside.trace_image",
    "AbsoluteShtuka.Inside.least",
    "AbsoluteShtuka.Inside.supported",
    "AbsoluteShtuka.Inside.faithful",
    "AbsoluteShtuka.Inside.nonzero",
    "AbsoluteShtuka.Inside.division",
    "AbsoluteShtuka.Inside.rational",
    "AbsoluteShtuka.Recognition.read_power",
    "AbsoluteShtuka.Recognition.at_exponent",
    "AbsoluteShtuka.Recognition.kernel_test",
    "AbsoluteShtuka.Recognition.depth_example",
    "AbsoluteShtuka.Recognition.finite_panel",
    "AbsoluteShtuka.Recognition.resolution",
    "AbsoluteShtuka.Recognition.grid_example",
    "AbsoluteShtuka.Recognition.between",
    "AbsoluteShtuka.Recognition.recover_number",
    "AbsoluteShtuka.Recognition.Pair.nested_iff",
    "AbsoluteShtuka.Recognition.observations_iff",
    "AbsoluteShtuka.Recognition.recognition",
    "AbsoluteShtuka.Recognition.carrier_boundary",
    "AbsoluteShtuka.Recognition.local_maps",
    "AbsoluteShtuka.Recognition.kernel_iff",
    "AbsoluteShtuka.Recognition.width_iff",
    "AbsoluteShtuka.Recognition.depth_iff",
    "AbsoluteShtuka.Profiles.Comparison.chain_at",
    "AbsoluteShtuka.Profiles.Comparison.fixed_prime",
    "AbsoluteShtuka.Recognition.first_drop",
    "AbsoluteShtuka.Profiles.Threshold.diagram",
    "AbsoluteShtuka.Recognition.same_ranks",
})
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
    # A conservative first pass. A successful scan never replaces elaboration.
    if match := BANNED.search(text):
        line = 1 + text[:match.start()].count("\n")
        raise ValueError(f"Forbidden source construct in {name} on line {line}")
    require("\0" not in text, f"Invalid character in {name}")


def naming_check(name: str, content: str) -> None:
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
        else:
            require(not row["original_sha256"] and row["source"] == "Absolute Shtuka", name)
        content = path.read_text()
        source_check(name, content)
        naming_check(name, content)
        inventory[name] = path
    for name in ("LICENSE", "NOTICE"):
        require(sha(tree / "Foundations" / name) == upstream[name], f"Changed {name}")
    require(used | {"NOTICE", "LICENSE"} == set(upstream) and len(used) == 1081,
            "Incomplete source attribution")
    files = set()
    for folder, dirs, names in os.walk(tree):
        dirs[:] = [d for d in dirs if d != ".lake"]
        require(not any((Path(folder) / d).is_symlink() for d in dirs), f"Linked source in {folder}")
        files.update(Path(folder) / name for name in names if name.endswith(".lean"))
    require(files == set(inventory.values()) and len(files) == len(inventory) == 1194,
            "Unindexed or missing Lean source")
    for root, expected in (("AbsoluteShtuka", 1090), ("AbsoluteShtuka.All", 1194)):
        graph = closure(inventory, root)
        require(len(graph) == expected, f"Wrong import count for {root}")
        require(not graph.intersection({"ArithmeticFoundation.GaussianGeometryExistence.Diophantine.BinaryGaussianModel", "ArithmeticFoundation.GaussianModels.StepRankIntegrals.SurjectiveIffValuation",
                                        "ArithmeticFoundation.NumberFieldAbc.NumberFieldGaussianGeometry.Closed", "ArithmeticFoundation.AbcPolynomialMethod.AllDegreesAbc.ScalarColumnImage", "ArithmeticFoundation.GaussianGeometryMethod.AllDegreesFormSteps.SchemeBranchSmoothCurveIntegralData"}),
                "An upstream final input entered the proof")
    print("Checked all 1,194 proof sources and both import closures.", flush=True)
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
        log = run(["lake", "build", "+AbsoluteShtuka.All"], work, dest / "build.log", env)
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
        "AbsoluteShtuka": ("core", "Inspect.lean", EXPECTED),
        "AbsoluteShtuka.All": ("reader", "InspectReader.lean", READER),
    }[root]
    with measure(dest.parent, folder + "_index") as note:
        modules = closure(files, root)
        with (PAPER / "src/lean/results.csv").open() as index:
            indexed = {r["lean_declaration"]: r["kind"] for r in csv.DictReader(index)
                       if r["audit_target"] == root}
        names = {name for name, kind in indexed.items() if kind == "theorem"}
        require(expected <= names, f"Missing primary results in the manuscript index for {root}")
        require((len(names), len(indexed)) == ((109, 182) if folder == "core" else (232, 248)),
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
