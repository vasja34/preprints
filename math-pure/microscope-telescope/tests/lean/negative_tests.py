"""Check rejection of invalid source, missing checks and hidden dependencies.

Test modules live only inside a temporary directory. No test fixture is
imported by the proof library. Run with the pinned toolchain in lake env.
"""
from __future__ import annotations

import os
import subprocess
import tempfile
from pathlib import Path

from verify import CHECKS, EXPECTED, READER, axiom_check, diagnostics, require, source_check, axiom_reports


def rejected(check, *args) -> None:
    try:
        check(*args)
    except ValueError:
        return
    raise RuntimeError(f"Unexpectedly passed {check.__name__}")


def main() -> None:
    # All deliberate bad declarations below are test data, never project modules.
    forbidden = [
        "by sorry", "by admit", "exact sorryAx", "native_decide", "by decide +native",
        "axiom test : False", "constant test : False", "unsafe def test := 0",
        "partial def test := 0", "run_tac", "implemented_by", "Lean.ofReduceBool",
        "by exact?", "#eval 1", "run_cmd", "opaque test : False",
        "trustCompiler", "Lean.ofReduceNat", "admitAx", "run_meta", "extern",
        "by_elab", "decide +native", "implementedBy", "set_option warningAsError false",
    ]
    for fragment in forbidden:
        rejected(source_check, "fixture", fragment)
    valid = "\n".join(f"'{n}' depends on axioms: [propext]" for n in sorted(EXPECTED | READER))
    axiom_check(valid)
    rejected(axiom_check, valid.split("\n", 1)[1])
    rejected(axiom_check, valid.replace("propext", "privatePostulate", 1))
    detailed = valid.replace("propext", "propext, Classical.choice.{u}, Quot.sound.{u}")
    axiom_check(detailed)
    require(axiom_reports("'clock' does not depend on any axioms") == [("clock", "none")],
            "Missing empty axiom report")
    first, rest = valid.split("\n", 1)
    bare = first.replace("depends on axioms: [propext]", "does not depend on any axioms")
    with_location = "info: History.lean:99:0: " + bare
    axiom_check(with_location + "\n" + rest)
    require(axiom_reports(with_location) == axiom_reports(bare),
            "Lake and Lean must report the same axiom-free declaration")
    for prefix in ("warning: History.lean:99:0: ", "no output for ", "info: "):
        rejected(axiom_check, prefix + bare + "\n" + rest)
    rejected(axiom_check, with_location + " today\n" + rest)
    print("Matched both Lean and Lake axiom-free lines and rejected four malformed variants.")
    require(not axiom_reports("no report"), "Fabricated an empty report")
    rejected(axiom_reports, "'clock' depends on axioms: [Other.{u}]")
    rejected(axiom_check, detailed.replace("Quot.sound.{u}", "Other.sound.{u}", 1))
    rejected(axiom_check, detailed.replace("choice.{u}", "choice.{u}.extra", 1))
    for problem in ["warning: History/X.lean:1:2: unknown diagnostic",
                    "warning: History/All.lean:1:2: Try this: ",
                    "warning: History/X.lean:1:2: declaration uses 'sorry'"]:
        rejected(diagnostics, problem)
    print("Rejected an unknown warning, an article warning and a proof admission.")
    print(f"Rejected {len(forbidden)} source patterns and four invalid reports.", flush=True)

    with tempfile.TemporaryDirectory(prefix="comparison-tests-") as base:
        root = Path(base)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(root), env.get("LEAN_PATH", "")])
        def command(*cmd: str) -> subprocess.CompletedProcess[str]:
            return subprocess.run(cmd, cwd=root, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)

        def compile_module(name: str, source: str, *, success: bool = True) -> None:
            file = root / f"{name}.lean"
            file.write_text(source + "\n")
            job = command("lean", "-j2", "-R", str(root), "-o", f"{name}.olean", file.name)
            if success:
                require(job.returncode == 0, job.stdout)
            else:
                require(job.returncode != 0 and "error" in job.stdout, "Accepted an unresolved goal")

        def audit(name: str, modules: list[str], expected: str = "") -> None:
            (root / "modules").write_text("\n".join(modules) + "\n")
            job = command("lean", "--run", str(CHECKS / "Audit.lean"), name, "modules", "result.tsv")
            if expected:
                require(job.returncode != 0 and expected in job.stdout, job.stdout or name)
                print(f"Rejected {name} for the intended reason ({expected}).", flush=True)
            else:
                require(job.returncode == 0 and "Project declarations" in job.stdout, job.stdout)

        # Each fixture changes a mathematical claim without changing the proof.
        scope = """import History.All
open History
"""
        tests = [
            ("ClosedNoise", "decodable (1/8) 0 2 ∧ ¬decodable (1/4) 0 2 ∧ ¬decodable (1/8) (43/3072) 2",
             "decodable (1/8) 0 2 ∧ ¬decodable (1/4) 0 2 ∧ decodable (1/8) (43/3072) 2",
             "hand_scale", "decodable"),
            ("WrongBudget", "2^2 < (5:ℕ) ∧ 5 ≤ (2:ℕ)^3 ∧ 1 ≤ (2:ℕ)^0",
             "2^2 < (5:ℕ) ∧ 5 ≤ (2:ℕ)^2 ∧ 1 ≤ (2:ℕ)^0", "hand_budget", "5"),
            ("WrongOrder", "(census 2).length = 204 ∧ 2 * (census 2).length = 408 ∧ 2 * (census 3).length = 612",
             "(census 2).length = 408 ∧ 2 * (census 2).length = 204 ∧ 2 * (census 3).length = 612",
             "hand_counts", "census"),
            ("WrongThreshold", "(259:ℝ)/1536 - 216/1536 = 43/1536 ∧ (216:ℝ)/1536 + 43/3072 = 475/3072 ∧ (259:ℝ)/1536 - 43/3072 = 475/3072",
             "(259:ℝ)/1536 - 216/1536 = 43/1536 ∧ (216:ℝ)/1536 + 43/3072 = 476/3072 ∧ (259:ℝ)/1536 - 43/3072 = 475/3072",
             "hand_gap", "476"),
        ]
        compile_module("Compatible", scope + "\n".join(
            f"example : {valid} := {proof}" for _, valid, _, proof, _ in tests))
        for name, valid, claim, proof, required in tests:
            (root / f"{name}.lean").write_text(scope + f"example : {claim} := {proof}\n")
            bad = command("lean", f"{name}.lean")
            require(bad.returncode != 0 and "type mismatch" in bad.stdout.lower()
                    and required in bad.stdout, bad.stdout)
            print(f"Rejected {name} for the intended type mismatch.")
        print("Rejected four changed comparison statements.")

        compile_module("Clean", "theorem good : True := True.intro")
        audit("Clean", ["Clean"])
        audit("Clean", ["Clean", "Absent"], "Unloaded project module")
        compile_module("Hole", "theorem hole : True := by exact ?_", success=False)
        compile_module("Hidden", "axiom unsupportedClaim : False")
        compile_module("Dependent", "import Hidden\ntheorem fromAnotherFile : False := unsupportedClaim")
        # Omit Hidden deliberately. A type-and-value traversal must still reject it.
        audit("Dependent", ["Dependent"], "Unexpected axiom unsupportedClaim")
        compile_module("Unused", "theorem mainResult : True := True.intro\naxiom neverUsed : False")
        audit("Unused", ["Unused"], "Unexpected axiom neverUsed")
        compile_module("Admitted", "theorem incomplete : False := by sorry")
        audit("Admitted", ["Admitted"], "Unexpected axiom sorryAx")
        compile_module("Native", "theorem accelerated : 3 + 4 = 7 := by native_decide")
        audit("Native", ["Native"], "Unexpected axiom")
        compile_module("Runtime", "unsafe def bogus : Nat := 0")
        audit("Runtime", ["Runtime"], "Unexpected runtime declaration")
        compile_module("Part", "partial def loop (n : Nat) : Nat := loop (n + 1)")
        audit("Part", ["Part"], "Unpaired runtime definition")
    print("Positive control passed. All bad cases were rejected.")


if __name__ == "__main__":
    main()
