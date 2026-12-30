"""Check rejection of invalid source, missing checks and hidden dependencies.

Test modules live only inside a temporary directory. No test fixture is
imported by the proof library. Run with the pinned toolchain in lake env.
"""
from __future__ import annotations

import os
import re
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
    ]
    for fragment in forbidden:
        rejected(source_check, "fixture", fragment)
    valid = "\n".join(f"'{n}' depends on axioms: [propext]" for n in sorted(EXPECTED | READER))
    axiom_check(valid)
    head, rest = valid.split("\n", 1)
    free = head.replace("depends on axioms: [propext]", "does not depend on any axioms")
    prefixed = "info: SplitArithmetic/All.lean:24:0: " + free
    axiom_check(prefixed + "\n" + rest)
    rejected(axiom_check, valid + "\n" + prefixed)
    rejected(axiom_check, prefixed.replace("info:", "warning:") + "\n" + rest)
    rejected(axiom_check, valid + "\n'other' does not depend on any axioms")
    rejected(axiom_check, rest)
    rejected(axiom_check, valid.replace("propext", "privatePostulate", 1))
    detailed = valid.replace("propext", "propext, Classical.choice.{u}, Quot.sound.{u}")
    axiom_check(detailed)
    require(axiom_reports("'clock' does not depend on any axioms") == [("clock", "none")],
            "Missing empty axiom report")
    require(not axiom_reports("no report"), "Fabricated an empty report")
    rejected(axiom_reports, "'clock' depends on axioms: [Other.{u}]")
    rejected(axiom_check, detailed.replace("Quot.sound.{u}", "Other.sound.{u}", 1))
    rejected(axiom_check, detailed.replace("choice.{u}", "choice.{u}.extra", 1))
    for problem in ["warning: Example/T.lean:1:2: unknown diagnostic",
                    "warning: SplitArithmetic/All.lean:1:2: Try this: ",
                    "warning: Example/T.lean:1:2: declaration uses 'sorry'",
                    "warning: SplitArithmetic/Order.lean:1:2: unknown diagnostic",
                    "warning: SplitArithmetic/Order.lean:1:2: Try this: declaration uses 'sorry'",
                    "warning: SplitArithmetic/Five.lean:1:2: deprecated",
                    "error: unexpected diagnostic"]:
        rejected(diagnostics, problem)
    print("Rejected an unknown warning, an article warning and a proof admission.")
    print(f"Rejected {len(forbidden)} source patterns and eight invalid reports.", flush=True)

    with tempfile.TemporaryDirectory(prefix="shtuka-negative-") as base:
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

        # First typecheck the nearby statements. Each misuse below must fail in its own right.
        compile_module("Nearby", """import SplitArithmetic.All
        open SplitArithmetic
        theorem threeCopies : ∀ x, act Five.move (act Five.move x) = (-3:ℤ) • x :=
          Five.checked_move.2.2.2.2
        theorem aLaw : Law Five.child Five.q (cell (0,-3)) :=
          admissible_cell Five.reach Five.frame (by exact ⟨-1,by decide⟩)
        theorem weakLaw (μ : ProductLaw) (g : Law Five.child Five.q μ) :
            mark Five.child Five.q (μ west west) :=
          ((law_description Five.reach Five.coordinates
            ((Five.frame.stationary _).mpr (dvd_zero 3))).mp g).1
        theorem knownAction : Strict Five.child Five.q (act Five.blue) := Five.all_strict.1
        theorem sameValues : readings Five.blue = readings Five.plum := Five.three_readings.1
        theorem generatedAt : reachAll Five.plum up := Five.incompatible.2.2.2.2.1
        theorem firstStep : shifted 3 Five.third 3 2 := Five.joint_reading.1
        theorem separate (v : Plane) (k : ℤ) :
            (∃ z, level 3 z ∧ act Five.plum v = k • z) ↔
              ∃ z, level 3 z ∧ act Five.third v = k • z := Five.mark_tie v k
        theorem otherArity : Build.possible true 1 (⊤ : Submodule ℤ ℤ) := Build.arity_control.1
        theorem fixedBudget (D : Cost.Data) (h : ℕ) (u : 1 ≤ h) :
            IsLeast {B : ℕ | ∃ P, Cost.charged D h P B} (Cost.pool D h).card :=
          Cost.optimum D u
        theorem oneWay {m : ℤ} {T V : Op} (g : conjugate m T V) :
            sameReplies m T V := invariant g
        theorem topCost (m H : ℕ) : budget m H = m*H*(H+1)/2 := charge m H
        """)
        file = root / "Mismatch.lean"
        file.write_text("""import Nearby
        open SplitArithmetic
        example : ∀ x, act Five.move (act Five.move x) = (-1:ℤ) • x := threeCopies
        example : Law Five.child Five.q (cell (0,-1)) := aLaw
        example (μ : ProductLaw) (g : Law Five.child Five.q μ) :
            mark Five.child Five.q (μ west west) ∧ μ = cell (μ west west) := weakLaw μ g
        example : reachAll Five.blue up := knownAction
        example : Five.blue = Five.plum := sameValues
        example : reachAll Five.third up := generatedAt
        example : shifted 3 Five.plum 3 2 := firstStep
        example (v : Plane) (k : ℤ) :
            (shifted 3 Five.plum 3 k ↔ shifted 3 Five.third 3 k) := separate v k
        example : Build.possible true 2 (⊤ : Submodule ℤ ℤ) := otherArity
        example (D : Cost.Data) (h : ℕ) (u : 1 ≤ h) :
            IsLeast {B : ℕ | ∃ P, Cost.covers D h P B} (Cost.pool D h).card := fixedBudget D h u
        example {m : ℤ} {T V : Op} (g : conjugate m T V) :
            sameReplies m T V ↔ conjugate m T V := oneWay g
        example (m H : ℕ) : budget m H = m*H*H/2 := topCost m H
        """)
        report = command("lean", file.name)
        keys = ("threeCopies", "aLaw", "weakLaw", "knownAction", "sameValues", "generatedAt",
                "firstStep", "separate", "otherArity", "fixedBudget", "oneWay", "topCost")
        errors = re.findall(r"^Mismatch\.lean:\d+:\d+: error: Type mismatch\n  (\w+)", report.stdout, re.M)
        require(report.returncode != 0 and tuple(errors) == keys and
                report.stdout.count("error:") == len(keys), report.stdout)
        print("Rejected incorrect square, unmarked cell, missing uniqueness data and action without generation.")
        print("Rejected equal readings in place of equality, changed operator and two wrong shifted conclusions.")
        print("Rejected ternary extrapolation, public residue shortcut, one-way test and short query count.")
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
    print("Positive control passed. All bad cases were rejected.")


if __name__ == "__main__":
    main()
