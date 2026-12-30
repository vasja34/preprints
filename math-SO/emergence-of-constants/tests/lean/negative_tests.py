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
    prefixed = "info: Observables/All.lean:24:0: " + free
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
                    "warning: Observables/All.lean:1:2: Try this: ",
                    "warning: Example/T.lean:1:2: declaration uses 'sorry'",
                    "warning: Observables/Order.lean:1:2: unknown diagnostic",
                    "warning: Observables/Order.lean:1:2: Try this: declaration uses 'sorry'",
                    "warning: Observables/Five.lean:1:2: deprecated",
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

        # Check the nearby true statements before proposing incorrect substitutions.
        compile_module("Nearby", """import Observables.All
        open Observables
        theorem leftCount : spend firstTray 2 4 = 53 := tray_check.2.2.2.2.1
        theorem withTwo (s M : ℕ) :
            (∃ f, legal f s ∧ ∃ i ≤ s+1, M ≤ f i) ↔ M ≤ Nat.fib (s+2) := threshold s M
        theorem depth (n : ℤ) (h : 0 < n) :
            (∃ x y z w, admitted 1 2 x y z w ∧ squares n x y z w) ↔ (3:ℤ)^2 ∣ n :=
          square_test (by decide) 2 h
        theorem twice (x y : ℤ) :
            quarter (quarter x y).1 (quarter x y).2 = (-x,-y) := turns x y
        """)
        file = root / "Mismatch.lean"
        file.write_text("""import Nearby
        open Observables
        example : spend secondTray 2 4 = 53 := leftCount
        example (s M : ℕ) :
            (∃ f, legal f s ∧ ∃ i ≤ s+1, M ≤ f i) ↔ M ≤ Nat.fib (s+1) := withTwo s M
        example (n : ℤ) (h : 0 < n) :
            (∃ x y z w, admitted 1 2 x y z w ∧ squares n x y z w) ↔ (3:ℤ) ∣ n := depth n h
        example (x y : ℤ) :
            quarter (quarter x y).1 (quarter x y).2 = (x,y) := twice x y
        """)
        report = command("lean", file.name)
        keys = ("leftCount", "withTwo", "depth", "twice")
        errors = re.findall(r"^Mismatch\.lean:\d+:\d+: error: Type mismatch\n  (\w+)", report.stdout, re.M)
        require(report.returncode != 0 and tuple(errors) == keys and
                report.stdout.count("error:") == len(keys), report.stdout)
        print("Rejected a changed tray, shifted Fibonacci index, wrong depth and wrong sign.")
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
