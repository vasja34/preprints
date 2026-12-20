"""Check rejection of invalid source, missing checks and hidden dependencies.

Test modules live only inside a temporary directory. No test fixture is
imported by the proof library. Run with the pinned toolchain in lake env.
"""
from __future__ import annotations

import os
import subprocess
import tempfile
from pathlib import Path

from verify import CHECKS, EXPECTED, axiom_check, diagnostics, require, source_check, axiom_reports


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
    valid = "\n".join(f"'{n}' depends on axioms: [propext]" for n in sorted(EXPECTED))
    axiom_check(valid)
    rejected(axiom_check, valid.split("\n", 1)[1])
    rejected(axiom_check, valid.replace("propext", "privatePostulate", 1))
    detailed = valid.replace("propext", "propext, Classical.choice.{u}, Quot.sound.{u}")
    axiom_check(detailed)
    require(axiom_reports("'clock' does not depend on any axioms") == [("clock", "none")],
            "Missing empty axiom report")
    require(not axiom_reports("no report"), "Fabricated an empty report")
    rejected(axiom_reports, "'clock' depends on axioms: [Other.{u}]")
    rejected(axiom_check, detailed.replace("Quot.sound.{u}", "Other.sound.{u}", 1))
    rejected(axiom_check, detailed.replace("choice.{u}", "choice.{u}.extra", 1))
    require("deprecated" in diagnostics("warning: Foundations/T.lean:1:2: x has been deprecated"),
            "Unrecognized deprecation")
    for problem in ["warning: Foundations/T.lean:1:2: unknown diagnostic",
                    "warning: AbsoluteShtuka/All.lean:1:2: Try this: ",
                    "warning: Foundations/T.lean:1:2: declaration uses 'sorry'"]:
        rejected(diagnostics, problem)
    print("Rejected an unknown warning, an article warning and a proof admission.")
    print(f"Rejected {len(forbidden)} source patterns and four invalid reports.", flush=True)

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

        # Dropping the fixed-rank conjunct produces a true but weaker result.
        # Lean must accept the weak fact, then reject it at the release type.
        weak = """import AbsoluteShtuka
open AbsoluteShtuka ArithmeticProofFramework
theorem arithmeticOnly : ∃ A : ArithmeticGaussianGeometry, Laws.Arithmetic (Laws.forget A) := by
  obtain ⟨A, h, _⟩ := exists_arithmetic_shtuka
  exact ⟨A, h⟩
example : Existence := exists_arithmetic_shtuka"""
        compile_module("Weak", weak)
        (root / "Mismatch.lean").write_text(
            "import Weak\nexample : AbsoluteShtuka.Existence := arithmeticOnly\n")
        wrong = command("lean", "Mismatch.lean")
        require(wrong.returncode != 0 and "type mismatch" in wrong.stdout.lower()
                and "arithmeticOnly" in wrong.stdout and "Existence" in wrong.stdout,
                "Failed to distinguish the dropped rank condition")
        print("Rejected the weaker existence type without the Frobenius rank test.")
        # The local chart, specialization and final witness must fit one another.
        compile_module("Compatible", """import AbsoluteShtuka
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem AbsoluteShtuka.Construction
variable (z w : PowerInvariantGaussianModel) (d e : ∀ p : Nat.Primes, z.LocalImpl p)
#check assemble z (chart z) (fun p => geometric p (chart z p))
#check assemble z d (fun p => geometric p (d p))
#check (show AbsoluteShtuka.Existence from AbsoluteShtuka.exists_arithmetic_shtuka)
""")
        (root / "Mixed.lean").write_text("""import AbsoluteShtuka
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem AbsoluteShtuka.Construction
variable (z w : PowerInvariantGaussianModel) (d e : ∀ p : Nat.Primes, z.LocalImpl p)
#check assemble z (chart w)
#check assemble z d (fun p => geometric p (e p))
#check (show AbsoluteShtuka.Existence from AbsoluteShtuka.Laws.exists_data)
""")
        mismatch = command("lean", "Mixed.lean")
        require(mismatch.returncode != 0 and mismatch.stdout.count("error:") == 3
                and all(token in mismatch.stdout for token in (
                    "chart w", "w.LocalImpl", "z.LocalImpl", "(e p).specializationData",
                    "(d p).specializationData", "Laws.exists_data", "AbsoluteShtuka.Existence")),
                "A mismatched construction failed for the wrong reason")
        print("Rejected mixed seeds, incompatible residue maps and existence of the data alone.")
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
