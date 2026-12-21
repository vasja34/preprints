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
    require(not axiom_reports("no report"), "Fabricated an empty report")
    rejected(axiom_reports, "'clock' depends on axioms: [Other.{u}]")
    rejected(axiom_check, detailed.replace("Quot.sound.{u}", "Other.sound.{u}", 1))
    rejected(axiom_check, detailed.replace("choice.{u}", "choice.{u}.extra", 1))
    for problem in ["warning: Example/T.lean:1:2: unknown diagnostic",
                    "warning: SymplecticTomography/All.lean:1:2: Try this: ",
                    "warning: Example/T.lean:1:2: declaration uses 'sorry'",
                    "warning: Foundations/Example.lean:1:2: unknown diagnostic",
                    "warning: Foundations/Example.lean:1:2: Try this: declaration uses 'sorry'",
                    "warning: AbsoluteShtuka/Construction/Assembly.lean:1:2: deprecated",
                    "error: unexpected diagnostic"]:
        rejected(diagnostics, problem)
    print("Rejected an unknown warning, an article warning and a proof admission.")
    print(f"Rejected {len(forbidden)} source patterns and five invalid reports.", flush=True)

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

        # Type mismatches are meaningful only if the weakened facts elaborate.
        compile_module("Nearby", """import SymplecticTomography.All
        open SymplecticTomography
        variable {ι : Type} [Fintype ι] [LinearOrder ι] [Nonempty ι] {n : ℕ}
        theorem weak (h : Solves (energy (ι := Phase ι)) id n (model ι)) : budget ι ≤ n :=
          Nat.le_of_succ_le ((real_optimal n).mp h)
        example (h : Solves (energy (ι := Phase ι)) id n (model ι)) :
            budget ι + 1 ≤ n := (real_optimal n).mp h
        example : Fixed Original.observe normalized (model ι) (Original.design ι) := Original.fixed
        example : Certificate.IntegerTest.check Certificate.Design2.data = true :=
          Certificate.Design2.checked
        example (m : Marking ι Unit Unit Unit) (q : Probe (Phase ι)) (T : Frame ι) :
            m.reply q T = readRank q (gram T) := m.calibration q T
        example (g : ℕ) (hg : 1 ≤ g) (h : g ≤ 4) :
            ∃ qs : List (Grid (Phase (Fin g))), qs.length = budget (Fin g) + 1 ∧
              Fixed integerEnergy id (model (Fin g)) qs ∧ Fixed singleRank id (model (Fin g)) qs :=
          small_design g hg h
        open ArithmeticProofFramework
        example (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
            Solves (Shtuka.unary A p ι) (Shtuka.target A) n (Shtuka.inputs A ι) ↔ budget ι + 1 ≤ n :=
          (Shtuka.budgets A p ι n).1
        example (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (u v : Label ι) :
            Shtuka.layer A p (((Shtuka.chart A (Phase ι)).point u).step 0 ⊓
              ((Shtuka.chart A (Phase ι)).point v).step 0) = overlap u v 1 :=
          Shtuka.angular_rank A p u v
        """)
        file = root / "Mismatch.lean"
        file.write_text("""import Nearby
        open SymplecticTomography
        variable {ι : Type} [Fintype ι] [LinearOrder ι] [Nonempty ι] {n : ℕ}
        example (h : Solves (energy (ι := Phase ι)) id n (model ι)) : budget ι + 1 ≤ n := weak h
        example : Fixed Original.observe id (model ι) (Original.design ι) := Original.fixed
        example : Certificate.IntegerTest.check Certificate.Design2.data = false :=
          Certificate.Design2.checked
        example (m m' : Marking ι Unit Unit Unit) (q : Probe (Phase ι)) (T : Frame ι) :
            m.reply q T = readRank q (gram T) := m'.calibration q T
        example (g : ℕ) (hg : 1 ≤ g) :
            ∃ qs : List (Grid (Phase (Fin g))), qs.length = budget (Fin g) + 1 ∧
              Fixed integerEnergy id (model (Fin g)) qs ∧ Fixed singleRank id (model (Fin g)) qs :=
          small_design g hg
        open ArithmeticProofFramework
        example (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
            Solves (Shtuka.unary A p ι) (Shtuka.target A) n (Shtuka.inputs A ι) ↔ budget ι ≤ n :=
          (Shtuka.budgets A p ι n).1
        example (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (u v : Label ι) :
            Shtuka.layer A p (((Shtuka.chart A (Phase ι)).point u).step 0) = overlap u v 1 :=
          Shtuka.angular_rank A p u v
        """)
        report = command("lean", file.name)
        require(report.returncode != 0 and report.stdout.lower().count("type mismatch") == 7
                and all(key in report.stdout for key in (
                    "weak h", "Original.fixed", "normalized", "Design2.checked",
                    "false", "calibration", "small_design", "g ≤ 4",
                    "Shtuka.budgets", "Shtuka.angular_rank")), report.stdout)
        print("Rejected the weaker bound, wrong target, false certificate, different marking and missing size bound.")
        print("Rejected a reduced unary budget on the actual family and a single cut in place of a meet.")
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
