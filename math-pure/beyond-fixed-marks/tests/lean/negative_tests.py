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
        "trustCompiler", "Lean.ofReduceNat", "admitAx", "run_meta", "extern",
        "by_elab", "decide +native", "implementedBy", "set_option warningAsError false",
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
                    "warning: UnaryHeights/All.lean:1:2: Try this: ",
                    "warning: Foundations/T.lean:1:2: declaration uses 'sorry'"]:
        rejected(diagnostics, problem)
    print("Rejected an unknown warning, an article warning and a proof admission.")
    print(f"Rejected {len(forbidden)} source patterns and four invalid reports.", flush=True)

    with tempfile.TemporaryDirectory(prefix="marks-controls-") as base:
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

        # A true weaker consequence does not have the required comparison type.
        context = """import UnaryHeights
open HeightTest ArithmeticProofFramework MinimalSystems CoveredGeometry
variable {A B : ArithmeticGaussianGeometry} (m : Minimal A) (n : Minimal B)
  (h : code A ⊆ code B)
"""
        compile_module("Weak", context + """
def Claim (A B : ArithmeticGaussianGeometry) :=
  ∃! u, EquivalentAt (rebuild A) (rebuild B) u
theorem weaker {A B : ArithmeticGaussianGeometry} (a : Minimal A) (b : Minimal B)
    (e : code A ⊆ code B) : ∃ u, Embeds (rebuild A) (rebuild B) u := by
  obtain ⟨u,f,_⟩ := (reconstruction a b).mp e
  exact ⟨u,f.1⟩
example : Claim A B := (reconstruction m n).mp h
""")
        (root / "Mismatch.lean").write_text(context.replace("import UnaryHeights","import Weak") +
            "example : Claim A B := weaker m n h\n")
        wrong = command("lean", "Mismatch.lean")
        require(wrong.returncode != 0 and "type mismatch" in wrong.stdout.lower()
                and "weaker" in wrong.stdout and "Claim" in wrong.stdout, wrong.stdout)
        print("Rejected mere existence of an embedding in place of unique equivalence.")
        compile_module("Compatible", context + """
example : ∃! u, EquivalentAt (rebuild A) (rebuild B) u := (reconstruction m n).mp h
example (a : Balanced A) (b : Balanced B) : ∃! u, EquivalentAt A B u :=
  (original_pair m n a).mpr ⟨h,b⟩
example (p : Nat.Primes) (s : ℕ) : Level.SameTable A B p s := all_tables h p s
""")
        (root / "Mixed.lean").write_text(context + """
example : ∃! u, EquivalentAt A B u := (reconstruction m n).mp h
example (a : Balanced A) : ∃! u, EquivalentAt A B u := (original_pair m n a).mpr h
example (p : Nat.Primes) (s : ℕ) (g : Level.Forward A B p s) :
    Level.SameTable A B p (s+1) := Level.unary_table.mp g
""")
        mismatch = command("lean", "Mixed.lean")
        require(mismatch.returncode != 0 and len([line for line in mismatch.stdout.splitlines()
                if line.startswith("Mixed.lean:") and "error" in line]) == 3
                and all(token in mismatch.stdout for token in
                        ("rebuild", "Balanced B", "Level.weight A p s", "Level.weight A p (s + 1)")), mismatch.stdout)
        print("Rejected omitted rebuilding, missing target balance and a change of level.")

        # Keep each mistake separate so that a syntax error cannot mask the intended rejection.
        scope = """import BeyondFixedMarks
open ArithmeticProofFramework RankComparison BeyondFixedMarks
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Form Unit)
  (c : ℝ) (a : 0 < c) (b : c < 1)
"""
        compile_module("Endpoints", scope + """
example : Shadow A p (chain x (schedule c true)) ↔ c < num A x :=
  exact_cut A p x a b true
example : Shadow A p (chain x (schedule c false)) ↔ c ≤ num A x :=
  exact_cut A p x a b false
""")
        for name, claim, required in [
            ("Tie", """example : Shadow A p (chain x (schedule c true)) ↔ c ≤ num A x :=
  exact_cut A p x a b true""", ("c ≤", "schedule c true")),
            ("Repeated", """example : Shadow A p (fun _ => gauge 0) :=
  (at_half A p).1""", ("chain", "gauge")),
            ("Direction", """open MarkedSystem.LocalCore HeightTest HeightTest.FirstDepth
example (X : (place A p).Sub Unit) (Y : Window A p Unit)
    (h : Y.val ≤ (place A p).o.pow Unit) (n : ℕ) :
    (place A p).rel (BeyondFixedMarks.Local.tube A p n Y.val)
      (BeyondFixedMarks.Local.tube A p n X) = ⨆ U, BeyondFixedMarks.Local.difference A p X Y.val n U :=
  BeyondFixedMarks.Local.recover X h Y.property.2 n""", ("tube", "difference")),
        ]:
            (root / f"{name}.lean").write_text(scope + claim + "\n")
            bad = command("lean", f"{name}.lean")
            require(bad.returncode != 0 and "type mismatch" in bad.stdout.lower()
                    and all(item in bad.stdout for item in required), bad.stdout)
            print(f"Rejected {name} for the intended type mismatch.")
        print("Rejected swapped endpoint, missing freshness and reversed distance.")

        # Type-correct controls bind the direction of the cleaned charge and
        # the quantifier over all real shifts, including irrational ones.
        local = scope + """open MarkedSystem.LocalCore HeightTest HeightTest.FirstDepth Filter Topology
open BeyondFixedMarks.Local BeyondFixedMarks.Escape
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
variable (X Y : (place A p).Sub Unit) (n w : ℕ) (z : ℝ)
  (bY : Near A p (tube A p n Y)) (h : Tendsto (partialAt A p) atTop (𝓝 Y))
"""
        valid_cost = """example : adjusted p (costs A p n w X) (costs A p n w Y) =
    (place A p).rel (tube A p n X) (visible A p n w Y) :=
  adjusted_eq X n w bY"""
        valid_shift = """example : ¬ Raw A p ((place A p).scale z (tube A p n Y)) :=
  no_raw h n z"""
        compile_module("Costs", local + valid_cost + "\n" + valid_shift + "\n")
        for name, claim, required in [
            ("WrongRow", valid_cost.replace("w X) (costs A p n w Y)", "w Y) (costs A p n w X)"),
                ("adjusted", "costs", "visible")),
            ("NoClip", valid_cost.replace("visible A p n w Y", "tube A p n Y"),
                ("visible", "tube", "adjusted")),
            ("OneShift", valid_shift.replace("h n z", "h n 0"), ("scale 0", "scale z")),
        ]:
            (root / f"{name}.lean").write_text(local + claim + "\n")
            bad = command("lean", f"{name}.lean")
            require(bad.returncode != 0 and "type mismatch" in bad.stdout.lower()
                    and all(item in bad.stdout for item in required), bad.stdout)
            print(f"Rejected {name} for the intended type mismatch.")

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
