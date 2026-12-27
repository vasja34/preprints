"""Check rejection of invalid source, missing checks and hidden dependencies.

Test modules live only inside a temporary directory. No test fixture is
imported by the proof library. Run with the pinned toolchain in lake env.
"""
from __future__ import annotations

import os
import subprocess
import tempfile
from pathlib import Path

from verify import CHECKS, EXPECTED, axiom_check, axiom_reports, diagnostics, require, source_check


def rejected(check, *args) -> None:
    try:
        check(*args)
    except ValueError:
        return
    raise RuntimeError(f"Unexpectedly passed {check.__name__}")


def main() -> None:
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
    require(
        axiom_reports("'witness' does not depend on any axioms") == [("witness", "none")],
        "Missing empty axiom report",
    )
    require(not axiom_reports("no report"), "Fabricated an empty report")
    rejected(axiom_reports, "'witness' depends on axioms: [Other.{u}]")
    rejected(axiom_check, detailed.replace("Quot.sound.{u}", "Other.sound.{u}", 1))
    rejected(axiom_check, detailed.replace("choice.{u}", "choice.{u}.extra", 1))
    for problem in [
        "warning: DensityBarriers/X.lean:1:2: unknown diagnostic",
        "warning: DensityBarriers/All.lean:1:2: Try this: ",
        "warning: DensityBarriers/X.lean:1:2: declaration uses 'sorry'",
    ]:
        rejected(diagnostics, problem)
    print("Rejected an unknown warning, an article warning and a proof admission.")
    print(f"Rejected {len(forbidden)} source patterns and four invalid reports.", flush=True)

    with tempfile.TemporaryDirectory(prefix="density-barriers-tests-") as base:
        root = Path(base)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(root), env.get("LEAN_PATH", "")])

        def command(*cmd: str) -> subprocess.CompletedProcess[str]:
            return subprocess.run(
                cmd,
                cwd=root,
                env=env,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                check=False,
            )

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
        scope = """import DensityBarriers.All
open DensityBarriers
"""
        tests = [
            (
                "WrongEliminate",
                "∀ m p q u v : ℤ, ∀ c : List ℤ, m ∣ (u * p - v * q) → m ∣ ev (p * q) c → m ∣ hom (u * p * p) v c",
                "∀ m p q u v : ℤ, ∀ c : List ℤ, m ∣ (u * p - v * q) → m ∣ ev (p * q) c → m ∣ hom (u * p) v c",
                "eliminate",
                "hom",
            ),
            (
                "WrongHaar",
                "∀ W P a b h, 0 < P → (∀ j, W (j + P) = W j) → 0 < h / P → 0 < segSum W 0 P → "
                "|(segSum W a h : ℚ) - (segSum W b h : ℚ)| / ((segSum W a h : ℚ) + (segSum W b h : ℚ)) ≤ "
                "1 / (2 * ((h / P : ℕ) : ℚ))",
                "∀ W P a b h, 0 < P → (∀ j, W (j + P) = W j) → 0 < h / P → 0 < segSum W 0 P → "
                "|(segSum W a h : ℚ) - (segSum W b h : ℚ)| / ((segSum W a h : ℚ) + (segSum W b h : ℚ)) ≤ "
                "1 / (4 * ((h / P : ℕ) : ℚ))",
                "haar_ratio_bound",
                "segSum",
            ),
            (
                "WrongCarry",
                "∀ u v W s, 0 < u → 0 < v → u.Coprime v → 1 ≤ W → s < W → "
                "∃! p : ℕ × ℕ × ℕ, p.1 < u ∧ p.2.1 < v ∧ p.2.2 ≤ (W + u * v - 1) / (u * v) ∧ "
                "s + u * v = p.1 * v + p.2.1 * u + p.2.2 * (u * v)",
                "∀ u v W s, 0 < u → 0 < v → u.Coprime v → 1 ≤ W → s < W → "
                "∃! p : ℕ × ℕ × ℕ, p.1 < u ∧ p.2.1 < v ∧ p.2.2 < (W + u * v - 1) / (u * v) ∧ "
                "s + u * v = p.1 * v + p.2.1 * u + p.2.2 * (u * v)",
                "carry_unique",
                "Coprime",
            ),
        ]
        compile_module(
            "Compatible",
            scope + "\n".join(f"example : {valid} := {proof}" for _, valid, _, proof, _ in tests),
        )
        for name, valid, claim, proof, required in tests:
            (root / f"{name}.lean").write_text(scope + f"example : {claim} := {proof}\n")
            bad = command("lean", f"{name}.lean")
            require(
                bad.returncode != 0
                and "type mismatch" in bad.stdout.lower()
                and required in bad.stdout,
                bad.stdout,
            )
            print(f"Rejected {name} for the intended type mismatch.")
        print("Rejected three changed comparison statements.")

        compile_module("Clean", "theorem good : True := True.intro")
        audit("Clean", ["Clean"])
        audit("Clean", ["Clean", "Absent"], "Unloaded project module")
        compile_module("Hole", "theorem hole : True := by exact ?_", success=False)
        compile_module("Hidden", "axiom unsupportedClaim : False")
        compile_module("Dependent", "import Hidden\ntheorem fromAnotherFile : False := unsupportedClaim")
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
