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


def rejected(check, *args, reason: str) -> None:
    try:
        check(*args)
    except ValueError as exc:
        require(reason in str(exc), f"Wrong reason for {check.__name__}: {exc}")
        return
    raise RuntimeError(f"Unexpectedly passed {check.__name__}")


def check_report_name(valid_report: str, old: str, new: str) -> None:
    """Prove coverage before changing just one name and require the precise rejection."""
    axiom_check(valid_report)
    mutated = valid_report.replace(old, new, 1)
    require(old != new and new not in valid_report and mutated.count(new) == 1,
            "The control must change exactly one name")
    changed = [a for a, b in zip(mutated.splitlines(), valid_report.splitlines(), strict=True)
               if a != b]
    require(len(changed) == 1, "The control must change one line")
    target = changed[0].split("'")[1]
    rejected(axiom_check, mutated, reason=f"Unapproved axiom in {target} {{'{new}'}}")


def main() -> None:
    # Deny-list tokens and simulated diagnostic records stay in memory.
    # They are never written to a Lean file or used to construct a proof.
    forbidden = [
        "sorry", "admit", "sorryAx", "native_decide", "decide +native",
        "axiom", "constant", "unsafe",
        "partial", "run_tac", "implemented_by", "Lean.ofReduceBool",
        "exact?", "#eval", "run_cmd", "opaque",
        "trustCompiler", "Lean.ofReduceNat", "admitAx", "run_meta", "extern",
        "by_elab", "allow_sorry", "implementedBy", "set_option warningAsError false",
    ]
    for fragment in forbidden:
        rejected(source_check, "fixture", fragment, reason="Forbidden source construct")
    valid_report = "\n".join(f"'{n}' depends on axioms: [propext]" for n in sorted(EXPECTED))
    axiom_check(valid_report)
    rejected(axiom_check, valid_report.split("\n", 1)[1], reason="Missing reports")
    check_report_name(valid_report, "propext", "privatePostulate")
    detailed = valid_report.replace("propext", "propext, Classical.choice.{u}, Quot.sound.{u}")
    axiom_check(detailed)
    require(axiom_reports("'clock' does not depend on any axioms") == [("clock", "none")],
            "Missing empty axiom report")
    require(not axiom_reports("no report"), "Fabricated an empty report")
    rejected(axiom_reports, "'clock' depends on axioms: [Other.{u}]", reason="Unapproved axiom in clock")
    check_report_name(detailed, "Quot.sound.{u}", "Other.sound.{u}")
    check_report_name(detailed, "Classical.choice.{u}", "Classical.choice.{u}.extra")
    rejected(diagnostics, "warning: Foundations/X.lean:1:2: unknown diagnostic",
             reason="Unclassified warning")
    rejected(diagnostics, "warning: NoisyTomography/All.lean:1:2: Try this: ",
             reason="Warning outside the adapted inputs")
    rejected(axiom_reports, "warning: NoisyTomography/X.lean:1:2: declaration uses 'sorry'",
             reason="Admission reported during elaboration")
    print("Rejected an unknown warning, an article warning and a proof admission.")
    print(f"Rejected {len(forbidden)} source patterns, four incorrect axiom lists and a malformed entry.", flush=True)

    with tempfile.TemporaryDirectory(prefix="comparison-tests-") as base:
        root = Path(base)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(root), env.get("LEAN_PATH", "")])
        def command(*cmd: str) -> subprocess.CompletedProcess[str]:
            return subprocess.run(cmd, cwd=root, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)

        def compile_module(name: str, source: str) -> None:
            # Only fully checked examples and definitions can enter a compiled fixture.
            source_check(name, source)
            file = root / f"{name}.lean"
            file.write_text(source + "\n")
            job = command("lean", "-j2", "-R", str(root), "-o", f"{name}.olean", file.name)
            require(job.returncode == 0 and "warning:" not in job.stdout, job.stdout)

        def audit(name: str, modules: list[str], expected: str = "",
                  *options: str, label: str = "") -> None:
            (root / "modules").write_text("\n".join(modules) + "\n")
            job = command("lean", "--run", str(CHECKS / "Audit.lean"), name,
                          "modules", "result.tsv", *options)
            if expected:
                require(job.returncode != 0 and expected in job.stdout, job.stdout or name)
                print(f"Rejected {label or name} for the intended reason ({expected}).", flush=True)
            else:
                require(job.returncode == 0 and "Project declarations" in job.stdout, job.stdout)

        # Each fixture changes a mathematical claim without changing the proof.
        scope = """import NoisyTomography.All
open NoisyTomography NoisyTomography.Bench SymplecticTomography.Certificate
"""
        tests = [
            ('WrongPenalty', 'Sharp list 1', 'Sharp list 2', 'flat_raw', 'Sharp list 1'),
            ('WrongFit', 'Fits list 1 ![5/2,2,3] (two 2 1)',
             'Fits list 1 ![5/2,2,3] (two 1 2)', 'direct.1', 'two 2 1'),
            ('WrongAxis', 'Fits list 1 ![2,5/2,3] (two 1 2)',
             'Fits list 1 ![2,5/2,3] (two 2 1)', 'direct.2.1', 'two 1 2'),
            ('WrongAnchor', 'Fits list 1 ![1,1,2] (two 1 1)',
             'Fits list 1 ![1,1,1] (two 1 1)', 'direct.2.2', 'two 1 1'),
            ('WrongDecision', '¬ ∃ a b, Fits list 1 ![5/2,2,4] (two a b)',
             '¬ ∃ a b, Fits list 1 ![5/2,2,3] (two a b)', 'refused', 'two a b'),
            ('WrongGain', '∀ t : ℝ, 0 < t → values list (two (2*t) t) - values list (two t (2*t)) = '
             '(2*t^2) • (leftData t-rightData t)',
             '∀ t : ℝ, 0 < t → values list (two (2*t) t) - values list (two t (2*t)) = '
             '(2*t) • (leftData t-rightData t)', '(fun _ h => (exchange h).2.2)', 'leftData'),
        ]
        compile_module("Compatible", scope + "\n".join(
            f"example : {valid} := {proof}" for _, valid, _, proof, _ in tests))
        for name, valid, claim, proof, required in tests:
            require(claim != valid, f"Unchanged example {name}")
            example = scope + f"example : {claim} := {proof}\n"
            source_check(name, example)
            (root / f"{name}.lean").write_text(example)
            bad = command("lean", f"{name}.lean")
            require(bad.returncode != 0 and "type mismatch" in bad.stdout.lower()
                    and required in bad.stdout, bad.stdout)
            print(f"Rejected {name} for the intended type mismatch.")
        print("Rejected six altered tomography statements.")

        compile_module("Clean", "theorem good : True := True.intro")
        audit("Clean", ["Clean"])
        audit("Clean", ["Clean", "Absent"], "Unloaded project module")
        # Denying even the standard propext tests direct and hidden dependencies
        # without creating an extra postulate. The unused theorem must also count.
        compile_module("Bridge", "theorem bridge {p q : Prop} (h : p ↔ q) : p = q := propext h")
        compile_module("Dependent", "import Bridge\ntheorem indirect {p q : Prop} (h : p ↔ q) : p = q := bridge h")
        compile_module("Unused", "theorem trivialClaim : True := True.intro\n"
                       "theorem independent {p q : Prop} (h : p ↔ q) : p = q := propext h")
        for case in ("Dependent", "Unused"):
            audit(case, [case])
            audit(case, [case], "Unexpected axiom propext", "--deny-propext")
        # Inspect existing Init declarations by *name* as extra forbidden roots.
        # No term is constructed with any of them. None enters an article audit.
        for label, name, reason in (
                ("Admission", "sorryAx", "Unexpected axiom"),
                ("Runtime", "Bool.ctorIdx._impl", "Unsafe dependency"),
                ("Part", "Nat.sub._unsafe_rec", "Partial definition")):
            audit("Clean", ["Clean"], f"{reason} {name}", "--inspect-also", name, label=label)
        # The compiler would add a declaration of this shape. Exercise the
        # axiom report filter on the name alone, without invoking that tactic.
        check_report_name(valid_report, "propext", "example._native.native_decide.ax")
        print("Rejected Native for the intended reason (one unapproved name in a complete report).")
    print("Positive control passed. All bad cases were rejected.")


if __name__ == "__main__":
    main()
