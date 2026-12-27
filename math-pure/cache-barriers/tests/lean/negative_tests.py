"""Check rejection of invalid source, missing checks and hidden dependencies.

Test modules live only inside a temporary directory. No test fixture is
imported by the proof library. Run with the pinned toolchain in lake env.
"""
from __future__ import annotations

import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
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
        "warning: CacheBarriers/X.lean:1:2: unknown diagnostic",
        "warning: CacheBarriers/All.lean:1:2: Try this: ",
        "warning: CacheBarriers/X.lean:1:2: declaration uses 'sorry'",
    ]:
        rejected(diagnostics, problem)
    print("Rejected an unknown warning, an article warning and a proof admission.")
    print(f"Rejected {len(forbidden)} source patterns and four invalid reports.", flush=True)

    with tempfile.TemporaryDirectory(prefix="cache-barriers-tests-") as base:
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
        scope = """import CacheBarriers.All
open CacheBarriers
"""
        tests = [
            (
                "WrongRank",
                "∀ {K : Type} [Field K] (n k r_cache : ℕ), 2 ≤ n → 2 * k < n.minFac → "
                "∀ (f g : Fin r_cache → ℕ → K), "
                "(∀ x, shiftOrigin n k ≤ x → x ≤ n.minFac - k - 1 → ∀ y ≤ k, "
                "(unitFlag n (x + y) k : K) = ∑ u : Fin r_cache, f u x * g u y) → k + 1 ≤ r_cache",
                "∀ {K : Type} [Field K] (n k r_cache : ℕ), 2 ≤ n → 2 * k < n.minFac → "
                "∀ (f g : Fin r_cache → ℕ → K), "
                "(∀ x, shiftOrigin n k ≤ x → x ≤ n.minFac - k - 1 → ∀ y ≤ k, "
                "(unitFlag n (x + y) k : K) = ∑ u : Fin r_cache, f u x * g u y) → k + 2 ≤ r_cache",
                "fun {_} _ n k r hn hs f g rep => rank_lower_bound_field n k r hn hs f g rep",
                "k + 2 ≤ r",
            ),
            (
                "WrongLostBit",
                "∀ r r_inv m h k i a t : ℤ, r_inv * r = 1 + (2 * m) ^ 2 * i → "
                "2 * t = (r + 2 * m * h) + (r + 2 * m * k) → "
                "2 * a = r + r_inv * (r + 2 * m * h) * (r + 2 * m * k) → 2 * m ^ 2 ∣ a - t",
                "∀ r r_inv m h k i a t : ℤ, r_inv * r = 1 + (2 * m) ^ 2 * i → "
                "2 * t = (r + 2 * m * h) + (r + 2 * m * k) → "
                "2 * a = r + r_inv * (r + 2 * m * h) * (r + 2 * m * k) → 4 * m ^ 2 ∣ a - t",
                "lost_bit_reconciliation",
                "m ^ 2",
            ),
            (
                "WrongContent",
                "∀ {O κ : Type} [CommRing O] [Field κ] [IsDomain O] (V : LocalValuation O κ) "
                "(A : O), V.res (2 * (A ^ 2 - 4)) ≠ 0 → ∀ (cP cQ cD : ℕ) "
                "(x0 z0 y0 w0 d0 e0 u vs lam : O), "
                "(V.res x0 ≠ 0 ∨ V.res z0 ≠ 0) → (V.res y0 ≠ 0 ∨ V.res w0 ≠ 0) → "
                "(V.res u ≠ 0 ∨ V.res vs ≠ 0) → d0 ≠ 0 → e0 ≠ 0 → "
                "montF x0 z0 y0 w0 = lam * (u * d0) → "
                "montT A x0 z0 y0 w0 = lam * (u * e0 + vs * d0) → "
                "montH x0 z0 y0 w0 = lam * (vs * e0) → "
                "let R := xaddRaw (V.pi ^ cP * x0) (V.pi ^ cP * z0) (V.pi ^ cQ * y0) (V.pi ^ cQ * w0) "
                "(V.pi ^ cD * d0) (V.pi ^ cD * e0); "
                "pairContent V R.1 R.2 = 2 * cP + 2 * cQ + cD + V.val (d0 * e0)",
                "∀ {O κ : Type} [CommRing O] [Field κ] [IsDomain O] (V : LocalValuation O κ) "
                "(A : O), V.res (2 * (A ^ 2 - 4)) ≠ 0 → ∀ (cP cQ cD : ℕ) "
                "(x0 z0 y0 w0 d0 e0 u vs lam : O), "
                "(V.res x0 ≠ 0 ∨ V.res z0 ≠ 0) → (V.res y0 ≠ 0 ∨ V.res w0 ≠ 0) → "
                "(V.res u ≠ 0 ∨ V.res vs ≠ 0) → d0 ≠ 0 → e0 ≠ 0 → "
                "montF x0 z0 y0 w0 = lam * (u * d0) → "
                "montT A x0 z0 y0 w0 = lam * (u * e0 + vs * d0) → "
                "montH x0 z0 y0 w0 = lam * (vs * e0) → "
                "let R := xaddRaw (V.pi ^ cP * x0) (V.pi ^ cP * z0) (V.pi ^ cQ * y0) (V.pi ^ cQ * w0) "
                "(V.pi ^ cD * d0) (V.pi ^ cD * e0); "
                "pairContent V R.1 R.2 = 2 * cP + 2 * cQ + 2 * cD + V.val (d0 * e0)",
                "fun {_ _} _ _ _ V A hgood cP cQ cD x0 z0 y0 w0 d0 e0 u vs lam hp hq hS hd0 he0 hF hT hH => "
                "content_xadd_valuation V A hgood cP cQ cD x0 z0 y0 w0 d0 e0 u vs lam hp hq hS hd0 he0 hF hT hH",
                "pairContent",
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
