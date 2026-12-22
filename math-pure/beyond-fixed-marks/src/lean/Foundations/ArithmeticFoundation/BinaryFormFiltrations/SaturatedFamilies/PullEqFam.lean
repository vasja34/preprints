-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.ConstSubSub
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.FinCasesEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace SaturatedFamily
variable (𝔟 limValueEqZero : SaturatedFamily M)
theorem const_identity (S : M.Sub Unit) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (const S).supportMemIdeal g q = piSubspace fun _ => S := ComapEqTruncTheory.const_identity hg S q
section
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem monotone_gt_comap_submodule (q : ℕ) : Monotone fun e => ((𝔟.b e).comap (symPowMatrix g e)).map (trunc K q e) :=
  ComapEqTruncTheory.monotone_gt_trunc (ComapEqTruncTheory.chartImpl 𝔟 hg) q
theorem mul_identity_pull_eq_fam (q : ℕ) : FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal g q) = q * 𝔟.rank := ComapEqTruncTheory.mul_identity_pull_eq_fam 𝔟 hg q
theorem coord_identity : (𝔟.supportMemIdeal g 1).map (coordImpl K 1 0) = 𝔟.fiber (onePointMatrix g) := ComapEqTruncTheory.coord_identity 𝔟 hg
theorem trunc_identity {q q' : ℕ} (h : q ≤ q') : (𝔟.supportMemIdeal g q').map (trunc K q q') = 𝔟.supportMemIdeal g q :=
  ComapEqTruncTheory.trunc_identity_chart (ComapEqTruncTheory.chartImpl 𝔟 hg) h
theorem comap_submodule_identity_pull_eq_fam (q i : ℕ) : (𝔟.supportMemIdeal g (q + i)).comap (polyMulMatrix (X ^ i) q (q + i)) = 𝔟.supportMemIdeal g q :=
  ComapEqTruncTheory.comap_submodule_identity_comap_eq_trunc_theory (ComapEqTruncTheory.chartImpl 𝔟 hg) q i
theorem chart_matrix_le (r : K[X]) (q : ℕ) : (𝔟.supportMemIdeal g q).map (polyMulMatrix r q q) ≤ 𝔟.supportMemIdeal g q :=
  ComapEqTruncTheory.pow_bound_le_refl_le (ComapEqTruncTheory.chartImpl 𝔟 hg) r q
end
theorem i_sup_mono_submodule_system_le_pull_eq_fam {𝔟 limValueEqZero : SaturatedFamily M} (h : 𝔟 ≤ limValueEqZero) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.supportMemIdeal g q ≤ limValueEqZero.supportMemIdeal g q :=
  iSup_mono fun e => SubmoduleSystem.Sub.mono_identity _ (SubmoduleSystem.Sub.monotone_setoid _ (h e))
theorem tendsto_gt_pull_eq_fam {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (matrixTaggedFunctionalRealization : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ)
    (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).comap (matrixFrobenius (g v) (q v) _)) -
      FiniteMassSubmoduleSystem.rank (𝔟.b e)) atTop (𝓝 (∑ v, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.supportMemIdeal (g v) (q v) ⊓ Λ v))) :=
  ComapEqTruncTheory.tendsto_gt_pull_eq_fam 𝔟 q hg matrixTaggedFunctionalRealization Λ

section
variable {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
  (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
include hφ
theorem _root_.ArithmeticProofFramework.BinaryForms.app_i_sup_congr (ι : Type) [Fintype ι] (A : M.Sub ι) : FiniteMassSubmoduleSystem.rank (M := N) (φ.app ι A) = FiniteMassSubmoduleSystem.rank A :=
  ComapEqTruncTheory.app_i_sup_congr φ hφ A
theorem app_identity_saturated_families (p : K × K) : (𝔟.hom φ).fiber p = φ.app Unit (𝔟.fiber p) := by
  rw [fiber, fiber, ComapEqTruncTheory.app_i_sup φ hφ]
  exact iSup_congr fun e => (φ.app_map _ _).symm
theorem app_identity_pull_eq_fam (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (𝔟.hom φ).supportMemIdeal g q = φ.app (Fin q) (𝔟.supportMemIdeal g q) := by
  rw [supportMemIdeal, supportMemIdeal, ComapEqTruncTheory.app_i_sup φ hφ]
  exact iSup_congr fun e => by rw [φ.app_map, φ.app_comap]; rfl
theorem iff_algebra_map_i_sup_congr : (𝔟.hom φ).rank = 𝔟.rank ∧ ((𝔟.hom φ).HasFiniteDegree ↔ 𝔟.HasFiniteDegree) ∧ (𝔟.hom φ).degree = 𝔟.degree :=
  ComapEqTruncTheory.iff_and_self fun e => ComapEqTruncTheory.app_i_sup_congr φ hφ (𝔟.b e)
end
theorem algebra_map_eq_add (γ : GL (Fin 2) K) (p : K × K) :
    (𝔟.algebra_map_saturated_family γ).fiber p = 𝔟.fiber (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  iSup_congr fun e => (SubmoduleSystem.Sub.h_identity _ _ _).trans (by rw [matrix_identity_submodule_system])
theorem algebra_map_identity_saturated_families (γ : GL (Fin 2) K) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    (𝔟.algebra_map_saturated_family γ).supportMemIdeal (g * γ) q = 𝔟.supportMemIdeal g q := by
  refine iSup_congr fun e => congrArg (SubmoduleSystem.Sub.map _) ?_
  rw [matrix_identity_with_bot_homogenize, ← SubmoduleSystem.Sub.comap_eq_v]
  exact congrArg (SubmoduleSystem.Sub.comap _) (ComapEqTruncTheory.comap_submodule_eq_a (matrix_ne_zero_with_bot_homogenize γ.det_ne_zero e) _)
theorem algebra_map_identity_pull_eq_fam (γ : GL (Fin 2) K) :
    (𝔟.algebra_map_saturated_family γ).rank = 𝔟.rank ∧ ((𝔟.algebra_map_saturated_family γ).HasFiniteDegree ↔ 𝔟.HasFiniteDegree) ∧ (𝔟.algebra_map_saturated_family γ).degree = 𝔟.degree :=
  ComapEqTruncTheory.iff_and_self fun e => ComapEqTruncTheory.sub_inf_bot_eq (ComapEqTruncTheory.comap_submodule_eq_bot_app_sub (matrix_ne_zero_with_bot_homogenize γ.det_ne_zero e)) _
theorem pull_identity_fiber (Λ : Frobenius K) (p : K × K) (hp : p ≠ 0) : (𝔟.pull Λ).fiber p = 𝔟.fiber (Λ.φ p.1, Λ.φ p.2) :=
  ComapEqTruncTheory.pull_identity_fiber 𝔟 Λ hp
theorem pull_identity_saturated_families (Λ : Frobenius K) :
    (𝔟.pull Λ).rank = 𝔟.rank ∧ ((𝔟.pull Λ).HasFiniteDegree ↔ 𝔟.HasFiniteDegree) ∧ (𝔟.pull Λ).degree = Λ.q * 𝔟.degree :=
  ⟨ComapEqTruncTheory.pull_identity_fin_cases_eq 𝔟 Λ, ComapEqTruncTheory.pull_iff_fin_cases_eq 𝔟 Λ, ComapEqTruncTheory.pull_identity_saturated_families 𝔟 Λ⟩
theorem pull_eq_fam (Λ : Frobenius K) (s : OnePoint K) (n : ℕ) :
    (𝔟.pull Λ).supportMemIdeal (toZeroMatrix s) n = GradedFamily.pull Λ.q (𝔟.supportMemIdeal (toZeroMatrix (Λ.up 1 s))) n := by
  rw [ComapEqTruncTheory.fin_cases_eq_saturated_families, ComapEqTruncTheory.pull_eq_fam 𝔟 Λ (by simp [matrix_eq_one_support_monomial_eq])]
end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
