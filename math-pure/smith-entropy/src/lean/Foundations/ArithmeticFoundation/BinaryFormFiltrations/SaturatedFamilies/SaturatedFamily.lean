-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.GradedFamily
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.Length
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.DirectedE

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem GradedFamily.FamIsSaturatedCondition.is_saturated_directed_e {a : GradedFamily M} (h : a.FamIsSaturatedCondition) : a.famGradedFamily.IsSaturated := ValCastSuccValSuccTheory.is_saturated_directed_e h
theorem GradedFamily.IsSaturated.mul {a : GradedFamily M} (h : a.IsSaturated) : a.FamIsSaturatedCondition := ComapEqTruncTheory.mk_eq_zero_bot_le h
theorem GradedFamily.FamIsSaturatedCondition.submodule_eq_top {a a' : GradedFamily M} (h : a.FamIsSaturatedCondition) (h' : a'.FamIsSaturatedCondition) : GradedFamily.FamIsSaturatedCondition fun e => a e ⊔ a' e :=
  fun α β e => (SubmoduleSystem.Sub.sub_direct_sum_submodules ..).trans_le (sup_le_sup (h α β e) (h' α β e))
theorem GradedFamily.IsSaturated.degree_of_le_n {a a' : GradedFamily M} (h : a.IsSaturated) (h' : a'.IsSaturated) : GradedFamily.IsSaturated fun e => a e ⊓ a' e :=
  fun α β e h₀ => by rw [SubmoduleSystem.Sub.comap_submodule_identity_order_on_submodules, h α β e h₀, h' α β e h₀]
theorem GradedFamily.fam_gt_directed_e (S : M.Sub Unit) : GradedFamily.IsSaturated fun e => piSubspace fun _ : Fin e => S := ValCastSuccValSuccTheory.fam_gt_directed_e S
theorem GradedFamily.FamIsSaturatedCondition.value_nonneg_polynomial_le {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) {a : GradedFamily M} (h : a.FamIsSaturatedCondition) :
    GradedFamily.FamIsSaturatedCondition fun e => d.app (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.app _).monotone (h α β e))
theorem GradedFamily.IsSaturated.hom {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) {a : GradedFamily M} (h : a.IsSaturated) :
    GradedFamily.IsSaturated (M := N) fun e => φ.app (Fin e) (a e) :=
  fun α β e h₀ => by rw [← φ.app_comap, h α β e h₀]
theorem GradedFamily.IsSaturated.algebra_map_saturated_family (γ : GL (Fin 2) K) {a : GradedFamily M} (h : a.IsSaturated) :
    GradedFamily.IsSaturated fun e => (a e).map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) := ValCastSuccValSuccTheory.fam_gt_matrix γ h
theorem GradedFamily.IsSaturated.pull (Λ : Frobenius K) {a : GradedFamily M} (h : a.IsSaturated) : (a.pull Λ.q).IsSaturated := ComapEqTruncTheory.pull_is_saturated Λ h

@[ext] structure SaturatedFamily (M : FiniteMassSubmoduleSystem.{0} K) where
  b : GradedFamily M
  sat : b.IsSaturated

namespace SaturatedFamily
instance : PartialOrder (SaturatedFamily M) := PartialOrder.lift SaturatedFamily.b fun _ _ => SaturatedFamily.ext
theorem iff_iff_const {𝔟 limValueEqZero : SaturatedFamily M} : 𝔟 ≤ limValueEqZero ↔ ∀ e, 𝔟.b e ≤ limValueEqZero.b e := Iff.rfl
def const (S : M.Sub Unit) : SaturatedFamily M := ⟨_, GradedFamily.fam_gt_directed_e S⟩
def degreeOfLeN (𝔟 limValueEqZero : SaturatedFamily M) : SaturatedFamily M := ⟨_, 𝔟.sat.degree_of_le_n limValueEqZero.sat⟩
def gen (a : GradedFamily M) (h : a.FamIsSaturatedCondition) : SaturatedFamily M := ⟨_, h.is_saturated_directed_e⟩
def algebraicIndependentAlgebraic (𝔟 limValueEqZero : SaturatedFamily M) : SaturatedFamily M := gen _ (𝔟.sat.mul.submodule_eq_top limValueEqZero.sat.mul)
def pull (Λ : Frobenius K) (𝔟 : SaturatedFamily M) : SaturatedFamily M := ⟨_, 𝔟.sat.pull Λ⟩
def hom {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (𝔟 : SaturatedFamily M) : SaturatedFamily N := ⟨_, 𝔟.sat.hom φ⟩
def algebra_map_saturated_family (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) : SaturatedFamily M := ⟨_, 𝔟.sat.algebra_map_saturated_family γ⟩
def valueNonnegPolynomialLe {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (𝔟 : SaturatedFamily M) : SaturatedFamily N := gen _ (𝔟.sat.mul.value_nonneg_polynomial_le d)

variable (𝔟 limValueEqZero : SaturatedFamily M)
def fiber (p : K × K) : M.Sub Unit := ⨆ e, (𝔟.b e).map (monomialRow p e)
def rank : ℝ := ⨆ e, (FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e))
def HasFiniteDegree : Prop := BddAbove (Set.range fun e : ℕ => e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e))
def degree : ℝ := ⨆ e : ℕ, (e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e))
def supportMemIdeal (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).comap (symPowMatrix g e)).map (trunc K q e)

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
