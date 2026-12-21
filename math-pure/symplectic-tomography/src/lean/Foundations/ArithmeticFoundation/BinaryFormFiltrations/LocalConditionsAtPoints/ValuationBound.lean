-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.LinearMapMulLeft
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.DistBound
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.PowIdentity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem ge_of_tendsto_eventually_gt_at_top_le (D : Data M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.SubalgebraMvPolynomial (onePointMatrix g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : SaturatedFiltration M) :
    D.saturatedFiltration.limUnderCofinite c / ξ ≤ c.isIntegralToSubring g (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)) := submoduleExpandCondition.ge_of_tendsto_eventually_gt_at_top_le hg D hk hoff hξ h0 c
theorem add_bound_sum_product_formulas (hM : M.mass = 1) (D : Data M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.SubalgebraMvPolynomial (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : IsIntegerStepWithin z' R') : let x := (D.ringHomBound (-g 0 1, g 0 0)).shiftByNegFirstMoment
    radius x ^ 2 / ξ - dist z'.shiftByNegFirstMoment (ξ⁻¹ • x) * radius x ≤
      (D.h hM).matrixLimUnder g z' R' - z'.firstMoment * ∑ v, (D.z v).firstMoment := by
  have := submoduleExpandCondition.dist_bound_local_conditions_at_points hg D hk hoff hξ h0 hM z'
  rw [D.saturatedFiltration.nat_abs_inl_bound_eq hg hz, onePointMatrix, D.sum_identity_value_eq_zero hoff.1, D.step_identity_unused_variables_eq hoff] at this
  exact le_sub_iff_add_le.2 this
theorem submodule_pow_identity_ge (Λ : Frobenius K) (D D' : Data M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.saturatedFiltration.fiber p = (Λ.q : ℝ≥0) • D.saturatedFiltration.fiber (Λ.φ p.1, Λ.φ p.2) := by
  rw [Λ.apply_eq_pow, Λ.apply_eq_pow]
  exact submoduleExpandCondition.pow_identity_local_conditions_at_points (submoduleExpandCondition.expand_condition_pow_identity Λ) D D' (fun v a => (hg v a).trans (Λ.apply_eq_pow _)) hz hp
theorem valuation_bound_ite_ne_right_iff_reducible (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : Data M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.saturatedFiltration.fiber p = ((P : ℝ≥0) ^ i) • D.saturatedFiltration.fiber (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  simpa only [Nat.cast_pow] using submoduleExpandCondition.pow_identity_local_conditions_at_points (submoduleExpandCondition.expand_condition P i) D D' hg (by simpa only [Nat.cast_pow] using hz) hp
end BinaryForms
end ArithmeticProofFramework
