-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.CentralLimitModels.MeasureEqProd
public import ArithmeticFoundation.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction

theorem law_linear_combination_eq {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) : bivariateGaussianTail p q r a b = bivariateGaussianTail p' q' r' a b := by
  have law : measureTaggedFunctionalRealization p q r = measureTaggedFunctionalRealization p' q' r' := by
    refine measure_ext_of_char_fun_dual_eq (measure_in_proof_measure _ _ _) (measure_in_proof_measure _ _ _) fun s _ t _ => ?_
    rw [exp_identity_tagged_functional_realization, exp_identity_tagged_functional_realization]
    congr 2
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [← real_identity_measure_eq_prod, law, real_identity_measure_eq_prod]

theorem integral_eq_pow_central_limit_models (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂measureTaggedFunctionalRealization p q r = p ^ 2 := by
  have h := integral_eq_pow p 0 0
  rw [integral_eq_gaussian_real _ _ _ (by fun_prop)] at h ⊢
  simpa using h

theorem integral_eq_pow_pow_eq_matrix (p q r : ℝ) : ∫ z, z.2 ^ 2 ∂measureTaggedFunctionalRealization p q r = q ^ 2 + r ^ 2 := by
  have h := integral_eq_pow 0 q r
  rw [integral_eq_gaussian_real _ _ _ (by fun_prop)] at h ⊢
  simpa only [zero_mul, zero_sub, neg_sq] using h

theorem L2Filtration.pow_eq_matrix_central_limit_models {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariateGaussianTail p q r a b) :
    radius x ^ 2 = p ^ 2 ∧ conePairing x y = p * q ∧ radius y ^ 2 = q ^ 2 + r ^ 2 := by
  have law : L2Filtration.jointRankMeasure x y = measureTaggedFunctionalRealization p q r :=
    L2Filtration.measure_identity _ _ fun a b => (real_identity_measure_eq_prod p q r a b).trans (h a b).symm
  have fst : radius x ^ 2 = p ^ 2 := by
    rw [L2Filtration.pow_eq_integral, ← L2Filtration.map_fst_joint_rank_measure x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_eq_pow_central_limit_models]
  have snd : radius y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [L2Filtration.pow_eq_integral, ← L2Filtration.map_snd_joint_rank_measure x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_eq_pow_pow_eq_matrix]
  refine ⟨fst, ?_, snd⟩
  rw [conePairing, fst, snd, L2Filtration.dist_sq_eq_integral_sq_sub, law, integral_eq_pow]
  ring

end ArithmeticProofFramework
