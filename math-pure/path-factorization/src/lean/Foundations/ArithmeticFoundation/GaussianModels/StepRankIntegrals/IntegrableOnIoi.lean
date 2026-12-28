-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
namespace ArithmeticProofFramework

theorem value_nonneg_integrable_on_ioi (d ϑ : ℝ) : 0 ≤ gaussianPositivePart d ϑ :=
  integral_nonneg fun _ => le_max_right _ _

theorem exp_bound_integrable_on_ioi (d ϑ : ℝ) :
    gaussianPositivePart d ϑ ≤ (∫ z, Real.exp (d * z) ∂gaussianReal 0 1) * Real.exp (-ϑ) := by
  rw [gaussianPositivePart, ← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    ((integrable_exp_mul_gaussianReal d).mul_const _) (.of_forall fun z => ?_)
  refine max_le ?_ (by positivity)
  simp only [← Real.exp_add, ← sub_eq_add_neg]
  linarith [Real.add_one_le_exp (d * z - ϑ)]

theorem tendsto_at_top_integrable_on_ioi (d : ℝ) : Tendsto (gaussianPositivePart d) atTop (𝓝 0) := by
  refine squeeze_zero (value_nonneg_integrable_on_ioi d) (exp_bound_integrable_on_ioi d) ?_
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (∫ z, Real.exp (d * z) ∂gaussianReal 0 1)

theorem integrable_on_ioi_step_rank_integrals {g : ℝ → ℝ} (anti : Antitone g) (h₀ : ∀ r, 0 ≤ g r) {d : ℝ}
    (h : ∀ r, g r ≤ gaussianPositivePart d r) : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul (∫ z, Real.exp (d * z) ∂gaussianReal 0 1))
    anti.measurable.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (h₀ r)]
  exact (h r).trans (exp_bound_integrable_on_ioi d r)

end ArithmeticProofFramework
