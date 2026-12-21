-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import Mathlib

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework

private def aevalEqRange (s b : ℝ) : ℝ := (if b ≤ s then 1 else 0) - if b < 0 then 1 else 0

private theorem ioc_identity (s : ℝ) : aevalEqRange s = fun b => (Icc 0 s).indicator 1 b - (Ioo s 0).indicator 1 b := by
  funext b
  simp only [aevalEqRange, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem ioc_identity_deg_identity_top_identity_gt (s b : ℝ) : |aevalEqRange s b| = (Icc 0 s).indicator 1 b + (Ioo s 0).indicator 1 b := by
  simp only [aevalEqRange, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem integrable_icc (a b : ℝ) : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

private theorem integrable_ioo (a b : ℝ) : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo

private theorem ioi_eq_pow (s : ℝ) : ∫ b, aevalEqRange s b = s := by
  rw [ioc_identity, integral_sub (integrable_icc _ _) (integrable_ioo _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_identity_deg_identity_top_identity_gt (s : ℝ) : ∫ b, |aevalEqRange s b| = |s| := by
  simp only [ioc_identity_deg_identity_top_identity_gt]
  rw [integral_add (integrable_icc _ _) (integrable_ioo _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integrable_gt_volume (hX : Measurable X) (int : Integrable X μ) :
    Integrable (fun q : Ω × ℝ => aevalEqRange (X q.1) q.2) (μ.prod volume) := by
  have measurableGtENNReal : Measurable fun q : Ω × ℝ => aevalEqRange (X q.1) q.2 := by
    refine Measurable.sub ?_ ?_
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff measurableGtENNReal.aestronglyMeasurable).2 ⟨.of_forall fun ω => ?_, ?_⟩
  · simp only [ioc_identity]
    exact (integrable_icc _ _).sub (integrable_ioo _ _)
  · simpa only [Real.norm_eq_abs, integral_identity_deg_identity_top_identity_gt] using int.abs

private theorem real_eq_integral_step_rank_integrals (hX : Measurable X) (b : ℝ) :
    μ.real {ω | b ≤ X ω} - (if b < 0 then 1 else 0) = ∫ ω, aevalEqRange (X ω) b ∂μ := by
  have hm : MeasurableSet {ω | b ≤ X ω} := measurableSet_le measurable_const hX
  have e : (fun ω => if b ≤ X ω then (1 : ℝ) else 0) = {ω | b ≤ X ω}.indicator 1 := by
    funext ω
    simp [indicator]
  simp only [aevalEqRange]
  rw [integral_sub (e ▸ (integrable_const 1).indicator hm) (integrable_const _), e, integral_indicator_one hm,
    integral_const, probReal_univ, one_smul]

theorem integrable_gt_real (hX : Measurable X) (int : Integrable X μ) :
    Integrable fun b => μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0 := by
  simp only [real_eq_integral_step_rank_integrals hX]
  exact (integrable_gt_volume hX int).integral_prod_right

theorem real_eq_integral (hX : Measurable X) (int : Integrable X μ) :
    ∫ b, (μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0) = ∫ ω, X ω ∂μ := by
  simp only [real_eq_integral_step_rank_integrals hX]
  rw [← integral_integral_swap (integrable_gt_volume hX int)]
  simp only [ioi_eq_pow]

end ArithmeticProofFramework
