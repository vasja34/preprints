import SymplecticTomography.SmoothRanks

/-! Regularity of a moving bivariate Gaussian quadrant.
We use the same normal distribution as for one-cut calibration. -/
noncomputable section
open Set Filter Real MeasureTheory ProbabilityTheory Topology

namespace SymplecticTomography.Quadrant

abbrev R2 := ℝ × ℝ
abbrev R3 := ℝ × R2
abbrev density := gaussianPDFReal 0 1

theorem density_C1 : ContDiff ℝ 1 density := by
  simp only [density, gaussianPDFReal_def]
  fun_prop

theorem Phi_C1 : ContDiff ℝ 1 Phi :=
  contDiff_iff_contDiffAt.mpr fun t => (Phi_derivative t).1.contDiffAt

theorem Phi_norm (x : ℝ) : ‖Phi x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (show 0 ≤ Phi x from cdf_nonneg _ _)]
  exact cdf_le_one _ _

def arg (z : R2) (t : ℝ) := t * z.1 + z.2
def mass (z : R2) (u : ℝ) := ∫ t in Ioi u, Phi (arg z t) ∂normal

theorem phi_int (z : R2) : Integrable (fun t => Phi (arg z t)) normal :=
  (integrable_const (1 : ℝ)).mono' (Phi_continuous.comp
    (show Continuous (arg z) by unfold arg; fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun _ => Phi_norm _)

/-- The operator norm is bounded by K times 1+|t|, independently of z. -/
theorem fixed_limit : ContDiff ℝ 1 (fun z => mass z 0) := by
  let L (t : ℝ) : R2 →L[ℝ] ℝ := t • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ContinuousLinearMap.snd ℝ ℝ ℝ
  let D (z : R2) (t : ℝ) := density (arg z t) • L t
  let μ := normal.restrict (Ioi 0)
  let K := (√(2 * π))⁻¹
  let b (t : ℝ) := K * (‖t‖ + 1)
  have hc : Continuous density := density_C1.continuous
  have hi : Integrable b μ := by
    have hh : Integrable id normal := IsGaussian.integrable_id (μ := gaussianReal 0 1)
    exact ((hh.norm.add (integrable_const 1)).const_mul K).restrict
  have hm (z : R2) : AEStronglyMeasurable (D z) μ := by
    apply Continuous.aestronglyMeasurable
    unfold D L arg
    fun_prop
  have hb (z : R2) (t : ℝ) : ‖D z t‖ ≤ b t := by
    have hd (w : ℝ) : ‖density w‖ ≤ K := by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by nlinarith))
    have hl : ‖L t‖ ≤ ‖t‖ + 1 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (ContinuousLinearMap.norm_snd_le _ _ _))
      exact (norm_smul_le t (ContinuousLinearMap.fst ℝ ℝ ℝ)).trans (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ))
    exact (norm_smul_le _ _).trans (mul_le_mul (hd _) hl (norm_nonneg _) (by unfold K; positivity))
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨fun z => ∫ t, D z t ∂μ, ?_, ?_⟩
  · apply continuous_of_dominated hm (fun z => Eventually.of_forall (hb z)) hi
    apply Eventually.of_forall
    intro t
    unfold D arg
    fun_prop
  · intro z
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z t => Phi (arg z t)) (F' := D) univ_mem
      (Eventually.of_forall fun z => (phi_int z).restrict.aestronglyMeasurable)
      (phi_int z).restrict (hm z) (Eventually.of_forall fun t w _ => hb w t) hi ?_
    apply Eventually.of_forall
    intro t w _
    exact (Phi_derivative (L t w)).2.comp_hasFDerivAt w (L t).hasFDerivAt


theorem split_mass (z : R2) (u : ℝ) :
    mass z u = mass z 0 - ∫ t in (0 : ℝ)..u, density t * Phi (arg z t) := by
  let g (t : ℝ) := density t * Phi (arg z t)
  have hc : Continuous density := density_C1.continuous
  have hp := Phi_continuous
  have hi : Integrable g := by
    have h : Continuous g := by unfold g arg; fun_prop
    refine (integrable_gaussianPDFReal 0 1).mono' h.aestronglyMeasurable
      (Eventually.of_forall ?_)
    intro t
    unfold g
    rw [norm_mul,Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (Phi_norm _)
  have h (x : ℝ) : (∫ t in Iic x, g t) + mass z x = ∫ t, Phi (arg z t) ∂normal := by
    have e := integral_add_compl (measurableSet_Iic (a := x)) (phi_int z)
    rw [compl_Iic, ← integral_indicator measurableSet_Iic] at e
    unfold normal at e
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0),
      ← Set.indicator_smul, integral_indicator measurableSet_Iic] at e
    exact e
  change mass z u = mass z 0 - ∫ t in (0 : ℝ)..u, g t
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  linarith [h u,h 0]

theorem mass_C1 : ContDiff ℝ 1 (fun p : R3 => mass p.2 p.1) := by
  let f (p : R3) (r : ℝ) := p.1 * (density (p.1 * r) * Phi (arg p.2 (p.1*r)))
  have hc := density_C1
  have hp := Phi_C1
  have hf : ContDiff ℝ 1 (Function.uncurry f) := by
    unfold Function.uncurry f arg
    fun_prop
  have he : (fun p : R3 => mass p.2 p.1) =
      fun p : R3 => mass p.2 0 - ∫ r in Ioc (0 : ℝ) 1, f p r := by
    funext p
    rw [split_mass, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    unfold f
    rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_mul_left (fun t => density t * Phi (arg p.2 t)),
      mul_zero,mul_one]
  rw [he]
  exact (fixed_limit.comp contDiff_snd).sub (ContDiff.parametric_integral
    (n := 1) (f := f) isCompact_Icc Ioc_subset_Icc_self (by simp) hf)

end SymplecticTomography.Quadrant
