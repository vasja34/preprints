import SymplecticTomography.Joint

/-! Compute the standard zero-threshold quadrant without assuming the
arcsine law. The derivative in the slope has an elementary antiderivative. -/
noncomputable section
open Set Filter Real MeasureTheory ProbabilityTheory Topology

namespace SymplecticTomography.Quadrant

theorem radial {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ in Ioi 0, t * exp (-b * t ^ 2) = (2 * b)⁻¹ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  exact integral_mul_cexp_neg_mul_sq (by simpa)

theorem integrated (c : ℝ) :
    (∫ t in Ioi 0, density (t*c) * t ∂normal) = (1 / (1+c^2)) / (2*π) := by
  let b := (1+c^2)/2
  have hb : 0 < b := by unfold b; positivity
  have hi (t : ℝ) :
      density t • (density (t*c) * t) = (2*π)⁻¹ * (t * exp (-b*t^2)) := by
    simp only [density,gaussianPDFReal_def, NNReal.coe_one,mul_one,sub_zero,smul_eq_mul]
    rw [show -b*t^2 = -t^2/2 + -(t*c)^2/2 by unfold b; ring,exp_add,
      show (2*π)⁻¹ = ((√(2*π))⁻¹)^2 by rw [inv_pow,sq_sqrt (by positivity)]]
    ring
  rw [← integral_indicator measurableSet_Ioi, normal,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0),
    ← Set.indicator_smul,integral_indicator measurableSet_Ioi]
  simp_rw [hi]
  rw [integral_const_mul,radial hb]
  unfold b
  ring

theorem slope_derivative (c : ℝ) :
    HasDerivAt (fun r : ℝ => mass (r,0) 0) ((1 / (1+c^2)) / (2*π)) c := by
  let μ := normal.restrict (Ioi 0)
  let K := (√(2*π))⁻¹
  let F (r t : ℝ) := Phi (t*r)
  let D (r t : ℝ) := density (t*r) * t
  have hi (r : ℝ) : Integrable (F r) μ := by
    simpa [F,arg,μ] using (phi_int (r,0)).restrict (s := Ioi 0)
  have hm : Integrable id normal := IsGaussian.integrable_id (μ := gaussianReal 0 1)
  have hc := density_C1.continuous
  have hd (r : ℝ) : Continuous (D r) := by unfold D; fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := c) (F := F) (F' := D)
    univ_mem (Eventually.of_forall fun r => (hi r).aestronglyMeasurable) (hi c)
    (hd c).aestronglyMeasurable (bound := fun t => K*‖t‖)
    (Eventually.of_forall fun t r _ => by
      have h : ‖density (t*r)‖ ≤ K := by
        rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        simp only [gaussianPDFReal_def, NNReal.coe_one,mul_one,sub_zero]
        exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by nlinarith))
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    (hm.norm.const_mul K).restrict (Eventually.of_forall fun t r _ => by
      simpa [F,D, Function.comp_def] using ((Phi_derivative (t*r)).2.comp r
        ((hasDerivAt_id' r).const_mul t)))
  simpa [F, D, μ, mass, arg, integrated] using h.2

theorem zero_slope (c : ℝ) : mass (c,0) 0 = (π/2+arctan c) / (2*π) := by
  let f (r : ℝ) := mass (r,0) 0 - (π/2+arctan r)/(2*π)
  have hd (r : ℝ) : HasDerivAt f 0 r := by
    simpa [f] using! ((slope_derivative r).sub (((hasDerivAt_arctan r).const_add (π/2)).div_const (2*π)))
  have hz : normal.real (Ioi 0) = 1/2 := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real,
        show cdf normal 0 = 1/2 from Phi_zero]
    norm_num [measureReal_def]
  have ha : mass (0,0) 0 = 1/4 := by
    simp only [mass,arg,mul_zero,add_zero, Phi_zero,setIntegral_const,hz,smul_eq_mul]
    norm_num
  have he := is_const_of_deriv_eq_zero (f := f) (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) c 0
  have hp := pi_pos
  simp only [f,ha,arctan_zero,add_zero] at he
  exact sub_eq_zero.mp (he.trans (by field_simp; ring))

end SymplecticTomography.Quadrant
