import SymplecticTomography.ShtukaExperiment

/-! Exactly how far two multiplicatively separated energies can move a first-layer rank. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

open ProbabilityTheory MeasureTheory
variable {x f : ℝ}

theorem normal_area (x : ℝ) : Phi x = ∫ u in Iic x, gaussianPDFReal 0 1 u := by
  rw [Phi,cdf_eq_real,measureReal_def,normal,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

theorem normal_deriv (x : ℝ) : HasDerivAt Phi (gaussianPDFReal 0 1 x) x := by
  have h : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
  have e : Phi = fun z => (∫ u in (0:ℝ)..z, gaussianPDFReal 0 1 u) + Phi 0 := by
    funext z
    apply sub_eq_iff_eq_add.mp
    rw [normal_area,normal_area]
    exact intervalIntegral.integral_Iic_sub_Iic (integrable_gaussianPDFReal _ _).integrableOn
      (integrable_gaussianPDFReal _ _).integrableOn
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).add_const _

def shift (f x : ℝ) := Phi (f*x)-Phi x
def peak (f : ℝ) := √(2*log f/(f^2-1))
def contrast (f : ℝ) := shift f (peak f)

theorem peak_pos (hf : 1 < f) : 0 < peak f :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (Real.log_pos hf)) (by nlinarith))

theorem peak_sq (hf : 1 < f) : (f^2-1)*peak f^2 = 2*log f := by
  have hd : 0 < f^2-1 := by nlinarith
  rw [peak,Real.sq_sqrt (div_pos (mul_pos (by norm_num) (Real.log_pos hf)) hd).le,
    mul_div_cancel₀ _ hd.ne']

theorem shift_deriv (hf : 1 < f) (x : ℝ) :
    deriv (shift f) x = (√(2*π))⁻¹ *
      (exp (log f-(f*x)^2/2) - exp (-(x^2)/2)) := by
  have e := ((normal_deriv (f*x)).comp x ((hasDerivAt_id' x).const_mul f)).sub (normal_deriv x)
  have a : 0 < f := by linarith
  change deriv ((Phi ∘ (fun x => f*x)) - Phi) x = _
  rw [e.deriv,Real.exp_sub,Real.exp_log a,div_eq_mul_inv,← Real.exp_neg]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,neg_div]
  ring

theorem shift_continuous (f : ℝ) : Continuous (shift f) :=
  (Phi_continuous.comp (continuous_const.mul continuous_id)).sub Phi_continuous

theorem below_peak (hf : 1 < f) (hx : 0 < x) (hne : x ≠ peak f) :
    shift f x < contrast f := by
  have hd : 0 < f^2-1 := by nlinarith
  have hp := peak_pos hf
  rcases lt_or_gt_of_ne hne with lt|gt
  · have mono : StrictMonoOn (shift f) (Icc 0 (peak f)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (shift_continuous f).continuousOn
      intro u hu
      rw [interior_Icc] at hu
      rw [shift_deriv hf]
      apply mul_pos (by positivity)
      rw [sub_pos,Real.exp_lt_exp]
      have b := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hu.2 hu.1.le (by decide : (2:ℕ) ≠ 0)) hd
      rw [peak_sq hf] at b
      linarith only [b]
    exact mono ⟨hx.le,lt.le⟩ (right_mem_Icc.mpr hp.le) lt
  · have anti : StrictAntiOn (shift f) (Ici (peak f)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) (shift_continuous f).continuousOn
      intro u hu
      rw [interior_Ici] at hu
      rw [shift_deriv hf]
      apply mul_neg_of_pos_of_neg (by positivity)
      rw [sub_neg,Real.exp_lt_exp]
      have b := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (show peak f < u from hu)
        hp.le (by decide : (2:ℕ) ≠ 0)) hd
      rw [peak_sq hf] at b
      linarith only [b]
    exact anti (mem_Ici.mpr le_rfl) gt.le gt

theorem separation (hf : 1 < f) (hx : 0 < x) : shift f x ≤ contrast f := by
  by_cases e : x = peak f
  · exact e ▸ le_rfl
  exact (below_peak hf hx e).le

theorem contrast_pos (hf : 1 < f) : 0 < contrast f :=
  sub_pos.mpr (Phi_strict (lt_mul_of_one_lt_left (peak_pos hf) hf))

end NoisyTomography
