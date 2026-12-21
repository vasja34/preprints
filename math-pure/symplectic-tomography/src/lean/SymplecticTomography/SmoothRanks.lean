import SymplecticTomography.Raw

/-! Analytic changes of units at positive energies and strict correlations. -/
noncomputable section
open Set Real Filter Topology MeasureTheory ProbabilityTheory

namespace SymplecticTomography

theorem Phi_integral (x : ℝ) : Phi x = ∫ t in Iic x, gaussianPDFReal 0 1 t := by
  rw [Phi, cdf_eq_real, measureReal_def, normal, gaussianReal_apply_eq_integral _ (by norm_num),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

/-- Restrict an entire primitive to the real line and identify it by FTC. -/
theorem Phi_derivative (x : ℝ) : AnalyticAt ℝ Phi x ∧ HasDerivAt Phi (gaussianPDFReal 0 1 x) x := by
  let f : ℂ → ℂ := fun z => ((√(2 * π) : ℝ) : ℂ)⁻¹ * Complex.exp (-z^2 / 2)
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  obtain ⟨F,h₀,hF⟩ := hf.isExactOn_univ.with_val_at 0 (Phi 0)
  have ha : Differentiable ℂ F := fun z => (hF z trivial).differentiableAt
  let g (t : ℝ) := (F t).re
  have hd (t : ℝ) : HasDerivAt g (gaussianPDFReal 0 1 t) t := by
    have he : f t = (gaussianPDFReal 0 1 t : ℂ) := by
      simp [f, gaussianPDFReal_def, Complex.ofReal_exp]
    have h := (hF (t : ℂ) trivial).real_of_complex
    rw [he, Complex.ofReal_re] at h
    exact h
  have hi := integrable_gaussianPDFReal 0 1
  have heq : Phi = g := by
    funext t
    have h₁ : Phi t - Phi 0 = g t - g 0 := by
      rw [Phi_integral, Phi_integral, intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) hi.intervalIntegrable]
    rw [show g 0 = Phi 0 by simp [g,h₀]] at h₁
    linarith
  rw [heq]
  refine ⟨?_, hd x⟩
  exact (Complex.reCLM.analyticAt _).comp
    (((ha.analyticAt (x : ℂ)).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x))

theorem Phi_regular (x : ℝ) : AnalyticAt ℝ Phi x ∧ 0 < deriv Phi x := by
  refine ⟨(Phi_derivative x).1,?_⟩
  rw [(Phi_derivative x).2.deriv]
  exact gaussianPDFReal_pos _ _ _ (by norm_num)

theorem tail_analytic {e : ℝ} (he : 0 < e) : AnalyticAt ℝ tailRank e := by
  have h : AnalyticAt ℝ (fun y => 1 - Phi (√y)⁻¹) e :=
    analyticAt_const.fun_sub ((Phi_regular _).1.comp
      (f := fun x => (√x)⁻¹) ((sqrt_analytic he).inv (sqrt_pos.mpr he).ne'))
  refine h.congr ?_
  filter_upwards [lt_mem_nhds he] with y hy
  exact (ite_eq_left hy).symm

theorem decode_analytic {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) (1/2)) :
    AnalyticAt ℝ decodeTail l := by
  have he := tail_right hl
  let a := (√(decodeTail l))⁻¹
  have ha : 0 < a := inv_pos.mpr (sqrt_pos.mpr he.1)
  have hf : Phi a = 1 - l := by
    rw [← he.2, tailRank, ite_eq_left he.1, sub_sub_cancel]
  have hi : AnalyticAt ℝ (Function.invFun Phi) (1-l) := by
    rw [← hf, ← analyticAt_comp_iff_of_deriv_ne_zero (Phi_regular a).1 (Phi_regular a).2.ne',
      Function.LeftInverse.id (Function.leftInverse_invFun Phi_strict.injective)]
    exact analyticAt_id
  have hn : Function.invFun Phi (1-l) ≠ 0 := by
    rw [← hf, Function.leftInverse_invFun Phi_strict.injective]
    exact ha.ne'
  have h : AnalyticAt ℝ (fun t => (Function.invFun Phi (1-t))⁻¹ ^ 2) l :=
    ((hi.comp (f := fun x => 1-x) (analyticAt_const.fun_sub analyticAt_id)).inv hn).fun_pow _
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hl.1] with y hy
  exact (ite_eq_right hy.ne').symm

theorem unsector_analytic (x : ℝ) : AnalyticAt ℝ unsector x :=
  (analyticAt_cos.comp (f := fun t => 2 * π * t) (analyticAt_const.fun_mul analyticAt_id)).neg

theorem sector_analytic {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) : AnalyticAt ℝ sector c := by
  have hh := sector_open hc
  let a := sector c
  have h₁ : 0 < 2 * π * a := mul_pos (by positivity) hh.1
  have h₂ : 2 * π * a < π := by nlinarith [mul_lt_mul_of_pos_left hh.2 pi_pos, show a = sector c from rfl]
  have hd : deriv unsector a ≠ 0 := by
    change deriv (-(fun t => cos (2 * π * t))) a ≠ 0
    rw [(hasDerivAt_id' a |>.const_mul (2 * π) |>.cos |>.neg).deriv]
    have hs := sin_pos_of_pos_of_lt_pi h₁ h₂
    simp only [mul_one, neg_mul, neg_neg]
    positivity
  have he : AnalyticAt ℝ (sector ∘ unsector) a := by
    apply (analyticAt_id (𝕜 := ℝ) (z := a)).congr
    filter_upwards [isOpen_Ioo.mem_nhds hh] with t ht
    exact (sector_right ht).symm
  have h := (analyticAt_comp_iff_of_deriv_ne_zero (unsector_analytic _) hd).mp he
  rwa [show unsector a = c from sector_left ⟨hc.1.le, hc.2.le⟩] at h

end SymplecticTomography
