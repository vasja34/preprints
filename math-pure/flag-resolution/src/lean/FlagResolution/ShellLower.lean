module

public import FlagResolution.TentMean

/-! # A matching lower integral on the shrinking interval of radii -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Set Filter Topology MeasureTheory Real

variable {m : ℕ} {s u : ℝ} (hm : 2 < (m:ℝ)) (hs : 0 < s)

include hm hs in
theorem minorize (p : 0 ≤ u) {r : ℝ} (v : r ∈ Icc (lo m s) (hi m s)) (e : u ≤ logWeight r) :
    u/(m:ℝ)^2 * shell m s r ≤ radialWeight r * tent (shift m s r) := by
  have t := (endpoints hm hs).1.trans_le v.1
  have a : (0:ℝ) < m := by linarith
  have b : r * speed m s r = m + shift m s r := by
    unfold speed shift
    field_simp
    ring
  have c : ((m:ℝ)-shift m s r)*(r*speed m s r) ≤ (m:ℝ)^2 := by
    rw [b]
    nlinarith [sq_nonneg (shift m s r)]
  have k := mul_le_mul_of_nonneg_left c p
  have y := mul_le_mul_of_nonneg_right e (sq_nonneg (m:ℝ))
  unfold logWeight at y
  have h := mul_le_mul_of_nonneg_right (k.trans y) (tent_nn (shift m s r))
  unfold shell kernel
  field_simp
  apply le_of_mul_le_mul_right _ t
  linarith only [h]

include hm hs in
theorem reverse_average (p : 0 ≤ u)
    (b : ∀ r ∈ Icc (lo m s) (hi m s), u ≤ logWeight r) :
    u/(m:ℝ)^2 * (2*m/3) ≤ ∫ r, tent (shift m s r) ∂radial := by
  have h : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), r ∉ Ioc (lo m s) (hi m s) →
      radialWeight r * tent (shift m s r) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr nr
    rw [off (le_of_not_gt (fun k => nr (active hm hr k).2)),mul_zero]
  have t : Ioc (lo m s) (hi m s) ⊆ Ioi 0 :=
    fun _ hk => (endpoints hm hs).1.trans hk.1
  rw [radial_integral,← setIntegral_eq_integral_of_ae_compl_eq_zero h,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr t,← intervalIntegral.integral_of_le (endpoints hm hs).2.1,
      ← change_var hm hs,← intervalIntegral.integral_const_mul]
  have k : ContinuousOn (fun r => radialWeight r * tent (shift m s r))
      (uIcc (lo m s) (hi m s)) :=
    weight_cont.continuousOn.mul (tent_cont.comp_continuousOn (shift_cont hm hs))
  exact intervalIntegral.integral_mono_on (endpoints hm hs).2.1
    ((shell_int hm hs).const_mul _) k.intervalIntegrable fun r hr => minorize hm hs p hr (b r hr)

theorem interval_limit (s : ℝ) :
    Tendsto (fun m : ℕ => lo m s) atTop (𝓝 s) ∧
    Tendsto (fun m : ℕ => hi m s) atTop (𝓝 s) := by
  have a := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 2
  have b := tendsto_const_nhds (x := s) |>.div (a.const_add 1) (by norm_num)
  have c := tendsto_const_nhds (x := s) |>.div (a.const_sub 1) (by norm_num)
  simp only [add_zero,sub_zero,div_one] at b c
  constructor
  · apply b.congr'
    filter_upwards [eventually_gt_atTop 0] with m h
    change s/(1+2/(m:ℝ)) = _
    rw [lo]
    field_simp
  · apply c.congr'
    filter_upwards [eventually_gt_atTop 2] with m h
    change s/(1-2/(m:ℝ)) = _
    rw [hi]
    have e : (2:ℝ) < m := by exact_mod_cast h
    have r : (0:ℝ) < m := by linarith
    field_simp

theorem high_weight (h : u < peak) :
    ∀ᶠ m : ℕ in atTop, ∀ r ∈ Icc (lo m (√3)) (hi m (√3)), u ≤ logWeight r := by
  have e : peak = logWeight (√3) := by
    rw [peak,logWeight,radialWeight,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  rw [e] at h
  have z := (log_deriv (√3)).continuousAt.eventually (lt_mem_nhds h)
  obtain ⟨a,b,⟨f,l⟩,q⟩ := mem_nhds_iff_exists_Ioo_subset.mp z
  obtain ⟨x,y⟩ := interval_limit (√3)
  filter_upwards [x.eventually (lt_mem_nhds f),y.eventually (gt_mem_nhds l)] with m d t
  intro r hr
  exact (show u < logWeight r from q ⟨lt_of_lt_of_le d hr.1,lt_of_le_of_lt hr.2 t⟩).le

end FlagResolution.Phase
