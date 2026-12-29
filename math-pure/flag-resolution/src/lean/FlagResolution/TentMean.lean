module

public import FlagResolution.Shell

/-! # Integrating the conditional estimate over the radial law -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Set MeasureTheory

theorem off {x : ℝ} (h : 2 ≤ |x|) : tent x = 0 := by
  rw [tent,max_eq_right (sub_nonpos.mpr h)]
  norm_num

theorem tent_int (m : ℕ) (s : ℝ) : Integrable (fun r => tent (shift m s r)) radial := by
  apply unit_int
  · exact (tent_cont.measurable.comp (by unfold shift; fun_prop)).aemeasurable
  intro r
  refine ⟨tent_nn _,?_⟩
  unfold tent
  have t : max (2-|shift m s r|) 0 ≤ 2 :=
    max_le (sub_le_self _ (abs_nonneg _)) (by norm_num)
  nlinarith [le_max_right (2-|shift m s r|) 0]

theorem averaged {m : ℕ} (hm : 2 < (m:ℝ)) (s : ℝ) :
    (∫ r, tent (shift m s r) ∂radial) ≤ peak / ((m:ℝ)^2-4) * (2*m/3) := by
  rcases lt_or_ge 0 s with hs | hs
  · have h : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), r ∉ Ioc (lo m s) (hi m s) →
        radialWeight r * tent (shift m s r) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr nr
      rw [off (le_of_not_gt (fun k => nr (active hm hr k).2)),mul_zero]
    have t : Ioc (lo m s) (hi m s) ⊆ Ioi 0 :=
      fun _ hk => (endpoints hm hs).1.trans hk.1
    rw [radial_integral,← setIntegral_eq_integral_of_ae_compl_eq_zero h,
      Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr t,
      ← intervalIntegral.integral_of_le (endpoints hm hs).2.1]
    exact truncated hm hs
  · have h : ∀ᵐ r ∂radial, tent (shift m s r) = 0 := by
      filter_upwards [radial_ae] with r hr
      exact off (le_of_not_gt (fun k => hs.not_gt (active hm hr k).1))
    rw [integral_eq_zero_of_ae h]
    have p := peak_pos
    have q : (0:ℝ) < (m:ℝ)^2-4 := by nlinarith
    positivity

end FlagResolution.Phase
