module

public import FlagResolution.Density
public import FlagResolution.Mix

/-! # The Gaussian as a scale mixture of symmetric uniform distributions -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Real Set MeasureTheory Filter Topology

def radialWeight (r : ℝ) := 2*r^2*φ r
def radial := (volume.restrict (Ioi (0:ℝ))).withDensity (fun r => ENNReal.ofReal (radialWeight r))

@[fun_prop] theorem weight_cont : Continuous radialWeight := by unfold radialWeight; fun_prop
theorem weight_nn (r : ℝ) : 0 ≤ radialWeight r :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r)) (phi_pos _).le
theorem weight_wing : radialWeight = fun r => 2*wing 0 r := by
  ext r
  unfold radialWeight wing curvature
  ring

theorem weight_int : IntegrableOn radialWeight (Ioi 0) := by
  rw [weight_wing]
  exact (wing_int le_rfl).const_mul _

theorem weight_norm : (∫ r in Ioi 0, radialWeight r) = 1 := by
  rw [weight_wing,integral_const_mul,wing_tail le_rfl,gaussian_half]
  norm_num

instance radial_prob : IsProbabilityMeasure radial := by
  constructor
  rw [radial,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal weight_int (ae_of_all _ weight_nn),weight_norm,
    ENNReal.ofReal_one]

theorem radial_ae : ∀ᵐ r ∂radial, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem radial_null (x : ℝ) : radial {x} = 0 := by
  apply withDensity_absolutelyContinuous
  exact measure_singleton x

theorem radial_integral (f : ℝ → ℝ) :
    (∫ r, f r ∂radial) = ∫ r in Ioi 0, radialWeight r * f r := by
  rw [radial,integral_withDensity_eq_integral_toReal_smul weight_cont.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (weight_nn _),smul_eq_mul]

@[fun_prop] theorem ramp_meas (a : ℝ) : Measurable (fun r => ramp r a) := by
  unfold ramp line
  fun_prop

theorem ramp_int (a : ℝ) : Integrable (fun r => ramp r a) radial :=
  unit_int (ramp_meas _).aemeasurable (fun _ => ramp_bounds _ _)

theorem ramp_mean_nn {a : ℝ} (ha : 0 ≤ a) :
    (∫ r, ramp r a ∂radial) = Q a := by
  rw [radial_integral]
  have e : ∀ r ∈ Ioi 0, radialWeight r * ramp r a = (Ioi a).indicator (wing a) r := by
    intro r hr
    have y : 0 < r := hr
    by_cases u : a < r
    · rw [Set.indicator_of_mem (mem_Ioi.mpr u),ramp_mid y (by linarith) u.le]
      unfold line radialWeight wing curvature
      field_simp
    · rw [Set.indicator_of_notMem (notMem_Ioi.mpr (le_of_not_gt u)),ramp_zero y (le_of_not_gt u),
        mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi e,integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi ha),wing_tail ha]

theorem ramp_mean (a : ℝ) : (∫ r, ramp r a ∂radial) = Q a := by
  rcases le_total 0 a with h | h
  · exact ramp_mean_nn h
  have e : ∀ᵐ r ∂radial, ramp r a = 1-ramp r (-a) := by
    filter_upwards [radial_ae] with r hr
    rw [ramp_symm hr,sub_sub_cancel]
  rw [integral_congr_ae e,integral_sub (integrable_const _) (ramp_int _),
    integral_const,probReal_univ,one_smul,ramp_mean_nn (neg_nonneg.mpr h),gaussian_neg,sub_sub_cancel]

end FlagResolution
