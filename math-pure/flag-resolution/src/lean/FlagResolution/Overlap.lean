module

public import FlagResolution.CommonScale

/-! # Area removed where two neighbouring quadratic bounds overlap -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Set MeasureTheory

theorem quadratic_support : HasCompactSupport tent := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2:ℝ)) (b := 2))
  intro x hx
  exact abs_le.mp (le_of_not_gt (fun h => hx (off h.le)))

theorem quadratic_int : Integrable tent := tent_cont.integrable_of_hasCompactSupport quadratic_support

theorem quadratic_area : ∫ x, tent x = 2/3 := by
  have e := intervalIntegral.integral_comp_neg (a := 0) (b := 2) tent
  simp only [neg_zero,tent_symm,half_area] at e
  have h (x : ℝ) (hx : x ∉ Icc (-2:ℝ) 2) : tent x = 0 :=
    off (le_of_not_gt fun z => hx (abs_le.mp z.le))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (tent_cont.intervalIntegrable _ 0) (tent_cont.intervalIntegrable _ _),← e,half_area]
  norm_num

def overlap (x : ℝ) := tent (4*(x-3/2))/16

theorem overlap_area : ∫ x, overlap x = 1/96 := by
  have v := integral_sub_right_eq_self (μ := volume) (fun x : ℝ => tent (4*x)) (3/2)
  unfold overlap
  rw [integral_div,v,Measure.integral_comp_mul_left,quadratic_area]
  norm_num

theorem overlap_le (x : ℝ) :
    overlap x ≤ tent x ∧ overlap x ≤ tent (x-3) := by
  have p (z : ℝ) (h : |z| ≤ |x-3/2|+3/2) : overlap x ≤ tent z := by
    unfold overlap tent
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have a : max (2-4*|x-3/2|) 0 ≤ 4*max (2-|z|) 0 := by
      apply max_le <;> linarith [le_max_left (2-|z|) 0,le_max_right (2-|z|) 0]
    have e := pow_le_pow_left₀ (le_max_right _ _) a 2
    linarith
  exact ⟨p x (by rw [abs_le]; constructor <;> linarith [le_abs_self (x-3/2),neg_le_abs (x-3/2)]),
    p (x-3) (by rw [abs_le]; constructor <;> linarith [le_abs_self (x-3/2),neg_le_abs (x-3/2)])⟩

theorem overlap_int : Integrable overlap := by
  refine quadratic_int.mono' (show Continuous overlap by unfold overlap; fun_prop).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ overlap x from div_nonneg (tent_nn _) (by norm_num))]
  exact (overlap_le x).1

end FlagResolution.Phase
