module

public import FlagResolution.ScaleLoss

/-! # A common majorant with the smallest bin count in the denominator -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Set MeasureTheory

def prefactor (j : ℕ) := peak/(2*j*((j:ℝ)-2))

variable {j m : ℕ} {a b c s t : ℝ}

theorem pre_pos (hj : 3 ≤ j) : 0 < prefactor j := by
  have k : (2:ℝ) < j := by exact_mod_cast (show 2 < j by omega)
  exact div_pos peak_pos (mul_pos (by positivity) (sub_pos.mpr k))

theorem common_bound (hj : 3 ≤ j) (hm : j ≤ m) (d : 3 ∣ m) (hs : 0 < s)
    (e : s = -(a+b+c)) (t : ℝ) :
    0 ≤ loss m s a b c t ∧ loss m s a b c t ≤ prefactor j * tent (t-m) := by
  have done (v : loss m s a b c t = 0) :
      0 ≤ loss m s a b c t ∧ loss m s a b c t ≤ prefactor j * tent (t-m) := by
    rw [v]
    exact ⟨le_rfl,mul_nonneg (pre_pos hj).le (tent_nn _)⟩
  by_cases ht : 0 < t
  · have p : 0 < m := by omega
    have hr : 0 < radius m s t := by unfold radius; positivity
    have w := conditional hr p d a b c
    rw [← e,scaled p hs] at w
    have l : loss m s a b c t = (m*s/t^2)*(radialWeight (radius m s t)*error m (radius m s t) a b c) :=
      indicator_of_mem ht _
    by_cases edge : 2 ≤ |t-m|
    · rw [off edge] at w
      have z := le_of_mul_le_mul_left (w.2.trans_eq (mul_zero (2*(m:ℝ))).symm)
        (by positivity : (0:ℝ) < 2*m)
      exact done (by rw [l,z.antisymm w.1,mul_zero,mul_zero])
    have n : 0 ≤ loss m s a b c t := by
      rw [l]
      exact mul_nonneg (by positivity) (mul_nonneg (weight_nn _) w.1)
    have hj' : (2:ℝ) < j := by exact_mod_cast (show 2 < j by omega)
    have hm' : (j:ℝ) ≤ m := by exact_mod_cast hm
    have q : (j:ℝ)-2 ≤ t := by linarith [(abs_lt.mp (lt_of_not_ge edge)).1]
    refine ⟨n,?_⟩
    rw [prefactor,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by positivity) (sub_pos.mpr hj'))]
    calc
      _ ≤ loss m s a b c t * (2*m*t) := by gcongr
      _ = logWeight (radius m s t) * (2*m*error m (radius m s t) a b c) := by
        rw [l,logWeight]
        unfold radius
        field_simp
      _ ≤ _ := mul_le_mul (weight_peak _ hr.le) w.2
        (mul_nonneg (by positivity) w.1) peak_pos.le
  · exact done (indicator_of_notMem ht _)

theorem loss_int (hj : 3 ≤ j) (hm : j ≤ m) (d : 3 ∣ m) (hs : 0 < s)
    (e : s = -(a+b+c)) : Integrable (loss m s a b c) := by
  refine ((quadratic_int.comp_sub_right (m:ℝ)).const_mul (prefactor j)).mono'
    (measurable_loss _ _ _ _ _).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have h := common_bound hj hm d hs e t
  rw [Real.norm_of_nonneg h.1]
  exact h.2

theorem exclusive (hj : 0 < j) (h : j+3 ≤ m) (hs : 0 < s)
    (e : loss m s a b c t ≠ 0) : loss j s a b c t = 0 := by
  by_cases ht : 0 < t
  · rw [loss,indicator_of_mem ht] at e ⊢
    rw [disjoint hj h hs ht (right_ne_zero_of_mul (right_ne_zero_of_mul e)),mul_zero,mul_zero]
  · exact indicator_of_notMem ht _

end FlagResolution.Phase
