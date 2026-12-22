module

public import Borrowing.Centering

@[expose] public section

/-! Derivative estimates for the capped correction, with the distance factors kept explicit. -/
noncomputable section
namespace Borrowing
open Real
variable {m n : ℕ} {t : ℝ}

theorem ratio_curvature (h : 0 < edge n t) :
    |-1/wave (frequency n) t ^ 2| * edge n t ^ 2 ≤ π^2/4 := by
  have hw := wave_inside h
  rw [abs_div,abs_neg,abs_one,abs_of_pos (by positivity : 0 < wave (frequency n) t^2),
    one_div,inv_mul_le_iff₀ (by positivity)]
  have hh := (div_mul_eq_mul_div (2:ℝ) π (edge n t)).symm.trans_le (edge_value h.le).1
  rw [div_le_iff₀ pi_pos] at hh
  linarith only [pow_le_pow_left₀ (by positivity) hh 2]

theorem ratio_factor (h : 1 ≤ edge n t) : |ratio n t| ≤ 1 :=
  le_trans (le_mul_of_one_le_right (abs_nonneg _) h) (ratio_size (zero_lt_one.trans_le h))

theorem correction_slope {χ R B dχ dR dB D : ℝ}
    (h : 1 ≤ D) (hχ : |χ| ≤ 1) (hR : |R| * D ≤ 1) (hB : |B| ≤ D/64)
    (hc : |dχ| ≤ 1) (hr : |dR| * D^2 ≤ π^2/4) (hb : |dB| ≤ 2/64) :
    |(2*dχ*R+2*χ*dR)*B+2*χ*R*dB| ≤ 2/64*(1+π^2/4+2) := by
  have hd : 0 ≤ D := by linarith
  have hr' : |R| ≤ 1 := le_trans (le_mul_of_one_le_right (abs_nonneg _) h) hR
  have ha : |R| * |B| ≤ 1/64 := by
    linarith only [mul_le_mul_of_nonneg_left hB (abs_nonneg R),hR]
  have he : |dR| * D ≤ π^2/4 := by
    exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith : D ≤ D^2) (abs_nonneg _)) hr
  have hf : |dR| * |B| ≤ (π^2/4)/64 := by
    linarith only [mul_le_mul_of_nonneg_left hB (abs_nonneg dR),he]
  have hi : |R| * |dB| ≤ 2/64 :=
    le_trans (mul_le_of_le_one_left (abs_nonneg _) hr') hb
  rw [add_mul]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [mul_le_mul hc ha (by positivity) zero_le_one,
    mul_le_mul hχ hf (by positivity) zero_le_one,
    mul_le_mul hχ hi (by positivity) zero_le_one]

def correction (n : ℕ) (p : Spectrum m) (j : Fin m) (t : ℝ) :=
  2 * taper n t * ratio n t * capDiff n p j t

theorem correction_off (p : Spectrum m) (j : Fin m) (h : edge n t ≤ 1) :
    correction n p j t = 0 := by simp [correction,taper_off h]

theorem correction_size (n : ℕ) (p : Spectrum m) (j : Fin m) (t : ℝ) :
    |correction n p j t| ≤ 2/64 := by
  rcases le_total (edge n t) 1 with h|h
  · rw [correction_off p j h,abs_zero]
    norm_num
  have h0 := zero_lt_one.trans_le h
  have ht := taper_range n t
  have he : |ratio n t| * |capDiff n p j t| ≤ 1/64 := by
    linarith only [mul_le_mul_of_nonneg_left (cap_size p j h0.le) (abs_nonneg (ratio n t)),
      ratio_size h0]
  simp only [correction,abs_mul,abs_of_nonneg ht.1,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul ht.2 he (by positivity) zero_le_one]

end Borrowing
