module

public import Borrowing.Tangent
public import Borrowing.Moments

@[expose] public section

/-! Translation before and after the cutoff. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {b x h : ℝ}

theorem clip_stretch (b x : ℝ) (hh : 0 ≤ h) :
    0 ≤ clip b (x+h)-clip b x ∧ clip b (x+h)-clip b x ≤ h := by
  refine ⟨sub_nonneg.mpr (min_le_min_right _ (by linarith : x ≤ x+h)), ?_⟩
  simp only [clip,min_def]
  split_ifs <;> linarith

theorem test_unclipped_error (hb : 4 ≤ b) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    b*|b^2*(test b (x+h)-test b x)-coefficient b*(clip b (x+h)-clip b x)*secant b x^2| ≤
    48*h^2*secant b x^2 := by
  let d := clip b (x+h) - clip b x
  have hp : 0 < b := by linarith
  have hr := rate_pos hb
  have hy := add_nonneg hx hh
  have sx := secant_pos hb hx
  have sy := secant_pos hb hy
  obtain ⟨hd, hd'⟩ : 0 ≤ d ∧ d ≤ h := clip_stretch b x hh
  have h1 : b^2 * rate b ≤ 4 := coefficient_bound hb
  have hv := secant_lipschitz hb hx hy
  rw [add_sub_cancel_left, abs_of_nonneg hh] at hv
  have e1 : b*|b^2*(sin (rate b*d) - rate b*d)*secant b (x+h)*secant b x| ≤
      32*h^2*secant b x^2 := by
    simp only [abs_mul,abs_of_pos sx,abs_of_pos sy,abs_of_nonneg (sq_nonneg b)]
    have ha := mul_le_mul (sin_remainder (rate b*d)) (secant_bounds hb hy).2
      sy.le (by positivity)
    have hc := mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2)
      (pow_le_pow_left₀ hd hd' 2) (sq_nonneg d) (by norm_num)
    have hs : secant b x ≤ secant b x^2 := by nlinarith [(secant_bounds hb hx).1]
    linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ b^3*secant b x by positivity),
      mul_le_mul_of_nonneg_right hc sx.le, mul_le_mul_of_nonneg_left hs (sq_nonneg h)]
  have e2 : b*|b^2*rate b*d*(secant b (x+h)-secant b x)*secant b x| ≤
      16*h^2*secant b x^2 := by
    simp only [abs_mul,abs_of_pos sx,abs_of_pos hr,abs_of_nonneg hd,abs_of_nonneg (sq_nonneg b)]
    have hc := mul_le_mul h1 hd' hd (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ b^2*rate b*d*secant b x by positivity),
      mul_le_mul_of_nonneg_right hc (show 0 ≤ h*secant b x^2 by positivity)]
  rw [test_difference hb hx hy,phase_sub,show clip b (x+h) - clip b x = d from rfl,coefficient]
  rw [show b^2*(sin (rate b*d)*secant b (x+h)*secant b x) - b^2*rate b*d*secant b x^2 =
    b^2*(sin (rate b*d)-rate b*d)*secant b (x+h)*secant b x +
    b^2*rate b*d*(secant b (x+h)-secant b x)*secant b x by ring]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hp.le)
  linarith only [e1,e2]

theorem test_increment (hb : 4 ≤ b) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    b*|b^2*(test b (x+h)-test b x)-coefficient b*h*secant b x^2| ≤
    48*h^2*secant b x^2 + 4*b*(h-(clip b (x+h)-clip b x))*secant b x^2 := by
  let d := clip b (x+h)-clip b x
  have hp : 0 < b := by linarith
  have hd : d ≤ h := (clip_stretch b x hh).2
  have hc := coefficient_pos hb
  have h1 := test_unclipped_error hb hx hh
  have h2 : b*|coefficient b*d*secant b x^2-coefficient b*h*secant b x^2| ≤
      4*b*(h-d)*secant b x^2 := by
    rw [abs_sub_comm,← sub_mul,← mul_sub,abs_of_nonneg
      (mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hd)) (sq_nonneg _))]
    linarith only [mul_le_mul_of_nonneg_right (coefficient_bound hb)
      (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hd)) (sq_nonneg (secant b x)))]
  apply le_trans (mul_le_mul_of_nonneg_left
    (abs_sub_le _ (coefficient b*d*secant b x^2) _) hp.le)
  rw [mul_add]
  exact add_le_add h1 h2

theorem test_square_increment (hb : 4 ≤ b) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    b*|test b (x+h)^2-test b x^2| ≤ (8*h+16*h^2)*secant b x^2 := by
  have hp : 0 < b := by linarith
  have hy := add_nonneg hx hh
  have sx := secant_pos hb hx
  have hv := test_lipschitz hb hx hy
  rw [add_sub_cancel_left, abs_of_nonneg hh] at hv
  have ha : |test b (x+h)-test b x| ≤ 4*h*secant b x := by
    linarith only [hv, mul_le_mul_of_nonneg_right (show 1 ≤ b by linarith) (abs_nonneg (test b (x+h)-test b x))]
  have hs := test_bounds hb hx
  have hsum : |test b (x+h)+test b x| ≤ 2*secant b x + 4*h*secant b x := by
    rw [show test b (x+h)+test b x = (test b (x+h)-test b x)+test b x+test b x by ring]
    apply (abs_add_le _ _).trans
    linarith only [abs_add_le (test b (x+h)-test b x) (test b x),hs,ha]
  rw [sq_sub_sq,abs_mul,mul_left_comm]
  linarith only [mul_le_mul hsum hv (by positivity) (by positivity)]

end Borrowing
