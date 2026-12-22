module

public import Borrowing.Expectations
public import Borrowing.Euclidean

@[expose] public section

/-! Comparing two lists in a fixed matching, including zero cells. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {b a u : ℝ}

theorem nearby_log (ha : 0 < a) (hu : 0 < u) (h : u ≤ 2*a) :
    u * |log u - log a| ≤ 2*|u-a| := by
  rcases le_total a u with hy|hy
  · have hm := log_le_log ha hy
    rw [abs_of_nonneg (sub_nonneg.mpr hm),abs_of_nonneg (sub_nonneg.mpr hy)]
    have hv := log_le_sub_one_of_pos (div_pos hu ha)
    rw [log_div hu.ne' ha.ne',le_sub_iff_add_le,le_div_iff₀ ha] at hv
    linarith only [hv,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hm)]
  · have hm := log_le_log hu hy
    rw [abs_of_nonpos (sub_nonpos.mpr hm),abs_of_nonpos (sub_nonpos.mpr hy)]
    have hv := log_le_sub_one_of_pos (div_pos ha hu)
    rw [log_div ha.ne' hu.ne',le_sub_iff_add_le,le_div_iff₀ hu] at hv
    linarith only [hv,hy]

theorem nearby_info (ha : 0 ≤ a) (hu : 0 ≤ u) (h : u ≤ 2*a) :
    u^2 * |info u - info a| ≤ 8*a*|u-a| := by
  rcases hu.eq_or_lt with h0|h0
  · rw [← h0,zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  have hp : 0 < a := by linarith
  have hm : |info u - info a| = 2*|log u-log a| := by
    rw [info,info,log_pow,log_pow,neg_sub_neg,abs_sub_comm,← mul_sub,abs_mul]
    norm_num
  rw [hm]
  linarith only [mul_le_mul_of_nonneg_left (nearby_log hp h0 h) hu,
    mul_le_mul_of_nonneg_right h (abs_nonneg (u-a))]

theorem frozen_move (hb : 4 ≤ b) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hx : 0 ≤ info a) (hy : 0 ≤ info u) :
    b*u^2*|test b (info u)-test b (info a)| ≤
      8*b^2*(u-a)^2 + 32*a*secant b (info a)*|u-a| := by
  have hp : 0 < b := by linarith
  have hs := secant_pos hb hx
  by_cases h : u ≤ 2*a
  · linarith only [mul_le_mul_of_nonneg_left (test_lipschitz hb hx hy) (sq_nonneg u),
      mul_le_mul_of_nonneg_right (nearby_info ha hu h) hs.le,show 0 ≤ b^2*(u-a)^2 by positivity]
  have he : |test b (info u)-test b (info a)| ≤ 2*b := by
    apply (abs_sub _ _).trans
    linarith only [(test_bounds hb hx).trans (secant_bounds hb hx).2,
      (test_bounds hb hy).trans (secant_bounds hb hy).2]
  have hu2 : u^2 ≤ 4*(u-a)^2 := by
    linarith only [pow_le_pow_left₀ hu (show u ≤ 2*(u-a) by linarith) 2]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ b*u^2 by positivity),
    mul_le_mul_of_nonneg_left hu2 (sq_nonneg b),show 0 ≤ a*secant b (info a)*|u-a| by positivity]

theorem frozen_cell (hb : 4 ≤ b) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hx : 0 ≤ info a) (hy : 0 ≤ info u) :
    b*|u^2*test b (info u)-a^2*test b (info a) - 2*a*test b (info a)*(u-a)| ≤
      9*b^2*(u-a)^2 + 32*a*secant b (info a)*|u-a| := by
  have hp : 0 < b := by linarith
  rw [show u^2*test b (info u)-a^2*test b (info a) - 2*a*test b (info a)*(u-a) =
      u^2*(test b (info u)-test b (info a)) + (u-a)^2*test b (info a) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hp.le).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg u),abs_of_nonneg (sq_nonneg (u-a))]
  linarith only [frozen_move hb ha hu hx hy,
    mul_le_mul_of_nonneg_left ((test_bounds hb hx).trans (secant_bounds hb hx).2)
      (show 0 ≤ b*(u-a)^2 by positivity)]

end Borrowing
