module

public import RankPrediction.Budget

@[expose] public section
noncomputable section
namespace RankPrediction

def atom (x y : ℝ) := min x y

def endpoints (a b x y : ℝ) :=
  ((b-x)*atom a y + (x-a)*atom b y)/(b-a)

def tent (a b x : ℝ) := (x-a)*(b-x)/(b-a)

theorem agree_left {a b x y : ℝ} (hab : a < b) (hax : a ≤ x) (hy : y ≤ a) :
    atom x y = endpoints a b x y := by
  unfold atom endpoints
  simp only [atom, min_eq_right hy, min_eq_right (hy.trans hax),
    min_eq_right (hy.trans hab.le)]
  rw [eq_div_iff (by linarith : b-a ≠ 0)]
  ring

theorem agree_right {a b x y : ℝ} (hab : a < b) (hxb : x ≤ b) (hy : b ≤ y) :
    atom x y = endpoints a b x y := by
  unfold atom endpoints
  simp only [atom, min_eq_left hy, min_eq_left (hxb.trans hy),
    min_eq_left (hab.le.trans hy)]
  rw [eq_div_iff (by linarith : b-a ≠ 0)]
  ring

theorem discrepancy {a b x : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    atom x x - endpoints a b x x = tent a b x := by
  simp only [atom, endpoints, min_self, min_eq_left hax, min_eq_right hxb, tent]
  field_simp
  ring

theorem price_of_gap {a b x out e : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (left : |atom x x - out| ≤ e) (right : |endpoints a b x x - out| ≤ e) :
    tent a b x ≤ 2*e := by
  rw [←discrepancy hab hax hxb]
  exact (le_abs_self _).trans (separated left right)

theorem maximum_tent {a b : ℝ} (hab : a < b) (x : ℝ) : tent a b x ≤ (b-a)/4 := by
  rw [tent, div_le_iff₀ (by linarith : 0 < b-a)]
  nlinarith [sq_nonneg (2*x-a-b)]

theorem tent_mid {a b : ℝ} (hab : a < b) :
    tent a b ((a+b)/2) = (b-a)/4 := by
  unfold tent
  field_simp
  ring

theorem trim_left {a c x b : ℝ} (ac : a ≤ c) (cb : c < b) :
    tent c b x ≤ tent a b x := by
  rw [tent, tent, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith [mul_nonneg (sub_nonneg.mpr ac) (sq_nonneg (b-x))]

theorem trim_right {a x b c : ℝ} (ab : a < b) (bc : b ≤ c) :
    tent a b x ≤ tent a c x := by
  rw [tent, tent, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith [mul_nonneg (sub_nonneg.mpr bc) (sq_nonneg (x-a))]

theorem peak_error {p q z : ℝ} (hz : 0 ≤ z)
    (h : z ≤ 1) (budget : p+q ≤ 1) :
    min (p*z) (q*(1-z)) ≤ z*(1-z) := by
  by_cases a : p ≤ 1-z
  · exact (min_le_left _ _).trans (by nlinarith)
  exact (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

theorem dyadic_gap {k h : ℝ} (hpos : 0 < h) (large : h < k) :
    tent (1/(k+h)) (1/(k-h)) (1/k) = h/(2*k^2) := by
  have a : 0 < k := by linarith
  have b : 0 < k+h := by linarith
  have c : 0 < k-h := by linarith
  have d : 0 < 1/(k-h)-1/(k+h) := by
    apply sub_pos.mpr
    rw [div_lt_div_iff₀ b c]
    linarith
  unfold tent
  rw [div_eq_div_iff (ne_of_gt d) (by positivity)]
  field_simp
  ring

end RankPrediction
