module

public import FlagResolution.Endpoints

/-! # Error of the squared-mass approximation on an interior interval -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Set Real

theorem local_shift (x y : ℝ) : (1+(x^2-y^2)/2)*φ x ≤ φ y := by
  have e : exp ((x^2-y^2)/2)*φ x = φ y := by
    unfold φ
    rw [mul_left_comm,← exp_add]
    congr 2
    ring
  rw [← e]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp ((x^2-y^2)/2)]) (phi_pos _).le

theorem change_bounds {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : x ∈ Icc a (2*b-a)) :
    (1-(b-a)/b-3*b*(b-a))*curvature b ≤ curvature x ∧
    curvature x ≤ (1+(b-a)/b)*curvature b + b*(b-a)*curvature x := by
  have hb := ha.trans_lt hab
  have ex : 0 ≤ x := ha.trans hx.1
  have f : (b-a)/b*curvature b = (b-a)*φ b := by unfold curvature; field_simp
  have y : (1-(x^2-b^2)/2)*φ b ≤ φ x := by linarith [local_shift b x]
  have z : (1-b*(b-a))*φ x ≤ φ b := by
    have w : 1-b*(b-a) ≤ 1+(x^2-b^2)/2 := by
      nlinarith [hx.1,sq_nonneg (a-b)]
    exact (mul_le_mul_of_nonneg_right w (phi_pos x).le).trans (local_shift x b)
  have t : (x^2-b^2)/2 ≤ 3/2*b*(b-a) := by
    nlinarith [hx.2,mul_nonneg ha (sub_pos.mpr hab).le]
  have p : 0 ≤ b*(b-a) := mul_nonneg hb.le (sub_pos.mpr hab).le
  have l := mul_le_mul_of_nonneg_left y ex
  have k : x*((x^2-b^2)/2) ≤ 3*b*b*(b-a) :=
    (mul_le_mul_of_nonneg_left t ex).trans (by
      linarith [mul_le_mul_of_nonneg_right (show x ≤ 2*b by linarith [hx.2]) p])
  constructor
  · rw [sub_mul,sub_mul,f,one_mul,curvature,curvature]
    linarith [mul_le_mul_of_nonneg_right k (phi_pos b).le,
      mul_le_mul_of_nonneg_right hx.1 (phi_pos b).le]
  · rw [add_mul,f,one_mul,curvature,curvature]
    linarith [mul_le_mul_of_nonneg_left z ex,mul_le_mul_of_nonneg_right hx.2 (phi_pos b).le]

theorem sample_gap {a b x y : ℝ} (ha : 0 ≤ a) (h : a < b) (hx : x ∈ Icc a (2*b-a))
    (hy : y ∈ Icc a (2*b-a))
    (xhi : 4*((b-a)^2 * curvature x) ≤ 9 * mass a b ^ 2) :
    (b-a)^2*curvature x - (b-a)^2*curvature y ≤
      (27/2)*(mass a b/cum b + b*(b-a))*mass a b ^ 2 := by
  have p : 0 ≤ b*(b-a) := mul_nonneg (ha.trans h.le) (sub_pos.mpr h).le
  have t : 2*((b-a)/b)+3*b*(b-a) ≤ 6*(mass a b/cum b)+5*b*(b-a) := by
    linarith [(endpoint_ratios ha h).1]
  have z := endpoint_sq ha h.le
  have yb := change_bounds ha h hy
  have xb := change_bounds ha h hx
  have e : 0 ≤ (b-a)/b := div_nonneg (sub_pos.mpr h).le (ha.trans h.le)
  have f : 0 ≤ 2*((b-a)/b)+3*b*(b-a) := by linarith
  linarith only [mul_le_mul_of_nonneg_left xb.2 (sq_nonneg (b-a)),
    mul_le_mul_of_nonneg_left yb.1 (sq_nonneg (b-a)),mul_le_mul_of_nonneg_left xhi p,
    mul_le_mul_of_nonneg_left z f, mul_le_mul_of_nonneg_right t (sq_nonneg (mass a b))]

theorem cell_proxy {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    |cost Q a b - mass a b ^ 2| ≤ (27/2)*(mass a b/cum b + b*(b-a))*mass a b ^ 2 := by
  obtain ⟨x,hx,k⟩ := cost_sample h
  obtain ⟨y,hy,l⟩ := mass_sample ha h
  have u := cell_upper ha h.le
  rw [k] at u
  have t : 4*((b-a)^2 * curvature y) ≤ 9*mass a b ^ 2 := by
    rw [← l]
    nlinarith [sq_nonneg (mass a b)]
  exact abs_sub_le_iff.mpr ⟨by linarith [sample_gap ha h hx hy u],
    by linarith [sample_gap ha h hy hx t]⟩

end FlagResolution
