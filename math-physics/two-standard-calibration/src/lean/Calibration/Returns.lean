module
public import Calibration.Rate
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section
noncomputable section
namespace Calibration
open Real MeasureTheory

theorem nested_tail {L : Type*} [SemilatticeInf L] (rank : L → ℝ)
    {F : ℝ → L} (hf : Antitone F) (r s : ℝ) :
    rank (F r ⊓ F s) = rank (F (max r s)) := by
  rcases le_total r s with h|h
  · rw [max_eq_right h,inf_eq_right.mpr (hf h)]
  · rw [max_eq_left h,inf_eq_left.mpr (hf h)]

def raySq (μ : Measure ℝ) (k l : ℝ) := ∫ t, (k*t-l*t)^2 ∂μ

theorem ray_square {μ : Measure ℝ} {b : ℝ} (hb : (∫ t : ℝ, t^2 ∂μ) = b^2) (k l : ℝ) :
    raySq μ k l = (k-l)^2*b^2 := by
  unfold raySq
  simp_rw [← sub_mul,mul_pow]
  rw [integral_const_mul,hb]

def coneSq (r s d k l : ℝ) := k^2*r + l^2*s - k*l*(r+s-d)

theorem moving_arms (b v x y : ℝ) {k l : ℝ} (hk : 0 < k) (hl : 0 < l) :
    coneSq (b^2+v^2*(x/k)^2) (b^2+v^2*(y/l)^2)
      (v^2*(x/k-y/l)^2) k l = v^2*(x-y)^2+(k-l)^2*b^2 := by
  unfold coneSq
  field_simp
  ring

theorem echo_time {v w R u : ℝ} (hw : 0 < w) (he : w^2 = 1-v^2)
    (hr : 0 < R) (hu : 0 ≤ u) :
    u^2 = v^2*u^2+R^2 ↔ u = R/w := by
  rw [eq_div_iff hw.ne']
  have h : u^2 = v^2*u^2+R^2 ↔ (u*w)^2 = R^2 := by
    rw [mul_pow,he]
    constructor <;> intro h <;> linarith
  rw [h]
  exact ⟨fun hh => (sq_eq_sq₀ (mul_nonneg hu hw.le) hr.le).mp hh,fun hh => by rw [hh]⟩

theorem normalized_arm {b w : ℝ} (hb : 0 < b) (hw : 0 < w) (a : ℝ) :
    w * (2 * (a*b/w)) / (2*b) = a := by field_simp

def fromRay (μ : Measure ℝ) (b a : ℝ) := √(raySq μ (1+a) 1) / b

theorem arm_ratio {μ : Measure ℝ} {b a : ℝ} (h : (∫ t : ℝ, t^2 ∂μ) = b^2)
    (hb : 0 < b) (ha : 0 ≤ a) : fromRay μ b a = a := by
  rw [fromRay,ray_square h,add_sub_cancel_left,← mul_pow,sqrt_sq (mul_nonneg ha hb.le)]
  field_simp

theorem marked_test {μ : Measure ℝ} {b e : ℝ} {N : ℕ}
    (h : (∫ t : ℝ, t^2 ∂μ) = b^2) (hb : 0 < b)
    (hn : 0 < N) (he : 0 ≤ e) (ht : e ≤ 1/2) :
    fromRay μ b 1 = 1 ∧
    max (1/(N:ℝ)) (√e/(4*π)) ≤ value (fromRay μ b (√2)) N e ∧
      value (fromRay μ b (√2)) N e ≤ 18/(N+2:ℝ)+9*√e := by
  rw [arm_ratio h hb zero_le_one,arm_ratio h hb (sqrt_nonneg 2)]
  exact ⟨rfl,minimax hn he ht⟩

theorem echo_sign (t b : ℝ) (hb : b ≠ 0) :
    ((t+b)^2-(t-b)^2)/(4*b) = t ∧ ((t-b)^2-(t+b)^2)/(4*b) = -t := by
  constructor <;> field_simp <;> ring

end Calibration
