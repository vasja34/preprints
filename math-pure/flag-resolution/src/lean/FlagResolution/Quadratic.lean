module

public import FlagResolution.Calibration

/-! # Regularization by the ideal cell mass -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Real

namespace Calibration
variable {M W A B e : ℝ}

theorem typical (p : Calibration M W A B) (e : ℝ) :
    (1/8)*(M-e)^2 * M^2 - 7*e^2*|W-M^2| ≤ (W-2*e*M+e^2)*M^2 ∧
    (W-2*e*M+e^2)*M^2 ≤ 3*(M-e)^2 * M^2 + 7*e^2*|W-M^2| := by
  have l := p.low
  have u := p.high
  have s := sq_nonneg M
  have t := sq_nonneg (M-e)
  have z := mul_nonneg t s
  have y := mul_nonneg (sq_nonneg e) (abs_nonneg (W-M^2))
  constructor
  · by_cases h : W ≤ M^2
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      by_cases d : M^2 ≤ 7*e^2
      · linarith only [z,mul_nonneg (sub_nonneg.mpr d) (sub_nonneg.mpr h)]
      · have v := mul_nonneg (sub_nonneg.mpr (le_of_not_ge d)) (sub_nonneg.mpr l)
        linarith only [v,mul_nonneg (sq_nonneg (M-7*e)) s]
    · linarith only [z,y,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) s]
  · by_cases h : M^2 ≤ W
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      by_cases d : M^2 ≤ 7*e^2
      · linarith only [z,mul_nonneg (sub_nonneg.mpr d) (sub_nonneg.mpr h)]
      · have v := mul_nonneg (sub_nonneg.mpr (le_of_not_ge d)) (sub_nonneg.mpr u)
        linarith only [v,mul_nonneg (sq_nonneg (3*M-8*e)) s,mul_nonneg (sq_nonneg e) s]
    · linarith only [z,y,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) s]

theorem small_ratio (p : 0 < M) (h : M ≤ A) (u : M ≤ e) :
    M^2*(M/A) ≤ 2*e^2*(M/(e+A)) := by
  have a := p.trans_le h
  have b := p.trans_le u
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ a (by positivity)]
  have d : M*(e+A) ≤ 2*e*A := by
    linarith [mul_le_mul_of_nonneg_right h b.le,mul_le_mul_of_nonneg_right u a.le]
  linarith [mul_le_mul_of_nonneg_left d (sq_nonneg M),
    mul_le_mul_of_nonneg_right u (show 0 ≤ e*A*M by positivity)]

theorem large_ratio (p : 0 < M) (h : M ≤ A) (z : 0 < e) (u : e ≤ M) :
    M/A ≤ 2*(M/(e+A)) := by
  have a := p.trans_le h
  rw [← mul_div_assoc,div_le_div_iff₀ a (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (u.trans h) p.le]

def fee (M A B e : ℝ) := 588 * e^2 * (M/(e+A) + M/(e+B))

theorem adjust (p : Calibration M W A B) (he : 0 < e) :
    (1/8)*(M-e)^2 - fee M A B e ≤ W-2*e*M+e^2 ∧
    W-2*e*M+e^2 ≤ 3*(M-e)^2 + fee M A B e := by
  have l := p.pos
  have a := l.trans_le p.left
  have b := l.trans_le p.right
  have t := p.relative
  unfold fee
  rcases le_total M e with h | h
  · have u := small_ratio l p.left h
    have v := small_ratio l p.right h
    have f : |W-M^2| ≤ 588*e^2*(M/(e+A)+M/(e+B)) := by
      have g : 0 ≤ e^2*(M/(e+A)+M/(e+B)) := by positivity
      linarith only [g,t,u,v]
    rw [abs_le] at f
    constructor <;> linarith [sq_nonneg (M-e)]
  · have u := large_ratio l p.left he h
    have v := large_ratio l p.right he h
    have x : |W-M^2| ≤ 84*M^2*(M/(e+A)+M/(e+B)) := by
      linarith only [t,mul_le_mul_of_nonneg_left (add_le_add u v) (sq_nonneg M)]
    have y := mul_le_mul_of_nonneg_left x (sq_nonneg e)
    obtain ⟨f,g⟩ := p.typical e
    constructor <;> apply le_of_mul_le_mul_right _ (sq_pos_of_pos l) <;> linarith only [y,f,g]

end Calibration
end FlagResolution
