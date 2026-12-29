module

public import FlagResolution.Relative

/-! # Common estimates for ordinary and terminal cells -/

@[expose] public section
noncomputable section
namespace FlagResolution

/-- M is the cell mass, A is cumulative mass at its right end, B is
    remaining mass at its left end. Both include the cell. -/
structure Calibration (M W A B : ℝ) : Prop where
  pos : 0 < M
  left : M ≤ A
  right : M ≤ B
  low : M^2 ≤ 4*W
  high : 4*W ≤ 9*M^2
  relative : |W - M^2| ≤ 42 * M^2 * (M/A + M/B)

theorem crude {M W : ℝ} (l : M^2 ≤ 4*W) (h : 4*W ≤ 9*M^2) :
    |W - M^2| ≤ (5/4)*M^2 := abs_le.mpr ⟨by linarith [sq_nonneg M],by linarith⟩

theorem ordinary {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    Calibration (mass a b) (cost Q a b) (cum b) (remainder a) := by
  have l := cell_lower ha h.le
  have u := cell_upper ha h.le
  have t := mass_pos ha h
  have g := remainder_pos (ha.trans h.le)
  have r := remainder_pos ha
  have v := cum_pos (ha.trans_lt h)
  have j : mass a b + remainder b = remainder a := by unfold mass remainder; ring
  refine ⟨t,sub_le_self _ (cum_nn ha),by linarith,l,u,?_⟩
  have s := cell_proxy ha h
  have c := crude l u
  have k := (endpoint_ratios ha h).2
  have z : 0 ≤ (mass a b/cum b) * mass a b ^ 2 := by positivity
  apply le_of_mul_le_mul_right _ r
  rw [mul_add,mul_div_assoc',mul_div_assoc',add_mul,div_mul_cancel₀ _ r.ne']
  rw [mul_div_assoc]
  have w := mul_le_mul_of_nonneg_right s g.le
  have x := mul_le_mul_of_nonneg_right c t.le
  have y := mul_le_mul_of_nonneg_right k (sq_nonneg (mass a b))
  have e := mul_le_mul_of_nonneg_left (show remainder b ≤ remainder a by linarith) z
  rw [← j] at e ⊢
  linarith only [w,x,y,e,mul_nonneg z g.le,mul_nonneg z t.le,pow_nonneg t.le 3]

theorem terminal {a : ℝ} (ha : 0 ≤ a) :
    Calibration (remainder a) (Q a) I (remainder a) := by
  have p := remainder_pos ha
  have l := last_lower ha
  have u := last_upper ha
  refine ⟨p,sub_le_self _ (cum_nn ha),le_rfl,l,u,?_⟩
  rw [div_self p.ne']
  have r : 0 ≤ remainder a / I := div_nonneg p.le calibration_pos.le
  linarith [crude l u,mul_nonneg (sq_nonneg (remainder a)) r,sq_nonneg (remainder a)]

end FlagResolution
