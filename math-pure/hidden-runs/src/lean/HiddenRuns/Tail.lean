module

public import HiddenRuns.Chart

@[expose] public section
noncomputable section
namespace HiddenRuns


theorem shift_cost (t A B linearA linearB : ℝ) :
    (-t*(linearA+linearB)-t^2*B/2) + (-t^2*A/2 + t*linearA) =
    -t^2*(A+B)/2-t*linearB := by ring

theorem weight_change {d α w : ℝ} (pos : 0 < α) (s : d ≤ (1-α)*d + w) :
    d ≤ w/α := by
  rw [le_div_iff₀ pos]
  linarith

theorem tilted_quadratic {x y a b : ℝ} (p : 0 ≤ b) (q : b < 1)
    (lo : (1-b)*a^2 ≤ y) (hi : x^2 ≤ (1+b)^2*a^2) :
    (1-b)/(1+b)^2*x^2 ≤ y := by
  calc
    _ ≤ (1-b)/(1+b)^2*((1+b)^2*a^2) :=
      mul_le_mul_of_nonneg_left hi (div_nonneg (by linarith) (sq_nonneg _))
    _ = (1-b)*a^2 := by field_simp
    _ ≤ _ := lo

theorem weighted_moment {mass c norm tilt r : ℝ} (identity : mass = norm+tilt)
    (upper : 0 ≤ tilt) (positive : 0 < c) (test : c*r ≤ norm) :
    r ≤ mass/c := by
  rw [le_div_iff₀ positive]
  linarith

theorem cancel_background {t md mt rd rt jd jt W C : ℝ} (pos : 0 < t)
    (d : |md + t^2*rd/2 - jd| ≤ C*t*W)
    (a : |mt + t^2*rt/2 - jt| ≤ C*t*W)
    (b : |jt-jd| ≤ C*t*W) :
    |2/t^2*(mt-md) - (rd-rt)| ≤ 6*C*W/t := by
  obtain ⟨d1,d2⟩ := abs_le.mp d
  obtain ⟨a1,a2⟩ := abs_le.mp a
  obtain ⟨b1,b2⟩ := abs_le.mp b
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith

theorem one_level {f R C W χ t : ℝ} (w : 0 < W) (u : 0 < t) (v : C < χ*t)
    (low : χ*W ≤ R) (e : |f-R| ≤ C*W/t) : 0 < f := by
  have p : C*W/t < χ*W := by
    apply (div_lt_iff₀ u).mpr
    linarith [mul_lt_mul_of_pos_right v w]
  linarith [(abs_le.mp e).1]

theorem zero_weight {f R C t : ℝ} (a : 0 ≤ R) (b : R ≤ 0)
    (e : |f-R| ≤ C*0/t) : f = 0 := by
  rw [mul_zero,zero_div] at e
  obtain ⟨u,v⟩ := abs_le.mp e
  linarith

end HiddenRuns
