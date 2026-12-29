module

public import CommonBounds.Comparison

/-! # Rescaling the comparison and its diagonal -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {s u v x h a : ℝ} {q : ℝ → ℝ}

theorem scaled_sym (s h x u : ℝ) : scaledLaw s h x u = scaledLaw s h u x := by
  unfold scaledLaw comparisonLaw
  rw [back_sym]

theorem InteriorRoot.scaled_bends (g : InteriorRoot s) (hp : 0 < h) :
    Separate 0 1 (scaledLaw s h) := scaled_shape hp (g.sep _)

theorem InteriorRoot.scaled_wedge (g : InteriorRoot s) (p : 0 < h) (i : 0 ≤ x) (l : x ≤ u)
    (c : x ≤ s^2*u) : x ≤ scaledLaw s h x u := by
  rw [scaledLaw,mul_comm h,← div_le_iff₀ p]
  apply g.outside (div_nonneg i p.le) (div_le_div_of_nonneg_right l p.le)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right c p.le

theorem InteriorRoot.scaled_inside (g : InteriorRoot s) (p : 0 < h) (i : 0 ≤ x) (l : x ≤ u)
    (c : s^2*u ≤ x) : gammaSlope (s^2)*(x+u) ≤ scaledLaw s h x u := by
  rw [scaledLaw,mul_comm h,← div_le_iff₀ p,mul_div_assoc,add_div]
  apply g.inside (div_nonneg i p.le) (div_le_div_of_nonneg_right l p.le)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right c p.le

theorem InteriorRoot.scaled_offset (g : InteriorRoot s) (p : 0 < h) (i : 0 ≤ x) (l : x ≤ u) :
    min x (u-h) ≤ scaledLaw s h x u := by
  rw [scaledLaw,mul_comm h,← div_le_iff₀ p,← min_div_div_right p.le,sub_div,div_self p.ne']
  exact g.offset (div_nonneg i p.le) (div_le_div_of_nonneg_right l p.le)

theorem InteriorRoot.scaled_late (g : InteriorRoot s) {τ : ℝ}
    (j : 1 ≤ τ) (m : joinSlope s ≤ joinRate s*τ*(τ-1))
    (p : 0 < h) (i : 0 ≤ x) (l : x ≤ u) (e : (pivot s+τ)*h ≤ u) :
    x ≤ scaledLaw s h x u := by
  rw [scaledLaw,mul_comm h,← div_le_iff₀ p]
  exact g.late j m (div_nonneg i p.le) (div_le_div_of_nonneg_right l p.le)
    ((le_div_iff₀ p).mpr e)

theorem small_diagonal (p : 0 < h) (i : 0 ≤ u) (e : u ≤ pivot s*h) :
    scaledLaw s h u u = 2*gammaSlope (s^2)*u+
      amplitude s/h^(criticalExponent (s^2)-1)*u^criticalExponent (s^2) := by
  rw [scaledLaw,small_value le_rfl ((div_le_iff₀ p).mpr e),sub_self,zero_mul,sub_zero,
    powerLevel,Real.div_rpow i p.le,Real.rpow_sub_one p.ne']
  have v := Real.rpow_pos_of_pos p (criticalExponent (s^2))
  field_simp

theorem Slope.surplus (f : Slope q a) (j : UnitPt u) (l : x ≤ u) (w : a*u ≤ x) :
    u^(criticalExponent a-1)*(x-gammaSlope a*(x+u)) ≤ commonBound q x u-gammaSlope a*(x+u) := by
  rcases j.1.eq_or_lt with y|y
  · rw [← y,mul_zero] at w
    rw [← y] at l
    rw [le_antisymm l w,← y,(convex_ceiling f.tent).1.zeroLeft zero_pt]
    simp
  have d := f.inner_lower y l w one_pos (by simpa only [one_mul] using j.2)
  simp only [rayExcess,one_mul,diagonalExcess] at d
  have e := convex_ceiling f.tent
  have z := universal_floor f e.1 e.2.1 j
  unfold floorD at z
  have m := sub_pos.mpr (mul_lt_of_lt_one_left y f.lt)
  refine le_trans ?_ d
  have r : (x-a*u)/(u-a*u)*((1-2*gammaSlope a)*u^criticalExponent a) ≤
      (x-a*u)/(u-a*u)*(commonBound q u u-2*gammaSlope a*u) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_nonneg.mpr w) m.le)
  refine le_trans (le_of_eq ?_) r
  rw [Real.rpow_sub_one y.ne']
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_div_iff y.ne' m.ne']
  linear_combination (u^criticalExponent a*u*(x-u))*f.gamma

end CommonBounds
