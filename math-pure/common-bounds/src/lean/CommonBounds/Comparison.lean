module

public import CommonBounds.Amplitude

/-! # The two boundary identities of the comparison surface -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {s u v x y : ℝ}

theorem InteriorRoot.late_value (g : InteriorRoot s) (i : x ≤ u) (t : pivot s ≤ u) :
    comparisonLaw s x u = pivot s-joinSlope s+joinSlope s*(x+u-2*pivot s) +
      joinRate s*(x-pivot s)*(u-pivot s) := by
  rcases t.eq_or_lt with e|e
  · subst u
    rw [small_value i le_rfl,g.at_level,g.at_slope]
    ring
  exact large_value i e

theorem InteriorRoot.late_cone (g : InteriorRoot s) (t : pivot s ≤ u) :
    comparisonLaw s (s^2*u) u - s^2*u = joinRate s*s^2*(u-pivot s)^2 := by
  rw [g.late_value (mul_le_of_le_one_left (g.apex.le.trans t) g.lt.le) t]
  have i := sub_pos.mpr g.lt
  have p := g.pos
  unfold pivot joinRate joinSlope
  field_simp
  ring

theorem InteriorRoot.late_axis (g : InteriorRoot s) (t : pivot s ≤ u) :
    comparisonLaw s 0 u = joinRate s*s^2*(pivot s)^2+(joinSlope s)^2*u := by
  rw [g.late_value (g.apex.le.trans t) t]
  have p := g.pos
  have a := sub_pos.mpr g.lt
  unfold pivot joinRate joinSlope
  field_simp
  ring

theorem InteriorRoot.cone_identity (g : InteriorRoot s) (i : 0 ≤ u) :
    s^2*u ≤ comparisonLaw s (s^2*u) u := by
  have z := mul_le_of_le_one_left i g.lt.le
  rcases le_or_gt u (pivot s) with t|t
  · rw [small_value z t]
    suffices w : u*u^(criticalExponent (s^2)-1) = u^criticalExponent (s^2) by
      have a : gammaSlope (s^2)*(1+s^2)=s^2 :=
        div_mul_cancel₀ _ (by positivity : (1:ℝ)+s^2 ≠ 0)
      have b : criticalExponent (s^2)*(1-s^2)=2 :=
        div_mul_cancel₀ _ (sub_pos.mpr g.lt).ne'
      unfold powerLevel powerSlope
      rw [← w]
      apply le_of_eq
      linear_combination -u*a + (amplitude s*u*u^(criticalExponent (s^2)-1)/2)*b
    rcases i.eq_or_lt with e|e
    · rw [← e,zero_mul,Real.zero_rpow (by linarith [g.exp] : criticalExponent (s^2) ≠ 0)]
    rw [Real.rpow_sub_one e.ne',mul_div_cancel₀ _ e.ne']
  have k := g.late_cone t.le
  exact sub_nonneg.mp (k.ge.trans' (mul_nonneg (mul_nonneg g.rate.le (sq_nonneg _)) (sq_nonneg _)))

theorem InteriorRoot.offset_identity (g : InteriorRoot s) (t : pivot s ≤ u) :
    comparisonLaw s (u-1) u-(u-1) = joinRate s*(u-pivot s-1)^2 := by
  rw [g.late_value (by linarith : u-1 ≤ u) t]
  have p := g.pos
  have a := sub_pos.mpr g.lt
  unfold pivot joinRate joinSlope
  field_simp
  ring

theorem InteriorRoot.slope_min (g : InteriorRoot s) (i : 0 ≤ u) :
    gammaSlope (s^2) ≤ matchedK s u := by
  have y : 0 < criticalExponent (s^2) := by linarith [g.exp]
  have m := g.amp
  have a (t : ℝ) (j : 0 ≤ t) : gammaSlope (s^2) ≤ powerSlope s t := by
    apply le_add_of_nonneg_right
    positivity
  unfold matchedK piecewiseJoin
  split
  · exact a _ i
  rename_i r
  have e := a _ g.apex.le
  rw [g.at_slope] at e
  exact e.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (le_of_not_ge r)) g.rate.le))

theorem back_increment {d k : ℝ → ℝ} (i : x ≤ u) (j : y ≤ u) :
    backwardSheet d k x u = backwardSheet d k y u+(x-y)*k u := by
  rw [back_order i,back_order j]
  ring

theorem InteriorRoot.axis (g : InteriorRoot s) (i : 0 ≤ u) :
    0 ≤ comparisonLaw s 0 u := by
  rcases le_or_gt u (pivot s) with t|t
  · have h := g.diff_k (pivot s)
    have pos : ∀ ⦃x⦄, 0 < x → x < pivot s → 0 ≤ matchedP s x := by
      intro x w l
      rw [matchedP,piecewiseJoin,ite_eq_left l.le]
      exact g.nonneg_rate w
    have j := h.inc pos i t le_rfl
    rw [show matchedK s (pivot s) = joinSlope s by
      rw [matchedK,piecewiseJoin,ite_eq_left le_rfl,g.at_slope]] at j
    rw [comparisonLaw,back_increment i (mul_le_of_le_one_left i g.lt.le)]
    have v := g.cone_identity i
    unfold comparisonLaw at v
    linarith only [v,mul_le_of_le_one_right (mul_nonneg (sq_nonneg s) i) (j.trans g.mid.2.le)]
  rw [g.late_axis t.le]
  have p := g.rate
  positivity

theorem InteriorRoot.outside (g : InteriorRoot s) (i : 0 ≤ x) (l : x ≤ u)
    (h : x ≤ s^2*u) : x ≤ comparisonLaw s x u := by
  have y := i.trans l
  have w := mul_le_of_le_one_left y g.lt.le
  have z := g.cone_identity y
  have p := g.axis y
  unfold comparisonLaw at *
  rcases le_total (matchedK s u) 1 with e|e
  · rw [back_increment l w]
    linarith only [z,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr h)]
  rw [back_increment l y]
  linarith only [p,mul_le_mul_of_nonneg_left e i]

theorem InteriorRoot.inside (g : InteriorRoot s) (i : 0 ≤ x) (l : x ≤ u)
    (h : s^2*u ≤ x) : gammaSlope (s^2)*(x+u) ≤ comparisonLaw s x u := by
  have y := i.trans l
  have w := mul_le_of_le_one_left y g.lt.le
  have z := g.cone_identity y
  have a : gammaSlope (s^2)*(1+s^2)=s^2 :=
    div_mul_cancel₀ _ (by positivity : (1:ℝ)+s^2 ≠ 0)
  unfold comparisonLaw at *
  rw [back_increment l w]
  linarith only [z,mul_le_mul_of_nonneg_left (g.slope_min y) (sub_nonneg.mpr h),
    congrArg (fun z => z*u) a]

theorem InteriorRoot.offset (g : InteriorRoot s) (i : 0 ≤ x) (l : x ≤ u) :
    min x (u-1) ≤ comparisonLaw s x u := by
  have y := i.trans l
  have w : u-1 ≤ u := by linarith
  rcases le_or_gt (u-1) (s^2*u) with p|p
  · rcases le_total x (s^2*u) with e|e
    · exact (min_le_left _ _).trans (g.outside i l e)
    have m := g.inside i l e
    have a : gammaSlope (s^2)*(1+s^2)=s^2 :=
      div_mul_cancel₀ _ (by positivity : (1:ℝ)+s^2 ≠ 0)
    refine (min_le_right _ _).trans (p.trans ?_)
    linarith only [m,congrArg (fun z => z*u) a,
      mul_le_mul_of_nonneg_left e (show 0 ≤ gammaSlope (s^2) by unfold gammaSlope; positivity)]
  have late : pivot s < u := by
    by_contra! e
    have k := mul_le_mul_of_nonneg_left e (sub_pos.mpr g.lt).le
    rw [g.left] at k
    linarith [g.small]
  have z : u-1 ≤ comparisonLaw s (u-1) u :=
    sub_nonneg.mp ((g.offset_identity late.le).ge.trans' (mul_nonneg g.rate.le (sq_nonneg _)))
  have c := g.axis y
  unfold comparisonLaw at *
  rcases le_total (u-1) x with e|e
  · rw [min_eq_right e,back_increment l w]
    have m := le_trans (show 0 ≤ gammaSlope (s^2) by unfold gammaSlope; positivity) (g.slope_min y)
    exact z.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr e) m))
  rw [min_eq_left e]
  rcases le_total (matchedK s u) 1 with h|h
  · rw [back_increment l w]
    linarith only [z,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr e)]
  rw [back_increment l y]
  linarith only [c,mul_le_mul_of_nonneg_left h i]

theorem InteriorRoot.late (g : InteriorRoot s) {τ : ℝ}
    (j : 1 ≤ τ) (m : joinSlope s ≤ joinRate s*τ*(τ-1))
    (i : 0 ≤ x) (l : x ≤ u) (p : pivot s+τ ≤ u) : x ≤ comparisonLaw s x u := by
  have w : τ ≤ u-pivot s := by linarith
  have y : 0 < u := by linarith [g.apex]
  have k := m.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left w g.rate.le) (sub_le_sub_right w 1)
    (sub_nonneg.mpr j) (mul_nonneg g.rate.le (by linarith)))
  have d : u ≤ comparisonLaw s u u := by
    rw [large_value le_rfl (show pivot s < u by linarith)]
    have n : 1-2*joinSlope s = joinRate s := by
      have t := g.pos
      unfold joinRate joinSlope
      field_simp
      ring
    linarith only [k,congrArg (fun b => (u-pivot s)*b) n]
  have b := (g.sep u).1 y.le le_rfl le_rfl i l le_rfl
  unfold Chord at b
  apply le_of_mul_le_mul_left _ y
  linarith only [b,mul_le_mul_of_nonneg_left d i,mul_nonneg (sub_nonneg.mpr l) (g.axis y.le)]

end CommonBounds
