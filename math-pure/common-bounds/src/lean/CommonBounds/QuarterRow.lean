module

public import CommonBounds.Prices
public import CommonBounds.Samples

/-! # The two knots and the entire quarter row -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Real

theorem quadratic_contact_lower {t : ℝ} (i : 0 ≤ t) (u : t ≤ 1/2) :
    lowerContact quadraticGap t = t^2 := by
  have a : UnitPt t := ⟨i,by linarith⟩
  obtain ⟨z,_,e,_,v,w⟩ := quadratic_tent.lower_max a
  have k := w a le_rfl (le_add_of_nonneg_right (quadratic_tent.pos a))
  rw [v]
  unfold quadraticGap at *
  nlinarith [mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ 1-t-z by linarith)]

theorem quadratic_contact_flat {t : ℝ} (i : 1/4 ≤ t) (u : t ≤ 1/2) :
    upperContact quadraticGap t = t+1/4 := by
  obtain ⟨z,_,_,_,v,w⟩ := quadratic_tent.upper_max
    (show UnitPt t by constructor <;> linarith)
  have k := w (by constructor <;> norm_num : UnitPt (1/2)) u
    (by unfold quadraticGap; linarith)
  rw [v]
  unfold quadraticGap at *
  nlinarith [sq_nonneg (z-1/2)]

theorem quadratic_contact_early {t : ℝ} (i : 0 ≤ t) (u : t ≤ 1/4) :
    upperContact quadraticGap t = √t := by
  have m : √t ≤ 1/2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have y := Real.sq_sqrt i
  obtain ⟨z,_,_,e,v,w⟩ := quadratic_tent.upper_max (show UnitPt t from ⟨i,by linarith⟩)
  have p : UnitPt (√t) := ⟨Real.sqrt_nonneg _,by linarith⟩
  have k := w p (by nlinarith [p.1]) (by unfold quadraticGap; linarith)
  unfold quadraticGap at *
  have zt : z ≤ √t := Real.le_sqrt_of_sq_le (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr zt) (show 0 ≤ 1-z-√t by linarith)]

theorem quarter_row (x : ℝ) :
    rowSeed quadraticGap x (1/4) = 4/7*min x (1/16)+3/7*min x (1/2) := by
  unfold rowSeed contactInterpolant rowMix rowWeight
  rw [quadratic_contact_flat le_rfl (by norm_num),quadratic_contact_lower (by norm_num) (by norm_num)]
  norm_num

theorem quarter_midpoint : rowSeed quadraticGap (1/4) (1/4) = 1/7 := by
  rw [quarter_row]
  norm_num

theorem quarter_maxima {x : ℝ} (i : UnitPt x) :
    quadraticTop x (1/4) =
      if x ≤ 1/4 then min x (1/16) else min (1/4) (x^2) := by
  have j : UnitPt (1/4) := by constructor <;> norm_num
  unfold quadraticTop
  split
  · rename_i h
    rw [min_eq_left h,max_eq_right h]
    have m := (quadratic_tent.interval_top (a := inputTop quadraticGap x (1/4)) i j h).mp le_rfl
    refine le_antisymm (le_min m.1 ?_) ((quadratic_tent.interval_top i j h).mpr ⟨min_le_left _ _,?_⟩)
    · have a := m.2 h le_rfl
      unfold quadraticGap at a ⊢
      linarith
    intro t _ z
    refine le_trans (min_le_right _ _) ?_
    unfold quadraticGap
    nlinarith [sq_nonneg (t-1/4)]
  rename_i h
  have e := (lt_of_not_ge h).le
  rw [min_eq_right e,max_eq_left e]
  have m := (quadratic_tent.interval_top (a := inputTop quadraticGap (1/4) x) j i e).mp le_rfl
  refine le_antisymm (le_min m.1 ?_) ((quadratic_tent.interval_top j i e).mpr ⟨min_le_left _ _,?_⟩)
  · have a := m.2 e le_rfl
    unfold quadraticGap at a ⊢
    linarith
  intro t _ z
  unfold quadraticGap
  rcases le_total x (1/2) with g|g
  · apply le_trans (min_le_right _ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr z) (show 0 ≤ 1-t-x by linarith)]
  · apply le_trans (min_le_left _ _)
    nlinarith [sq_nonneg (t-1/2)]
end CommonBounds
