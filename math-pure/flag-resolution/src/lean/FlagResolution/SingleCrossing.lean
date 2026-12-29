module

public import FlagResolution.Slopes

/-! # Removal of the redundant lower bound for the Gaussian profile -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open Real Set Filter Topology

theorem falls {f g : ℝ → ℝ} (e : ∀ x, HasDerivAt f (g x) x)
    {x y : ℝ} (l : x < y) (h : f y < f x) : ∃ t ∈ Ioo x y, g t < 0 := by
  obtain ⟨a,b,c⟩ := exists_hasDerivAt_eq_slope f g l
    (fun t _ => (e t).continuousAt.continuousWithinAt) (fun t _ => e t)
  exact ⟨a,b,c.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr l))⟩

theorem climbs {f g : ℝ → ℝ} (e : ∀ x, HasDerivAt f (g x) x)
    {x y : ℝ} (l : x < y) (h : f x < f y) : ∃ t ∈ Ioo x y, 0 < g t := by
  obtain ⟨a,b,c⟩ := exists_hasDerivAt_eq_slope f g l
    (fun t _ => (e t).continuousAt.continuousWithinAt) (fun t _ => e t)
  exact ⟨a,b,c.symm ▸ div_pos (sub_pos.mpr h) (sub_pos.mpr l)⟩

theorem difference_nn {x : ℝ} (l : 0 < x) (r : x ≤ left) : 0 ≤ difference x := by
  have t : 0 < difference left := sub_pos.mpr (other_neg.trans rise_pos)
  by_contra! v
  obtain ⟨a,⟨i,j⟩,ha⟩ := falls difference_rate l
    (show difference x < difference 0 by simpa [difference,rise_zero,other_zero] using v)
  obtain ⟨b,⟨u,_⟩,hb⟩ := climbs difference_rate
    (lt_of_le_of_ne r (by rintro rfl; linarith)) (v.trans t)
  have e := neg_of_mul_neg_right ha (mul_nonneg (by norm_num) (phi_pos _).le)
  have f := pos_of_mul_pos_right hb (mul_nonneg (by norm_num) (phi_pos _).le)
  have w := (convex_ratio (by norm_num : (0:ℝ) ≤ 1)).le_max_of_mem_Icc
    (mem_univ 0) (mem_univ (sq b)) (show sq a ∈ Icc 0 (sq b) from
      ⟨by unfold sq; positivity,square i.le (j.trans u).le⟩)
  have k : ratio 1 0 = 2 := by norm_num [ratio]
  rw [max_eq_left (by linarith : ratio 1 (sq b) ≤ ratio 1 0)] at w
  linarith

theorem other_nonpos {x : ℝ} (p : left ≤ x) : other x ≤ 0 := by
  by_contra! r
  obtain ⟨a,⟨i,j⟩,ha⟩ := falls other_rate positive_left (other_zero.symm ▸ other_neg)
  obtain ⟨b,⟨u,v⟩,hb⟩ := climbs other_rate
    (lt_of_le_of_ne p (by rintro rfl; linarith [other_neg])) (other_neg.trans r)
  obtain ⟨y,k,g⟩ := ((eventually_gt_atTop x).and
    (other_limit.eventually (gt_mem_nhds r))).exists
  obtain ⟨c,⟨d,_⟩,hc⟩ := falls other_rate k g
  have s := neg_of_mul_neg_right ha (phi_pos _).le
  have t := pos_of_mul_pos_right hb (phi_pos _).le
  have m := neg_of_mul_neg_right hc (phi_pos _).le
  have w := (convex_ratio (by norm_num : (0:ℝ) ≤ 6)).le_max_of_mem_Icc
    (mem_univ (sq a)) (mem_univ (sq c)) (show sq b ∈ Icc (sq a) (sq c) from
      ⟨square i.le (j.trans u).le,square (positive_left.trans u).le (v.trans d).le⟩)
  exact ((le_trans w (max_le (by linarith) (by linarith) : _ ≤ (6:ℝ)))).not_gt
    (by linarith)

end FlagResolution.Window
