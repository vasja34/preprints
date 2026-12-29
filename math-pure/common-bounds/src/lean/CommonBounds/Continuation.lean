module

public import CommonBounds.Strip

/-! # The first strict departure from an optimal strip -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set

variable {p R b r s t a x y : ℝ}

def tangentLaw (p s : ℝ) := clipMargins (extendedFan (powerIndex p) s)

theorem Cut.optimal (f : Cut p R b r s) (w : t ≤ s) :
    OptimumStrip p R t (tangentLaw p s) := by
  refine ⟨f.shaped,f.dominates.clip,fun _ _ _ _ e => wide_value p (e.trans w),?_⟩
  intro D h c u v i j e
  rw [tangentLaw,wide_value p (e.trans w)]
  exact f.bound c h i j ((e.trans w).trans f.lt.le)

theorem Cut.earlier (f : Cut p R b r s) (i : 0 < t) (j : t ≤ s) : Cut p R b r t :=
  ⟨f.toStripData,i,j.trans_lt f.early,f.high.trans_le (f.local_fit.dec i j f.lt)⟩

theorem Cut.rate_strict (f : Cut p R b r s) (i : 0 < x) (j : x < y) (l : y < r) :
    coreRate (powerIndex p) y < coreRate (powerIndex p) x := by
  let v := powerIndex p
  have d : ∀ z ∈ Icc x y, HasDerivAt (coreRate v) (coreBend v z) z :=
    fun _ h => (f.inside (i.trans_le h.1) (h.2.trans l.le)).1.bend (alpha_range f.power).1
  obtain ⟨z,w,e⟩ := exists_hasDerivAt_eq_slope (coreRate v) (coreBend v) j
    (fun _ a => (d _ a).continuousAt.continuousWithinAt)
    (fun _ a => d _ (Ioo_subset_Icc_self a))
  have g := f.inside (i.trans w.1) (w.2.trans l).le
  have z0 := i.trans w.1
  have n : coreBend v z < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos z0 _) g.2.2)
    (mul_pos (sq_pos_of_pos z0) (spare_pos _ _))
  exact sub_neg.mp ((eq_div_iff (sub_pos.mpr j).ne').mp e ▸ mul_neg_of_neg_of_pos n (sub_pos.mpr j))

theorem Cut.above_slope (f : Cut p R b r s) (j : s < x) (l : x < r) :
    coreSlope (powerIndex p) x <
      extendedSlope s (coreSlope (powerIndex p)) (coreRate (powerIndex p)) x := by
  obtain ⟨u,w,h⟩ := f.local_fit.slope.sec f.pos.le j l.le
  have v := f.rate_strict f.pos w.1 (w.2.trans l)
  rw [extendedSlope,piecewiseJoin,ite_eq_right j.not_ge]
  linarith only [h,mul_lt_mul_of_pos_right v (sub_pos.mpr j)]

theorem Cut.above_level (f : Cut p R b r s) (j : s < x) (l : x < r) :
    coreLevel (powerIndex p) x < extendedLevel s (coreLevel (powerIndex p))
      (coreSlope (powerIndex p)) (coreRate (powerIndex p)) x := by
  let v := powerIndex p
  have g := f.local_fit
  have e := g.extend f.pos f.lt
  have d : Smooth x (fun y => extendedLevel s (coreLevel v) (coreSlope v) (coreRate v) y - coreLevel v y)
      (fun y => 2*extendedSlope s (coreSlope v) (coreRate v) y - 2*coreSlope v y) :=
    ⟨e.level.1.sub g.level.1,fun _ i u => (e.level.2 i ((u.trans l).trans_le f.fit)).sub
      (g.level.2 i (u.trans l))⟩
  obtain ⟨u,w,z⟩ := d.sec f.pos.le j le_rfl
  have m := f.above_slope w.1 (w.2.trans l)
  have h : extendedLevel s (coreLevel v) (coreSlope v) (coreRate v) s = coreLevel v s :=
    ite_eq_left le_rfl
  rw [h,sub_self,sub_zero] at z
  apply sub_pos.mp
  rw [← z]
  exact mul_pos (sub_pos.mpr (mul_lt_mul_of_pos_left m (by norm_num))) (sub_pos.mpr j)

theorem Cut.below_cap (f : Cut p R b r s) (i : 0 < x) (l : x < r) :
    coreLevel (powerIndex p) x < x := by
  obtain ⟨u,z,m⟩ := f.local_fit.slope.sec le_rfl i l.le
  rw [core_k_zero (alpha_range f.power).1,sub_zero,sub_zero] at m
  have g := f.inside z.1 (z.2.trans l).le
  have k : 0 < coreSlope (powerIndex p) x := by
    rw [← m]
    exact mul_pos (div_pos (mul_pos (Real.rpow_pos_of_pos z.1 _) g.2.1) z.1) i
  have v := f.arm.positive i l.le
  linarith only [mul_pos (sub_pos.mpr v) k,f.arm.level i.le l.le]

theorem Cut.diagonal (f : Cut p R b r s) (i : 0 < t) (j : t ≤ s) :
    tangentLaw p s t t = coreLevel (powerIndex p) t := by
  rw [tangentLaw,wide_value p (by simpa using j : min t t ≤ s),
    stripValue,clipMargins,min_self,fan_order le_rfl,sub_self,zero_mul,add_zero,
    min_eq_right (f.below_cap i (j.trans_lt f.lt)).le]

theorem Cut.departure (f : Cut p R b r s) (j : s < t) (l : t < r) :
    coreLevel (powerIndex p) t < tangentLaw p s t t := by
  rw [tangentLaw,clipMargins,extendedFan,fan_order le_rfl,sub_self,zero_mul,add_zero,min_self]
  exact lt_min (f.below_cap (f.pos.trans j) l) (f.above_level j l)

end CommonBounds
