module

public import CommonBounds.Intervals
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # Propagating a single optimal observation along a contact curve -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

variable {f g w d k p : ℝ → ℝ} {B : Sheet} {x y t u r a s m : ℝ}

/-- At a point of contact, the derivative of an uncapped lower function
bounds the whole section to the right. -/
theorem tangent_from_left (h : Bends 0 1 f) (j : 0 < x) (l : x ≤ y) (v : y ≤ 1)
    (low : ∀ ⦃z⦄, 0 ≤ z → z ≤ x → min z (g z) ≤ f z)
    (free : g x < x) (same : f x = g x) (dg : HasDerivWithinAt g m (Iio x) x) :
    f y ≤ g x+(y-x)*m := by
  have l₀ : Tendsto (fun z : ℝ => z) (𝓝[<] x) (𝓝 x) := nhdsWithin_le_nhds
  have i := dg.continuousWithinAt.tendsto.eventually_lt l₀ free
  have e := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Iio x from lt_irrefl _)).mp dg
  have lim := e.const_mul (y-x)
  have q : f y-g x ≤ (y-x)*m := by
    apply ge_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsLT j,i] with z hz active
    have b : g z ≤ f z := (min_eq_right (le_of_lt active)).ge.trans (low hz.1.le hz.2.le)
    have c := h hz.1.le hz.2.le l v
    unfold Chord at c
    rw [same] at c
    rw [slope_def_field,← mul_div_assoc,le_div_iff_of_neg (sub_neg.mpr hz.2)]
    linarith only [c,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr l)]
  linarith

theorem Arm.propagate (f : Arm r w d k) (h : Shaped B) (c : Meets B r w)
    (i : 0 < s) (j : s ≤ t) (z : t ≤ r) (u : 0 < m)
    (wide : ∀ ⦃x⦄, s ≤ x → x ≤ t → m ≤ w x-x) :
    d t+(B s s-d s)*Real.exp (2*(s-t)/m) ≤ B t t := by
  let e := B s s-d s
  have ep : 0 ≤ e := sub_nonneg.mpr (f.compare h.rising (h.zeroLeft zero_pt).ge c i.le (j.trans z))
  let q := fun x => Real.exp (2*(s-x)/m)
  let F := fun x => d x+e*q x
  have ct : Continuous F := f.smooth.1.add (continuous_const.mul (by unfold q; fun_prop))
  have start : F s ≤ B s s := by simp [F,e,q]
  refine h.rising.compare (k := fun x => k x-e*q x/m) i.le j (z.trans f.stop) ct start ?_
  intro x a b
  have xp := i.trans a
  have xr := b.trans_le z
  obtain ⟨l,o⟩ := c xp.le xr.le
  refine ⟨w x,f.positive xp xr.le,f.bound xp.le xr.le,l,o,?_,?_⟩
  · have v := (((((hasDerivAt_id' x).const_sub s).const_mul 2).div_const m).exp).const_mul e
    convert (f.smooth.2 xp xr).add v using 1
    unfold q
    ring
  · have q0 := div_nonneg (mul_nonneg ep (Real.exp_pos (2*(s-x)/m)).le) u.le
    change 0 ≤ e*q x/m at q0
    have v := mul_le_mul_of_nonneg_right (wide a.le b.le) q0
    rw [mul_div_cancel₀ _ u.ne'] at v
    unfold F
    linarith only [v,f.level xp.le xr.le]

theorem Arm.from_one (f : Arm r w d k) (w0 : ContinuousOn w (Ioc 0 r)) (h : Shaped B) (c : Meets B r w)
    (s0 : 0 < s) (j : s ≤ t) (z : t ≤ r) (same : B t t = d t) :
    B s s = d s := by
  have ct : ContinuousOn (fun x => w x-x) (Icc s t) :=
    (w0.mono (show Icc s t ⊆ Ioc 0 r from fun _ b => ⟨s0.trans_le b.1,b.2.trans z⟩)).sub continuousOn_id
  obtain ⟨u,i,m⟩ := isCompact_Icc.exists_isMinOn (show (Icc s t).Nonempty from ⟨s,le_rfl,j⟩) ct
  have v := sub_pos.mpr (f.positive (s0.trans_le i.1) (i.2.trans z))
  have g := f.propagate h c s0 j z v (fun _ l r => m ⟨l,r⟩)
  rw [same] at g
  apply le_antisymm _ (f.compare h.rising (h.zeroLeft zero_pt).ge c s0.le (j.trans z))
  by_contra! bad
  linarith only [g,mul_pos (sub_pos.mpr bad) (Real.exp_pos (2*(s-t)/(w u-u)))]

theorem Arm.from_point (f : Arm r w d k) (h : Shaped B) (c : Meets B r w)
    (i : 0 < t) (j : t ≤ r) (l : t ≤ u) (v : u < w t)
    (e : B t u = clipMargins (affineSheet d k) t u) : B t t = d t := by
  have q := h.bend.2 i.le (j.trans f.stop) i.le l v.le (f.bound i.le j)
  unfold Chord at q
  have y := e.le.trans (min_le_right _ _)
  rw [fan_order l] at y
  apply le_antisymm _ (f.compare h.rising (h.zeroLeft zero_pt).ge c i.le j)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr v)
  linarith only [q,mul_le_mul_of_nonneg_left (c i.le j).1 (sub_nonneg.mpr l),
    mul_le_mul_of_nonneg_left y (sub_nonneg.mpr (f.positive i j).le),
    congrArg (fun z => (u-t)*z) (f.level i.le j)]

theorem Arm.left_tangent (f : Arm r w d k) (i : 0 < x) (v : x ≤ r)
    (g : ContinuousWithinAt k (Iio x) x) :
    HasDerivWithinAt (fun z => d z + (x-z)*k z) (k x) (Iio x) x := by
  have e : HasDerivWithinAt d (2*k x) (Iio x) x := by
    apply hasDerivWithinAt_Iio_iff_Iic.mpr
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s:=Ioo 0 x) ?_
      (f.smooth.1.continuousWithinAt) (Ioo_mem_nhdsLT i) ?_
    · intro y j
      exact (f.smooth.2 j.1 (j.2.trans_le v)).differentiableAt.differentiableWithinAt
    apply (g.tendsto.const_mul 2).congr'
    filter_upwards [Ioo_mem_nhdsLT i] with y b
    exact (f.smooth.2 b.1 (b.2.trans_le v)).deriv.symm
  have u : x ∉ Iio x := lt_irrefl _
  rw [hasDerivWithinAt_iff_tendsto_slope' u] at e ⊢
  have b := e.sub g.tendsto
  rw [show 2*k x-k x = k x by ring] at b
  apply b.congr'
  filter_upwards [Ioo_mem_nhdsLT i] with y j
  have n := sub_ne_zero.mpr j.2.ne
  rw [slope_def_field,slope_def_field]
  field_simp
  ring

theorem Arm.tangent_ray (f : Arm r w d k) (h : Shaped B) (c : Meets B r w)
    (i : UnitPt x) (j : UnitPt y) (l : x ≤ y) (v : x ≤ r) (e : B x x = d x)
    (g : 0 < x → ContinuousWithinAt k (Iio x) x) (p₀ : 0 ≤ k x) :
    B y x = clipMargins (affineSheet d k) y x := by
  apply le_antisymm _ (f.outer h.rising (h.zeroLeft zero_pt).ge c j i (Or.inr v))
  apply le_min (le_min (h.le_x j i) (h.le_y j i))
  rw [fan_sym,fan_order l]
  by_cases gap : d x < x
  · have x0 : 0 < x := i.1.lt_of_ne (fun eq => by rw [← eq,f.init] at gap; exact lt_irrefl _ gap)
    have low : ∀ ⦃z⦄, 0 ≤ z → z ≤ x → min z (d z+(x-z)*k z) ≤ B z x := by
      intro z m n
      have t := f.row h.rising (h.zeroLeft zero_pt).ge c m (n.trans v) n i.2
      rwa [clipMargins,min_eq_left n,fan_order n] at t
    have t : d x+(x-x)*k x = d x := by ring
    have b := tangent_from_left (h.bend.1 i.1 i.2) x0 l j.2 low (t.trans_lt gap)
      (e.trans t.symm) (f.left_tangent x0 v (g x0))
    rwa [t] at b
  exact (h.le_y j i).trans ((le_of_not_gt gap).trans
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr l) p₀)))

theorem Arm.on_strips (f : Arm r w d k) (w0 : ContinuousOn w (Ioc 0 r))
    (g : ContinuousOn k (Ioc 0 t)) (p₀ : ∀ ⦃u⦄, 0 ≤ u → u ≤ t → 0 ≤ k u)
    (h : Shaped B) (c : Meets B r w) (z : t ≤ r) (e : B t t = d t)
    (i : UnitPt x) (j : UnitPt y) (v : min x y ≤ t) :
    B x y = clipMargins (affineSheet d k) x y := by
  have matchDiag : ∀ ⦃u⦄, UnitPt u → u ≤ t → B u u = d u := by
    intro u b l
    rcases b.1.eq_or_lt with o|o
    · rw [← o,h.zeroLeft zero_pt,f.init]
    exact f.from_one w0 h c o l z e
  have left : ∀ ⦃u⦄, u ≤ t → 0 < u → ContinuousWithinAt k (Iio u) u := by
    intro u ut up
    exact (g u ⟨up,ut⟩).mono_of_mem_nhdsWithin (mem_of_superset (Ioc_mem_nhdsLT up)
      (fun _ b => ⟨b.1,b.2.trans ut⟩))
  rcases le_total y x with m|m
  · rw [min_eq_right m] at v
    exact f.tangent_ray h c j i m (v.trans z) (matchDiag j v) (left v) (p₀ j.1 v)
  rw [min_eq_left m] at v
  rw [clip_fan_sym]
  exact f.tangent_ray h.flip c.flip i j m (v.trans z) (matchDiag i v) (left v) (p₀ i.1 v)

/-- One sharp uncapped value in either order identifies all sections up to t.
The two functions w,k need not have limits at zero. -/
theorem Arm.two_strips (f : Arm r w d k) (w0 : ContinuousOn w (Ioc 0 r))
    (g : ContinuousOn k (Ioc 0 r)) (p₀ : ∀ ⦃v⦄, 0 ≤ v → v ≤ r → 0 ≤ k v)
    (h : Shaped B) (c : Meets B r w)
    (i : 0 < t) (z : t ≤ r) (l : t ≤ u) (v : u < w t)
    (e : B t u = clipMargins (affineSheet d k) t u ∨ B u t = clipMargins (affineSheet d k) u t)
    (a : UnitPt x) (b : UnitPt y) (s : min x y ≤ t) :
    B x y = clipMargins (affineSheet d k) x y := by
  have same : B t t = d t := by
    rcases e with o|o
    · exact f.from_point h c i z l v o
    rw [clip_fan_sym] at o
    exact f.from_point (B:=transposeSheet B) h.flip c.flip i z l v o
  exact f.on_strips w0 (g.mono (fun _ j => ⟨j.1,j.2.trans z⟩))
    (fun _ m n => p₀ m (n.trans z)) h c z same a b s

end CommonBounds
