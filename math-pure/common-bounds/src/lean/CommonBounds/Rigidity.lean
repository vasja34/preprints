module

public import CommonBounds.Angles

/-! # A diagonal limit fixes the entire interior angular profile
Only the limiting power is differentiated. -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

variable {q : ℝ → ℝ} {a b x y z t p n L c : ℝ}

theorem Slope.inner_lower (s : Slope q a) (j : 0 < y) (e : x ≤ y) (u : a*y ≤ x)
    (i : 0 < t) (v : t*y ≤ 1) :
    (x-a*y)/(y-a*y)*diagonalExcess q a (t*y) ≤ rayExcess q a x y t := by
  have c := (convex_ceiling s.tent).1
  have w := mul_pos i j
  have g := mul_le_mul_of_nonneg_left u i.le
  rw [mul_left_comm t] at g
  have d := mul_le_mul_of_nonneg_left e i.le
  have l := mul_nonneg s.pos w.le
  have r := c.bend.1 w.le v l g d v
  have k := s.on_wedge (x:=a*(t*y)) ⟨l,g.trans (d.trans v)⟩ ⟨w.le,v⟩ le_rfl
  unfold Chord at r
  dsimp only at r
  rw [k] at r
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (sub_pos.mpr (mul_lt_of_lt_one_left j s.lt))).mpr
  apply le_of_mul_le_mul_left _ i
  unfold rayExcess diagonalExcess
  linarith only [r,congrArg (fun b => t^2*y*(y-x)*b) s.gamma]

theorem Tent.inner_upper (h : Tent q) (e : 0 ≤ x) (u : x ≤ z) (v : z < y)
    (i : 0 < t) (l : t*y ≤ 1) (a : ℝ) :
    rayExcess q a x y t ≤ diagonalExcess q a (t*y) - (y-x)/(2*(y-z))*(diagonalExcess q a (t*y)-diagonalExcess q a (t*z)) := by
  have c := (convex_ceiling h).1
  have x0 := mul_nonneg i.le e
  have d := mul_le_mul_of_nonneg_left u i.le
  have r := mul_le_mul_of_nonneg_left v.le i.le
  have m := c.rect (x0.trans d) r l (x0.trans d) r l
  unfold Mass at m
  rw [h.symmetry ⟨(x0.trans d).trans r,l⟩ ⟨x0.trans d,r.trans l⟩] at m
  have w := c.bend.1 ((x0.trans d).trans r) l x0 d r l
  unfold Chord at w
  rw [le_sub_comm,div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < 2*(y-z) by linarith)).mpr
  apply le_of_mul_le_mul_left _ i
  unfold rayExcess diagonalExcess
  linarith only [w,mul_le_mul_of_nonneg_left m (sub_nonneg.mpr (d.trans r))]

theorem normal_ray (g : Tendsto (normalRatio q a) (𝓝[>] 0) (𝓝 L)) (j : 0 < y) :
    Tendsto (fun t => diagonalExcess q a (t*y) / t^criticalExponent a) (𝓝[>] 0) (𝓝 (L*y^criticalExponent a)) := by
  apply ((g.comp (zoom j)).mul_const (y^criticalExponent a)).congr'
  filter_upwards [self_mem_nhdsWithin] with t v
  have i : 0 < t := v
  have l := Real.rpow_pos_of_pos j (criticalExponent a)
  simp only [Function.comp_apply,normalRatio,Real.mul_rpow i.le j.le]
  field_simp

theorem angle_test (p L : ℝ) (j : 0 < y) (e : x < y)
    (v : L*highRay p x y < b) :
    ∃ z, x < z ∧ z < y ∧ L*y^p-(y-x)/(2*(y-z))*(L*y^p-L*z^p) < b := by
  have der := hasDerivAt_iff_tendsto_slope_zero.mp
    (Real.hasDerivAt_rpow_const (p:=p) (Or.inl j.ne'))
  have lim := tendsto_const_nhds.sub
    ((der.mono_left (nhdsLT_le_nhdsNE 0)).const_mul ((y-x)*L/2))
    (a := L*y^p)
  have d : L*y^p-(y-x)*L/2*(p*y^(p-1)) < b := by
    unfold highRay at v
    linarith only [v]
  obtain ⟨t,⟨s,u⟩,w⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (sub_neg.mpr e))).and
    (lim.eventually_lt_const d)).exists
  refine ⟨y+t,by linarith,by linarith,?_⟩
  simp only [smul_eq_mul] at w
  convert w using 1
  have l : y-(y+t) = -t := by ring
  rw [l]
  ring

theorem forced_angle (s : Slope q a) (g : Tendsto (normalRatio q a) (𝓝[>] 0) (𝓝 L))
    (j : 0 < y) (e : x ≤ y) (u : a*y ≤ x) :
    Tendsto (fun t : ℝ => rayExcess q a x y t/t^criticalExponent a)
      (𝓝[>] 0) (𝓝 (L*highRay (criticalExponent a) x y)) := by
  have v := normal_ray g j
  rcases e.eq_or_lt with m|m
  · subst x
    rw [highRay,sub_self,zero_mul,zero_mul,zero_div,sub_zero]
    convert v using 1
    funext t
    unfold rayExcess diagonalExcess
    ring
  have a1 := s.lt
  have h := sub_pos.mpr (mul_lt_of_lt_one_left j a1)
  have l : (x-a*y)/(y-a*y)*(L*y^criticalExponent a) = L*highRay (criticalExponent a) x y := by
    rw [highRay,Real.rpow_sub_one j.ne',criticalExponent]
    have k := sub_pos.mpr s.lt
    field_simp
    ring
  have w := v.const_mul ((x-a*y)/(y-a*y))
  rw [l] at w
  have d := (zoom j).eventually (Ioc_mem_nhdsGT zero_lt_one)
  apply tendsto_order.mpr
  constructor
  · intro b a0
    filter_upwards [self_mem_nhdsWithin,d,w.eventually_const_lt a0] with t t0 y1 lt
    have i : 0 < t := t0
    refine lt.trans_le ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (s.inner_lower j e u i y1.2) (Real.rpow_nonneg i.le _)
  intro b b0
  obtain ⟨z,a0,r,bnd⟩ := angle_test (criticalExponent a) L j m b0
  have x0 := (mul_nonneg s.pos j.le).trans u
  have k := v.sub ((v.sub (normal_ray g (x0.trans_lt a0))).const_mul ((y-x)/(2*(y-z))))
  filter_upwards [self_mem_nhdsWithin,d,k.eventually_lt_const bnd] with t t0 y1 lt
  have i : 0 < t := t0
  apply lt_of_le_of_lt _ lt
  have r1 := s.tent.inner_upper x0 a0.le r i y1.2 a
  rw [← sub_div,← mul_div_assoc,← sub_div]
  exact div_le_div_of_nonneg_right r1 (Real.rpow_nonneg i.le _)

theorem remote_law (s : Slope q a) (a0 : 0 < a) (w : criticalExponent a < n)
    (r : AtMost (residual q a) (fun t => t^n)) :
    ∃ L, 0 < L ∧ ∀ ⦃x y⦄, 0 < y → x ≤ y → a*y ≤ x →
    Tendsto (fun t : ℝ => rayExcess q a x y t/t^criticalExponent a)
      (𝓝[>] 0) (𝓝 (L*highRay (criticalExponent a) x y)) := by
  obtain ⟨v,i,d,_⟩ := supercritical_limit s a0 w r
  exact ⟨v,i,fun _ _ => forced_angle s d⟩

end CommonBounds
