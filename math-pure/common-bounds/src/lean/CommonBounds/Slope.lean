module

public import CommonBounds.Mirror

/-! # The first-order tail and a barrier imposed by the far corner -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Filter Topology

def gammaSlope (a : ℝ) := a/(1+a)
def criticalExponent (a : ℝ) := 2/(1-a)
def wedge (a : ℝ) := clipMargins (fun x y => gammaSlope a*(x+y))

structure Slope (q : ℝ → ℝ) (a : ℝ) : Prop where
  tent : Tent q
  pos : 0 ≤ a
  lt : a < 1
  lower : ∀ ⦃t⦄, UnitPt t → a*t ≤ inputDiagonal q t

variable {q : ℝ → ℝ} {a x y s t r : ℝ} {B : Sheet}

theorem Slope.base (h : Slope q a) : 0 ≤ gammaSlope a ∧ gammaSlope a < 1/2 := by
  have u : 0 < 1+a := by linarith [h.pos]
  exact ⟨div_nonneg h.pos u.le,(div_lt_iff₀ u).mpr (by linarith [h.lt])⟩

theorem Slope.gamma (h : Slope q a) : gammaSlope a*(1+a) = a :=
  div_mul_cancel₀ _ (by linarith [h.pos] : 1+a ≠ 0)

theorem Slope.crit (h : Slope q a) : 2 ≤ criticalExponent a ∧ criticalExponent a*(1-a) = 2 := by
  have e := sub_pos.mpr h.lt
  exact ⟨(le_div_iff₀ e).mpr (by linarith [h.pos]),div_mul_cancel₀ _ e.ne'⟩

theorem Slope.at_contact (h : Slope q a) (f : Covers (BelowDiag (inputDiagonal q)) B)
    (ht : UnitPt t) : a*t ≤ B t (a*t) ∧ a*t ≤ B (a*t) t := by
  have u := mul_le_of_le_one_left ht.1 h.lt.le
  have v : UnitPt (a*t) := ⟨mul_nonneg h.pos ht.1,u.trans ht.2⟩
  have i : ∀ ⦃z⦄, UnitPt z → a*t ≤ z → z ≤ t → q z ≤ t-a*t := by
    intro z hz _ zt
    have g := h.lower hz
    unfold inputDiagonal at g
    linarith only [g,mul_nonneg (sub_nonneg.mpr zt) (sub_nonneg.mpr h.lt.le)]
  obtain ⟨C,c,e⟩ := h.tent.attain v ht u i
  exact ⟨e.ge.trans (f c.flip ht v),e.ge.trans (f c v ht)⟩

def floorD (a x : ℝ) := 2*gammaSlope a*x+(1-2*gammaSlope a)*x^criticalExponent a
def floorK (a x : ℝ) := gammaSlope a+(1-2*gammaSlope a)*criticalExponent a*x^(criticalExponent a-1)/2

theorem floor_deriv (i : 0 < x) :
    HasDerivAt (floorD a) (2*floorK a x) x := by
  have e := Real.hasDerivAt_rpow_const (p := criticalExponent a) (Or.inl i.ne')
  convert ((hasDerivAt_id' x).const_mul (2*gammaSlope a)).add
    (e.const_mul (1-2*gammaSlope a)) using 1
  · rfl
  unfold floorK
  ring

theorem Slope.floor_line (h : Slope q a) (i : 0 < x) :
    floorD a x - (x-a*x)*floorK a x = a*x := by
  have j : x*x^(criticalExponent a-1) = x^criticalExponent a := by
    rw [Real.rpow_sub_one i.ne',mul_div_cancel₀ _ i.ne']
  unfold floorD floorK
  rw [← j]
  linear_combination x*h.gamma - ((1-2*gammaSlope a)*x*x^(criticalExponent a-1)/2)*h.crit.2

theorem universal_floor (h : Slope q a) (b : Shaped B)
    (f : Covers (BelowDiag (inputDiagonal q)) B) (ht : UnitPt t) :
    floorD a t ≤ B t t := by
  have u : Continuous (floorD a) :=
    (continuous_id'.const_mul _).add ((Real.continuous_rpow_const (by linarith [h.crit.1] :
      0 ≤ criticalExponent a)).const_mul _)
  apply backward (k := floorK a) b ht.1 ht.2 le_rfl u
  · rw [b.oneLeft one_pt,floorD,Real.one_rpow]
    linarith
  intro z i j
  have m := ht.1.trans_lt i
  obtain ⟨s,l⟩ := h.at_contact f ⟨m.le,j.le⟩
  exact ⟨a*z,mul_nonneg h.pos m.le,mul_lt_of_lt_one_left m h.lt,
    s,l,floor_deriv m,(h.floor_line m).le⟩

theorem Slope.wedge_row (h : Slope q a) (b : Shaped B)
    (f : Covers (BelowDiag (inputDiagonal q)) B) (hx : UnitPt x) (hy : UnitPt y) (xy : x ≤ y) :
    wedge a x y ≤ B x y := by
  have g := (h.at_contact f hy).2
  have u := mul_nonneg h.pos hy.1
  have l := mul_le_of_le_one_left hy.1 h.lt.le
  have z := universal_floor h b f hy
  unfold floorD at z
  have j : 2*gammaSlope a*y ≤ B y y := le_trans
    (le_add_of_nonneg_right (mul_nonneg (by linarith [h.base.2]) (Real.rpow_nonneg hy.1 _))) z
  unfold wedge clipMargins
  rw [min_eq_left xy]
  rcases le_total x (a*y) with i|i
  · apply le_trans (min_le_left _ _)
    linarith only [b.lip_x hx.1 i (l.trans hy.2) hy,g]
  rcases hy.1.eq_or_lt with e|e
  · subst y
    apply le_trans (min_le_left _ _)
    linarith only [xy,b.nonneg hx zero_pt]
  apply le_trans (min_le_right _ _)
  have t := b.bend.1 hy.1 hy.2 u i xy hy.2
  unfold Chord at t
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (mul_lt_of_lt_one_left e h.lt))
  linarith only [t,mul_le_mul_of_nonneg_left g (sub_nonneg.mpr xy),
    mul_le_mul_of_nonneg_left j (sub_nonneg.mpr i),
    congrArg (fun r => (y-x)*y*r) h.gamma]

theorem Slope.wedge_lower (h : Slope q a) (b : Shaped B)
    (f : Covers (BelowDiag (inputDiagonal q)) B) : Under (wedge a) B := by
  intro x y hx hy
  rcases le_total x y with e|e
  · exact h.wedge_row b f hx hy e
  have c : Covers (BelowDiag (inputDiagonal q)) (transposeSheet B) :=
    fun _ v _ _ i j => f v.flip j i
  rw [show wedge a x y = wedge a y x by simp only [wedge,clipMargins,min_comm x y,add_comm x y]]
  exact h.wedge_row b.flip c hy hx e

theorem Slope.wedge_data (h : Slope q a) : TailData (wedge a) where
  surface := by
    intro r _
    have i := h.base.1
    have m : Surface r (fun x y => gammaSlope a*(x+y)) := by
      refine ⟨fun _ _ x0 _ y0 _ => mul_nonneg i (add_nonneg x0 y0),?_,?_,?_,?_⟩
      · intro u v _ _ uv _ _ _
        exact mul_le_mul_of_nonneg_left (add_le_add_left uv _) i
      · intro u v _ _ uv _ _ _
        exact mul_le_mul_of_nonneg_left (add_le_add_right uv _) i
      · constructor <;> intro _ _ _ _ _ _ _ _ _ _ <;> unfold Chord <;> linarith
      intro _ _ _ _ _ _ _ _ _ _
      unfold Mass
      linarith
    refine ⟨?_,?_,?_,m.bend.clip,m.clip_rect⟩
    · intro x y x0 xr y0 yr
      exact le_min (le_min x0 y0) (m.pos x0 xr y0 yr)
    · intro x y s k l u g j
      exact min_le_min (min_le_min l le_rfl) (m.mono_x k l u g j)
    intro x y s k l u g j
    exact min_le_min (min_le_min le_rfl l) (m.mono_y k l u g j)
  cap := fun _ _ _ _ => min_le_left _ _
  scale := by
    intro t x y i _ _
    simp only [wedge,clipMargins,mul_min_of_nonneg _ _ i.le,mul_add,mul_left_comm t (gammaSlope a)]

theorem Slope.wedge_near (h : Slope q a)
    (e : Tendsto (fun t => inputDiagonal q t/t) (𝓝[>] 0) (𝓝 a))
    (u : 0 < x) (v : 0 < y) (xy : x ≤ y) {ε : ℝ} (eps : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ⦃F⦄, BelowDiag (inputDiagonal q) F →
      F (t*x) (t*y) ≤ t*(wedge a x y+ε) := by
  have g := (e.comp (down_ray v)).eventually_lt tendsto_const_nhds
    (lt_add_of_pos_right a (div_pos eps v))
  filter_upwards [g,ray_unit u,ray_unit v,self_mem_nhdsWithin] with t m i j ht
  intro C f
  have p : 0 < t := ht
  have b : inputDiagonal q (t*y) / (t*y) < a+ε/y := m
  rw [div_lt_iff₀ (mul_pos p v)] at b
  have n := (f.1.mono_x i.1 (mul_le_mul_of_nonneg_left xy p.le) j.2 j).trans (f.2 j)
  have z : C (t*x) (t*y) ≤ t*(a*y+ε) := by
    apply n.trans
    convert b.le using 1
    field_simp
  simp only [wedge,clipMargins,min_eq_left xy]
  rcases le_total x (gammaSlope a*(x+y)) with l|l
  · rw [min_eq_left l]
    linarith only [f.1.le_x i j,mul_pos p eps]
  rw [min_eq_right l]
  apply z.trans
  apply mul_le_mul_of_nonneg_left _ p.le
  have k : a*y ≤ x := by
    linarith only [mul_le_mul_of_nonneg_right l (by linarith [h.pos] : 0 ≤ 1+a),
      congrArg (fun z => (x+y)*z) h.gamma]
  linarith only [congrArg (fun z => y*z) h.gamma, mul_le_mul_of_nonneg_left k h.base.1]

theorem Slope.ray_below (h : Slope q a)
    (e : Tendsto (fun t => inputDiagonal q t/t) (𝓝[>] 0) (𝓝 a)) :
    RayBelow (BelowDiag (inputDiagonal q)) (wedge a) := by
  intro x y ε i j u
  rcases le_total x y with d|d
  · exact h.wedge_near e i j d u
  rw [show wedge a x y = wedge a y x by simp only [wedge,clipMargins,min_comm x y,add_comm x y]]
  exact (h.wedge_near e j i d u).mono (fun _ l _ c => l c.flip)

theorem Tent.family (h : Tent q) : Family (BelowDiag (inputDiagonal q)) := by
  obtain ⟨F,i,_⟩ := h.upper_hit zero_pt
  exact ⟨⟨F,i⟩,fun _ e => e.1⟩

theorem convex_tail (h : Slope q a) (e : Tendsto (fun t => inputDiagonal q t/t) (𝓝[>] 0) (𝓝 a)) :
    HasTail (commonBound q) (wedge a) := by
  have i := h.ray_below e
  have f := h.tent.family
  have l := h.wedge_data
  have m := rate_modulus f l i
  have t := convex_ceiling h.tent
  have u := t.2.2 (fill_shaped l m) (fill_covers f m (rate_controls f l i))
  exact tail_squeeze l m (h.wedge_lower t.1 t.2.1)
    (fun _ _ hx hy => (u hx hy).trans (min_le_right _ _))

end CommonBounds
