module

public import CommonBounds.Local

/-! # The homogeneous profile based at the smaller coordinate -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

def angularTilt (r : ℝ) := (1-r)/(1+r)
def lowRay (r x y : ℝ) := x^r*(y+angularTilt r*x)
def lowLevel (a r b t : ℝ) := 2*gammaSlope a*t + 2*b/(1+r)*t^(1+r)
def lowSlope (a r b t : ℝ) := gammaSlope a+b*t^r
def lowRate (r b t : ℝ) := b*r*t^(r-1)
def lowSheet (a r b : ℝ) := affineSheet (lowLevel a r b) (lowSlope a r b)
def liftedLow (a r b R : ℝ) : Sheet := fun x y => lowSheet a r b x y + x*y/R

variable {q : ℝ → ℝ} {a b r R x y t u n c : ℝ} {C : Sheet}

theorem low_formula (g : 0 < r) (i : 0 < x) (j : x ≤ y) (a b : ℝ) :
    lowSheet a r b x y = gammaSlope a*(x+y)+b*lowRay r x y := by
  rw [lowSheet,fan_order j,lowLevel,lowSlope,lowRay,angularTilt,Real.rpow_add i,Real.rpow_one]
  field_simp
  ring

theorem low_shape (s : Slope q a) (g : 0 < r) (l : r < 1) (w : 0 ≤ b) :
    Profile 1 (lowLevel a r b) (lowSlope a r b) (lowRate r b) := by
  constructor
  · rw [lowLevel,Real.zero_rpow (by linarith : 1+r ≠ 0)]
    ring
  · simpa only [lowSlope, Real.zero_rpow g.ne',mul_zero,add_zero] using s.base.1
  · refine ⟨((continuous_id'.const_mul _).add
      ((Real.continuous_rpow_const (by linarith : 0 ≤ 1+r)).const_mul _)),?_⟩
    intro t i _
    have h := ((hasDerivAt_id' t).const_mul (2*gammaSlope a)).add
      ((Real.hasDerivAt_rpow_const (p:=1+r) (Or.inl i.ne')).const_mul (2*b/(1+r)))
    convert h using 1
    · rfl
    unfold lowSlope
    rw [add_sub_cancel_left]
    field_simp
  · refine ⟨continuous_const.add ((Real.continuous_rpow_const g.le).const_mul _),?_⟩
    intro t i _
    convert ((Real.hasDerivAt_rpow_const (p:=r) (Or.inl i.ne')).const_mul b).const_add
      (gammaSlope a) using 1
    · rfl
    unfold lowRate
    ring
  · intro t i _
    exact mul_nonneg (mul_nonneg w g.le) (Real.rpow_nonneg i.le _)
  intro t z i j _
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos i j (sub_nonpos.mpr l.le))
    (mul_nonneg w g.le)

theorem low_separate (s : Slope q a) (g : 0 < r) (l : r < 1) (w : 0 ≤ b) (R : ℝ) :
    Separate 0 1 (liftedLow a r b R) := by
  have h := (low_shape s g l w).surface.bend
  constructor
  · intro u i j x y z e t d m
    have v := h.1 i j e t d m
    unfold Chord at *
    unfold liftedLow lowSheet
    simp only [div_eq_mul_inv]
    linarith only [v]
  intro u i j x y z e t d m
  have v := h.2 i j e t d m
  unfold Chord at *
  unfold liftedLow lowSheet
  simp only [div_eq_mul_inv]
  linarith only [v]

theorem low_input (f : PowerData q a n c) (g : 0 < r) (l : r < 1) (w : 0 ≤ b)
    (m : 0 < R)
    (hits : ∀ ⦃t⦄, 0 < t → t ≤ R →
      inputDiagonal q t ≤ lowSheet a r b (inputDiagonal q t) t)
    (d : BelowDiag (inputDiagonal q) C) (i : UnitPt x) (j : UnitPt y) (e : x ≤ y) :
    C x y ≤ liftedLow a r b R x y := by
  have h := (low_shape f.slope g l w).surface
  have v : 0 ≤ lowSheet a r b x y := h.pos i.1 i.2 j.1 j.2
  unfold liftedLow
  rcases le_total R y with u|u
  · refine (d.1.le_x i j).trans (le_add_of_nonneg_of_le v ?_)
    exact (le_div_iff₀ m).mpr (mul_le_mul_of_nonneg_left u i.1)
  apply le_add_of_le_of_nonneg _ (div_nonneg (mul_nonneg i.1 j.1) m.le)
  rcases j.1.eq_or_lt with t|t
  · exact (d.1.le_y i j).trans (t.ge.trans v)
  have k := hits t u
  have p := f.tent.diag_bounds j
  rcases le_total (inputDiagonal q y) x with z|z
  · exact ((d.1.mono_x i.1 e j.2 j).trans (d.2 j)).trans
      (k.trans (h.mono_x p.1 z i.2 j.1 j.2))
  apply (d.1.le_x i j).trans
  rcases p.1.eq_or_lt with t0|t0
  · exact (z.trans t0.ge).trans v
  have chord := h.bend.1 j.1 j.2 le_rfl i.1 z (p.2.trans j.2)
  unfold Chord at chord
  apply le_of_mul_le_mul_left _ t0
  unfold lowSheet at *
  linarith only [chord,mul_le_mul_of_nonneg_left k i.1,
    mul_nonneg (sub_nonneg.mpr z) (h.pos le_rfl zero_le_one j.1 j.2)]

theorem low_upper (f : PowerData q a n c) (g : 0 < r) (l : r < 1) (w : 0 ≤ b)
    (hits : ∀ᶠ t in 𝓝[>] 0, inputDiagonal q t ≤ lowSheet a r b (inputDiagonal q t) t) :
    ∃ R : ℝ, 0 < R ∧ Under (commonBound q) (liftedLow a r b R) := by
  obtain ⟨z,j,p⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hits
  refine ⟨z,j,f.tent.least_separate.2.2 (low_separate f.slope g l w z) ?_⟩
  intro D d x y i m
  rcases le_total x y with e|e
  · exact low_input f g l w j (fun _ e a => p ⟨e,a⟩) d i m e
  rw [show liftedLow a r b z x y = liftedLow a r b z y x by
    unfold liftedLow lowSheet; rw [fan_sym,mul_comm x]]
  exact low_input f g l w j (fun _ e a => p ⟨e,a⟩) d.flip m i e

theorem forward_base (f : PowerData q a n c)
    (hits : ∀ᶠ t in 𝓝[>] 0, lowSheet a r b (inputDiagonal q t) t ≤ inputDiagonal q t) :
    ∃ T, 0 < T ∧ T ≤ 1 ∧
      ∀ ⦃x⦄, 0 < x → x ≤ T → ∃ u, x < u ∧ u ≤ 1 ∧ x ≤ commonBound q x u ∧
        x ≤ commonBound q u x ∧ lowLevel a r b x+(u-x)*lowSlope a r b x ≤ x := by
  obtain ⟨z,j,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (f.hits.and hits)
  have p := (h ⟨j,le_rfl⟩).1
  refine ⟨inputDiagonal q z,p.1,p.2.1.le.trans p.2.2.1,?_⟩
  intro t d k
  have d0 := f.tent.diag_zero
  have ct : ContinuousOn (inputDiagonal q) (Icc 0 z) :=
    continuous_id'.continuousOn.sub (f.tent.continuous.mono (Icc_subset_Icc_right p.2.2.1))
  obtain ⟨u,e,m⟩ := intermediate_value_Icc (show 0 ≤ z from le_of_lt j) ct
    (show t ∈ Icc (inputDiagonal q 0) (inputDiagonal q z) from ⟨d0.le.trans d.le,k⟩)
  have u0 : 0 < u := e.1.lt_of_ne fun o => by rw [← o,d0] at m; linarith
  obtain ⟨⟨_,v,z1,y,y'⟩,a1⟩ := h (show u ∈ Ioc 0 z from ⟨u0,e.2⟩)
  change lowSheet a r b (inputDiagonal q u) u ≤ inputDiagonal q u at a1
  rw [lowSheet,fan_order v.le] at a1
  rw [← m]
  exact ⟨u,v,z1,y,y',a1⟩

theorem forward_floor (f : PowerData q a n c) (g : 0 < r) (l : r < 1) (w : 0 ≤ b)
    (hits : ∀ᶠ t in 𝓝[>] 0, lowSheet a r b (inputDiagonal q t) t ≤ inputDiagonal q t) :
    ∃ T, 0 < T ∧ ∀ ⦃x y⦄, 0 < x → x ≤ T → x ≤ y → y ≤ 1 →
      min x (lowSheet a r b x y) ≤ commonBound q x y := by
  obtain ⟨z,j,z1,h⟩ := forward_base f hits
  have p := low_shape f.slope g l w
  have m := (convex_ceiling f.tent).1
  refine ⟨z,j,?_⟩
  intro t v i e s d
  have k : lowLevel a r b t ≤ commonBound q t t := by
    apply m.rising.compare (k:=lowSlope a r b) le_rfl i.le (e.trans z1)
      p.level.1 (by rw [p.zero,m.zeroLeft zero_pt])
    intro x u a
    obtain ⟨y,v,w,b1,b2,t0⟩ := h u (a.le.trans e)
    exact ⟨y,v,w,b1,b2,p.level.2 u (a.trans_le (e.trans z1)),t0⟩
  obtain ⟨u,v0,u1,b1,_,b2⟩ := h i e
  rcases le_total u v with a|a
  · exact (min_le_left _ _).trans (b1.trans (m.mono_y ⟨i.le,e.trans z1⟩ (i.trans v0).le a d))
  apply (min_le_right _ _).trans
  rw [lowSheet,fan_order s]
  have r1 := m.bend.2 i.le (e.trans z1) i.le s a u1
  unfold Chord at r1
  apply le_of_mul_le_mul_left _ (sub_pos.mpr v0)
  linarith only [r1,mul_le_mul_of_nonneg_left k (sub_nonneg.mpr a),
    mul_le_mul_of_nonneg_left (b2.trans b1) (sub_nonneg.mpr s)]

end CommonBounds
