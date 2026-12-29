module

public import CommonBounds.QuadraticProfile

/-! # Whole-square solution with no symmetry hypothesis on the competing function -/

@[expose] public section
noncomputable section
namespace CommonBounds

def quadraticBound := joinedSheet (3/8) (5/8) quadraticLevel quadraticSlope quadraticLevel quadraticSlope

theorem q_other : Wing (1-5/8) (1-3/8) tileSlope tileRate quadraticContact quadraticLevel quadraticSlope quadraticRate := by
  convert q_wing using 1 <;> norm_num

theorem global_separate : LeastSeparate (BelowDiag squareCeiling) quadraticBound :=
  q_wing.least_separate q_other quad_gate quad_reverse

theorem global_least : LeastBound (BelowDiag squareCeiling) quadraticBound :=
  q_wing.least q_other quad_gate quad_reverse

theorem global_sym (x y : ℝ) : quadraticBound x y = quadraticBound y x :=
  roof_sym _ _ _ _ _ _ _ _

variable {x y : ℝ}

theorem global_arm (hx : UnitPt x) (hy : UnitPt y) (xa : x ≤ 3/8) (xy : x ≤ y) :
    quadraticBound x y = x-quadraticSlope x*max 0 (quadraticContact x-y) := by
  rw [quadraticBound,(q_wing.patch q_other).lo hx hy (.inl xa)]
  unfold clipMargins
  rw [min_eq_left xy,fan_order xy]
  have e := q_arm.level hx.1 xa
  have k := q_profile.pos hx.1 hx.2
  rcases le_total (quadraticContact x) y with l|l
  · rw [max_eq_left (sub_nonpos.mpr l),mul_zero,sub_zero]
    exact min_eq_left (by linarith only [e,mul_le_mul_of_nonneg_right l k])
  rw [max_eq_right (sub_nonneg.mpr l),min_eq_right
    (by linarith only [e,mul_le_mul_of_nonneg_right l k] :
      quadraticLevel x + (y-x)*quadraticSlope x ≤ x)]
  linarith only [e]

theorem global_other (hx : UnitPt x) (hy : UnitPt y) (yb : 5/8 ≤ y) :
    quadraticBound x y = x+y-1+quadraticBound (1-x) (1-y) := by
  have l : 1-y ≤ 3/8 := by linarith
  have p := q_wing.patch q_other
  unfold quadraticBound
  rw [p.hi hx hy (.inr (.inl yb)),p.lo hx.reflect hy.reflect (.inr (.inl l))]
  rfl

theorem global_centre (ax : 3/8 ≤ x) (xb : x ≤ 5/8) (ay : 3/8 ≤ y) (yb : y ≤ 5/8) :
    quadraticBound x y = tile (3/8) (5/8) tileSlope tileRate x y := by
  have hx : UnitPt x := ⟨by linarith,by linarith⟩
  have hy : UnitPt y := ⟨by linarith,by linarith⟩
  rw [quadraticBound,(q_wing.patch q_other).lo hx hy (.inr (.inr ⟨xb,yb⟩)),q_wing.on_tile ax xb ay yb]

theorem global_root (x0 : 0 ≤ x) (xh : x ≤ 1/4) (xy : x ≤ y) (y1 : y ≤ 1) :
    quadraticBound x y = min x (y*√x + x*√x/3-y*x/3) := by
  have xa : x ≤ 3/8 := by linarith
  rw [quadraticBound,(q_wing.patch q_other).lo ⟨x0,xy.trans y1⟩ ⟨x0.trans xy,y1⟩ (.inl xa)]
  unfold clipMargins
  rw [min_eq_left xy,fan_order xy]
  simp only [quadraticSlope,quadraticLevel,piecewiseJoin,xa,xh,↓reduceIte,rootLevel,rootSlope]
  congr 1
  ring

theorem global_square (x0 : 0 ≤ x) (xh : x ≤ 1/4) : quadraticBound x x = rootLevel x := by
  have u : UnitPt x := ⟨x0,by linarith⟩
  have xa : x ≤ 3/8 := by linarith
  rw [global_arm u u xa le_rfl,max_eq_right (sub_nonneg.mpr (reach_up x0 xa))]
  have v := q_arm.level x0 xa
  rw [show quadraticLevel x = rootLevel x from (ite_eq_left xa).trans (ite_eq_left xh)] at v
  linarith only [v]

theorem sixteenth_value : quadraticBound (1/16) (1/16) = 5/256 := by
  rw [global_square (by norm_num) (by norm_num),rootLevel,
    show √((1:ℝ)/16) = 1/4 from
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  norm_num

theorem centre_value : quadraticBound (1/2) (1/2) = 3/8 + 1/(96*Real.exp 1) := by
  rw [global_centre (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  unfold tile tileSlope expSlope tileRate expRate
  rw [show (-8:ℝ)*(3/8-1/4) = -1 by norm_num,Real.exp_neg]
  ring

theorem global_shortfall {D : Sheet} (d : Shaped D) {ε : ℝ} (h : 0 ≤ ε) :
    Within squareCeiling D ε ↔ ∀ ⦃x y⦄, UnitPt x → UnitPt y → quadraticBound x y ≤ D x y + ε :=
  global_least.tolerance (fun _ i => i.1) d h

end CommonBounds
