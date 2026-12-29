module

public import CommonBounds.Variation
public import CommonBounds.DiagonalLoss

/-! # Secant extrapolation at a diagonal cut and at the midpoint of an edge -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {B : Sheet} {x y z u t R : ℝ}

theorem uncapped_fan (i : 0 ≤ x) (a : x ≤ 3/8) (j : x ≤ y) (r : y ≤ quadraticContact x) :
    quadraticBound x y = rawFan x y := by
  have l : UnitPt x := ⟨i,by linarith⟩
  have m : UnitPt y := ⟨i.trans j,r.trans (q_arm.bound i a)⟩
  rw [global_arm l m a j,max_eq_right (sub_nonneg.mpr r),rawFan,fan_order j]
  linarith only [q_arm.level i a]

theorem SquareCover.extrapolate (h : SquareCover B) (i : 0 < z) (j : z < t) (a : t ≤ 3/8)
    (ty : t ≤ y) (v : y ≤ quadraticContact z) (w : y ≤ quadraticContact t)
    (tu : t ≤ u) (k : u ≤ 1) (d : 0 ≤ R) (r : R ≤ 1) (s : R^2 ≤ 2*z)
    (aff : quadraticBound u y = rawFan t y + (u-t)*rawGradient y t) :
    R^3*(t-z)*excess B u y ≤ R^3*(u-z)*excess B t y + 6*(u-t)*(y-z)*(t-z)^2 := by
  have t0 := i.trans j
  have m : UnitPt y := ⟨t0.le.trans ty,w.trans (q_arm.bound t0.le a)⟩
  have l : UnitPt z := ⟨i.le,by linarith⟩
  have low := h.above l m
  rw [uncapped_fan i.le (j.le.trans a) (j.le.trans ty) v] at low
  have c := h.1.bend.1 m.1 m.2 i.le j.le tu k
  unfold Chord at c
  have f := secant_loss i j a ty d r s
  have p := sub_nonneg.mpr tu
  unfold excess
  rw [aff,uncapped_fan t0.le a ty w]
  linear_combination R^3*c + R^3*(u-t)*low + (u-t)*f

theorem shifted_contact (i : 0 < z) (j : z < t) (a : t ≤ 3/8) (s : t ≤ 2*z) :
    t ≤ quadraticContact z := by
  unfold quadraticContact
  split
  · apply Real.le_sqrt_of_sq_le
    nlinarith only [a,s,i,j]
  linarith

theorem contact_size (i : 0 ≤ t) (a : t ≤ 3/8) : quadraticContact t-t ≤ √t := by
  unfold quadraticContact
  split
  · exact sub_le_self _ i
  rename_i e
  have v := Real.sqrt_le_sqrt (le_of_not_ge e)
  rw [sqrt_quarter] at v
  linarith

theorem SquareCover.diag_secant (h : SquareCover B) (i : 0 < z) (j : z < t) (a : t ≤ 3/8)
    (s : t ≤ 2*z) (tu : t ≤ u) (w : u ≤ quadraticContact t) :
    (√t)^3*(t-z)*excess B u t ≤ (√t)^3*(u-z)*excess B t t + 6*(u-t)*(t-z)^3 := by
  have l := (i.trans j).le
  have m := h.extrapolate i j a le_rfl (shifted_contact i j a s) (reach_up l a) tu
    (w.trans (q_arm.bound l a)) (Real.sqrt_nonneg t) (Real.sqrt_le_one.mpr (by linarith))
    ((Real.sq_sqrt l).le.trans s)
  have e : quadraticBound u t = rawFan t t + (u-t)*rawGradient t t := by
    rw [global_sym,uncapped_fan l a tu w]
    unfold rawFan rawGradient affineSlope
    rw [fan_order le_rfl,fan_order tu,ite_eq_left le_rfl]
    ring
  linear_combination m e

theorem edge_contact (i : 1/4 ≤ z) : 1/2 ≤ quadraticContact z := by
  unfold quadraticContact
  rcases i.eq_or_lt with e|e
  · subst z
    rw [ite_eq_left le_rfl,sqrt_quarter]
  rw [ite_eq_right e.not_ge]
  linarith

theorem edge_affine (k : InCore u) :
    quadraticBound u (1/2) = rawFan (3/8) (1/2) + (u-3/8)*rawGradient (1/2) (3/8) := by
  rw [global_centre k.1 k.2 (by norm_num) (by norm_num),rawFan,fan_order (by norm_num),
    rawGradient,affineSlope,ite_eq_left (by norm_num),q_wing.extendD le_rfl (by norm_num),
    q_wing.extendK le_rfl (by norm_num)]
  have p : quadraticRate (3/8) = tileRate := by
    unfold quadraticRate piecewiseJoin
    rw [ite_eq_left le_rfl,ite_eq_right (by norm_num)]
    rfl
  rw [p]
  unfold tile
  ring

theorem SquareCover.edge_secant (h : SquareCover B) (i : 1/4 ≤ z) (j : z < 3/8) (k : InCore u) :
    (3/8-z)*excess B u (1/2) ≤ (u-z)*excess B (3/8) (1/2) + 3*(3/8-z)^2 := by
  have d := h.extrapolate (by linarith : 0 < z) j le_rfl (by norm_num) (edge_contact i)
    (edge_contact (by norm_num)) k.1 k.unit.2 (R := 1/2)
    (by norm_num) (by norm_num) (by linarith) (edge_affine k)
  have r : (u-3/8)*(1/2-z) ≤ 1/16 := by
    have w : u-3/8 ≤ 1/4 := by linarith only [k.2]
    have v : 1/2-z ≤ 1/4 := by linarith
    exact (mul_le_mul w v (by linarith) (by norm_num)).trans (by norm_num)
  have n := mul_le_mul_of_nonneg_right r (sq_nonneg (3/8-z))
  linear_combination 8*d + 48*n

end CommonBounds
