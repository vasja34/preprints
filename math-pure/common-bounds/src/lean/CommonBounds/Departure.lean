module

public import CommonBounds.Matching

/-! # A strict diagonal departure and an off-diagonal discrepancy of quadratic size -/

@[expose] public section
noncomputable section
namespace CommonBounds

def SomeGap (B : Sheet) (e : ℝ) := ∃ x y, UnitPt x ∧ UnitPt y ∧ e ≤ excess B x y

theorem gap_reverse {B : Sheet} {e : ℝ} (t : SomeGap B e) : SomeGap (survivalTransform B) e := by
  obtain ⟨x,y,i,j,h⟩ := t
  exact ⟨1-x,1-y,i.reflect,j.reflect,by rw [excess_reflect i j]; exact h⟩

theorem quarter_slope {x : ℝ} (i : 1/4 ≤ x) (j : x ≤ 1) : 5/12 ≤ quadraticSlope x := by
  have z : quadraticSlope (1/4) = 5/12 := by
    unfold quadraticSlope piecewiseJoin
    rw [ite_eq_left (by norm_num),ite_eq_left le_rfl,root_exp_k]
    norm_num [expSlope]
  exact z.ge.trans (q_profile.inc (by norm_num) i j)

theorem tilt_le : tileRate ≤ 2/3 := by
  have u := exp_decreases (by norm_num : (1:ℝ)/4 ≤ 3/8)
  exact u.trans (by norm_num [expRate])

namespace Pulse
variable {p q : Pulse} {x y : ℝ}

def factor := tileRate/256

theorem factor_pos : 0 < factor := div_pos tilt_pos (by norm_num)

theorem Match.departure (h : p.Match q) (l : p.start < x) (a : x ≤ 3/8) :
    quadraticBound x x < p.law q x x := by
  have b := h.lo.base.trans_lt l
  have i : UnitPt x := ⟨by linarith,by linarith⟩
  have k := quarter_slope b.le i.2
  have d := q_arm.level i.1 a
  rw [quadraticContact,ite_eq_right b.not_ge] at d
  rw [h.law_low i i a le_rfl,global_arm i i a le_rfl,quadraticContact,ite_eq_right b.not_ge,
    max_eq_right (by linarith : (0:ℝ) ≤ x+1/4-x)]
  exact lt_min (by linarith) (by linarith only [d,h.lo.positive l a])

theorem Match.witness (h : p.Match q) (u : factor/32 ≤ p.half (1/2)) :
    SomeGap (p.law q) (factor*p.h^2/256) := by
  let t := 3/8-p.h/2
  have l : p.start < t := by unfold start t; linarith [h.lo.pos]
  have a : t ≤ 3/8 := by unfold t; linarith [h.lo.pos]
  have b := h.lo.base.trans_lt l
  have i : UnitPt t := ⟨by linarith,by linarith⟩
  have j : UnitPt (t+1/8) := ⟨by linarith,by linarith⟩
  have s : p.scale t = 1/2 := by
    unfold scale start t
    field_simp [h.lo.pos.ne']
    ring
  have w : p.h^2*(factor/32) ≤ p.extraK t := by
    rw [(h.lo.active l.le a).2,patchK,s]
    exact mul_le_mul_of_nonneg_left u (sq_nonneg _)
  have k := quarter_slope b.le i.2
  have d := q_arm.level i.1 a
  rw [quadraticContact,ite_eq_right b.not_ge] at d
  have e : t ≤ t+1/8 := by linarith
  refine ⟨t,t+1/8,i,j,le_sub_iff_add_le.mpr ?_⟩
  rw [h.law_low i j a e,global_arm i j a e,quadraticContact,ite_eq_right b.not_ge,
    max_eq_right (by linarith : (0:ℝ) ≤ t+1/4-(t+1/8))]
  have small : factor*p.h^2 ≤ 1 := by
    have v : factor ≤ 1 := by unfold factor; linarith only [tilt_le]
    have z := mul_le_mul_of_nonneg_right v (sq_nonneg p.h)
    nlinarith only [z,h.lo.pos,h.lo.small]
  exact le_min (by linarith only [small,k]) (by linarith only [w,d,h.lo.positive l a])

theorem Match.opposite (h : p.Match q) (u : factor/32 ≤ q.half (1/2)) :
    SomeGap (p.law q) (factor*q.h^2/256) := by
  obtain ⟨x,y,i,j,v⟩ := h.swap.witness u
  exact ⟨1-x,1-y,i.reflect,j.reflect,(h.swap.reverse i j) ▸ v⟩

end Pulse
end CommonBounds
