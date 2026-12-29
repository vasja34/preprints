module

public import CommonBounds.Identify

/-! # Transfer of a diagonal error back to all preceding cuts -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {B : Sheet} {x y t : ℝ}

theorem lower_diagonal (i : UnitPt t) (a : t ≤ 3/8) : quadraticBound t t = quadraticLevel t := by
  rw [global_arm i i a le_rfl,max_eq_right (sub_nonneg.mpr (reach_up i.1 a))]
  linarith only [q_arm.level i.1 a]

theorem SquareCover.late_diag (h : SquareCover B) (u : 1/4 ≤ t) (a : t ≤ 3/8) :
    excess B t t ≤ 4*excess B (3/8) (3/8) := by
  have e : 0 < t := by linarith
  have i : UnitPt t := ⟨e.le,by linarith⟩
  have w : ∀ ⦃x⦄, t ≤ x → x ≤ 3/8 → 1/4 ≤ quadraticContact x-x := by
    intro x l _
    unfold quadraticContact
    rcases (u.trans l).eq_or_lt with r|r
    · subst x
      rw [ite_eq_left le_rfl,sqrt_quarter]
      norm_num
    rw [ite_eq_right r.not_ge]
    linarith
  have z := q_arm.propagate h.1 (quad_gate.meets h.2) e a le_rfl (by norm_num) w
  have f : 1/4 ≤ Real.exp (2*(t-3/8)/(1/4)) := by
    have k := Real.add_one_le_exp (-(1/2))
    have q : (1:ℝ)/4 ≤ Real.exp (-(1/2)) * Real.exp (-(1/2)) := by nlinarith only [k]
    rw [← Real.exp_add] at q
    exact q.trans (Real.exp_le_exp.mpr (by linarith))
  have v := h.excess_nonneg i i
  unfold excess at v ⊢
  rw [lower_diagonal i a] at v
  rw [lower_diagonal i a,lower_value]
  linarith only [z,mul_le_mul_of_nonneg_left f v]

theorem root_weight (i : 0 < x) :
    HasDerivAt (fun t : ℝ => (1-√t)^4) (-2*(1-√x)^3/√x) x := by
  convert ((Real.hasDerivAt_sqrt i.ne').const_sub 1).pow 4 using 1
  norm_num
  ring

theorem SquareCover.early_diag (h : SquareCover B) (u : 0 ≤ t) (a : t ≤ 1/4) :
    excess B t t ≤ 16*excess B (1/4) (1/4) := by
  have i : UnitPt t := ⟨u,by linarith⟩
  have j : UnitPt (1/4) := by constructor <;> norm_num
  let e := excess B t t
  let F : ℝ → ℝ := fun x => quadraticLevel x + e * (1-√x)^4
  have ct : Continuous F := q_level.1.add (continuous_const.mul (by fun_prop))
  have start : F t ≤ B t t := by
    have f := pow_le_one₀ (sub_nonneg.mpr (Real.sqrt_le_one.mpr i.2))
      (sub_le_self 1 (Real.sqrt_nonneg t)) (n := 4)
    have s : 0 ≤ e := h.excess_nonneg i i
    have k := mul_le_mul_of_nonneg_left f s
    have g : e = B t t - quadraticLevel t := by
      unfold e excess
      rw [lower_diagonal i (by linarith)]
    unfold F
    linarith only [k,g]
  have cmp : F (1/4) ≤ B (1/4) (1/4) := by
    refine h.1.rising.compare (k := fun x => quadraticSlope x - e*(1-√x)^3/√x)
      u a j.2 ct start ?_
    intro x l b
    have xp := u.trans_lt l
    have xr : x < 3/8 := by linarith
    obtain ⟨v,w⟩ := quad_gate.meets h.2 xp.le xr.le
    refine ⟨quadraticContact x,reach_start xp xr.le,q_arm.bound xp.le xr.le,v,w,?_,?_⟩
    · convert (q_arm.smooth.2 xp xr).add ((root_weight xp).const_mul e) using 1
      ring
    have d := q_arm.level xp.le xr.le
    have z : (quadraticContact x - x)*(e*(1-√x)^3/√x) = e*(1-√x)^4 := by
      rw [quadraticContact,ite_eq_left b.le]
      field_simp [Real.sqrt_pos.mpr xp]
      linear_combination e*(1-√x)^3*Real.sq_sqrt xp.le
    unfold F
    linarith only [z,d]
  change e ≤ 16*(B (1/4) (1/4)-quadraticBound (1/4) (1/4))
  rw [lower_diagonal j (by norm_num)]
  unfold F at cmp
  rw [sqrt_quarter] at cmp
  linarith only [cmp]

theorem SquareCover.propagation (h : SquareCover B) (u : 0 ≤ t) (a : t ≤ 3/8) :
    excess B t t ≤ 64*excess B (3/8) (3/8) := by
  rcases le_total t (1/4) with z|z
  · linarith only [h.early_diag u z,h.late_diag le_rfl (by norm_num)]
  have i : UnitPt (3/8) := by constructor <;> norm_num
  linarith only [h.late_diag z a,h.excess_nonneg i i]

end CommonBounds
