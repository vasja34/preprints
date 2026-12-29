module

public import CommonBounds.Extension

/-! # A uniform estimate for the rate down to the square-root singularity -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {x y z t R : ℝ}

theorem root_drop (i : 0 < x) (j : x ≤ y) (d : 0 ≤ R) (s : R^2 ≤ 2*x) :
    R^3*(rootRate x-rootRate y) ≤ 6*(y-x) := by
  have u := Real.sqrt_pos.mpr i
  have v := Real.sqrt_le_sqrt j
  have w := u.trans_le v
  have f := Real.sq_sqrt i.le
  have g := Real.sq_sqrt (i.le.trans j)
  have p : R ≤ 2*√x := by nlinarith only [f,s,u,d]
  have b : R^3 ≤ 4*x*√x := by
    nlinarith only [mul_le_mul s p d (show 0 ≤ 2*x by positivity)]
  have k : 2*√x*√y*(√x+√y) ≥ 4*x*√x := by
    calc
      _ ≥ 2*√x*√x*(√x+√x) := by gcongr
      _ = 4*x*√x := by linear_combination 4*√x*f
  have l : R^3*(rootRate x-rootRate y) ≤ y-x := by
    have c := mul_le_mul_of_nonneg_right (b.trans k) (sub_nonneg.mpr v)
    have e : y-x = (√x+√y)*(√y-√x) := by linear_combination f-g
    rw [e]
    unfold rootRate
    field_simp
    linear_combination 3*c
  linarith only [l,j]

theorem exp_drop (a : 1/4 ≤ x) (j : x ≤ y) (b : y ≤ 3/8) (d : 0 ≤ R) (v : R ≤ 1) :
    R^3*(expRate x-expRate y) ≤ 6*(y-x) := by
  rcases j.eq_or_lt with e|e
  · simp [e]
  obtain ⟨w,m,l⟩ := Pulse.rate_smooth.sec (by linarith) e (by linarith)
  have z : expRate w ≤ 2/3 := (exp_decreases (a.trans m.1.le)).trans (by norm_num [expRate])
  have g := mul_le_mul_of_nonneg_right z (sub_nonneg.mpr j)
  have k := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 3) d v) (sub_nonneg.mpr (exp_decreases j))
  linarith only [l,j,k,g]

theorem rate_drop (i : 0 < x) (j : x ≤ y) (b : y ≤ 3/8) (d : 0 ≤ R) (v : R ≤ 1)
    (s : R^2 ≤ 2*x) : R^3*(quadraticRate x-quadraticRate y) ≤ 6*(y-x) := by
  unfold quadraticRate piecewiseJoin
  rw [ite_eq_left (j.trans b),ite_eq_left b]
  by_cases g : y ≤ 1/4
  · rw [ite_eq_left g,ite_eq_left (j.trans g)]
    exact root_drop i j d s
  rw [ite_eq_right g]
  by_cases a : x ≤ 1/4
  · rw [ite_eq_left a]
    have h := root_drop i a d s
    rw [root_exp_p] at h
    linarith only [h,exp_drop (x := 1/4) le_rfl (le_of_not_ge g) b d v]
  rw [ite_eq_right a]
  exact exp_drop (le_of_not_ge a) j b d v

theorem slope_back (i : 0 < x) (j : x ≤ t) (b : t ≤ 3/8) :
    quadraticSlope x + (t-x)*quadraticRate t ≤ quadraticSlope t := by
  rcases j.eq_or_lt with e|e
  · simp [e]
  obtain ⟨w,m,l⟩ := q_smooth.sec i.le e (by linarith)
  have f := q_decreases (i.trans m.1) m.2.le
  linarith only [l,mul_le_mul_of_nonneg_right f (sub_nonneg.mpr j)]

def rawFan := affineSheet quadraticLevel quadraticSlope
def rawGradient := affineSlope quadraticSlope quadraticRate

theorem gradient_drop (i : 0 < x) (j : x ≤ t) (b : t ≤ 3/8) (m : t ≤ y)
    (d : 0 ≤ R) (v : R ≤ 1) (s : R^2 ≤ 2*x) :
    R^3*(rawGradient y x - rawGradient y t) ≤ 6*(y-x)*(t-x) := by
  have e := slope_back i j b
  have w := rate_drop i j b d v s
  unfold rawGradient affineSlope
  rw [ite_eq_left m,ite_eq_left (j.trans m)]
  have a := sub_nonneg.mpr (j.trans m)
  linear_combination R^3*e + (y-x)*w

theorem secant_loss (i : 0 < z) (j : z < t) (b : t ≤ 3/8) (m : t ≤ y)
    (d : 0 ≤ R) (v : R ≤ 1) (s : R^2 ≤ 2*z) :
    R^3*(rawFan t y-rawFan z y-(t-z)*rawGradient y t) ≤ 6*(y-z)*(t-z)^2 := by
  obtain ⟨x,u,e⟩ := (q_profile.smooth_fan y).sec i.le j (by linarith)
  change rawGradient y x * (t-z) = rawFan t y - rawFan z y at e
  have s' : R^2 ≤ 2*x := by linarith only [s,u.1]
  have l := gradient_drop (i.trans u.1) u.2.le b m d v s'
  have t0 := sub_nonneg.mpr j.le
  have w : 6*(y-x)*(t-x) ≤ 6*(y-z)*(t-z) := by
    have k := sub_nonneg.mpr (j.le.trans m)
    have n := sub_nonneg.mpr u.2.le
    gcongr <;> exact u.1.le
  rw [← e]
  linear_combination (t-z)*(l.trans w)

end CommonBounds
