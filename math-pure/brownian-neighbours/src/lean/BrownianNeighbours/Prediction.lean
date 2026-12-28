module

public import BrownianNeighbours.Heat
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
namespace BrownianNeighbours


def tilt (F : ℝ → ℝ) (x : ℝ) : ℝ := x + 1/2 - 1/(2*F x)
def slope (x l : ℝ) : ℝ := 1-l+l*(l-1/2)/x

theorem integral_ode {F : ℝ → ℝ} {x d : ℝ} (fx : 0 < F x)
    (e : 2*x*d = 1-(1+2*x)*F x) : tilt F x = -x*d/F x := by
  unfold tilt
  field_simp
  linarith

theorem tilt_derivative {F : ℝ → ℝ} {x d : ℝ} (xp : 0 < x) (fx : 0 < F x)
    (fd : HasDerivAt F d x) (e : 2*x*d = 1-(1+2*x)*F x) :
    HasDerivAt (tilt F) (slope x (tilt F x)) x := by
  have h := ((hasDerivAt_id' x).add_const (1/2:ℝ)).sub
    ((hasDerivAt_const x (1:ℝ)).div (fd.const_mul 2) (by positivity))
  have a : 1 - (0*(2*F x)-1*(2*d))/(2*F x)^2 = slope x (tilt F x) := by
    unfold slope
    rw [integral_ode fx e]
    field_simp
    nlinarith [congrArg (fun u : ℝ => d*u) e]
  rw [a] at h
  exact h

theorem low_slope {x l : ℝ} (h : 0 < l) (u : l < x) (v : l ≤ 1/2) :
    1/2 ≤ slope x l := by
  unfold slope
  have hx : 0 < x := lt_trans h u
  rw [add_comm (1-l), ← sub_le_iff_le_add, le_div_iff₀ hx]
  nlinarith

theorem middle_slope {x l : ℝ} (x0 : 0 < x) (a : 1/2 ≤ l) (b : l ≤ 1) :
    0 < slope x l := by
  unfold slope
  rw [add_comm (1-l), ← sub_lt_iff_lt_add, lt_div_iff₀ x0]
  rcases lt_or_eq_of_le b with c|c
  · nlinarith [mul_pos (sub_pos.mpr c) x0]
  rw [c]
  norm_num

theorem peak_curvature {L : ℝ → ℝ} {x : ℝ} (x0 : 0 < x)
    (stationary : HasDerivAt L 0 x) (high : 1 < L x) :
    ∃ d < (0:ℝ), HasDerivAt (fun y => slope y (L y)) d x := by
  have t := (hasDerivAt_const x (1:ℝ)).sub stationary
  have w := (stationary.mul (stationary.sub_const (1/2:ℝ))).div (hasDerivAt_id' x) x0.ne'
  refine ⟨_,?_, t.add w⟩
  simp only [mul_zero,zero_mul,zero_add,sub_zero,mul_one,zero_sub]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by linarith) (by linarith))) (by positivity)

def ratio (F : ℝ → ℝ) (c x : ℝ) := c * F (c^2*x) / F x

theorem ratio_derivative {F : ℝ → ℝ} {x c a b : ℝ} (xp : 0 < x) (fx : 0 < F x)
    (fp : 0 < F (c^2*x)) (dx : HasDerivAt F a x) (dc : HasDerivAt F b (c^2*x))
    (ex : 2*x*a = 1-(1+2*x)*F x) (ec : 2*(c^2*x)*b = 1-(1+2*(c^2*x))*F (c^2*x)) :
    HasDerivAt (ratio F c)
      (ratio F c x * ((tilt F x - tilt F (c^2*x))/x)) x := by
  have h := ((dc.comp x ((hasDerivAt_id' x).const_mul (c^2))).const_mul c).div dx fx.ne'
  have e : (c*(b*(c^2*1))*F x - c*F (c^2*x)*a)/(F x)^2 =
      ratio F c x * ((tilt F x - tilt F (c^2*x))/x) := by
    unfold ratio
    rw [integral_ode fx ex, integral_ode fp ec]
    field_simp
    ring
  rw [← e]
  exact h

theorem forward_bound {F : ℝ → ℝ} (d : AntitoneOn F (Set.Ici (0:ℝ)))
    {c x : ℝ} (c1 : 1 ≤ c) (x0 : 0 ≤ x) (f : 0 < F x) : ratio F c x ≤ c := by
  have u : x ≤ c^2*x := by nlinarith [mul_nonneg (by nlinarith : 0 ≤ c^2-1) x0]
  have h := d (show x ∈ Set.Ici (0:ℝ) from x0)
    (show c^2*x ∈ Set.Ici (0:ℝ) from x0.trans u) u
  exact (div_le_iff₀ f).mpr (mul_le_mul_of_nonneg_left h (by linarith))

theorem crossing_decreases {L : ℝ → ℝ} {m r : ℝ}
    (up : StrictMonoOn L (Set.Iic m)) (down : StrictAntiOn L (Set.Ici m)) (r0 : 0 < r) :
    StrictAntiOn (fun x => L x - L (r*x)) (Set.Icc m (m/r)) := by
  intro x hx y hy h
  have l := down hx.1 hy.1 h
  have w := up (show r*x ∈ Set.Iic m from by rw [Set.mem_Iic,mul_comm];exact (le_div_iff₀ r0).mp hx.2)
    (show r*y ∈ Set.Iic m from by rw [Set.mem_Iic,mul_comm];exact (le_div_iff₀ r0).mp hy.2)
    (mul_lt_mul_of_pos_left h r0)
  dsimp
  linarith

end BrownianNeighbours
