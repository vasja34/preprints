module

public import FlagResolution.Certificate

/-! # Comparing the three derivatives using two convex exponential sums -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open Estimates Real Set Filter Topology

def ratio (c w : ℝ) := exp (3*w)+c*exp (-5*w)

theorem convex_ratio {c : ℝ} (p : 0 ≤ c) : ConvexOn ℝ univ (ratio c) := by
  have f (t : ℝ) : ConvexOn ℝ univ (fun w => exp (t*w)) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b l r e
    simp only [smul_eq_mul]
    rw [show t*(a*x+b*y)=a*(t*x)+b*(t*y) by ring]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) l r e
  exact (f 3).add ((f (-5)).smul p)

def sq (x : ℝ) := x^2/2

theorem square {x y : ℝ} (h : 0 ≤ x) (t : x ≤ y) : sq x ≤ sq y := by unfold sq; nlinarith

theorem tilt (c h : ℝ) : φ (2*h)*ratio c (sq h) = φ h+c*φ (3*h) := by
  have e (a d : ℝ) (l : -(1/2:ℝ)*(2*h)^2 + a*sq h = -(1/2:ℝ)*(d*h)^2) :
      φ (2*h)*exp (a*sq h) = φ (d*h) := by
    unfold φ
    rw [mul_assoc,← exp_add,l]
  rw [ratio,mul_add,mul_left_comm (φ _) c,
    e 3 1 (by unfold sq; ring),e (-5) 3 (by unfold sq; ring),one_mul]

theorem span_change (a x : ℝ) : HasDerivAt (fun y => span (a*y)) (a*φ (a*x)) x := by
  have e := ((gaussian_deriv (a*x)).const_sub (1/2:ℝ)).comp x ((hasDerivAt_id' x).const_mul a)
  convert e using 1
  · rfl
  ring

theorem span_rate (x : ℝ) : HasDerivAt span (φ x) x := by
  simpa using span_change 1 x

theorem rise_rate (x : ℝ) :
    HasDerivAt rise (φ x*(3*exp (-(4*x^2))-2)) x := by
  have e : φ x*exp (-(4*x^2)) = φ (3*x) := by
    unfold φ
    rw [mul_assoc,← exp_add]
    ring_nf
  convert (span_change 3 x).sub ((span_rate x).const_mul 2) using 1
  · rfl
  linarith

theorem other_rate (x : ℝ) :
    HasDerivAt other (φ (2*x)*(ratio 6 (sq x)-6)) x := by
  convert (((span_change 3 x).const_mul 2).sub ((span_change 2 x).const_mul 3)).add
    (span_rate x) using 1
  · rfl
  linarith [tilt 6 x]

theorem difference_rate (x : ℝ) :
    HasDerivAt difference (3*φ (2*x)*(2-ratio 1 (sq x))) x := by
  convert ((span_change 3 x).sub ((span_rate x).const_mul 2)).sub
    (((span_change 3 x).const_mul 2).sub ((span_change 2 x).const_mul 3) |>.add
      (span_rate x)) using 1
  · rfl
  linarith [tilt 1 x]

theorem span_zero : span 0 = 0 := by simp [span,gaussian_half]
theorem rise_zero : rise 0 = 0 := by simp [rise,span_zero]
theorem other_zero : other 0 = 0 := by simp [other,span_zero]

theorem span_limit (a : ℝ) (v : 0 < a) :
    Tendsto (fun x => span (a*x)) atTop (𝓝 (1/2)) := by
  simpa [span] using (gaussian_zero.comp ((tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop v)).const_sub
    (1/2:ℝ)

theorem other_limit : Tendsto other atTop (𝓝 0) := by
  have t := (((span_limit 3 (by norm_num)).const_mul 2).sub
    ((span_limit 2 (by norm_num)).const_mul 3)).add (span_limit 1 (by norm_num))
  norm_num [other,Pi.add_apply,Pi.sub_apply,Function.comp_def] at t ⊢
  exact t

end FlagResolution.Window
