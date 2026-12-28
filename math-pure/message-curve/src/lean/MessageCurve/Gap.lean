module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace MessageCurve

theorem operator_gap (u : ℝ) :
    4*(2+u^3)^2 - 3*(1+u^2)^3 - 12 = (u-1)^4*(u^2+4*u+1) := by
  ring

theorem cube_bound (u : ℝ) (pos : 0 ≤ u) :
    ((1+u^2)^3)/12 + 1/3 ≤ ((2+u^3)/3)^2 := by
  have h : 0 ≤ (u-1)^4*(u^2+4*u+1) := by positivity
  linarith [operator_gap u]

def discrepancy (i c t d : ℝ) := 2*t*(i-c) - t^2*d

theorem cancel (i c d e : ℝ) :
    2*discrepancy i c (1/2) e - discrepancy i c 1 d = d-e/2 := by
  unfold discrepancy
  ring

theorem two_readings (i c d e h : ℝ) (hh : 0 < h)
    (one : i/2 ≤ d) (half : e ≤ i-i^2/h) :
    i^2/(6*h) ≤ max |discrepancy i c (1/2) e| |discrepancy i c 1 d| := by
  set x := discrepancy i c (1/2) e
  set y := discrepancy i c 1 d
  have eq : 2*x-y=d-e/2 := cancel i c d e
  have r : i^2/(6*h) = i^2/h/6 := by field_simp
  rw [r]
  linarith [le_max_left |x| |y|,le_max_right |x| |y|,le_abs_self x,neg_le_abs y]

theorem force (i c t d e : ℝ) (eq : discrepancy i c t e = 0)
    (unit : discrepancy i c 1 d = 0) (ht : 0 < t) : d = t*e := by
  unfold discrepancy at eq unit
  apply mul_left_cancel₀ (ne_of_gt ht)
  nlinarith [congrArg (fun z => t*z) unit]

end MessageCurve
