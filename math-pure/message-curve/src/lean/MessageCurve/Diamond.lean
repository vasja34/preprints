module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace MessageCurve

def headHeight (r t : ℝ) := if t ≤ r then r else (r+t)/2

def footHeight (r t : ℝ) := if t ≤ r then t else (r+t)/2

def charge (r t : ℝ) := headHeight r t ^ 2 + footHeight r t ^ 2

theorem ordered (r t : ℝ) : footHeight r t ≤ headHeight r t := by
  unfold headHeight footHeight
  split <;> linarith

theorem assemble (u v t : ℝ) (h : u ≤ v) :
    headHeight u t ≤ headHeight v t ∧ footHeight u t ≤ footHeight v t := by
  unfold headHeight footHeight
  split_ifs <;> constructor <;> linarith

theorem total (r t : ℝ) : headHeight r t + footHeight r t = r+t := by
  unfold headHeight footHeight
  split <;> ring

theorem tight (r t : ℝ) :
    r*headHeight r t + t*footHeight r t = charge r t := by
  unfold charge headHeight footHeight
  split <;> ring

theorem hinge (r t : ℝ) :
    2*charge r t = (r+t)^2 + (max (r-t) 0)^2 := by
  unfold charge headHeight footHeight
  split
  · rw [max_eq_left (by linarith : 0 ≤ r-t)]
    ring
  · rw [max_eq_right (by linarith : r-t ≤ 0)]
    ring

/-- Maximum when the old direction gets the larger height. -/
theorem old_axis (r t u v : ℝ) (ok : v ≤ u) :
    2*(r*u+t*v) - (u^2 + v^2) ≤ charge r t := by
  unfold charge headHeight footHeight
  split
  · nlinarith [sq_nonneg (r-u), sq_nonneg (t-v)]
  · have h : 0 ≤ (t-r)*(u-v) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (u-(r+t)/2),sq_nonneg (v-(r+t)/2)]

/-- Either added axis sees its weight t/2 on the first height. -/
theorem new_axis (r t u v : ℝ) (ok : v ≤ u) (pos : 0 ≤ r) :
    2*(t/2*u+(r+t/2)*v) - (u^2+v^2) ≤ charge r t := by
  have b : (r+t)^2/2 ≤ charge r t := by
    linarith [hinge r t, sq_nonneg (max (r-t) 0)]
  nlinarith [sq_nonneg (u-(r+t)/2),sq_nonneg (v-(r+t)/2),
    mul_nonneg pos (sub_nonneg.mpr ok)]

theorem cap (s a b c : ℝ) (ab : a+b ≤ s) (ac : a+c ≤ s) (bc : b+c ≤ s) :
    b+c ≤ min s (2*(s-a)) := le_min bc (by linarith)

theorem split_cost (s a b c t x y : ℝ) (ht : 0 ≤ t)
    (ab : a+b ≤ s) (ac : a+c ≤ s) (bc : b+c ≤ s)
    (mono : a ≤ s/2 → x ≤ y) :
    x + t/2*(b+c) ≤ if a ≤ s/2 then y+t*(s-s/2) else x+t*(s-a) := by
  split
  · next h => nlinarith [mono h, mul_le_mul_of_nonneg_left bc ht]
  · nlinarith [mul_le_mul_of_nonneg_left (cap s a b c ab ac bc |>.trans (min_le_right _ _)) ht]

end MessageCurve
