module

public import TwoThresholds.Repair
public import TwoThresholds.Slots

@[expose] public section
noncomputable section
namespace TwoThresholds


theorem perturbed_idempotent {R : Type*} [Ring R] (B Z : R) (b : B*B=B) :
    (B+Z)*(B+Z)-(B+Z)=B*Z+Z*(B+Z-1) := by
  rw [add_mul, mul_add, b, mul_sub, mul_one]
  abel

theorem forbidden (eps a b loss : ℝ)
    (rows : a ≤ 3*eps/8) (cols : b ≤ 3*eps/4)
    (step : loss ≤ 2*b+4*b+2*a+6*b+3*a) :
    loss ≤ 5*a+12*b ∧ loss ≤ 87*eps/8 := by
  constructor <;> linarith

theorem stable_price (t p u v x y loss : ℝ) (weight : 2*t ≤ p)
    (inside : 7*x-2*y ≤ 4*t)
    (drop : u-x ≤ loss) (other : y ≤ v) :
    7*u-2*v ≤ 2*p+7*loss := by linarith

theorem shadow (u v x y eta loss : ℝ)
    (base : 7*x-2*y ≤ 3/4+7*loss)
    (a : u-x ≤ eta/2) (b : y-v ≤ eta/2) :
    7*u-2*v ≤ 3/4+7*loss+9*eta/2 := by linarith

theorem necessity (l a eta loss u v theta : ℝ)
    (h : 2*a < l) (minus : u=(l*(1-theta)+(2*theta-1)*a)/4)
    (plus : v=1/2-(l-a)/4)
    (stable : 7*u-2*v ≤ 3/4+7*loss+9*eta/2) :
    (9*(l-a)-7-28*loss-18*eta)/(7*(l-2*a)) ≤ theta := by
  rw [div_le_iff₀ (by linarith : 0 < 7*(l-2*a))]
  linarith

theorem imperfect_window (f empty one odd eps : ℝ)
    (h : f ≤ 3/2+9*eps/2) (d : 1+2*empty ≤ f)
    (k : one ≤ odd) (q : odd ≤ 3*eps) :
    empty ≤ 1/4+9*eps/4 ∧ one ≤ 3*eps := by constructor <;> linarith

theorem moving_tail (eps z t a b e q u : ℝ)
    (full : 9*(a-z)+b ≤ 9/4)
    (positive : 0 ≤ b) (err : 0 ≤ eps)
    (miss : 2*(1-t)-2*e-q ≤ b)
    (empty : e ≤ 1/4+9*eps/4) (one : q ≤ 3*eps)
    (name : u = cap t) :
    a ≤ u+5*eps/6+z := by
  rw [name,cap]
  rcases le_total (3/4-t) 0 with h|h
  · rw [max_eq_right h];linarith
  · rw [max_eq_left h];linarith

theorem leader_deficit (a b theta t : ℝ) :
    t-((1-theta)*a+theta*b)/2-(t-a/2)=theta*(a-b)/2 := by ring

theorem smoothing (h q x a c : ℝ) (gap : c*q ≤ x-a)
    (width : 0 ≤ q) (small : h ≤ 2*c) : a+h*q/2 ≤ x := by
  linarith [mul_le_mul_of_nonneg_right small width]

end TwoThresholds
