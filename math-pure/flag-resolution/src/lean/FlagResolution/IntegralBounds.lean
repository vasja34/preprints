module

public import FlagResolution.Brackets

/-! # Integrating the upper and lower polynomials -/

@[expose] public section
noncomputable section
namespace FlagResolution.Estimates
open Real Set

theorem increment {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x)
    (h : ∀ x > 0, 0 ≤ g x) {x : ℝ} (a : 0 < x) : f 0 ≤ f x := by
  obtain ⟨t,⟨l,_⟩,e⟩ := exists_hasDerivAt_eq_slope f g a
    (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => d x)
  have k := h t l
  rw [e,sub_zero] at k
  have w := (le_div_iff₀ a).mp k
  linarith

theorem even {x : ℝ} (a : 0 < x) (n : ℕ) : exp (-x) ≤ poly (2*n) x := by
  have e := increment (derivative (2*n)) (fun t _ => by rw [pow_mul]; positivity) a
  rw [exp_zero,poly_zero,one_mul] at e
  rwa [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm]

theorem odd {x : ℝ} (a : 0 < x) (n : ℕ) : poly (2*n+1) x ≤ exp (-x) := by
  have e := increment (f := fun t => -(exp t*poly (2*n+1) t))
    (g := fun t => -(exp t * (-t)^(2*n+1)/(2*n+1).factorial))
    (fun t => (derivative (2*n+1) t).neg) (fun t h => by
      rw [pow_succ,pow_mul,mul_neg,mul_neg,neg_div,neg_neg]
      positivity) a
  rw [exp_zero,poly_zero,one_mul,neg_le_neg_iff] at e
  rwa [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]

def span (x : ℝ) := 1/2-Q x

theorem span_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => c₀ * primitive n y + Q y)
      (c₀*(poly n (x^2/2)-exp (-(x^2/2)))) x := by
  convert ((primitive_deriv n x).const_mul c₀).add (gaussian_deriv x) using 1
  unfold φ
  ring_nf

theorem span_bounds {x : ℝ} (a : 0 < x) (n : ℕ) :
    c₀*primitive (2*n+1) x ≤ span x ∧ span x ≤ c₀*primitive (2*n) x := by
  have t := increment (span_deriv (2*n)) (fun t h =>
    mul_nonneg c_pos.le (sub_nonneg.mpr (even (by positivity) _))) a
  have l := increment (f := fun t => -(c₀ * primitive (2*n+1) t + Q t))
    (g := fun t => -(c₀ * (poly (2*n+1) (t^2/2)-exp (-(t^2/2)))))
    (fun t => (span_deriv (2*n+1) t).neg)
    (fun t h => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos c_pos.le
      (sub_nonpos.mpr (odd (by positivity) _)))) a
  rw [primitive_zero,gaussian_half] at t l
  unfold span
  constructor <;> linarith

end FlagResolution.Estimates
