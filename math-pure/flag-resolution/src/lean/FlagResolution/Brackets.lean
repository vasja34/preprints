module

public import FlagResolution.Gaussian

/-! # Alternating polynomials for the unnormalized normal density -/

@[expose] public section
noncomputable section
namespace FlagResolution.Estimates
open Real MeasureTheory Set

def poly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => poly n x + (-x)^(n+1) / (n+1).factorial

def primitive : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => primitive n x + ((-(1/2:ℝ))^(n+1) /
      ((n+1).factorial*(2*(n:ℝ)+3))) * x^(2*n+3)

theorem poly_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (poly n) ((-x)^n/(n.factorial:ℝ)-poly n x) x := by
  induction n with
  | zero => simpa [poly] using hasDerivAt_const x (1:ℝ)
  | succ n ih =>
    have d := ih.add ((((hasDerivAt_id' x).neg).pow (n+1)).div_const ((n+1).factorial:ℝ))
    rw [show poly (n+1) = fun x => poly n x + (-x)^(n+1) / (n+1).factorial by rfl]
    convert d using 1
    simp only [Pi.neg_apply]
    rw [Nat.factorial_succ,Nat.succ_sub_one]
    have s : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
    push_cast
    field_simp
    ring

theorem primitive_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (primitive n) (poly n (x^2/2)) x := by
  induction n with
  | zero => exact hasDerivAt_id' x
  | succ n ih =>
    have d := ih.add (((hasDerivAt_id' x).pow (2*n+3)).const_mul
      ((-(1/2:ℝ))^(n+1) / ((n+1).factorial*(2*(n:ℝ)+3))))
    convert d using 1
    · rfl
    rw [poly,show 2*n+3-1=2*(n+1) by omega,pow_mul]
    have s : 0 < ((n+1).factorial:ℝ) := by exact_mod_cast (n+1).factorial_pos
    push_cast
    rw [show -(x^2/2) = -(1/2:ℝ)*x^2 by ring,mul_pow]
    field_simp

theorem derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => exp y * poly n y) (exp x * (-x)^n / n.factorial) x := by
  convert (Real.hasDerivAt_exp x).mul (poly_deriv n x) using 1
  ring

theorem poly_zero (n : ℕ) : poly n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [poly,ih]

theorem primitive_zero (n : ℕ) : primitive n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [primitive,ih]

end FlagResolution.Estimates
