module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic

@[expose] public section
namespace TwoBeacons

/-!
# Harmonic-Pair Floor and Cubic Energy Difference

Formalizes the algebraic 50% floor `max(|x|, |2*x^2 - 1|) ≥ 1/2` guaranteeing
that the harmonic pair `(s, 2*s)` of `Z_c` retains at least half the DC
amplitude, together with the sign-definite cubic collision-energy difference
`Δ_c = E_c - E_1 = 2 * λ_s * (2*r - 1 - 2*λ_r)` and its exact decoding identity.
-/

/-- Harmonic-pair floor: for every real `x`, either `|x| ≥ 1/2` or `|2*x^2 - 1| ≥ 1/2`. -/
theorem two_modes (x : ℝ) :
    (1 : ℝ) / 2 ≤ |x| ∨ 1 / 2 ≤ |2 * x ^ 2 - 1| := by
  by_cases h : (1 : ℝ) / 2 ≤ |x|
  · exact Or.inl h
  · right
    have h1 : |x| < 1 / 2 := lt_of_not_ge h
    have h2 := abs_lt.mp h1
    have h3 := neg_le_abs (2 * x ^ 2 - 1)
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt h2.2))
      (show 0 ≤ x + 1 / 2 by linarith [h2.1])]

/-- Cubic collision-energy difference identity `E_c - E_1 = 2 * λ_s * (2*r - 1 - 2*λ_r)`. -/
theorem cubic_difference (r s a b : ℤ) :
    (2 * r - 1 - 2 * a) * (2 * s - 1) - (2 * r - 1 - 2 * a) * (2 * s - 1 - 2 * b) =
      2 * b * (2 * r - 1 - 2 * a) := by ring

/-- Exact decoding of `r` from `Δ_c` when `λ_s^2 = 1`. -/
theorem cubic_decode (r a b : ℤ) (hb : b ^ 2 = 1) :
    b * (2 * b * (2 * r - 1 - 2 * a)) + 2 + 4 * a = 4 * r := by
  calc
    b * (2 * b * (2 * r - 1 - 2 * a)) + 2 + 4 * a
        = 2 * b ^ 2 * (2 * r - 1 - 2 * a) + 2 + 4 * a := by ring
    _ = 4 * r := by rw [hb]; ring

/-- Sign-definiteness of the cubic factor: for `r ≥ 2` and `λ_r ∈ {-1, 1}`, `0 < 2*r - 1 - 2*λ_r`. -/
theorem cubic_positive_factor (r a : ℤ) (hr : 2 ≤ r) (ha : a ^ 2 = 1) :
    0 < 2 * r - 1 - 2 * a := by
  have ha1 : a ≤ 1 := by nlinarith
  linarith

/-- Cross-product identity for linear combinations of factors. -/
theorem cross_identity (p q a b : ℤ) :
    (a * p + b * q) * (b * p + a * q) = a * b * (p + q) ^ 2 + (a - b) ^ 2 * (p * q) := by ring

/-- Offset sum and difference identities for `(2*p + q, p + 2*q)`. -/
theorem offset_identities (p q : ℤ) :
    (2 * p + q) + (p + 2 * q) = 3 * (p + q) ∧ (p + 2 * q) - (2 * p + q) = q - p := by
  constructor <;> ring

/-- Euler-totient sum identity `p*q + 1 - (p + q) = (p - 1)*(q - 1)`. -/
theorem totient_obstruction (p q : ℤ) :
    p * q + 1 - (p + q) = (p - 1) * (q - 1) := by ring

/-- First-order shift identity `(1 + n*(n + 1)) - (1 + n*t) = n*(n + 1 - t)`. -/
theorem derivative_identity (n t : ℤ) :
    (1 + n * (n + 1)) - (1 + n * t) = n * (n + 1 - t) := by ring

end TwoBeacons
