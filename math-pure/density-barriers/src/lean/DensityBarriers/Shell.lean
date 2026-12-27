module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace DensityBarriers

/-- Exact shell-index equivalence: `k ≤ floor(sqrt(delta / m^2))` iff `(m * k)^2 ≤ delta`. -/
theorem shell (delta m k : ℕ) (hm : 0 < m) :
    k ≤ Nat.sqrt (delta / (m * m)) ↔ (m * k) ^ 2 ≤ delta := by
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by positivity : 0 < m * m)]
  rw [show k * k * (m * m) = (m * k) ^ 2 by ring]

/-- Every shell index `k = floor(sqrt J)` encloses `J` in `[k^2, (k + 1)^2)`. -/
theorem interval (J k : ℕ) (e : Nat.sqrt J = k) :
    k ^ 2 ≤ J ∧ J < (k + 1) ^ 2 := by
  subst k
  simpa only [pow_two, Nat.succ_eq_add_one] using And.intro (Nat.sqrt_le J) (Nat.lt_succ_sqrt J)

/-- Width of shell `k` in the uniform grid `J` is the odd integer `2*k + 1`. -/
theorem width (k : ℕ) : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring

/-- Real conjugate gap identity `(q - p)^2 = (q + p - 2*z)*(q + p + 2*z)` when `z^2 = p*q`. -/
theorem gap_real (p q z : ℝ) (e : z ^ 2 = p * q) :
    (q - p) ^ 2 = (q + p - 2 * z) * (q + p + 2 * z) := by nlinarith

/-- Square-root coordinate identity `x^2 + y^2 - 2*x*y = (y - x)^2`. -/
theorem coordinate (x y : ℝ) :
    x ^ 2 + y ^ 2 - 2 * x * y = (y - x) ^ 2 := by ring

/-- Exact hyperbola secant identity: fixed `a^2 - c^2 = b^2 - d^2` links `(a - c) - (b - d)` to `b - a`. -/
theorem secant (a b c d : ℝ) (eq : a ^ 2 - c ^ 2 = b ^ 2 - d ^ 2) :
    ((a - c) - (b - d)) * (d + c) = (b - a) * ((a - c) + (b - d)) := by nlinarith

/-- Uniform square-root stability of `P(s) = s - sqrt(s^2 - N)` across the boundary `H`. -/
theorem stability (a b c d w z L B : ℝ)
    (eq : a ^ 2 - c ^ 2 = b ^ 2 - d ^ 2) (jump : b - a = (z - w) * (z + w))
    (length : 0 < d + c) (pos : 0 ≤ z - w) (pos2 : 0 ≤ z + w) (pos3 : 0 ≤ L)
    (bound : a - c + (b - d) ≤ L * B) (vert : B * (z + w) ≤ d + c) :
    (a - c) - (b - d) ≤ L * (z - w) := by
  apply le_of_mul_le_mul_right _ length
  rw [secant a b c d eq, jump]
  calc
    _ ≤ (z - w) * (z + w) * (L * B) := mul_le_mul_of_nonneg_left bound (mul_nonneg pos pos2)
    _ = L * (z - w) * (B * (z + w)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left vert (mul_nonneg pos3 pos)

/-- Difference-of-squares slope bound `y^2 - x^2 ≤ a * b`. -/
theorem slope (x y a b : ℝ) (p : 0 < x + y) (u : x + y ≤ b)
    (m : 0 ≤ a) (j : y - x ≤ a) :
    y ^ 2 - x ^ 2 ≤ a * b := by
  rw [show y ^ 2 - x ^ 2 = (y - x) * (x + y) by ring]
  exact mul_le_mul j u (le_of_lt p) m

/-- Congruence-class packing: elements `r ≥ q` with `q ≡ r [MOD m]` inside width `m * h` have at most `h + 1` positions. -/
theorem packed (q r m h : ℕ) (pos : 0 < m) (ord : q ≤ r)
    (same : q ≡ r [MOD m]) (width0 : r - q ≤ m * h) :
    ∃ z ≤ h, r = q + z * m := by
  rcases (Nat.modEq_iff_dvd' ord).mp same with ⟨z, hz⟩
  rw [hz] at width0
  exact ⟨z, Nat.le_of_mul_le_mul_left width0 pos, by rw [mul_comm z m]; omega⟩

/-- Monotone-strip width barrier: a nonincreasing predictor matching two rising values within `e` forces rise `d ≤ 2*e`. -/
theorem monotone_strip (x y d g h e : ℝ)
    (lo : g - e ≤ x) (hi : y ≤ h + e) (mono : h ≤ g)
    (rise : d ≤ y - x) : d ≤ 2 * e := by linarith

end DensityBarriers
