module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Basic

@[expose] public section
namespace TwoBeacons

/-!
# Two Beacons on Frequency One, Folding Law, Bernoulli Kernels, and Idempotent

Formalizes the telescoping triangular-wave folding law on odd residue classes,
exact factor recovery on fixed frequency `k = 1` from only the two earliest
support points `(u, v = r - u)`, the parity rounding radius, the non-smallness
lower bound `δ_1^2 ≥ r + 16*c` for `r > 16*c`, the quadratic and quartic
Bernoulli kernels selecting the opposite branch `s`, and the quadratic-ring
splitting idempotent `e^2 ≡ e (mod r*s)`.
-/

open Finset

/-- Opposite pair cancellation inside an odd residue class of the triangular kernel `K_N`. -/
theorem opposite (n r j u : ℤ) :
    (n - 4 * (j * r + u)) + (n - 4 * (j * r - u)) = 2 * n - 8 * j * r := by ring

/-- Closed-form sum of the `m` symmetric pairs in a class of odd size `2*m + 1`. -/
theorem paired_sum (n r : ℤ) (m : ℕ) :
    (∑ i ∈ range m, (2 * n - 8 * ((i : ℤ) + 1) * r)) =
      2 * (m : ℤ) * n - 4 * r * m * ((m : ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Exact telescoping law for one residue class modulo `r`:
`∑_{j=0}^{2m} K_{(2m+1)r}(u + j*r) = K_r(u) = r - 4*u`. -/
theorem one_class (n r u : ℤ) (m : ℕ) (h : n = (2 * (m : ℤ) + 1) * r) :
    n - 4 * u + (∑ i ∈ range m, (2 * n - 8 * ((i : ℤ) + 1) * r)) = r - 4 * u := by
  rw [paired_sum, h]
  ring

/-- Folding law at `k = 2` in the branch `4*u ≤ r`: `2*|r - 4*u| - (r - 8*u) = r`. -/
theorem small_fold (r u : ℤ) (h : 4 * u ≤ r) :
    2 * |r - 4 * u| - (r - 4 * (2 * u)) = r := by
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  ring

/-- Folding law at `k = 2` in the branch `r ≤ 4*u`: `2*|r - 4*u| - (r - 4*(r - 2*u)) = r`. -/
theorem big_fold (r u : ℤ) (h : r ≤ 4 * u) :
    2 * |r - 4 * u| - (r - 4 * (r - 2 * u)) = r := by
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  ring

/-- Exact divisibility of `A(1)^2 - 64*c` by `r` when `u^2 ≡ c (mod r)`. -/
theorem root_code (r u c z : ℤ) (h : u ^ 2 - c = r * z) :
    (2 * (r - 4 * u)) ^ 2 - 64 * c = r * (4 * r - 32 * u + 64 * z) := by
  calc
    (2 * (r - 4 * u)) ^ 2 - 64 * c = r * (4 * r - 32 * u) + 64 * (u ^ 2 - c) := by ring
    _ = r * (4 * r - 32 * u + 64 * z) := by rw [h]; ring

/-- Triangular-wave two-harmonic floor: `max(|x|, |2*|x| - 1|) ≥ 1/3`. -/
theorem two_samples (x : ℝ) :
    (1 : ℝ) / 3 ≤ |x| ∨ (1 : ℝ) / 3 ≤ |2 * |x| - 1| := by
  by_cases h : (1 : ℝ) / 3 ≤ |x|
  · exact Or.inl h
  · right
    linarith [neg_le_abs (2 * |x| - 1)]

/-- Shifted conic identity `(r - 1)*(s + 1) = r*s - 1 + r - s`. -/
theorem shifted_conic (n r s : ℤ) (h : n = r * s) :
    (r - 1) * (s + 1) = n - 1 + r - s := by rw [h]; ring

/-- Quadratic-ring norm identity `(1 + c)^2 - 4*c = (1 - c)^2`. -/
theorem norm_identity (c : ℤ) : (1 + c) ^ 2 - 4 * c = (1 - c) ^ 2 := by ring

/-- Earliest-pair ordering: `u < r - u < i*r + u` and `r - u ≤ i*r + (r - u)` for all `i ≥ 1`. -/
theorem first_pair (u r i : ℤ) (hu : 0 < u) (hr : 2 * u < r) (hi : 1 ≤ i) :
    u < r - u ∧ r - u < i * r + u ∧ r - u ≤ i * r + (r - u) := by
  have h : 0 ≤ (i - 1) * r := mul_nonneg (by linarith) (by linarith)
  constructor
  · linarith
  constructor <;> linarith

/-- Two-beacon identity: `A(1) = 2*(v - 3*u) = 2*(r - 4*u)` depends only on `(u, v = r - u)`. -/
theorem sample (u v r : ℤ) (h : v = r - u) :
    2 * (v - 3 * u) = 2 * (r - 4 * u) := by rw [h]; ring

/-- Direct two-beacon witness identity without mentioning `r` explicitly. -/
theorem witness (u v c z : ℤ) (h : u ^ 2 - c = (u + v) * z) :
    (2 * (v - 3 * u)) ^ 2 - 64 * c = (u + v) * (4 * (u + v) - 32 * u + 64 * z) := by
  calc
    (2 * (v - 3 * u)) ^ 2 - 64 * c = (u + v) * (4 * (u + v) - 32 * u) + 64 * (u ^ 2 - c) := by ring
    _ = (u + v) * (4 * (u + v) - 32 * u + 64 * z) := by rw [h]; ring

/-- Congruence grid for `A(1)`: whenever `r` is odd, `2*(r - 4*u) ≡ 2 (mod 4)`. -/
theorem two_beacon_parity (r u : ℤ) (hr : ∃ k : ℤ, r = 2 * k + 1) :
    2 * (r - 4 * u) % 4 = 2 := by
  rcases hr with ⟨k, rfl⟩
  omega

/-- Non-smallness bound for the first-frequency half-amplitude `δ_1 = |r - 4*u|`:
whenever `r > 16*c > 0`, `r ∣ δ_1^2 - 16*c`, and `δ_1^2 ≠ 16*c`, we have `δ_1^2 ≥ r + 16*c`. -/
theorem non_small_signal (r u c : ℤ) (hc : 0 < c) (hr : 16 * c < r)
    (hdiv : r ∣ (r - 4 * u) ^ 2 - 16 * c) (hne : (r - 4 * u) ^ 2 ≠ 16 * c) :
    r + 16 * c ≤ (r - 4 * u) ^ 2 := by
  rcases hdiv with ⟨k, hk⟩
  have hsq : 0 ≤ (r - 4 * u) ^ 2 := sq_nonneg _
  have hrpos : 0 < r := by linarith
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    exact hne (sub_eq_zero.mp hk)
  have hkpos : 1 ≤ k := by
    by_contra hlt
    have hle : k ≤ -1 := by omega
    have hmul : r * k ≤ -r := by nlinarith
    linarith
  nlinarith

/-- Quadratic Bernoulli kernel `K_N^(2)(t) = 6*t^2 - 6*N*t + N^2`. -/
def quadKernel (n t : ℤ) : ℤ := 6 * t ^ 2 - 6 * n * t + n ^ 2

/-- Quartic Bernoulli kernel `K_N^(4)(t) = 30*t^2*(t - N)^2 - N^4`. -/
def quarticKernel (n t : ℤ) : ℤ := 30 * t ^ 2 * (t - n) ^ 2 - n ^ 4

/-- Telescoping antiderivative for `quadKernel` along an arithmetic progression of step `r`. -/
def quadAntideriv (n r u j : ℤ) : ℤ :=
  2 * r ^ 2 * j * (j - 1) * (j - 2) +
    (3 * r ^ 2 + 6 * u * r - 3 * n * r) * j * (j - 1) + quadKernel n u * j

/-- Finite-difference step identity for `quadAntideriv`. -/
theorem quad_step (n r u j : ℤ) :
    quadAntideriv n r u (j + 1) - quadAntideriv n r u j = quadKernel n (u + j * r) := by
  unfold quadAntideriv quadKernel
  ring

/-- Prefix sum of `quadKernel` along an arithmetic progression. -/
theorem quad_prefix_sum (n r u : ℤ) (m : ℕ) :
    (∑ j ∈ range m, quadKernel n (u + (j : ℤ) * r)) = quadAntideriv n r u m := by
  induction m with
  | zero => simp [quadAntideriv]
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, ← quad_step]
    ring

/-- Bernoulli multiplication law for `K_N^(2)` over one full class modulo `r`. -/
theorem class_sum_quad (r u : ℤ) (s : ℕ) :
    (∑ j ∈ range s, quadKernel (r * s) (u + (j : ℤ) * r)) = (s : ℤ) * quadKernel r u := by
  rw [quad_prefix_sum]
  unfold quadAntideriv quadKernel
  ring

/-- Sum of `K_N^(2)` over both conjugate classes `±u (mod r)` equals `2*s*K_r^(2)(u)`. -/
theorem two_classes_quad (r u : ℤ) (s : ℕ) :
    (∑ j ∈ range s, quadKernel (r * s) (u + (j : ℤ) * r)) +
    (∑ j ∈ range s, quadKernel (r * s) ((r - u) + (j : ℤ) * r)) =
      2 * (s : ℤ) * quadKernel r u := by
  rw [class_sum_quad, class_sum_quad]
  unfold quadKernel
  ring

/-- Quadratic Bernoulli branch selection: `S_2 ≡ 12*s*c (mod r*s)`, isolating `s = gcd(S_2, N)`. -/
theorem quadratic_code (r u s c z : ℤ) (h : u ^ 2 - c = r * z) :
    2 * s * quadKernel r u - 12 * s * c = (r * s) * (12 * z - 12 * u + 2 * r) := by
  unfold quadKernel
  calc
    2 * s * (6 * u ^ 2 - 6 * r * u + r ^ 2) - 12 * s * c
        = 12 * s * (u ^ 2 - c) + r * s * (-12 * u + 2 * r) := by ring
    _ = (r * s) * (12 * z - 12 * u + 2 * r) := by rw [h]; ring

/-- Quartic Bernoulli branch selection: `S_4 ≡ 60*s*c^2 (mod r*s)`, isolating `s` for `r ≠ 5`. -/
theorem quartic_code (r u s c z : ℤ) (h : u ^ 2 - c = r * z) :
    2 * s * quarticKernel r u - 60 * s * c ^ 2 =
      (r * s) * (60 * z * (u ^ 2 + c) - 120 * u ^ 3 + 60 * r * u ^ 2 - 2 * r ^ 3) := by
  unfold quarticKernel
  calc
    2 * s * (30 * u ^ 2 * (u - r) ^ 2 - r ^ 4) - 60 * s * c ^ 2
        = 60 * s * (u ^ 2 - c) * (u ^ 2 + c) +
            (r * s) * (-120 * u ^ 3 + 60 * r * u ^ 2 - 2 * r ^ 3) := by ring
    _ = (r * s) * (60 * z * (u ^ 2 + c) - 120 * u ^ 3 + 60 * r * u ^ 2 - 2 * r ^ 3) := by
          rw [h]; ring

/-- Quadratic-ring splitting idempotent: `e ≡ 0 (mod r)` and `e ≡ 1 (mod s)` imply `e^2 ≡ e (mod r*s)`. -/
theorem idempotent (r s e a b : ℤ) (ha : e = r * a) (hb : e - 1 = s * b) :
    e ^ 2 - e = (r * s) * (a * b) := by
  calc
    e ^ 2 - e = e * (e - 1) := by ring
    _ = e * (s * b) := by rw [hb]
    _ = (r * s) * (a * b) := by rw [ha]; ring

/-- Interval-strip equivalence for two-axis sum coordinates. -/
theorem strip_bounds (l m w i j : ℤ) :
    (l ≤ l - m + i + j ∧ l - m + i + j ≤ l + w) ↔
      (m - i ≤ j ∧ j ≤ m + w - i) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- Scaled two-axis strip equivalence for CRT sum filtering. -/
theorem filter_bounds (a b l w i j : ℤ) :
    (l ≤ l - a * b + b * i + a * j ∧ l - a * b + b * i + a * j ≤ l + w) ↔
      (a * b - b * i ≤ a * j ∧ a * j ≤ a * b + w - b * i) := by
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith

end TwoBeacons
