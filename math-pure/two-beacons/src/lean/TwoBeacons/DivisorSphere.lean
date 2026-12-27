module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace TwoBeacons

/-!
# Divisor Spheres and Continuous Two-Phase Coherence Threshold

The prime-power logarithm kernel `log gcd(a, b)` defines the Euclidean Gram
geometry of an absolute shtuka. Here we formalize the diameter sphere `[1, N]`,
its empty interior, the sharp `log 2` separation gap, the threshold indicator,
the orthogonal divisor projector, and the exact continuous two-phase coherence
half-width `η*(N) = (1/2) * log(1 + 1/N)`.
-/

noncomputable section

/-- Squared-radius excess `log d - log gcd(d, n)` outside the divisor sphere. -/
def excess (n d : ℕ) : ℝ := Real.log d - Real.log (Nat.gcd d n)

/-- Squared radius `(1/4) log n` of the sphere with diameter `[v(1), v(n)]`. -/
def radiusSq (n : ℕ) : ℝ := Real.log n / 4

/-- Squared Euclidean distance from `v(d)` to the midpoint `v(n)/2`. -/
def distSq (n d : ℕ) : ℝ := Real.log d + Real.log n / 4 - Real.log (Nat.gcd d n)

/-- Exact identity relating distance-squared excess to `excess n d`. -/
theorem excess_identity (n d : ℕ) : distSq n d - radiusSq n = excess n d := by
  unfold distSq radiusSq excess
  ring

/-- Every positive non-divisor `d` satisfies `2 * gcd(d, n) ≤ d`. -/
theorem miss (n d : ℕ) (hd : 0 < d) (h : ¬ d ∣ n) :
    2 * Nat.gcd d n ≤ d := by
  have ne : Nat.gcd d n ≠ d := fun e => h (Nat.gcd_eq_left_iff_dvd.mp e)
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left d n
  have h0 : k ≠ 0 := by
    intro he
    rw [he, mul_zero] at hk
    omega
  have h1 : k ≠ 1 := by
    intro he
    rw [he, mul_one] at hk
    exact ne hk.symm
  calc
    2 * Nat.gcd d n = Nat.gcd d n * 2 := Nat.mul_comm _ _
    _ ≤ Nat.gcd d n * k := Nat.mul_le_mul_left _ (by omega)
    _ = d := hk.symm

/-- Sharp contrast gap: every positive non-divisor lies at excess at least `log 2`. -/
theorem contrast (n d : ℕ) (hd : 0 < d) (h : ¬ d ∣ n) :
    Real.log 2 ≤ excess n d := by
  have hg : 0 < (Nat.gcd d n : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left n hd
  have hb : (2 : ℝ) * Nat.gcd d n ≤ d := by exact_mod_cast miss n d hd h
  have ht := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by norm_num) hg.ne'] at ht
  unfold excess
  linarith

/-- Divisor sphere characterization: `v(d)` lies on the diameter sphere iff `d ∣ n`. -/
theorem sphere (n d : ℕ) (hd : 0 < d) : distSq n d = radiusSq n ↔ d ∣ n := by
  rw [← sub_eq_zero, excess_identity]
  constructor
  · intro he
    by_contra hn
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith [contrast n d hd hn]
  · intro h
    unfold excess
    rw [Nat.gcd_eq_left h, sub_self]

/-- Empty interior: no positive integer lies strictly inside the divisor sphere. -/
theorem no_interior (n d : ℕ) (hd : 0 < d) : radiusSq n ≤ distSq n d := by
  by_cases h : d ∣ n
  · exact ((sphere n d hd).mpr h).ge
  · have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith [contrast n d hd h, excess_identity n d]

/-- Threshold criterion: `d < 2 * gcd(d, n)` iff `d ∣ n`. -/
theorem threshold (n d : ℕ) (hd : 0 < d) :
    d < 2 * Nat.gcd d n ↔ d ∣ n := by
  constructor
  · intro h
    by_contra he
    exact (Nat.not_lt.mpr (miss n d hd he)) h
  · intro h
    rw [Nat.gcd_eq_left h]
    omega

/-- Idempotence of the orthogonal divisor-subspace projector `gcd(·, n)`. -/
theorem projection (n d : ℕ) : Nat.gcd (Nat.gcd d n) n = Nat.gcd d n :=
  Nat.gcd_eq_left (Nat.gcd_dvd_right d n)

/-- Orthogonal decomposition identity along the diameter axis `[v(1), v(n)]`. -/
theorem axis_identity (l g d : ℝ) :
    (2 * g - l) ^ 2 + 4 * (d * l - g ^ 2) - l ^ 2 = 4 * l * (d - g) := by ring

/-- Moment recovery identity `((a + b)^2 - (a - b)^2) / 2 = 2*a*b`. -/
theorem lift_product (a b : ℝ) :
    ((a + b) ^ 2 - (a - b) ^ 2) / 2 = 2 * a * b := by ring

/-- Exact `ℓ∞`-to-`ℓ1` folding identity `max |u + v| |u - v| = |u| + |v|`. -/
theorem neighbors (u v : ℝ) :
    max |u + v| |u - v| = |u| + |v| := by
  simp only [abs_eq_max_neg]
  rcases le_total 0 u with a | a <;> rcases le_total 0 v with b | b <;>
    simp only [max_def] <;> split_ifs <;> linarith

/-- Continuous hyperbolic-arc separation law along `ξ±(θ) = L/2 ± θ`. -/
theorem width (θ a b l : ℝ) :
    max |θ + l / 2 - a| |-θ + l / 2 - b| = |θ - (a - b) / 2| + |(l - a - b) / 2| := by
  have h := neighbors (θ - (a - b) / 2) ((l - a - b) / 2)
  rw [← h, ← abs_neg (-θ + l / 2 - b)]
  congr 2 <;> ring

/-- Exact sharpness of the alien-free coherence half-width `η*(n) = (1/2) log(1 + 1/n)`:
every positive integer `m ≠ n` satisfies `log(1 + 1/n) ≤ |log(m / n)|`. -/
theorem critical_width_sharp (n m : ℕ) (hn : 2 ≤ n) (hm : 0 < m) (hne : m ≠ n) :
    Real.log (1 + 1 / (n : ℝ)) ≤ |Real.log ((m : ℝ) / n)| := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hm0 : (0 : ℝ) < m := by positivity
  have h1 : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (m : ℝ) ≤ (n : ℝ) - 1 := by
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      linarith
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hfrac : 1 + 1 / (n : ℝ) ≤ (n : ℝ) / m := by
      have hdiv1 : (n : ℝ) / ((n : ℝ) - 1) ≤ (n : ℝ) / m :=
        div_le_div_of_nonneg_left hn0.le hm0 hle
      have hdiv2 : 1 + 1 / (n : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := by
        rw [le_div_iff₀ hnm1]
        have : (1 + 1 / (n : ℝ)) * ((n : ℝ) - 1) = (n : ℝ) - 1 / (n : ℝ) := by
          field_simp
          ring
        rw [this]
        have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
        linarith
      linarith
    have hlog : Real.log (1 + 1 / (n : ℝ)) ≤ Real.log ((n : ℝ) / m) :=
      Real.log_le_log h1 hfrac
    have hneg : Real.log ((n : ℝ) / m) = -Real.log ((m : ℝ) / n) := by
      rw [Real.log_div hn0.ne' hm0.ne', Real.log_div hm0.ne' hn0.ne']
      ring
    rw [hneg] at hlog
    exact le_trans hlog (neg_le_abs _)
  · have hge : (n : ℝ) + 1 ≤ m := by
      have : n + 1 ≤ m := hgt
      exact_mod_cast this
    have hfrac : 1 + 1 / (n : ℝ) ≤ (m : ℝ) / n := by
      rw [show 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / n by field_simp]
      exact div_le_div_of_nonneg_right hge hn0.le
    have hlog : Real.log (1 + 1 / (n : ℝ)) ≤ Real.log ((m : ℝ) / n) :=
      Real.log_le_log h1 hfrac
    exact le_trans hlog (le_abs_self _)

/-- Algebraic shadow identity `(x + y)^2 - (x - y)^2 = 4*x*y`. -/
theorem shadow_identity (x y : ℝ) :
    (x + y) ^ 2 - (x - y) ^ 2 = 4 * x * y := by ring

/-- Algebraic split-energy identity `2*(a^2 + b^2) - (a + b)^2 = (a - b)^2`. -/
theorem split_energy (a b : ℝ) :
    2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 = (a - b) ^ 2 := by ring

end
end TwoBeacons
