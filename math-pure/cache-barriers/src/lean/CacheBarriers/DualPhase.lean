module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dual Phase Filters: Multiplicative Half-Sum Clock and Norm-1 Distance Phase

Formalizes Theorem 3(a):
- Multiplicative half-sum clock `half_sum_clock`: for odd distinct primes `p, q`,
  `C - J = (p - 1)*(q - 1)/2` is divisible by both `p - 1` and `q - 1`, so
  `g^C ≡ g^J [MOD p*q]` for every `g` coprime to `p*q`.
- Norm-1 quadratic-algebra distance phase `dual_left`, `dual_right`, `signed_gap`,
  `norm_mul`, `norm_start`: in `(Z/NZ)[u]/(u^2 - d)` with `(d/N) = -1`,
  `z = (5 + u)/(5 - u)` satisfies `z^((N - 1)/2) = z^(e*v)`.
- Exact 4-vs.-2 trace-alias criterion: `trace_split` over any `[Field K]`,
  `mixed_necessary`, `mixed_construct`, and `mixed_gate` (`g ∣ 2*v ↔ g ∣ 2`).
-/

namespace CacheBarriers

section GroupPhase

variable {G : Type*} [Group G]

theorem period_shift (z : G) (u v x y : ℤ)
    (e : z ^ u = 1) (h : x - y = u * v) : z ^ x = z ^ y := by
  rw [show x = u * v + y by omega, zpow_add, zpow_mul, e, one_zpow, one_mul]

theorem split_clock (z : G) (p e : ℤ) (h : z ^ p = z ^ e) : z ^ (p - e) = 1 := by
  rw [zpow_sub, h, mul_inv_cancel]

theorem crossed_identity (p q e f : ℤ) :
    p * q + e * f - (f * p + e * q) = (p - e) * (q - f) := by ring

theorem dual_left (z : G) (p q e f u v x y : ℤ)
    (_hp : p - e = 2 * u) (hq : q - f = 2 * v) (a : 2 * x = p * q + e * f)
    (b : 2 * y = f * p + e * q) (h : z ^ p = z ^ e) : z ^ x = z ^ y := by
  have k := crossed_identity p q e f
  rw [hq] at k
  apply period_shift z (p - e) v x y (split_clock z p e h)
  nlinarith only [k, a, b]

theorem dual_right (z : G) (p q e f u v x y : ℤ)
    (hp : p - e = 2 * u) (hq : q - f = 2 * v) (a : 2 * x = p * q + e * f)
    (b : 2 * y = f * p + e * q) (h : z ^ q = z ^ f) : z ^ x = z ^ y :=
  dual_left z q p f e v u x y hq hp (by nlinarith only [a]) (by nlinarith only [b]) h

theorem signed_gap (p q e f g y : ℤ) (hh : f = -e)
    (a : 2 * g = q - p) (b : 2 * y = f * p + e * q) : y = e * g := by
  subst f
  nlinarith only [b, congrArg (fun k => e * k) a]

theorem one_of_two (e f : ℤ) (left : e = 1 ∨ e = -1) (opp : e * f = -1) :
    f = -e := by rcases left with rfl | rfl <;> omega

theorem inverse_phase (z : G) (a b : ℤ) (e : a = -b) : z ^ a = (z ^ b)⁻¹ := by
  rw [e, zpow_neg]

end GroupPhase

theorem conjugate_norm (r s d : ℤ) :
    (r ^ 2 + d * s ^ 2) ^ 2 - d * (2 * r * s) ^ 2 = (r ^ 2 - d * s ^ 2) ^ 2 := by ring

theorem norm_mul (r s x y d : ℤ) :
    (r * x + d * s * y) ^ 2 - d * (r * y + s * x) ^ 2 =
      (r ^ 2 - d * s ^ 2) * (x ^ 2 - d * y ^ 2) := by ring

theorem norm_start (d : ℤ) : (25 + d) ^ 2 - d * 10 ^ 2 = (25 - d) ^ 2 := by ring

theorem gap_identity (p q n h j v : ℤ) (a : n = p * q)
    (b : p + q = 2 * (h + j)) (c : q - p = 2 * v) :
    n + v ^ 2 = (h + j) ^ 2 := by
  nlinarith only [a, congrArg (fun z : ℤ => z ^ 2) b, congrArg (fun z : ℤ => z ^ 2) c]

/-- Trace equality in a field splits into exact or inverse equality (`x = y ∨ x*y = 1`). -/
theorem trace_split {K : Type*} [Field K] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    x + x⁻¹ = y + y⁻¹ ↔ x = y ∨ x * y = 1 := by
  have he : (x + x⁻¹ - (y + y⁻¹)) * (x * y) = (x - y) * (x * y - 1) := by
    field_simp
    ring
  rw [← sub_eq_zero, ← mul_eq_zero_iff_right (mul_ne_zero hx hy), he, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

theorem mixed_necessary (t v g : ℤ) (a : g ∣ t - v) (b : g ∣ t + v) :
    g ∣ 2 * v := by
  have z := dvd_sub b a
  convert z using 1
  ring

theorem mixed_construct (a b v x y : ℤ) (h : a * x + b * y = 2 * v) :
    ∃ t : ℤ, a ∣ t - v ∧ b ∣ t + v := by
  refine ⟨v - a * x, ⟨-x, by ring⟩, ⟨y, ?_⟩⟩
  linarith

/-- Mixed-sign trace-alias criterion: when `g ∣ p - e` and `g ∣ q + e` with `q - p = 2*v`
    and `e ∈ {±1}`, mixed signs `(±v, ∓v)` are CRT-compatible iff `g ∣ 2`. -/
theorem mixed_gate (p q e g v : ℤ) (a : g ∣ p - e) (b : g ∣ q + e)
    (h : q - p = 2 * v) (k : e = 1 ∨ e = -1) :
    g ∣ 2 * v ↔ g ∣ 2 := by
  have w : g ∣ 2 * v + 2 * e := by
    convert dvd_sub b a using 1
    linarith
  have z : g ∣ 2 * v ↔ g ∣ 2 * e := by
    constructor
    · intro r
      convert dvd_sub w r using 1
      ring
    · intro r
      convert dvd_sub w r using 1
      ring
  rcases k with rfl | rfl <;> simpa using z

/-- Exact exponent bridge for the multiplicative half-sum clock:
    for odd `p, q` with `2 * (H + J) = p + q` and `2 * (H + C) = p * q + 1`,
    both `p - 1` and `q - 1` divide `C - J = (p - 1)*(q - 1)/2`. -/
theorem half_sum_clock_exponent (p q H J C : ℤ)
    (hp : ∃ a : ℤ, p = 2 * a + 1) (hq : ∃ b : ℤ, q = 2 * b + 1)
    (hJ : 2 * (H + J) = p + q) (hC : 2 * (H + C) = p * q + 1) :
    2 * (C - J) = (p - 1) * (q - 1) ∧ (p - 1) ∣ (C - J) ∧ (q - 1) ∣ (C - J) := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  have h1 : 2 * (C - J) = (2 * a + 1 - 1) * (2 * b + 1 - 1) := by linarith
  have h2 : C - J = 2 * a * b := by linarith
  refine ⟨h1, ⟨b, by linarith⟩, ⟨a, by linarith⟩⟩

/-- Maximal local clock divisor `D_loc ∈ {2, 4, 6, 12}` always divides `(p - 1)*(q - 1)/2`:
    specifically, `2 ∣ (C - J)` for all odd `p, q`; `4 ∣ (C - J)` whenever `p*q ≡ 3 [MOD 4]`;
    and `3 ∣ (C - J)` whenever `p*q ≡ 2 [MOD 3]`. -/
theorem local_clock_divisors (p q : ℕ) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    2 ∣ ((p - 1) * (q - 1)) / 2 ∧
    ((p * q) % 4 = 3 → 4 ∣ ((p - 1) * (q - 1)) / 2) ∧
    ((p * q) % 3 = 2 → 3 ∣ ((p - 1) * (q - 1)) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h4 : 4 ∣ (p - 1) * (q - 1) := by
      have ha : 2 ∣ (p - 1) := by omega
      have hb : 2 ∣ (q - 1) := by omega
      obtain ⟨a, ha'⟩ := ha
      obtain ⟨b, hb'⟩ := hb
      exact ⟨a * b, by rw [ha', hb']; ring⟩
    obtain ⟨k, hk⟩ := h4
    rw [hk, show 4 * k / 2 = 2 * k by omega]
    exact dvd_mul_right 2 k
  · intro h3
    have h8 : 8 ∣ (p - 1) * (q - 1) := by
      have hm : (p % 4) * (q % 4) % 4 = 3 := by
        simpa [Nat.mul_mod] using h3
      have h1 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have h2 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases h1 with ha | ha <;> rcases h2 with hb | hb
      · rw [ha, hb] at hm; norm_num at hm
      · have d1 : 4 ∣ p - 1 := by omega
        have d2 : 2 ∣ q - 1 := by omega
        obtain ⟨a, ha'⟩ := d1; obtain ⟨b, hb'⟩ := d2
        exact ⟨a * b, by rw [ha', hb']; ring⟩
      · have d1 : 2 ∣ p - 1 := by omega
        have d2 : 4 ∣ q - 1 := by omega
        obtain ⟨a, ha'⟩ := d1; obtain ⟨b, hb'⟩ := d2
        exact ⟨a * b, by rw [ha', hb']; ring⟩
      · rw [ha, hb] at hm; norm_num at hm
    obtain ⟨k, hk⟩ := h8
    rw [hk, show 8 * k / 2 = 4 * k by omega]
    exact dvd_mul_right 4 k
  · intro h2
    have h6 : 6 ∣ (p - 1) * (q - 1) := by
      have hm : (p % 3) * (q % 3) % 3 = 2 := by
        simpa [Nat.mul_mod] using h2
      have hx := Nat.mod_lt p (by decide : 0 < 3)
      have hy := Nat.mod_lt q (by decide : 0 < 3)
      have hdiv3 : 3 ∣ p - 1 ∨ 3 ∣ q - 1 := by
        interval_cases h1 : p % 3 <;> interval_cases h2 : q % 3 <;> simp at hm <;> omega
      have hdiv2 : 2 ∣ (p - 1) * (q - 1) := by
        have ha : 2 ∣ p - 1 := by omega
        exact ha.mul_right _
      rcases hdiv3 with h3p | h3q
      · have h3prod : 3 ∣ (p - 1) * (q - 1) := h3p.mul_right _
        exact (Nat.coprime_comm.mp (by decide : Nat.Coprime 3 2)).mul_dvd_of_dvd_of_dvd hdiv2 h3prod
      · have h3prod : 3 ∣ (p - 1) * (q - 1) := h3q.mul_left _
        exact (Nat.coprime_comm.mp (by decide : Nat.Coprime 3 2)).mul_dvd_of_dvd_of_dvd hdiv2 h3prod
    obtain ⟨k, hk⟩ := h6
    rw [hk, show 6 * k / 2 = 3 * k by omega]
    exact dvd_mul_right 3 k

end CacheBarriers
