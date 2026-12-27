module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace DensityBarriers

/-- Steinfeld--Zheng reconciliation: lifting `z` via inverse `r*z = 1 + (2*m)^2*i` preserves the extra factor `2*m^2 ∣ a - t`. -/
theorem lost_bit (z m h k r i a t : ℤ) (inv : r * z = 1 + (2 * m) ^ 2 * i)
    (center : 2 * t = z + 2 * m * h + (z + 2 * m * k))
    (lift : 2 * a = z + r * (z + 2 * m * h) * (z + 2 * m * k)) :
    2 * m ^ 2 ∣ a - t := by
  refine ⟨i * (2 * t - z) + r * h * k, ?_⟩
  have id : 2 * a - 2 * t = (r * z - 1) * (2 * t - z) + r * (2 * m) ^ 2 * h * k := by
    rw [lift, center]
    ring
  rw [inv] at id
  nlinarith only [id]

/-- Reduced discriminant layer update along shifts `t + s*m^2`. -/
theorem layers (n t m s e : ℤ) (base : t ^ 2 - n = m ^ 2 * e) :
    (t + s * m ^ 2) ^ 2 - n = m ^ 2 * (e + 2 * t * s + m ^ 2 * s ^ 2) := by
  nlinarith only [base]

/-- Twelve-shift periodicity modulo 24 of the reduced discriminant polynomial. -/
theorem layer_period (e t m s : ℤ) :
    (24 : ℤ) ∣ (e + 2 * t * (s + 12) + m ^ 2 * (s + 12) ^ 2) - (e + 2 * t * s + m ^ 2 * s ^ 2) := by
  exact ⟨t + m ^ 2 * (s + 6), by ring⟩

/-- Every integer coprime to 6 satisfies `24 ∣ y^2 - 1`. -/
theorem primitive (y : ℤ) (h : y % 2 ≠ 0) (g : y % 3 ≠ 0) : 24 ∣ y ^ 2 - 1 := by
  have z : y = 6 * (y / 6) + 1 ∨ y = 6 * (y / 6) + 5 := by omega
  generalize y / 6 = w at z
  have p : ∃ k : ℤ, w * w = w + 2 * k := by
    have f : w = 2 * (w / 2) ∨ w = 2 * (w / 2) + 1 := by omega
    generalize w / 2 = u at f
    rcases f with e | e
    · exact ⟨2 * u ^ 2 - u, by rw [e]; ring⟩
    · exact ⟨2 * u ^ 2 + u, by rw [e]; ring⟩
  obtain ⟨k, hk⟩ := p
  rcases z with e | e
  · exact ⟨2 * w + 3 * k, by rw [e]; nlinarith only [hk]⟩
  · exact ⟨4 * w + 3 * k + 1, by rw [e]; nlinarith only [hk]⟩

/-- Descending to a child modulus `m * k` preserves the 12-layer window invariant. -/
theorem move_to_child (t h m y k a : ℕ) (small : t < h + 12 * m ^ 2)
    (good : m ∣ y) (coef : 1 ≤ k) (child : k ∣ y / m) (base : a ≤ t) :
    m * k ∣ y ∧ t < h + 12 * (m * k) ^ 2 ∧ a ≤ t := by
  obtain ⟨u, hu⟩ := child
  have e : m * (k * u) = y := by rw [← hu, Nat.mul_div_cancel' good]
  have l : m ≤ m * k := by simpa only [mul_one] using Nat.mul_le_mul_left m coef
  exact ⟨⟨u, by rw [mul_assoc, e]⟩, by
    have f : m ^ 2 ≤ (m * k) ^ 2 := by simpa only [pow_two] using Nat.mul_self_le_mul_self l
    omega, base⟩

/-- Local uniqueness modulo 4 of the reduced-discriminant layer shift. -/
theorem unique4 :
    ∀ t m : Fin 4, ∀ a b : Fin 4,
    ((m.val % 2 = 0 ∧ t.val % 2 = 1) ∨ (m.val % 2 = 1 ∧
      (t.val + a.val) % 2 = 0 ∧ (t.val + b.val) % 2 = 0)) →
    ((2 * t.val * a.val + m.val ^ 2 * a.val ^ 2) % 8 =
     (2 * t.val * b.val + m.val ^ 2 * b.val ^ 2) % 8) →
    a = b := by decide

/-- Local uniqueness modulo 3 of the reduced-discriminant layer shift. -/
theorem unique3 :
    ∀ t m : Fin 3, ∀ a b : Fin 3,
    ((m.val = 0 ∧ t.val ≠ 0) ∨ (m.val ≠ 0 ∧
      (t.val + a.val) % 3 = 0 ∧ (t.val + b.val) % 3 = 0)) →
    ((2 * t.val * a.val + m.val ^ 2 * a.val ^ 2) % 3 =
     (2 * t.val * b.val + m.val ^ 2 * b.val ^ 2) % 3) →
    a = b := by decide

/-- CRT uniqueness across the 12 layers modulo 12 from residues modulo 4 and 3. -/
theorem one_of_twelve (a b : ℕ) (x : a < 12) (y : b < 12)
    (p : a % 4 = b % 4) (q : a % 3 = b % 3) : a = b := by omega

end DensityBarriers
