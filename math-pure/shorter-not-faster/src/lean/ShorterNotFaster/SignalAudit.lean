module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring

/-!
# Projective ECM collapse, Selberg moments, Schemmel curvature, and band saturation

Formalizes the algebraic audit identities behind projective signal extraction:
* GCD split/collision laws, group mirror laws, and unnormalized Montgomery `xadd` collapse and persistence
* Selberg second-moment identities and even-gap uniqueness
* Schemmel coprime-run counts `A(p, q, k) = (p - k)(q - k)`, uniform curvature `Δ² A = 2`,
  two-scale differences, and band-product saturation over distinct residue fields `K × L`
-/

@[expose] public section

namespace ShorterNotFaster

theorem gcd_split (p q f : ℕ) (hq : q.Prime) (hp : p ∣ f) (hf : ¬ q ∣ f) :
    Nat.gcd (p * q) f = p := by
  obtain ⟨v, rfl⟩ := hp
  have hv : ¬ q ∣ v := fun h => hf (dvd_mul_of_dvd_right h p)
  have hc : q.Coprime v := hq.coprime_iff_not_dvd.mpr hv
  rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]

theorem gcd_both (p q f : ℕ) (h : p * q ∣ f) : Nat.gcd (p * q) f = p * q :=
  Nat.gcd_eq_left h

theorem gcd_no_hit (p q f : ℕ) (hp : p.Coprime f) (hq : q.Coprime f) :
    Nat.gcd (p * q) f = 1 :=
  (hp.mul_left hq).gcd_eq_one

theorem common_clock (p q : ℤ) :
    (p * q) ^ 2 - 1 = (p - 1) * (p + 1) * q ^ 2 + (q ^ 2 - 1) := by
  ring

section GroupMirror

variable {G : Type} [AddCommGroup G]

theorem smul_exchange (a b : ℕ) (P : G) : a • b • P = b • a • P := by
  rw [← mul_smul, ← mul_smul, Nat.mul_comm]

theorem mirror_plus (i j : ℕ) (Q : G) :
    (i + j) • Q = 0 ↔ i • Q = -(j • Q) := by
  rw [add_smul, eq_neg_iff_add_eq_zero]

theorem mirror_minus (i j : ℕ) (Q : G) (h : j ≤ i) :
    (i - j) • Q = 0 ↔ i • Q = j • Q := by
  rw [sub_nsmul Q h, ← sub_eq_add_neg, sub_eq_zero]

theorem residual_order (d k : ℕ) (R : G) (h : (2 * d) • R = 0) :
    (2 * d) • k • R = 0 := by
  rw [smul_exchange, h, smul_zero]

theorem double_bound (d k B : ℕ) (hd : d < k) (hk : k ≤ B) :
    2 * d < 2 * B := by
  omega

end GroupMirror

section MontgomeryCollapse

variable {K : Type} [CommRing K]

/-- Unnormalized Montgomery differential addition `xADD(x:z, u:v; dx:dz)`. -/
def xadd (x z u v dx dz : K) : K × K :=
  (dz * (x * u - z * v) ^ 2, dx * (x * v - z * u) ^ 2)

theorem collapsed_o (x z u v dx : K) (h : x * v = z * u) :
    xadd x z u v dx 0 = (0, 0) := by
  simp [xadd, h]

theorem collapsed_t (x z u v dz : K) (h : x * u = z * v) :
    xadd x z u v 0 dz = (0, 0) := by
  simp [xadd, h]

theorem xadd_persists (u v dx dz : K) :
    xadd 0 0 u v dx dz = (0, 0) := by
  simp [xadd]

theorem collapsed_diff (x z u v : K) :
    xadd x z u v 0 0 = (0, 0) := by
  simp [xadd]

theorem nonzero_product {F : Type} [Field F] (x z u v : F) :
    x * v - z * u = 0 ↔ x * v = z * u :=
  sub_eq_zero

end MontgomeryCollapse

section MomentAndSchemmel

variable {K : Type} [CommRing K]

theorem selberg_moment (a c : K) : (a + c) ^ 2 - a ^ 2 - c ^ 2 = 2 * a * c := by
  ring

theorem moment_direction (a c : K) : (a + c) ^ 2 - 2 * (2 * a * c) = (c - a) ^ 2 := by
  ring

theorem moment_difference (a c x y : K) (h : a + c = x + y) :
    (c - a) ^ 2 - (y - x) ^ 2 = 4 * (x * y - a * c) := by
  rw [← moment_direction, ← moment_direction, h]
  ring

theorem even_gap (a c : ℤ) (h : -2 < 2 * a - 2 * c) (k : 2 * a - 2 * c < 2) : a = c := by
  omega

/-- Schemmel coprime-run count `(p - k)(q - k)` for semiprime factors `p, q` and run length `k`. -/
def schemmelCount (p q k : K) : K := (p - k) * (q - k)

/-- Split-mass complement `k (p + q - 2k)` hitting exactly one factor of `p * q`. -/
def splitMass (p q k : K) : K := k * (p + q - 2 * k)

theorem read_trace (p q k : K) :
    p * q + k ^ 2 - schemmelCount p q k = k * (p + q) := by
  unfold schemmelCount
  ring

theorem schemmel_curvature (p q k : K) :
    schemmelCount p q (k - 1) - 2 * schemmelCount p q k + schemmelCount p q (k + 1) = 2 := by
  unfold schemmelCount
  ring

theorem schemmel_edge (p q : K) : schemmelCount p q (p - 1) = q - p + 1 := by
  unfold schemmelCount
  ring

theorem schemmel_outcomes (p q k : K) :
    schemmelCount p q k + splitMass p q k + k ^ 2 = p * q := by
  unfold schemmelCount splitMass
  ring

theorem best_gap (p q k : K) :
    (p + q) ^ 2 - 8 * splitMass p q k = (p + q - 4 * k) ^ 2 := by
  unfold splitMass
  ring

theorem two_scales (p q k l : K) :
    schemmelCount p q k - schemmelCount p q l = (l - k) * (p + q - k - l) := by
  unfold schemmelCount
  ring

theorem scale_determinant (x y z w left right : K) :
    x * left * (w * right) - y * right * (z * left) = (x * w - y * z) * (left * right) := by
  ring

theorem pair_distance (a b p q : K) :
    (a * p + b * q) ^ 2 - (a * p - b * q) ^ 2 = 4 * (a * b) * (p * q) := by
  ring

theorem blind_shift (u L t : K) :
    (L - 2 * u ^ 2 * t ^ 2) - (L - u ^ 2) = u ^ 2 * (1 - 2 * t ^ 2) := by
  ring

theorem zero_support {F : Type} [Field F] (D x y : F) (h : D ≠ 0 → (x = 0 ↔ y = 0)) :
    D * x = 0 ↔ D = 0 ∨ y = 0 := by
  by_cases hz : D = 0
  · simp [hz]
  · simp [hz, h hz]

/-- Band saturation over distinct residue fields `K × L` (matching `𝔽_p × 𝔽_q`):
multiplying two individually nonzero branch hits annihilates both branches simultaneously. -/
theorem block_memory {K L : Type} [Field K] [Field L] (a b : K × L)
    (ha : a.1 = 0) (hb : b.2 = 0) (hx : a.2 ≠ 0) (hy : b.1 ≠ 0) :
    (a.1 * b.1, a.2 * b.2) = (0, 0) ∧ a ≠ (0, 0) ∧ b ≠ (0, 0) := by
  refine ⟨by simp [ha, hb], ?_, ?_⟩
  · intro eq
    exact hx (congrArg Prod.snd eq)
  · intro eq
    exact hy (congrArg Prod.fst eq)

end MomentAndSchemmel

end ShorterNotFaster
