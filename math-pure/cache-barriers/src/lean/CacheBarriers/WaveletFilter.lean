module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Frobenius Descent, Haar-Orthogonal Density Towers, and Lifted Dual-Phase Filters

Formalizes Theorem 3(b):
- Absolute-shtuka minimal return degree `return_degree` (`d^k = p → d = p ∧ k = 1`).
- Frobenius subspace descent via linear-form annihilator invariance
  (`frobenius_line_test`, `frobenius_subspace_descent`).
- Exact conditional expectation, Haar orthogonality, Pythagorean energy split,
  and second-moment gain along modular density towers `m ∣ M` (`scaled_mass`,
  `orthogonal_detail`, `pythagoras_detail`, `energy_gain`).
- Lifted local 2-adic and 3-adic congruence filters (`lifted_three`,
  `lift_eight_even`, `lift_eight_odd`) and carry-ordered two-table band bounds
  (`visit_bound`, `band_representative`, `unit_lift`).
-/

namespace CacheBarriers

open Finset

/-- Minimal prime-branch return degree in `Ω′`: an integer power `d^k = p` forces `d = p, k = 1`. -/
theorem return_degree (d k p : ℕ) (pr : p.Prime) (e : d ^ k = p) :
    d = p ∧ k = 1 :=
  pr.pow_eq_iff.mp e

theorem orbit_bound (m u v : ℕ) (uu : u < m) (vv : v < m) : u + v < 2 * m := by omega

theorem frobenius_line_test {K : Type*} [Field K] (a b : K)
    (h : ∀ t : K, (a - t = 0 ↔ b - t = 0)) : a = b := by
  have z : b - a = 0 := (h a).mp (sub_self a)
  exact (sub_eq_zero.mp z).symm

/-- Frobenius subspace descent criterion over any finite-dimensional coordinate space `Fin n → E`:
    for a field automorphism `σ : E ≃+* E`, the coordinatewise image `σ(S)` equals `S`
    iff every linear form `T : (Fin n → E) →ₗ[E] E` annihilating `S` has its conjugate
    `σ(T)` annihilating `S` as well (equivalently `dim(TS) = dim(σ(T)S)` for every row `T`). -/
theorem frobenius_subspace_descent {E : Type*} [Field E] {n : ℕ} (σ : E ≃+* E)
    (S : Submodule E (Fin n → E)) :
    (∀ v ∈ S, (fun i => σ (v i)) ∈ S) ↔
      ∀ c : Fin n → E,
        (∀ v ∈ S, ∑ i : Fin n, c i * v i = 0) →
        (∀ v ∈ S, ∑ i : Fin n, σ.symm (c i) * v i = 0) := by
  constructor
  · intro hS c hc v hv
    have hmap := hc (fun i => σ (v i)) (hS v hv)
    have happly := congrArg σ.symm hmap
    simp only [map_sum, map_mul, map_zero, RingEquiv.symm_apply_apply] at happly
    exact happly
  · intro hdual v hv
    let w : Fin n → E := fun i => σ (v i)
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S w]
    intro f hf
    let c : Fin n → E := fun i => f (Pi.single i 1)
    have hf_eval : ∀ x : Fin n → E, f x = ∑ i : Fin n, c i * x i := by
      intro x
      have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : E) := by
        ext j
        simp [Pi.single_apply, Finset.sum_apply]
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
    have hc : ∀ x ∈ S, ∑ i : Fin n, c i * x i = 0 := by
      intro x hx
      rw [← hf_eval x]
      exact (Submodule.mem_dualAnnihilator f).mp hf x hx
    have hzero := hdual c hc v hv
    rw [hf_eval w]
    have happly := congrArg σ hzero
    simp only [map_sum, map_mul, map_zero, RingEquiv.apply_symm_apply] at happly
    exact happly

/-! ### Haar-orthogonal density tower identities -/

section DensityTower

variable {α : Type*} (s : Finset α) (w : α → ℤ) (m r p : ℤ)

theorem scaled_mass (h : ∑ i ∈ s, w i = r * p) (count : (s.card : ℤ) = m) :
    ∑ i ∈ s, (m * w i - r * p) = 0 := by
  rw [sum_sub_distrib, ← mul_sum, h, sum_const, nsmul_eq_mul, count, sub_self]

theorem orthogonal_detail (h : ∑ i ∈ s, w i = r * p) (count : (s.card : ℤ) = m) (x : ℤ) :
    ∑ i ∈ s, x * (m * w i - r * p) = 0 := by
  rw [← mul_sum, scaled_mass s w m r p h count, mul_zero]

theorem pythagoras_detail (h : ∑ i ∈ s, w i = r * p) (count : (s.card : ℤ) = m) :
    (∑ i ∈ s, (m * w i - r * p) ^ 2) + m * (r * p) ^ 2 = m ^ 2 * (∑ i ∈ s, (w i) ^ 2) := by
  have B (i : α) : (m * w i - r * p) ^ 2 = m ^ 2 * (w i) ^ 2 - (2 * m * r * p) * w i + (r * p) ^ 2 := by
    ring
  simp_rw [B]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h, sum_const, nsmul_eq_mul, count]
  ring

end DensityTower

theorem energy_gain (l c : ℤ) : l * (2 * l - 3 - c) - (l - 1) ^ 2 = l * (l - 1 - c) - 1 := by
  ring

theorem sign_bound (l r n E : ℤ) (a : -E ≤ l - n ∧ l - n ≤ E)
    (b : -E ≤ r - n ∧ r - n ≤ E) : -(2 * E) ≤ l - r ∧ l - r ≤ 2 * E := by omega

theorem corrected_mass (a b c d : ℤ) : (a + b) - (c + d) = (a - c) + (b - d) := by ring

theorem unit_lift (m n a x y : ℕ) (hm : m ∣ n) (e : x ≡ y [MOD n]) :
    a * x ≡ a * y [MOD m] :=
  (e.of_dvd hm).mul_left a

/-! ### Lifted local filters and carry-ordered two-table band bounds -/

theorem lifted_three (p q d : ℕ) (e : d = p - q) (c : q ≤ p) (h : (p * q) % 3 = 1) :
    3 ∣ d := by
  rw [Nat.mul_mod] at h
  have x := Nat.mod_lt p (by decide : 0 < 3)
  have y := Nat.mod_lt q (by decide : 0 < 3)
  rw [Nat.dvd_iff_mod_eq_zero]
  interval_cases h1 : p % 3 <;> interval_cases h2 : q % 3 <;> simp at h <;> omega

theorem lift_eight_even (m s j : ℤ) (h : s = 4 * m) (e : j = s * s) :
    ∃ x, j = 16 * x ∧ x = m * m :=
  ⟨m * m, by rw [e, h]; ring, rfl⟩

theorem lift_eight_odd (m s : ℤ) (h : s = 4 * m + 2) (k : ℤ) (e : m * (m + 1) = 2 * k) :
    s * s = 32 * k + 4 := by
  rw [h]; nlinarith only [e]

theorem square_odd (m : ℤ) : (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 := by ring

theorem square_even (m : ℤ) : (2 * m) ^ 2 = 4 * (m * m) := by ring

theorem visit_bound (x y k L target : ℕ) (h : target + L = x + y + (k + 1) * L) :
    k * L ≤ target := by
  rw [Nat.add_mul, one_mul] at h; omega

theorem band_representative (aa bb k j L width : ℕ)
    (c : j + L = aa + bb + k * L) (b : j < width) (v : width ≤ k * L) :
    k * L ≤ j + L ∧ aa + bb < L := by omega

theorem difference_transport (l r L R : ℤ) :
    L - R = (l - r) + ((L - l) - (R - r)) := by ring

theorem two_children (a b M H : ℤ) (x : M = a + b) (y : H = a - b) :
    M + H = 2 * a ∧ M - H = 2 * b := by omega

theorem lap_identity (m n a b q r : ℤ) (h : a + b = q * m + r) :
    n * (a + b) - n * q * m = n * r := by rw [h]; ring

end CacheBarriers
