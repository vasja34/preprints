import SplitArithmetic.Quarter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Separating two levels. Strip common prime squares, then test
a missing prime or its missing second power. -/
namespace SplitArithmetic

def spectrum (m : ℕ) (D : ℤ) := 0 < D ∧ occurs m D

theorem trace_zero (n : ℕ) (d : ℤ) : occurs n (4*d) ↔ root n d := by
  have h := as_root (n:ℤ) 0 d
  simp only [poly, zero_mul, sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  rw [discriminant_test]
  exact h.symm

theorem inherited {n m : ℕ} (g : m ∣ n) {D : ℤ} (h : occurs n D) : occurs m D := by
  obtain ⟨T,a,b⟩ := h
  exact ⟨T,dvd_trans (Nat.cast_dvd_cast g) a,b⟩

theorem odd_missing {p n : ℕ} (a : p.Prime) (h : p ≠ 2) (u : ¬p ∣ n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ p ∧ ¬ root p ((n:ℤ)*k) := by
  let : Fact p.Prime := ⟨a⟩
  obtain ⟨z,nz⟩ := FiniteField.exists_nonsquare (F:=ZMod p)
    (by rw [ZMod.ringChar_zmod_n];exact h)
  have ng : (n : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp u
  let y := -z/(n:ZMod p)
  have v : (n:ZMod p) * y.val = -z := by
    rw [ZMod.natCast_zmod_val, mul_comm]
    exact div_mul_cancel₀ _ ng
  have w : 0 < y.val := by
    by_contra! no
    rw [show y.val = 0 by omega, Nat.cast_zero, mul_zero] at v
    exact nz ⟨0,by simpa using (neg_eq_zero.mp v.symm)⟩
  refine ⟨y.val,w,(ZMod.val_lt _).le, ?_⟩
  rintro ⟨x,g⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast,v,Int.cast_pow,pow_two,← sub_eq_add_neg, sub_eq_zero] at g
  exact nz ⟨_,g.symm⟩

theorem two_missing {n : ℕ} (u : ¬2 ∣ n) :
    occurs n (4*n-1) ∧ ¬occurs 2 (4*n-1) := by
  have e : 4*(n:ℤ)-1 = 4*(n:ℤ)-1^2 := by ring
  rw [e]
  constructor
  · exact (discriminant_test _ _).mpr ⟨1,1, by ring⟩
  intro g
  obtain ⟨T,a,b,_⟩ := (discriminant_at_trace _ 1 _).mp g
  obtain ⟨x,r⟩ := two_targets.mp ⟨T,a,b⟩
  simp only [poly, one_mul] at r
  have l := parity_square x
  omega

theorem first_missing {n p : ℕ} (hn : 0 < n) (a : p.Prime) (g : ¬p ∣ n) :
    ∃ D : ℤ, spectrum n D ∧ D ≤ 4*n*p ∧ ¬occurs p D := by
  by_cases h : p = 2
  · subst p
    exact ⟨4*n-1,⟨by omega,(two_missing g).1⟩,by omega,(two_missing g).2⟩
  obtain ⟨k,u,v,w⟩ := odd_missing a h g
  refine ⟨4*(n*k),⟨by positivity,?_⟩,?_,?_⟩
  · rw [trace_zero]
    exact ⟨0, by simp⟩
  · rw [mul_assoc]
    have vk : (k:ℤ) ≤ p := by omega
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vk (by omega)) (by decide)
  rwa [trace_zero]

theorem second_missing {n p : ℕ} (a : p.Prime) (d : p ∣ n) (g : ¬p^2 ∣ n) :
    ¬ occurs (↑(p^2 : ℕ)) (4*n) := by
  rw [trace_zero]
  rintro ⟨x,h⟩
  have b : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp a
  rw [Nat.cast_pow] at h
  have e : (p:ℤ) ∣ x^2 := (dvd_add_left (Nat.cast_dvd_cast d)).mp
    (dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) h)
  have y := b.dvd_of_dvd_pow e
  have f : (p:ℤ)^2 ∣ (n:ℤ) := (dvd_add_right (pow_dvd_pow_of_dvd y 2)).mp h
  exact g (Int.natCast_dvd_natCast.mp (by simpa using f))

end SplitArithmetic
